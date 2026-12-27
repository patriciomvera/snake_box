import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s25964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7895909108658213191704) (lf 57349) (lf 57349)) (node (lf 1035927981531652230) (lf 9371864822732938641460) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333810761) (lf 1130533261996294212) (lf 57730333810761) (lf 57730333810761)) (node (lf 13724936101522781798484) (lf 1062958370959196230) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9597722763) (lf 6715326497336932417564) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155303) (lf 116561655005256) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 738665113598590984) (lf 14430134419) (lf 14430134419)) (lf 3490077)) (node (node (lf 26939175837705) (lf 7822230222052832739358) (lf 26939175837705) (lf 26939175837705)) (node (lf 12282290327) (lf 137997836943368) (lf 12282290327) (lf 12282290327)) (node (lf 1663131) (lf 13959299092) (lf 1663131) (lf 1663131)) (lf 3309923)) (node (node (lf 6715326495144419672198) (lf 7896125292435443646508) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8523341855) (lf 85222218448918) (lf 8523341855) (lf 8523341855)) (node (lf 15906676933) (lf 130855172161606) (lf 15906676933) (lf 15906676933)) (lf 7379409277394614468624))) (node (node (node (lf 4630683653) (lf 9297933715856727310360) (lf 4630683653) (lf 4630683653)) (node (lf 7181017131) (lf 105565330604086) (lf 7181017131) (lf 7181017131)) (node (lf 128656552321162) (lf 138002668879952) (lf 128656552321162) (lf 128656552321162)) (lf 14020088513050675216444)) (node (node (lf 86321394720907) (lf 9297942725255005323292) (lf 86321394720907) (lf 86321394720907)) (node (lf 1450033) (lf 116561923440716) (lf 1450033) (lf 1450033)) (node (lf 65426915254355) (lf 8707745983091911983112) (lf 65426915254355) (lf 65426915254355)) (lf 3359035)) (node (node (lf 114910844559497) (lf 9298077834343338311710) (lf 114910844559497) (lf 114910844559497)) (node (lf 516139) (lf 137998105378828) (lf 516139) (lf 516139)) (node (lf 15101304989) (lf 738672809240461334) (lf 15101304989) (lf 15101304989)) (lf 3178869)) (node (node (lf 10268885128) (lf 139649520484396) (lf 10268885128) (lf 10268885128)) (node (lf 175926223011888) (lf 1269848) (lf 175926223011888) (lf 175926223011888)) (node (lf 130857387475110) (lf 966772) (lf 130857387475110) (lf 130857387475110)) (lf 95667175669776))) (node (node (node (lf 4765048839) (lf 9297978751853001097240) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 116560447045686) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 76974940848136) (lf 130306155323533) (lf 130306155323533)) (lf 3162371)) (node (node (lf 6346382602072256233604) (lf 105563585773596) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995961004) (lf 2064508) (lf 105564995961004) (lf 105564995961004)) (node (lf 48934106603545) (lf 114358605185036) (lf 48934106603545) (lf 48934106603545)) (lf 3342661)) (node (node (lf 46731190542357) (lf 139648580960286) (lf 46731190542357) (lf 46731190542357)) (node (lf 2056363) (lf 1130534357884059662) (lf 2056363) (lf 2056363)) (node (lf 15101321375) (lf 11006705700) (lf 15101321375) (lf 15101321375)) (lf 3506557)) (node (node (lf 990895282651873420) (lf 7527172397661583638574) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026937276696404100) (lf 1130533259848810532) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 139104127639725) (lf 882796792335859750) (lf 139104127639725) (lf 139104127639725)) (lf 7822284257551779889168))) (node (node (node (lf 79791760533807327459983364) (lf 9371864807339775852568) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707655931444491223180) (lf 116561118134336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724066449) (lf 675614717875765256) (lf 114912724066449) (lf 114912724066449)) (lf 3326217)) (node (node (lf 96217938927759) (lf 9298113862040845713436) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363464594523139899412) (lf 137997836255240) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 778315) (lf 9530310670) (lf 778315) (lf 778315)) (lf 3211609)) (node (node (lf 87421443301523) (lf 7822239236948668891180) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685058205) (lf 16845176852) (lf 12685058205) (lf 12685058205)) (node (lf 942187) (lf 11812012080) (lf 942187) (lf 942187)) (lf 83572547584016)) (node (node (lf 55528894341157) (lf 9298122879135705120814) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 891809493645049904) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773485231) (lf 96764003287088) (lf 140203773485231) (lf 140203773485231)) (lf 138548129792016)))) (node (node (node (node (lf 1204357) (lf 6346391613663047041048) (lf 1204357) (lf 1204357)) (node (lf 3288653833) (lf 138550545711156) (lf 3288653833) (lf 3288653833)) (node (lf 114912455614661) (lf 107762542362692) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826975162455) (lf 129749620686936) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 13624270987) (lf 86871887822876) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 139651399532616) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972254741) (lf 747672311913824264) (lf 48933972254741) (lf 48933972254741)) (lf 3490079)) (node (node (lf 10035389090457605750796) (lf 7084369466302363254814) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1499317) (lf 137997837041672) (lf 1499317) (lf 1499317)) (node (lf 6510321741) (lf 950292) (lf 6510321741) (lf 6510321741)) (lf 3228009)) (node (node (lf 7896026205551489900678) (lf 117659287601196) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819292319) (lf 11006861348) (lf 12819292319) (lf 12819292319)) (node (lf 7449944167) (lf 129756331606096) (lf 7449944167) (lf 7449944167)) (lf 9297870661063897497616))) (node (node (node (lf 11074117765) (lf 95667712540696) (lf 11074117765) (lf 11074117765)) (node (lf 11745452171) (lf 109963377180726) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 138004682096728) (lf 59928820162629) (lf 59928820162629)) (lf 1139548160517701820)) (node (node (lf 112710479093899) (lf 7822230220953321111580) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362477615) (lf 9371909871923351961676) (lf 4362477615) (lf 4362477615)) (node (lf 65426915254295) (lf 8707754990291166740488) (lf 65426915254295) (lf 65426915254295)) (lf 3375425)) (node (node (lf 936845489248256140) (lf 139648580960286) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1548467) (lf 137998105477132) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 792716005708529686) (lf 16980353229) (lf 16980353229)) (lf 3309941)) (node (node (lf 1302683) (lf 9297969756748374245422) (lf 1302683) (lf 1302683)) (node (lf 11953868503918762827780) (lf 15838961772) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7449960523) (lf 792723700276658212) (lf 7449960523) (lf 7449960523)) (lf 98965710602256))) (node (node (node (lf 13355786375) (lf 105563317338136) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 9371909859828724056118) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 6124958618387998687240) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3227907)) (node (node (lf 7527046286980775231620) (lf 112160655638556) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 9298122900026426048596) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 747674510937079820) (lf 53332287332425) (lf 53332287332425)) (lf 3260743)) (node (node (lf 46732801122309) (lf 8264925065921484406828) (lf 46732801122309) (lf 46732801122309)) (node (lf 4362575917) (lf 85222217662484) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 96768163708966) (lf 1843297) (lf 1843297)) (lf 3408255)) (node (node (lf 10551960982613777399830) (lf 7896125293534955274286) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1468229558448218118) (lf 1130500274633703462) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 130307497500845) (lf 91266445148198) (lf 130307497500845) (lf 130307497500845)) (lf 109960827043856))) (node (node (node (lf 84122371432581) (lf 138548666662936) (lf 84122371432581) (lf 84122371432581)) (node (lf 1433647) (lf 138551351017536) (lf 1433647) (lf 1433647)) (node (lf 1008921229187940496) (lf 96766150443016) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3408145)) (node (node (lf 711647915559436422) (lf 138548935098396) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12148170917) (lf 738675560167014408) (lf 12148170917) (lf 12148170917)) (node (lf 1810643) (lf 747675610448707598) (lf 1810643) (lf 1810643)) (lf 3318163)) (node (node (lf 100615985504407) (lf 105564659515436) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091037) (lf 10403102742) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 11812126768) (lf 1990885) (lf 1990885)) (lf 9371630615761105649680)) (node (node (lf 125355869642884) (lf 9372080992216517935150) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852103) (lf 96767425970224) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407344877742) (lf 891820485338775620) (lf 131407344877742) (lf 131407344877742)) (lf 9371900831738748370960)))) (node (node (node (node (lf 80273610948740) (lf 86871619387416) (lf 80273610948740) (lf 80273610948740)) (node (lf 7046832165) (lf 117659824472116) (lf 7046832165) (lf 7046832165)) (node (lf 114362699792580) (lf 108862053875782) (lf 114362699792580) (lf 114362699792580)) (lf 1024123)) (node (node (lf 24740957888523) (lf 7084324429206577840156) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403384938639) (lf 9298122893429356281928) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 7305703361494888349704) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3457325)) (node (node (lf 97316511015053) (lf 9371765731446508404766) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953493657) (lf 10403020812) (lf 12953493657) (lf 12953493657)) (node (lf 8389369941) (lf 90170020102166) (lf 8389369941) (lf 8389369941)) (lf 3260781)) (node (node (lf 48929945346069) (lf 7896161321232462676012) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114325151) (lf 11812429872) (lf 17114325151) (lf 17114325151)) (node (lf 7986864231) (lf 15972810840) (lf 7986864231) (lf 7986864231)) (lf 94567664025616))) (node (node (node (lf 1006706695) (lf 9297942723055982067736) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416811) (lf 9371864823832450269238) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114947084) (lf 138004682096744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1148555359906676926)) (node (node (lf 112709673787525) (lf 7084369465202851627036) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288702993) (lf 117661971955796) (lf 3288702993) (lf 3288702993)) (node (lf 118211661586583) (lf 1062924286098604040) (lf 118211661586583) (lf 118211661586583)) (lf 3506497)) (node (node (lf 1543675923) (lf 9371900839435329765406) (lf 1543675923) (lf 1543675923)) (node (lf 1564851) (lf 1130485979371716622) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 936831193784647702) (lf 6510338135) (lf 6510338135)) (lf 3449251)) (node (node (lf 10478020865789331144716) (lf 7896026214343152943150) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125907840344261) (lf 2056310) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040943819) (lf 891802892078989348) (lf 16040943819) (lf 16040943819)) (lf 7084369458605781860368))) (node (node (node (lf 11208417415) (lf 109961363914776) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577765) (lf 109964048269376) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 891787497707831304) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3318163)) (node (node (lf 25840603766799) (lf 9371864809538799108124) (lf 25840603766799) (lf 25840603766799)) (node (lf 12148170899) (lf 139652204838996) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438565960) (lf 7305586271203111387150) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3293515)) (node (node (lf 17044108140563) (lf 7527082324569524437036) (lf 17044108140563) (lf 17044108140563)) (node (lf 4094074909) (lf 96767425511444) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348688) (lf 11140792358) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 5756068777307456864272)) (node (node (lf 999886538786652302) (lf 123156980039726) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 127007083520135) (lf 137999850078246) (lf 127007083520135) (lf 127007083520135)) (node (lf 1067481769849749676) (lf 882802289893998640) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 112159850332176))) (node (node (node (lf 684626317392527492) (lf 9371900836136794882072) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 61026049810447) (lf 9298113881832055013440) (lf 61026049810447) (lf 61026049810447)) (node (lf 1008921229187940496) (lf 9127526408) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3277077)) (node (node (lf 783713206178758790) (lf 94568603549726) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633159703) (lf 1130500272620437512) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827027) (lf 78073245138958) (lf 1827027) (lf 1827027)) (lf 3473761)) (node (node (lf 118209782161559) (lf 9371810775139363586092) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362592303) (lf 792718756635082774) (lf 4362592303) (lf 4362592303)) (node (lf 133056612319460) (lf 13154189380) (lf 133056612319460) (lf 133056612319460)) (lf 7084252365015470014480)) (node (node (lf 3691372583) (lf 105565196386356) (lf 3691372583) (lf 3691372583)) (node (lf 48933166964745) (lf 138000521396272) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986913395) (lf 1062957271447437380) (lf 7986913395) (lf 7986913395)) (lf 9372080975723843518480)))) (node (node (node (node (lf 2483101701) (lf 94568200896536) (lf 2483101701) (lf 2483101701)) (node (lf 1333122667527847972) (lf 9372080995515052818484) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1663051) (lf 138001997791302) (lf 1663051) (lf 1663051)) (lf 2056435)) (node (node (lf 42334217707533) (lf 9297933718055750565916) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781442908838841073806) (lf 1671244) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295908548) (lf 7305793433487435923464) (lf 14295908548) (lf 14295908548)) (lf 3424565)) (node (node (lf 114910844559503) (lf 9371810767442782191646) (lf 114910844559503) (lf 114910844559503)) (node (lf 105565331554456) (lf 1130500272888872972) (lf 105565331554456) (lf 105565331554456)) (node (lf 8389369885) (lf 10067050518) (lf 8389369885) (lf 8389369885)) (lf 3244399)) (node (node (lf 1261056275853262868) (lf 117659287601196) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1441187619047702576) (lf 16845930564) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6912794663) (lf 950376) (lf 6912794663) (lf 6912794663)) (lf 7084333429808762830864))) (node (node (node (lf 1543626759) (lf 7527091320773662916632) (lf 1543626759) (lf 1543626759)) (node (lf 26941055082509) (lf 1490998) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 1130534364192292972) (lf 112713566560397) (lf 112713566560397)) (lf 2072801)) (node (node (lf 95118293049477) (lf 9371765730346996776988) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524526737) (lf 1753174) (lf 97318524526737) (lf 97318524526737)) (node (lf 118211594469526) (lf 90169349013516) (lf 118211594469526) (lf 118211594469526)) (lf 3195205)) (node (node (lf 945853788618670227) (lf 123155906297886) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1466539) (lf 882790748645785614) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 107763145932836) (lf 6376054815) (lf 6376054815)) (lf 3391869)) (node (node (lf 85837127663780156267462668) (lf 105564793733166) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 117111747289221) (lf 1130500274499485732) (lf 117111747289221) (lf 117111747289221)) (node (lf 68726792478797) (lf 90167873175588) (lf 68726792478797) (lf 68726792478797)) (lf 9297978747454954586128))) (node (node (node (lf 1677860873) (lf 7822338305145354944536) (lf 1677860873) (lf 1677860873)) (node (lf 130304812884133) (lf 9371846814931498893376) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750363153) (lf 82472499068936) (lf 53331750363153) (lf 53331750363153)) (lf 3547567)) (node (node (lf 87420906365067) (lf 138548935098396) (lf 87420906365067) (lf 87420906365067)) (node (lf 1089971177462849682) (lf 139654889193596) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 761939) (lf 91268994875406) (lf 761939) (lf 761939)) (lf 3277139)) (node (node (lf 30238650327059) (lf 9371756731943835041836) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389107741) (lf 138001997414420) (lf 8389107741) (lf 8389107741)) (node (lf 15101305041) (lf 107763951239216) (lf 15101305041) (lf 15101305041)) (lf 6715299469142098378768)) (node (node (lf 1351717) (lf 7896161322331974303790) (lf 1351717) (lf 1351717)) (node (lf 126457260597382) (lf 1130534359494672422) (lf 126457260597382) (lf 126457260597382)) (node (lf 1957999) (lf 891809491162021936) (lf 1957999) (lf 1957999)) (lf 116557896908816))) (node (node (node (lf 900803498022609030) (lf 123155503644696) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 91277957880799342247591950) (lf 139650862661696) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14430150867) (lf 6493992579054663139336) (lf 14430150867) (lf 14430150867)) (lf 3375389)) (node (node (lf 44531361898509) (lf 95668115193886) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437512784544503480342) (lf 1130517864806744072) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728715) (lf 11006148628) (lf 1728715) (lf 1728715)) (lf 3162467)) (node (node (lf 100615985488007) (lf 109962706092076) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309023) (lf 85222218203158) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 114362497499206) (lf 7047258149) (lf 7047258149)) (lf 9297861653864642740240)) (node (node (lf 100067236438150) (lf 109963242962996) (lf 100067236438150) (lf 100067236438150)) (node (lf 44535120437257) (lf 107762542116932) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727329415221) (lf 936857581124190278) (lf 68727329415221) (lf 68727329415221)) (lf 7379400274593406222360))))) (node (node (node (node (node (lf 1161938600137375748) (lf 85772107743256) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3288653861) (lf 116560312827956) (lf 3288653861) (lf 3288653861)) (node (lf 48933703852041) (lf 1130534361507938372) (lf 48933703852041) (lf 48933703852041)) (node (lf 13724904574675183108148) (lf 108859570847814) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11476770955) (lf 7084261378811794538524) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 117661166649416) (lf 97318524477583) (lf 97318524477583)) (node (lf 1089988771796639890) (lf 6494001586253917896712) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3522845)) (node (node (lf 44531361882121) (lf 98966650126366) (lf 44531361882121) (lf 44531361882121)) (node (lf 855784546461073558) (lf 1130533257969762312) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956932425629850) (lf 720916) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3342691)) (node (node (lf 7895918115861830975622) (lf 112161729380396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953575599) (lf 137998776582166) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 13288521798) (lf 15906676901) (lf 15906676901)) (lf 86871082516496))) (node (node (node (lf 9463472261) (lf 9371720692151699734552) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 9298023804341949300790) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 10402725976) (lf 1679437) (lf 1679437)) (lf 14020088513050138345532)) (node (node (lf 95117487743115) (lf 9371729701549977747484) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288719405) (lf 9298113888429124780108) (lf 3288719405) (lf 3288719405)) (node (lf 48934106587159) (lf 7674737322161552801800) (lf 48934106587159) (lf 48934106587159)) (lf 3391803)) (node (node (lf 792713258540826760) (lf 116558836432926) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 417835) (lf 1130533258238197772) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 747680008495218710) (lf 14832804045) (lf 14832804045)) (lf 3195253)) (node (node (lf 237595) (lf 9372080991117006307372) (lf 237595) (lf 237595)) (node (lf 1581233) (lf 2056280) (lf 1581233) (lf 1581233)) (node (lf 7047258185) (lf 6494001601647080685604) (lf 7047258185) (lf 7047258185)) (lf 9297942718657935556624))) (node (node (node (lf 9597689991) (lf 9371765728147973521432) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238057828838834188) (lf 9298113876334496874550) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306960629957) (lf 6124949611188743929864) (lf 130306960629957) (lf 130306960629957)) (lf 3187075)) (node (node (lf 7526974222789667537028) (lf 9298023790048298139676) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 864788446912544912) (lf 2080894) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348809) (lf 9396092940) (lf 53332287348809) (lf 53332287348809)) (lf 3162439)) (node (node (lf 46732801155093) (lf 9372080983420424912926) (lf 46732801155093) (lf 46732801155093)) (node (lf 2056347) (lf 85221681561614) (lf 2056347) (lf 2056347)) (node (lf 17114587351) (lf 129753378816036) (lf 17114587351) (lf 17114587351)) (lf 3539325)) (node (node (lf 1302559) (lf 7896107279136445759534) (lf 1302559) (lf 1302559)) (node (lf 1026937276964839556) (lf 1071946881670430756) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 130307900154029) (lf 882796793409601574) (lf 130307900154029) (lf 130307900154029)) (lf 105562780467216))) (node (node (node (lf 84122371432583) (lf 116558433779736) (lf 84122371432583) (lf 84122371432583)) (node (lf 8707709976289488486540) (lf 117660629778496) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085556881) (lf 8707538817509052563464) (lf 123709085556881) (lf 123709085556881)) (lf 3178765)) (node (node (lf 96217938911371) (lf 9371900838335818137628) (lf 96217938911371) (lf 96217938911371)) (node (lf 11363716799950764785700) (lf 698140414741495816) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 680011) (lf 130851414065166) (lf 680011) (lf 680011)) (lf 3277145)) (node (node (lf 100615582834835) (lf 7896026213243641315372) (lf 100615582834835) (lf 100615582834835)) (node (lf 16980091061) (lf 10402824212) (lf 16980091061) (lf 16980091061)) (node (lf 1594336947366314084) (lf 129754184122416) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 7822104113566684741648)) (node (node (lf 99517413499013) (lf 9371909855430677545006) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 1130512369932877872) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203773452463) (lf 96764808593456) (lf 140203773452463) (lf 140203773452463)) (lf 139647641436176)))) (node (node (node (node (lf 1138823) (lf 7084261376612771282968) (lf 1138823) (lf 1138823)) (node (lf 7046832167) (lf 139650057355316) (lf 7046832167) (lf 7046832167)) (node (lf 110514274869385) (lf 138001863589956) (lf 110514274869385) (lf 110514274869385)) (lf 69826975162423)) (node (node (lf 7453250302387237781643) (lf 9297870667660967264284) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 7896161336625625464904) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610133) (lf 8707610875103090622472) (lf 64327403610133) (lf 64327403610133)) (lf 3522847)) (node (node (lf 10035389090457605750792) (lf 7822239229252087496734) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953510041) (lf 85221278924808) (lf 12953510041) (lf 12953510041)) (node (lf 8389402717) (lf 966676) (lf 8389402717) (lf 8389402717)) (lf 3309929)) (node (node (lf 7896026205551422750854) (lf 1409068) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325175) (lf 16845668388) (lf 17114325175) (lf 17114325175)) (node (lf 7986815079) (lf 13959610448) (lf 7986815079) (lf 7986815079)) (lf 6420241635954756255760))) (node (node (node (lf 13221601413) (lf 7822203197156533583896) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 112162400469046) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 10402824280) (lf 44535388872717) (lf 44535388872717)) (lf 14093884496544902398014)) (node (node (lf 112711552835723) (lf 7896017197248293535772) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719377) (lf 138552156323916) (lf 3288719377) (lf 3288719377)) (node (lf 65426781003799) (lf 936823495189987336) (lf 65426781003799) (lf 65426781003799)) (lf 3408193)) (node (node (lf 936845489248256136) (lf 7896161313535881281566) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1548459) (lf 85221547360268) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 7674737329858134196246) (lf 14832738461) (lf 14832738461)) (lf 3228023)) (node (node (lf 1269907) (lf 7084369475098456277038) (lf 1269907) (lf 1269907)) (node (lf 11953940561512800755716) (lf 16846258284) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16040960235) (lf 792723701350400036) (lf 16040960235) (lf 16040960235)) (lf 7822230214356251344912))) (node (node (node (lf 10134610055) (lf 7822284261949826400280) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125901) (lf 138550679928886) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 6493893499862860808200) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3260675)) (node (node (lf 7527046286980976582788) (lf 7822338307344378200092) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3691421747) (lf 9371909876321398472788) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332377) (lf 7674638245168773726220) (lf 53332287332377) (lf 53332287332377)) (lf 3293511)) (node (node (lf 83418980732527781374738436) (lf 95669054717996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362575901) (lf 1269780) (lf 4362575901) (lf 4362575901)) (node (lf 53332690018385) (lf 107763280150566) (lf 53332690018385) (lf 53332690018385)) (lf 3441023)) (node (node (lf 10551960982613777399822) (lf 112161863598126) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12027736550504451858438) (lf 1130511269750145062) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 139104127393965) (lf 1071947978161979430) (lf 139104127393965) (lf 139104127393965)) (lf 7822320286348798918672))) (node (node (node (lf 110510650499205) (lf 139648178307096) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941189316623) (lf 139650862661696) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912656949392) (lf 107761266884616) (lf 114912656949392) (lf 114912656949392)) (lf 3457297)) (node (node (lf 783705509597364358) (lf 139648446742556) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12685058213) (lf 1130493675550572552) (lf 12685058213) (lf 12685058213)) (node (lf 1810635) (lf 792711606722494478) (lf 1810635) (lf 1810635)) (lf 3375457)) (node (node (lf 118208171548823) (lf 7822284272944942678060) (lf 118208171548823) (lf 118208171548823)) (node (lf 9298023808193998979228) (lf 738675561106538518) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925351) (lf 108864805060676) (lf 1925351) (lf 1925351)) (lf 6346382602065745772560)) (node (node (lf 125356406513796) (lf 100067638165556) (lf 125356406513796) (lf 125356406513796)) (node (lf 57729796874311) (lf 138000521297968) (lf 57729796874311) (lf 57729796874311)) (node (lf 139654017663150) (lf 936856480538820676) (lf 139654017663150) (lf 139654017663150)) (lf 9298167898639304491024)))) (node (node (node (node (lf 1089541) (lf 6715389545532692463640) (lf 1089541) (lf 1089541)) (node (lf 7046733833) (lf 9371909858729212428340) (lf 7046733833) (lf 7046733833)) (node (lf 110514207752328) (lf 138001997692998) (lf 110514207752328) (lf 110514207752328)) (lf 1040507)) (node (node (lf 42333143932939) (lf 7379472334386467536924) (lf 42333143932939) (lf 42333143932939)) (node (lf 131404458745999) (lf 138551887888456) (lf 131404458745999) (lf 131404458745999)) (node (lf 120960574963908) (lf 7674638242969750470664) (lf 120960574963908) (lf 120960574963908)) (lf 3359023)) (node (node (lf 114908697059469) (lf 105563719991326) (lf 114908697059469) (lf 114908697059469)) (node (lf 1581237) (lf 1130493675819008012) (lf 1581237) (lf 1581237)) (node (lf 6241820701) (lf 96767089967126) (lf 6241820701) (lf 6241820701)) (lf 3309933)) (node (node (lf 48929945346057) (lf 116559775957036) (lf 48929945346057) (lf 48929945346057)) (node (lf 9371810785588483047582) (lf 11812167728) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7449927751) (lf 950360) (lf 7449927751) (lf 7449927751)) (lf 94567664025616))) (node (node (node (lf 1543577607) (lf 7084360455804573614104) (lf 1543577607) (lf 1543577607)) (node (lf 24741897609229) (lf 116560447045686) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 16845275240) (lf 114912724082885) (lf 114912724082885)) (lf 2089213)) (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416605713) (lf 1736788) (lf 35737416605713) (lf 35737416605713)) (node (lf 122609976533143) (lf 1062924286098735112) (lf 122609976533143) (lf 122609976533143)) (lf 3522881)) (node (node (lf 12013723795) (lf 117658348077086) (lf 12013723795) (lf 12013723795)) (node (lf 1564843) (lf 10403037198) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 82471291781142) (lf 8523620447) (lf 8523620447)) (lf 3187075)) (node (node (lf 10478164980977407000588) (lf 100067235512366) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377215173) (lf 747687708499165220) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943787) (lf 891802893152731172) (lf 16040943787) (lf 16040943787)) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 7822320290746845429784) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511117) (lf 7822320312737077985344) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 936823494652624904) (lf 1712209) (lf 1712209)) (lf 3326211)) (node (node (lf 25840603750407) (lf 116558702215196) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308936883) (lf 9372081013107238862932) (lf 16308936883) (lf 16308936883)) (node (lf 12691760790363645214744) (lf 675618015336906766) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3457357)) (node (node (lf 30238650343447) (lf 98967589650476) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107765) (lf 138000520839188) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457315920) (lf 11140923430) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 5829855753602429288464)) (node (node (lf 999903581552459926) (lf 1425454) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127008023044231) (lf 91269867831334) (lf 127008023044231) (lf 127008023044231)) (node (lf 1135037413930401964) (lf 882802290967740464) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 7822338300747308433424))) (node (node (node (lf 7379382255801213173892) (lf 117657945423896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026049777679) (lf 9371900858127027437632) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 9127657480) (lf 1728595) (lf 1728595)) (lf 3277079)) (node (node (lf 1187857) (lf 9297933719155262193694) (lf 1187857) (lf 1187857)) (node (lf 11437260579116744491030) (lf 882790748243132424) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1827019) (lf 10066509844) (lf 1827019) (lf 1827019)) (lf 3490145)) (node (node (lf 100615985488019) (lf 7527172396562072010796) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592287) (lf 1130500273559961622) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 129755526299716) (lf 7315726437) (lf 7315726437)) (lf 85771570872336)) (node (node (lf 100617059360903) (lf 7896071253637961613364) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 138000521412656) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986896947) (lf 1071964470836396100) (lf 7986896947) (lf 7986896947)) (lf 6346382606463792283672)))) (node (node (node (node (lf 4630585349) (lf 7822194189957278826520) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 105565330604086) (lf 1400875) (lf 1400875)) (node (lf 1486246156249423882) (lf 138002668650576) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 2056427)) (node (node (lf 42333143932933) (lf 9371720694350722990108) (lf 42333143932933) (lf 42333143932933)) (node (lf 8781505959783715651726) (lf 138552156323916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 120960574963908) (lf 7674728314962298044424) (lf 120960574963908) (lf 120960574963908)) (lf 3522869)) (node (node (lf 97316510998665) (lf 109961766567966) (lf 97316510998665) (lf 97316510998665)) (node (lf 516157) (lf 882790748511567884) (lf 516157) (lf 516157)) (node (lf 15101305045) (lf 129752439291926) (lf 15101305045) (lf 15101305045)) (lf 3285391)) (node (node (lf 1261056275853262856) (lf 9298122878036193493036) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 175926223028284) (lf 13288824902) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911047) (lf 966760) (lf 16040911047) (lf 16040911047)) (lf 7527055287578597376016))) (node (node (node (lf 2617368583) (lf 100065759117336) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416805) (lf 138550679928886) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 138004547928172) (lf 130306155323589) (lf 130306155323589)) (lf 2072769)) (node (node (lf 112710479093893) (lf 105563585773596) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751783057) (lf 138552827412566) (lf 106114751783057) (lf 106114751783057)) (node (lf 122060220711062) (lf 96766418878476) (lf 122060220711062) (lf 122060220711062)) (lf 3227973)) (node (node (lf 15944596496403) (lf 9298167906335885885470) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466523) (lf 85221681332238) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 108862657576996) (lf 8523603999) (lf 8523603999)) (lf 3416479)) (node (node (lf 103364630364300) (lf 105564793733166) (lf 103364630364300) (lf 103364630364300)) (node (lf 1026937276964864197) (lf 882795697320525860) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 68726792233005) (lf 7674638259462424887334) (lf 68726792233005) (lf 68726792233005)) (lf 9371765723749927010320))) (node (node (node (lf 40133852274697) (lf 7896125281440327368728) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739076749) (lf 112163071557696) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513254010118275088) (lf 6051207670890045292552) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3178761)) (node (node (lf 96216999387275) (lf 139648446742556) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482805) (lf 698134917183275016) (lf 1482805) (lf 1482805)) (node (lf 761931) (lf 96766553096206) (lf 761931) (lf 761931)) (lf 3424597)) (node (node (lf 47830836371475) (lf 7379517379178834346028) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559213) (lf 10402594836) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 108863462883376) (lf 123709958095056) (lf 123709958095056)) (lf 7084234350616960499728)) (node (node (lf 3557138469) (lf 116559910174766) (lf 3557138469) (lf 3557138469)) (node (lf 1035945575462789254) (lf 137999850307622) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 69826438324271) (lf 936845485422542896) (lf 69826438324271) (lf 69826438324271)) (lf 117657408552976))) (node (node (node (lf 900803498022609028) (lf 138548666662936) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 91277957943850287122169870) (lf 9372081002112122585152) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309199059) (lf 738665111585325064) (lf 16309199059) (lf 16309199059)) (lf 3391773)) (node (node (lf 26939175854089) (lf 6715425577628246376478) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282388647) (lf 85221278679048) (lf 12282388647) (lf 12282388647)) (node (lf 2056403) (lf 11811553300) (lf 2056403) (lf 2056403)) (lf 3195235)) (node (node (lf 118208171532423) (lf 9298059827641410191404) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341879) (lf 85222218334230) (lf 8523341879) (lf 8523341879)) (node (lf 7852630117) (lf 13288276038) (lf 7852630117) (lf 7852630117)) (lf 9371648630159615164432)) (node (node (lf 126456052433063) (lf 112162266251316) (lf 126456052433063) (lf 126456052433063)) (node (lf 57730333745221) (lf 138001863344196) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727329300533) (lf 936857582063714374) (lf 68727329300533) (lf 68727329300533)) (lf 7526974227183351070744))))) (node (node (node (node (node (lf 1106053) (lf 9297861658262689251352) (lf 1106053) (lf 1106053)) (node (lf 2617548809) (lf 117659824472116) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874249) (lf 107762542346308) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826975260759) (lf 114356189331536) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 13624254603) (lf 86871887822876) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221927) (lf 123158724870216) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 7674593206973476683784) (lf 1744981) (lf 1744981)) (lf 3359007)) (node (node (lf 44533509398541) (lf 9297969747952281223198) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953510069) (lf 1130534357481406472) (lf 12953510069) (lf 12953510069)) (node (lf 1810525) (lf 851988) (lf 1810525) (lf 1810525)) (lf 3178857)) (node (node (lf 7896026205551489900690) (lf 9298077842039919706156) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953575583) (lf 11006148635) (lf 12953575583) (lf 12953575583)) (node (lf 15369543845) (lf 13959364688) (lf 15369543845) (lf 15369543845)) (lf 7822131135164449013776))) (node (node (node (lf 11074084997) (lf 7379481339386699038744) (lf 11074084997) (lf 11074084997)) (node (lf 11611234443) (lf 9371810780636921724982) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921925) (lf 16845176920) (lf 44535388921925) (lf 44535388921925)) (lf 114852565098911132447113276)) (node (node (lf 112709673787531) (lf 6715425576528734748700) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416622125) (lf 9371900864724097204300) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426915254343) (lf 891787498916200456) (lf 65426915254343) (lf 65426915254343)) (lf 3506491)) (node (node (lf 936828446616682632) (lf 1294366) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94905178124558540946620442) (lf 1130534357749841932) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353237) (lf 7305703369191469744150) (lf 16980353237) (lf 16980353237)) (lf 3228021)) (node (node (lf 253979) (lf 6715425586424339398702) (lf 253979) (lf 253979)) (node (lf 46734412161093) (lf 1269864) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621353597059760200) (lf 747687704002871332) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 9371729694952907980816))) (node (node (node (lf 10134560903) (lf 7379562404179991855128) (lf 10134560903) (lf 10134560903)) (node (lf 97318390292645) (lf 9371900852629469298742) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 630578721601978376) (lf 130305886822541) (lf 130305886822541)) (lf 3195139)) (node (node (lf 7527046280383705464964) (lf 9371810766343270563868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995960976) (lf 139654889193596) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332287348761) (lf 129751768203276) (lf 53332287348761) (lf 53332287348761)) (lf 3211591)) (node (node (lf 29139004465157) (lf 7084333445201925619756) (lf 29139004465157) (lf 29139004465157)) (node (lf 9224227824150015983770) (lf 137998239694862) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 11006804004) (lf 14967038111) (lf 14967038111)) (lf 3359103)) (node (node (lf 10551816850382935736334) (lf 112161863598126) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1630279) (lf 137999716089892) (lf 1630279) (lf 1630279)) (node (lf 139104127590605) (lf 891803991590617126) (lf 139104127590605) (lf 139104127590605)) (lf 9298023783451228373008))) (node (node (node (lf 110510650499207) (lf 117657945423896) (lf 110510650499207) (lf 110510650499207)) (node (lf 8707709974640019669132) (lf 123158187999296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085524113) (lf 90169080578056) (lf 123709085524113) (lf 123709085524113)) (lf 3244301)) (node (node (lf 96217938911367) (lf 117658213859356) (lf 96217938911367) (lf 96217938911367)) (node (lf 11363716799950764785684) (lf 10402988040) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 104576584825608356753915930) (lf 9530425358) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3359067)) (node (node (lf 118207768879251) (lf 100067101294636) (lf 118207768879251) (lf 118207768879251)) (node (lf 12684992669) (lf 16845275156) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 130853695766576) (lf 1892581) (lf 1892581)) (lf 83572547584016)) (node (node (lf 98967590576260) (lf 138550143057966) (lf 98967590576260) (lf 98967590576260)) (node (lf 57729259987013) (lf 1130517867491098672) (lf 57729259987013) (lf 57729259987013)) (node (lf 139654017663206) (lf 96764942811184) (lf 139654017663206) (lf 139654017663206)) (lf 116557896908816)))) (node (node (node (node (lf 1204359) (lf 86871619387416) (lf 1204359) (lf 1204359)) (node (lf 7046750217) (lf 7896161325630509187124) (lf 7046750217) (lf 7046750217)) (node (lf 114912455614601) (lf 108862053744710) (lf 114912455614601) (lf 114912455614601)) (lf 69826975031351)) (node (node (lf 1155085) (lf 9371657643955939688476) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 116561655005256) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135043605) (lf 747672312853348360) (lf 64327135043605) (lf 64327135043605)) (lf 3457321)) (node (node (lf 10035389090457605734408) (lf 100066161770526) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1581239) (lf 137997837058056) (lf 1581239) (lf 1581239)) (node (lf 6510321693) (lf 96762929217556) (lf 6510321693) (lf 6510321693)) (lf 3195245)) (node (node (lf 1253401) (lf 138550008840236) (lf 1253401) (lf 1253401)) (node (lf 12819226783) (lf 11141341222) (lf 12819226783) (lf 12819226783)) (node (lf 7047274567) (lf 852056) (lf 7047274567) (lf 7047274567)) (lf 6641602564839673528336))) (node (node (node (lf 13221798021) (lf 7895990173451506008088) (lf 13221798021) (lf 13221798021)) (node (lf 1053937981860438154) (lf 7822338321638029361206) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 59928820162573) (lf 138004547862632) (lf 59928820162573) (lf 59928820162573)) (lf 14093884496544365527102)) (node (node (lf 86321394720901) (lf 98966515908636) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416622097) (lf 139651667968076) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426780905495) (lf 936823496263729160) (lf 65426780905495) (lf 65426780905495)) (lf 3440961)) (node (node (lf 936845489248239752) (lf 116558836432926) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1548443) (lf 137998105493516) (lf 1548443) (lf 1548443)) (node (lf 16980353181) (lf 891795196571336726) (lf 16980353181) (lf 16980353181)) (lf 3252619)) (node (node (lf 1269899) (lf 100067235512366) (lf 1269899) (lf 1269899)) (node (lf 11953940565910847266820) (lf 16846274670) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15906726091) (lf 7305793448880598712356) (lf 15906726091) (lf 15906726091)) (lf 98965710602256))) (node (node (node (lf 11208351879) (lf 105563317338136) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511141) (lf 139650191573046) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 639585920856735752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3285391)) (node (node (lf 1171471) (lf 112160655638556) (lf 1171471) (lf 1171471)) (node (lf 11289920813158069854226) (lf 123159530176596) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48933972287513) (lf 9529622542) (lf 48933972287513) (lf 48933972287513)) (lf 3342663)) (node (node (lf 83418980840614172431630340) (lf 9371729710346070769708) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389140541) (lf 2056212) (lf 8389140541) (lf 8389140541)) (node (lf 12986944728738600517712) (lf 108862791794726) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506559)) (node (node (lf 105014031999119) (lf 116559910174766) (lf 105014031999119) (lf 105014031999119)) (node (lf 127008023060679) (lf 1130512369261789222) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135037413930598604) (lf 1062940778773151782) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 109960827043856))) (node (node (node (lf 110511187370117) (lf 116558433779736) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026184060967) (lf 7896161332227578953792) (lf 61026184060967) (lf 61026184060967)) (node (lf 123159329734800) (lf 108860778528776) (lf 123159329734800) (lf 123159329734800)) (lf 3490065)) (node (node (lf 783713206245908618) (lf 9372080982320913285148) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103366241173668) (lf 747682759421771784) (lf 103366241173668) (lf 103366241173668)) (node (lf 2056413) (lf 891790797451083790) (lf 2056413) (lf 2056413)) (lf 3408225)) (node (node (lf 100615582834823) (lf 105564659515436) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564735) (lf 747682760361295894) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 114362363281476) (lf 1990887) (lf 1990887)) (lf 6641530507245635469328)) (node (node (lf 1026919682631049348) (lf 100067638165556) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120453641) (lf 1130533260654116912) (lf 44535120453641) (lf 44535120453641)) (node (lf 139654017630382) (lf 936856481612562500) (lf 139654017630382) (lf 139654017630382)) (lf 138548129792016)))) (node (node (node (node (lf 872488965) (lf 7084324427007554584600) (lf 872488965) (lf 872488965)) (node (lf 7046832137) (lf 138550545711156) (lf 7046832137) (lf 7046832137)) (node (lf 114362699792520) (lf 1130533262130511942) (lf 114362699792520) (lf 114362699792520)) (lf 2072827)) (node (node (lf 24740957921293) (lf 94568469331996) (lf 24740957921293) (lf 24740957921293)) (node (lf 7010555477762724118670) (lf 139651399532616) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 120960574963908) (lf 792708307113869320) (lf 120960574963908) (lf 120960574963908)) (lf 3277107)) (node (node (lf 97316511015049) (lf 105563719991326) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482905) (lf 1130494775330652172) (lf 1482905) (lf 1482905)) (node (lf 8389369933) (lf 108861718052886) (lf 8389369933) (lf 8389369933)) (lf 3162479)) (node (node (lf 48929945329673) (lf 9298113870836938735660) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 16845766704) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 966744) (lf 7449927719) (lf 7449927719)) (lf 9297933711458680799248))) (node (node (node (lf 2617319431) (lf 98966247473176) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 117659958689846) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 10402840680) (lf 114912724082829) (lf 114912724082829)) (lf 2089185)) (node (node (lf 112710479126669) (lf 7822239228152575868956) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362477585) (lf 138552693194836) (lf 4362477585) (lf 4362477585)) (node (lf 122060220809414) (lf 74774710386696) (lf 122060220809414) (lf 122060220809414)) (lf 3547567)) (node (node (lf 14161207443) (lf 9298122870339612098590) (lf 14161207443) (lf 14161207443)) (node (lf 1564827) (lf 738675560569667598) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 91270471270436) (lf 6510338079) (lf 6510338079)) (lf 3219847)) (node (node (lf 10478164998020038606868) (lf 9297978763947629002798) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 117111478853765) (lf 1130494776941264932) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224444023324234301610) (lf 90166933520420) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 7822239221555506102288))) (node (node (node (lf 13356032135) (lf 109961363914776) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577741) (lf 7896107289032050409536) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 74772696432648) (lf 53331750395977) (lf 53331750395977)) (lf 3416479)) (node (node (lf 9961376916589078724614) (lf 117658213859356) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12282388627) (lf 138552827412566) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210304249880) (lf 675618017350172686) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3178833)) (node (node (lf 47830836387863) (lf 98967589650476) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009373) (lf 107762541953044) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401323098192) (lf 130853024677926) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 6346364587667236257808)) (node (node (lf 999903581552459918) (lf 138550143057966) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 126458200129735) (lf 137999850209318) (lf 126458200129735) (lf 126458200129735)) (node (lf 9298226494919463764140) (lf 891809489148756016) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 112159850332176))) (node (node (node (lf 900799099506311300) (lf 9298122867041077215256) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91276186993368266130636814) (lf 117660629778496) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5839167571) (lf 129751499767816) (lf 5839167571) (lf 5839167571)) (lf 3424537)) (node (node (lf 9346855575561) (lf 9371720695450234617886) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437512784544503578646) (lf 1130511267736879112) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056415) (lf 936831191234035732) (lf 2056415) (lf 2056415)) (lf 3514795)) (node (node (lf 118208171532435) (lf 7822320301741961707564) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523358271) (lf 882790749182656534) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 13154287684) (lf 7852597349) (lf 7852597349)) (lf 7822122127965194256400)) (node (node (lf 127005875364007) (lf 9371810779537410097204) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 891820488761327684) (lf 48933703852101) (lf 48933703852101)) (node (lf 16309182643) (lf 1062957271447568452) (lf 16309182643) (lf 16309182643)) (lf 6715317487938654404632)))) (node (node (node (node (lf 1409392645) (lf 7895981166252251250712) (lf 1409392645) (lf 1409392645)) (node (lf 3154485291) (lf 7822284278442500816950) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 114359612014672) (lf 15772262603) (lf 15772262603)) (lf 2072701)) (node (node (lf 42334217805837) (lf 95667980976156) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715618958) (lf 139651667968076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14765695172) (lf 882780299661443080) (lf 14765695172) (lf 14765695172)) (lf 3359031)) (node (node (lf 114908697043081) (lf 112160789856286) (lf 114908697043081) (lf 114908697043081)) (node (lf 499763) (lf 85221547114508) (lf 499763) (lf 499763)) (node (lf 15101305037) (lf 10067296278) (lf 15101305037) (lf 15101305037)) (lf 3309935)) (node (node (lf 1261056275853246472) (lf 123156845821996) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1441187619047702576) (lf 16845946950) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911015) (lf 15838658668) (lf 16040911015) (lf 16040911015)) (lf 95667175669776))) (node (node (node (lf 4764852231) (lf 7822239225953552613400) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416781) (lf 139650191573046) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724033677) (lf 138004682145902) (lf 114912724033677) (lf 114912724033677)) (lf 1843393)) (node (node (lf 112711552835717) (lf 7822284264148849655836) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751766673) (lf 139652339056726) (lf 106114751766673) (lf 106114751766673)) (node (lf 999917328870719638) (lf 107761535320076) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260741)) (node (node (lf 29139004465171) (lf 9371954882630858309662) (lf 29139004465171) (lf 29139004465171)) (node (lf 2056371) (lf 85221681463310) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 114360215797796) (lf 15101321431) (lf 15101321431)) (lf 3441021)) (node (node (lf 120956816408716) (lf 9298023799943902789678) (lf 120956816408716) (lf 120956816408716)) (node (lf 954875284611965060) (lf 90170356203556) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 13429720636300764741676) (lf 792724799788285990) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 7527136352371890192400))) (node (node (node (lf 4899086345) (lf 112160387203096) (lf 4899086345) (lf 4899086345)) (node (lf 6936768500368374268044) (lf 7822338327135587500096) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1513262256791027728) (lf 6124994647185017716744) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 3211529)) (node (node (lf 87420906365063) (lf 7896161312436369653788) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987412517) (lf 698136016694919176) (lf 64324987412517) (lf 64324987412517)) (node (lf 761883) (lf 114358739402766) (lf 761883) (lf 761883)) (lf 3490135)) (node (node (lf 47832447049751) (lf 7527091331768779194412) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559197) (lf 16845045780) (lf 12953559197) (lf 12953559197)) (node (lf 876645) (lf 114361021104176) (lf 876645) (lf 876645)) (lf 7379382255796850196496)) (node (node (lf 6778429477) (lf 9371900848231422787630) (lf 6778429477) (lf 6778429477)) (node (lf 126458200121478) (lf 137999850324006) (lf 126458200121478) (lf 126458200121478)) (node (lf 69826438291503) (lf 936845486496284720) (lf 69826438291503) (lf 69826438291503)) (lf 123154966773776))) (node (node (node (lf 1006739467) (lf 139648178307096) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 112163608428616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916691) (lf 738665112659066888) (lf 14295916691) (lf 14295916691)) (lf 3440925)) (node (node (lf 44531361898505) (lf 7527082316872943042590) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819292327) (lf 137997836812296) (lf 12819292327) (lf 12819292327)) (node (lf 1728667) (lf 13153894420) (lf 1728667) (lf 1728667)) (lf 3228003)) (node (node (lf 118209782210711) (lf 112161729380396) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243487) (lf 85222218432534) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 13288407110) (lf 7315693637) (lf 7315693637)) (lf 6715326490739862650896)) (node (node (lf 126455515504774) (lf 7896125296833490157620) (lf 126455515504774) (lf 126455515504774)) (node (lf 48933166948361) (lf 107762542248004) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727329169461) (lf 108858631192646) (lf 68727329169461) (lf 68727329169461)) (lf 85772107743256))))) (node (node (node (node (node (lf 1138821) (lf 9371648634557661675544) (lf 1138821) (lf 1138821)) (node (lf 7046750245) (lf 1474612) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745161) (lf 138001863573572) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826975260727) (lf 114357128855632) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 11476787339) (lf 7822131141761518780444) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 1638472) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327403610181) (lf 747672310840082440) (lf 64327403610181) (lf 64327403610181)) (lf 3408159)) (node (node (lf 44533509398537) (lf 9371756724247253647390) (lf 44533509398537) (lf 44533509398537)) (node (lf 12282405017) (lf 85221278908424) (lf 12282405017) (lf 12282405017)) (node (lf 6510321749) (lf 15838576660) (lf 6510321749) (lf 6510321749)) (lf 3211625)) (node (node (lf 7896026202252887867526) (lf 116559775957036) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819292335) (lf 11007123492) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 13959495760) (lf 1892455) (lf 1892455)) (lf 86871082516496))) (node (node (node (lf 13221568645) (lf 7527055291976643887128) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 109963377180726) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710733) (lf 138004547862616) (lf 59928551710733) (lf 59928551710733)) (lf 16980484317)) (node (node (lf 95118293049483) (lf 98966515908636) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189365777) (lf 117661435084876) (lf 26941189365777) (lf 26941189365777)) (node (lf 48934106488855) (lf 891787499989942280) (lf 48934106488855) (lf 48934106488855)) (lf 3350935)) (node (node (lf 7674638247921714299016) (lf 138549069316126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1564861) (lf 85221547343884) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 792716003695263766) (lf 14832803997) (lf 14832803997)) (lf 3277173)) (node (node (lf 1286299) (lf 98967723868206) (lf 1286299) (lf 1286299)) (node (lf 11953940565911115726917) (lf 2056296) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7449976939) (lf 8707610890496253411364) (lf 7449976939) (lf 7449976939)) (lf 7084360451406527102992))) (node (node (node (lf 11208302727) (lf 7527136356769936703512) (lf 11208302727) (lf 11208302727)) (node (lf 97318390292621) (lf 117659958689846) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 78074452492296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3219847)) (node (node (lf 7527046286980976582794) (lf 109961632350236) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995944592) (lf 117661971955796) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106505241) (lf 9396207628) (lf 48934106505241) (lf 48934106505241)) (lf 3227975)) (node (node (lf 46732801187861) (lf 95669054717996) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575925) (lf 137998239711246) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 11006820388) (lf 17114587295) (lf 17114587295)) (lf 3383707)) (node (node (lf 10551960965571011592206) (lf 7822338317239982850094) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1468229559387750471) (lf 792724804284579878) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 139104127590573) (lf 936839988938145830) (lf 139104127590573) (lf 139104127590573)) (lf 9371810759746200797200))) (node (node (node (lf 110511187370119) (lf 1245208) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709976289488437388) (lf 1572928) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123159329734856) (lf 91268592222216) (lf 123159329734856) (lf 123159329734856)) (lf 3244303)) (node (node (lf 6420178585566483398790) (lf 9371909845535072895004) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11363716799950764670996) (lf 16845438984) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1827037) (lf 6494001589552452780046) (lf 1827037) (lf 1827037)) (lf 3391835)) (node (node (lf 87421443301511) (lf 9371765739143089799212) (lf 87421443301511) (lf 87421443301511)) (node (lf 16980091053) (lf 10402840596) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 11812110384) (lf 1925349) (lf 1925349)) (lf 9297843639466133225488)) (node (node (lf 125356406571173) (lf 139649654702126) (lf 125356406571173) (lf 125356406571173)) (node (lf 40136939708425) (lf 138000521166896) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712696983726) (lf 891820484265033796) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 9298113855443775946768)))) (node (node (node (node (lf 1204363) (lf 7822131139562495524888) (lf 1204363) (lf 1204363)) (node (lf 3288637449) (lf 9371900851529957670964) (lf 3288637449) (lf 3288637449)) (node (lf 114912455598217) (lf 138001997561926) (lf 114912455598217) (lf 114912455598217)) (lf 13798700558169410289718)) (node (node (lf 15944059559947) (lf 6641602571436743295004) (lf 15944059559947) (lf 15944059559947)) (node (lf 131404458746023) (lf 117661166649416) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762089264516544363790356) (lf 7231916385199915925512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3375405)) (node (node (lf 79724190736521) (lf 9297978755151535980574) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499289) (lf 85221546557452) (lf 1499289) (lf 1499289)) (node (lf 6241820749) (lf 114355115524116) (lf 6241820749) (lf 6241820749)) (lf 3244397)) (node (node (lf 13745439023113) (lf 139649520484396) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325167) (lf 16845684774) (lf 17114325167) (lf 17114325167)) (node (lf 7047274535) (lf 15838576728) (lf 7047274535) (lf 7047274535)) (lf 7084324422609508073488))) (node (node (node (lf 882795696314450053) (lf 95667712540696) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1417261) (lf 112162400469046) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 130852286480488) (lf 59928551661581) (lf 59928551661581)) (lf 17114718399)) (node (node (lf 95117487743109) (lf 9371756723147742019612) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362477613) (lf 9372081008709192351820) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215151126) (lf 74773770731528) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3473729)) (node (node (lf 1204243) (lf 9298113863140357341214) (lf 1204243) (lf 1204243)) (node (lf 2056381) (lf 85221680775182) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 936831191771381782) (lf 1826911) (lf 1826911)) (lf 3277175)) (node (node (lf 1286173) (lf 7822239238048180518958) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 1269878) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906726059) (lf 882795693897973796) (lf 15906726059) (lf 15906726059)) (lf 9371756716550672252944))) (node (node (node (lf 13355835527) (lf 9371810764144247308312) (lf 13355835527) (lf 13355835527)) (node (lf 97318390243469) (lf 9372080996614564446262) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 9126969352) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3293443)) (node (node (lf 17043571204107) (lf 9298077833243826683932) (lf 17043571204107) (lf 17043571204107)) (node (lf 12282405043) (lf 138552693194836) (lf 12282405043) (lf 12282405043)) (node (lf 53332287234073) (lf 82472901722126) (lf 53332287234073) (lf 53332287234073)) (lf 3244363)) (node (node (lf 1237015) (lf 7084360466799689891884) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 137999849668628) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 114360350015526) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3539327)) (node (node (lf 855771350710796430) (lf 117659421818926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 118210990497927) (lf 1130517866820010022) (lf 118210990497927) (lf 118210990497927)) (node (lf 1135037413930598572) (lf 91267384803366) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 9298059812248247402512))) (node (node (node (lf 110511187435657) (lf 9298113859841822457880) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026184060943) (lf 116561118134336) (lf 61026184060943) (lf 61026184060943)) (node (lf 123159329702032) (lf 114358336749576) (lf 123159329702032) (lf 123159329702032)) (lf 3522833)) (node (node (lf 783713206245908614) (lf 94568603549726) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424633258007) (lf 1130494775062216712) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810587) (lf 891790799464349710) (lf 1810587) (lf 1810587)) (lf 3440993)) (node (node (lf 118207768879239) (lf 9298023798844391161900) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362592311) (lf 1130494776001740822) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 13154058308) (lf 1990891) (lf 1990891)) (lf 6715317483540607893520)) (node (node (lf 1368103) (lf 9371765743541136310324) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 1130534360165761072) (lf 57730333745223) (lf 57730333745223)) (node (lf 1144045712696983726) (lf 107759119564868) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 139647641436176)))) (node (node (node (node (lf 1409359877) (lf 7527046284777389129752) (lf 1409359877) (lf 1409359877)) (node (lf 1333091880531165192) (lf 139650057355316) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 114362699776136) (lf 1130534361642156102) (lf 114362699776136) (lf 114362699776136)) (lf 2089211)) (node (node (lf 42333143965709) (lf 94568469331996) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959783715651750) (lf 116561923440716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14765695186) (lf 792708308187611144) (lf 14765695186) (lf 14765695186)) (lf 3391797)) (node (node (lf 114908697059465) (lf 9298023791147809767454) (lf 114908697059465) (lf 114908697059465)) (node (lf 1581209) (lf 792718755963994124) (lf 1581209) (lf 1581209)) (node (lf 6241755165) (lf 114359276273686) (lf 6241755165) (lf 6241755165)) (lf 3211631)) (node (node (lf 1261021641035644936) (lf 9371900847131911159852) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1441187619047702576) (lf 13154607172) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986798663) (lf 15838576744) (lf 7986798663) (lf 7986798663)) (lf 9371720687753653223440))) (node (node (node (lf 4764803079) (lf 7084369463003828371480) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964941) (lf 123157516910646) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871749) (lf 16845291624) (lf 130305886871749) (lf 130305886871749)) (lf 2089153)) (node (node (lf 112711552868493) (lf 9297978754052024352796) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783085) (lf 139652204838996) (lf 106114751783085) (lf 106114751783085)) (node (lf 122060220809366) (lf 78074720927756) (lf 122060220809366) (lf 122060220809366)) (lf 3178821)) (node (node (lf 14161436819) (lf 9371909846634584522782) (lf 14161436819) (lf 14161436819)) (node (lf 2056383) (lf 1130494775464869902) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 96768029491236) (lf 8523604055) (lf 8523604055)) (lf 3375485)) (node (node (lf 10478164998020038606860) (lf 9371765740242601426990) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125908377247941) (lf 792723704772952100) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941613) (lf 1062939679261524004) (lf 1941613) (lf 1941613)) (lf 100065222246416))) (node (node (node (lf 1122313) (lf 112160387203096) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 109964048269376) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395921) (lf 74773770174472) (lf 53331750395921) (lf 53331750395921)) (lf 3514795)) (node (node (lf 9961448974183116652550) (lf 1277980) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16308953267) (lf 139652339056726) (lf 16308953267) (lf 16308953267)) (node (lf 778333) (lf 90169483231246) (lf 778333) (lf 778333)) (lf 3244369)) (node (node (lf 47832447000599) (lf 9297969755648862617644) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107757) (lf 138001863180308) (lf 8389107757) (lf 8389107757)) (node (lf 15101321425) (lf 11141038118) (lf 15101321425) (lf 15101321425)) (lf 6641512492847125954576)) (node (node (lf 8191210140077751713934) (lf 139649654702126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117661167575174) (lf 1130533259983028262) (lf 117661167575174) (lf 117661167575174)) (node (lf 1135037413527748780) (lf 891809490222497840) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 9298077826646756917264))) (node (node (node (lf 900803497552822404) (lf 9371909843336049639448) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91277957943850287122169894) (lf 138551351017536) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12470512451469814947858) (lf 9127772168) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 3490073)) (node (node (lf 26939175854093) (lf 95668115193886) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437512780695877238806) (lf 1130512367248523272) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826971) (lf 1062931982679457812) (lf 1826971) (lf 1826971)) (lf 3539297)) (node (node (lf 118209782145171) (lf 7896107278036934131756) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 1130511268676403222) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 13154304068) (lf 7047258181) (lf 7047258181)) (lf 85771570872336)) (node (node (lf 127005338427527) (lf 109963242962996) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874309) (lf 1130512371275055172) (lf 57729796874309) (lf 57729796874309)) (node (lf 137455262646450) (lf 936857580050448454) (lf 137455262646450) (lf 137455262646450)) (lf 7084252369413516525592)))) (node (node (node (node (lf 4630618117) (lf 94568200896536) (lf 4630618117) (lf 4630618117)) (node (lf 3020251147) (lf 7896071254737473241142) (lf 3020251147) (lf 3020251147)) (node (lf 13758980235) (lf 1130534362313244752) (lf 13758980235) (lf 13758980235)) (lf 14020088513050675347516)) (node (node (lf 81000834017446539126980612) (lf 95667980976156) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 7896161338824648720460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 882780300735184904) (lf 1761367) (lf 1761367)) (lf 3424567)) (node (node (lf 114910844559501) (lf 112160789856286) (lf 114910844559501) (lf 114910844559501)) (node (lf 516147) (lf 85221547245580) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 6125057705276382412822) (lf 16980386013) (lf 16980386013)) (lf 3482023)) (node (node (lf 10268893321) (lf 138550008840236) (lf 10268893321) (lf 10268893321)) (node (lf 175926223028272) (lf 16846028880) (lf 175926223028272) (lf 175926223028272)) (node (lf 15503777959) (lf 15972876398) (lf 15503777959) (lf 15503777959)) (lf 8264925050528321617936))) (node (node (node (lf 4764917767) (lf 100065759117336) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 7896161326730020814902) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960662733) (lf 138004682162286) (lf 130306960662733) (lf 130306960662733)) (lf 139654889996480)) (node (node (lf 112711552966797) (lf 7896071240443822080028) (lf 112711552966797) (lf 112711552966797)) (node (lf 864788446912544912) (lf 1835104) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348821) (lf 108861046964236) (lf 53332287348821) (lf 53332287348821)) (lf 3293509)) (node (node (lf 29139004497941) (lf 138549069316126) (lf 29139004497941) (lf 29139004497941)) (node (lf 1400987) (lf 137998239596558) (lf 1400987) (lf 1400987)) (node (lf 17114603743) (lf 11006574628) (lf 17114603743) (lf 17114603743)) (lf 3473789)) (node (node (lf 120958896808090) (lf 9371810776238875213870) (lf 120958896808090) (lf 120958896808090)) (node (lf 1026932878649892996) (lf 137999715991588) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 139104127639757) (lf 792724800862027814) (lf 139104127639757) (lf 139104127639757)) (lf 105562780467216))) (node (node (node (lf 4899151881) (lf 9298077831044803428376) (lf 4899151881) (lf 4899151881)) (node (lf 8707709976289488486564) (lf 9371864829330008408128) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085556937) (lf 7674521149379438624776) (lf 123709085556937) (lf 123709085556937)) (lf 3260681)) (node (node (lf 96216999387271) (lf 116558702215196) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987297813) (lf 85221278121992) (lf 64324987297813) (lf 64324987297813)) (node (lf 778323) (lf 9530179598) (lf 778323) (lf 778323)) (lf 3178841)) (node (node (lf 84023517546404981246148614) (lf 100067101294636) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685058221) (lf 10402725908) (lf 12685058221) (lf 12685058221)) (node (lf 942183) (lf 11811881008) (lf 942183) (lf 942183)) (lf 7526956208386795044880)) (node (node (lf 29140078338053) (lf 117659421818926) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 1130511270421233712) (lf 1646665) (lf 1646665)) (node (lf 1648378493627318318) (lf 8707800048277673082928) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 1179664))) (node (node (node (lf 5033287691) (lf 9372080980121890029592) (lf 5033287691) (lf 5033287691)) (node (lf 97318524510375) (lf 112163608428616) (lf 97318524510375) (lf 97318524510375)) (node (lf 16309215443) (lf 8707601867903835865096) (lf 16309215443) (lf 16309215443)) (lf 3473693)) (node (node (lf 44533509398543) (lf 98966650126366) (lf 44533509398543) (lf 44533509398543)) (node (lf 12819292311) (lf 85221278810120) (lf 12819292311) (lf 12819292311)) (node (lf 2056395) (lf 13288128532) (lf 2056395) (lf 2056395)) (lf 3260771)) (node (node (lf 118209782145159) (lf 7822338316140471222316) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341871) (lf 137998776565782) (lf 8523341871) (lf 8523341871)) (node (lf 7852564549) (lf 129755660517446) (lf 7852564549) (lf 7852564549)) (lf 7084261372214724771856)) (node (node (lf 126456052375686) (lf 112162266251316) (lf 126456052375686) (lf 126456052375686)) (node (lf 57729259970569) (lf 138001863475268) (lf 57729259970569) (lf 57729259970569)) (node (lf 64328208916533) (lf 1062958370959065158) (lf 64328208916533) (lf 64328208916533)) (lf 7822122132363240767512))))))
set_option maxRecDepth 524288 in
private def p25964 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa329c65300053c5e0d38f169e93166c1ea4f0f807a3c3a786c5211da93b461f88f0c9d971864768404180823b2a74bc0511d2d383e0d38e0e827306ac09c45f78c3217da0ddc1a7037506f60d381bc8b6b186c2da41d1835207420ebc1a903ad073e0d481ce8c53185431445ed86b217b2735c0551cd538f62948e3c9e8f10f41df4f45830a03840fc4f4388f212d27a0c16100213cfe08d80708c8f03640084267833e191a130c2610656099a79ec40b07b13cce0108f329e230124763c59b07b138be2d585cc8d4b16047884681870e38ba147c681064a1bd43524289808e3b1c2ce8289051e07fc79dc2fb06893ce62a18e9a9e6f011c03b4f3583fe07f417d827e9e6715dc77a4f319c720e5a797c0551cd93cb62538a829e5716341e44f29894e0f2a39ac3011cbd1c5e02783dc8b5b16b4281415f826206440af46fb8b4e177c2b187170e6a1bea793c523092d3c9602483d89d3f14cc74f470d8e6a1c32791c57f091a180a38cc72d0e313c8611e857d085e3c4a350c7470d420c9278fc13103221224010814c9e3b065424584d2893b15bc2f44499893213a424e4f1b8ca2180a78cc0d70cce1b1a78bc52703793c5627c84f309693c460158f109e27169c2de4f11888a0efa787c59307913c3601b85968d7f1cd437d85628ca3194435f465d8cba0182785c081022203aa784c01b07593c1e2d585e88d7319ec343465d8cba1ae2782c01b1d79165e2cb84a507953c0e1c8854703a53c062f8860e9dff39843624efb8d963bec2d24efd89e6111a77dc6e90e153be675c87049d7b15fc24383ac8977102c75e44b9897213c425d4e7f80aa39fa77bc479096d3bd624483ac8ccf1cb43334ef3800a060a339c71b0ce53bc602783d89ddf146c776c53d0ab5397e02a8e5e9dd705ac2a284b692af149c24b4189869a0d1c1a48956830b062400681849dd300a40f24ee786e614d475445d78a36156a2e9c5d70ace174a772c6110a2a026475785bb04821cfc348c71f0d2109ee10e827a9dc716140f641d5865a0c9c2a081d49dc30e241c682009c9f16047274edf810203aa76ec08101cd3b6e04080c49c6b06a471a85029d4b0e0c7524ed98a3614741e14ed785ea1d2c34fc7310d3d07060d381c09dab15042ad4ed38102030a768c47b0bed1c8e39a87229d9f02040744ecd844a0042765c59907911c9e38d87269d9316742b84ec78b3a3b1602381fc8cbb1cd432e4ec39d721b52361c6c30e66196a760c00d001e03a275fc22305291b6e39886da9d7b009c1e0473986e20e6232ac7390caa1bb42a74ebb86960e6a75cc7330d853ade75b8eb91aa6080c6a04eb98422082c69a4eb79a6e35841038d488c3f184430f4eb58aee0fdc1d540cb8bd2088c1a240c7818e001c06545eb871217aa754cea90a9d3ace29183af08913ac60d2837902a60722748c3711d213abe1ab85bb0c453ab61a6850b0a623aae2a88ea9873a3a9e37986f50d61074e0d481d29d4b088c15b829a9d47141c264854c9d431854292862880f7068c2a7848b036901e603d800500f1191e02280788c8b000c32386448b6316c42104e9f8aa218b474ec7450dd519d639886749cab000472a4e9b871e18c232fce870cbd3a662cf81fc9d2f0c040ff4e9585ae0d12749c52308993a461a6839c8dc7003c0c1464d8c9a1b8c26946318c2e18c2747c02d00213a3623c85028e53160422183c28e2b1ccc38a46518ca21ca2745c585005a0efa429c6e90d7d0a062448852811706b4045427f850209fc1a24e5589a639541d64e89812e026444b4e878e361b8a73bc08901d11a2e2cd859f052d196634585510cb21bda342ce770d093a162ec829a9d0716ac2f24e818c2e08042ce86309cff167c1ec4e7d8266060273dc45f0ab5383e2908e0e9cf30d947394e778e8e1baa73ac223053539ce29381be9ce3148c24a4e6f9cb61542736c59f07b939660d38e589cd7167c1004e698a3a117c2244e6788f2126a332c6bb0e5a1992732c6bd0ce31c6c338470f8e5a1c3a731c51d08911a6e32c869a9cc31cd435c4e5f8b3e07fa72ec67b0dd9396e70f86ec8dbb1bd436e4e51834e394272cc52b06ba070272bc35b1c7d395635c87350dc102fe29580be9ca314b47284e538d721cd43834e5186d20702727c5ab0b9d393634c87310e79392e11182969c9315b42b785e49c8f15942b385e48cd319a43a04e45811a16dc71f4e4387721272720c30306720a7a71fc22304c525e63e682b312f138f630a83670b9618a22f6c6110bd938ee714839a9c731aac33dc73b0cf519b671483988caf1ac408486570cd938de07281d49c6b04d40e94e338d561a5e39d86969c6311d42574e2f859e38b6111835f068938ae0d18519036938a670f86aa9c4f0d840df4e2586be0b1413145ed8a3218822f5c1a902d2074a077c5eb0ad617b2076c0ed001603ba37cc3990d67196435946438c861be42b146938e8e1a4a711c1a903a9388623c84969c3f1cec39c4e1d808603a270dc6a91c331d1c3424e178e9a1a2637a86888e8b1d1c3a24e1586be097a709c39d1c231d143a386a8817f069c05f8e0f86ca0702334c6570d010e860d18095036e0e7e084867b0e7619a20dfc1a7037d0c6e1d0831b073d38360d1850d069606d22aac1a50a6a0dcc0e44553883a111a26bc55509ae154a705c36f073d) (q (ReplayFast.packedGroup 6 0x1cf602681f88923124439e4fd7870214ec3164fd58b0607a2742c0cd1d090c7618e82f29fa701440fc4fd18b06079a7e7c1f104e9396605a8e589f9b14543744fcb86d239ca7e4c5fd05c93f1e29f863089231b6c2484fc58c9e1b427e1c3750c553f061a985fd0c4112be36e84ae9f7f0d9405981ba9f7b118c28e855a9f7702bc05180109f7316041e04fb7873238a43114fb589f21132172c35305ca18827d9c521037d3eae1b28faa9f631d143164faf8a7e156a7d6c47d027136fe1028dbe9f5714847c44fa984ba3e9e2c181ea9f4b02cc7284fa39eaa11327d0c7410d4e15327cfc0b704c53e762a085ea9f1b0e347c64f9b870218ac70b81ca9f3304fc0da42e59c9a0b927cbc2ed0672097a7cac33304bd3e4e2dd88e89f2316ec4c54f8f85760e0c14d450f8c1a18aa16ec4f10925090e16e824283730d3c287809d028e06e27c6c0e10e653e2e070829a8dbb1b743a646d38842140a218c73f0da610c27c4c0b303813e1e478809d11113e1629081c09d0f014c1eb44d58912135474380210d7a3bd27c1c02503d1080602682009f03013c76343ad891a0eb238fc04d0e3d3dfe350868f048112762b6849c802f005c1fe8ef49eeb16147ba4f7d8a8a388a7bdc585005a3b2a7bcc02b07793dde2c2802d078516ce2d9822c9eeb00b41e04f0b85063c2a7b9c4091e8f00ac7a345b5883a16d27b8c0551e693dbe1268f350aca07ac0f482e9048a09fc1a282fd03f1093612682eb03c93db612283448d8700c478786c300c1095e17582569ed7139c25b4f698aca0f627b3c35f1c7d3d3e05b844a9e53059409c4f1989e2156a77fc04500e1095e12b81e48797129c1f483ca9d9707fc0fe81eb0d0207a2729c58503d538de19982629a8b009c20780749a7716140f446658aee199269cc24f03d134460c886c98db2129c326c64d0d9133e6022819f00e12e2601081310e363c7a5c2c04700e129f6021807088a30d8429581be8897112c275845084030a442ce82008e3f0a4438f46d9807e3ca2125c5f11d7a183c36c86bc8083010466b4083849616bc04147158a9e1a543764709807a3c3c1378f188daf0b5c765445b8aba116a36ac13900211aee38385a48ce33bfc78740419a82010401e8a7d07be16341e48eb90e0a29f41ef858d0b4a15d46a246678ad617322aec5890daa1b5c38a87090bbe15742d24083810608b2020c0411a75199635a86459ca61692020c041008e39b22ccc57d00fa007c11e809f0cca0eaa020c0411d6d15fe1058db4894714ac7b0414b88523ad2020c0411a7d03561d182c68083335c69a814b0b3234f453e83df0946035453e83df1a763d3c68880410d921b646a3857f1a89035602286f31c6e34ec02086c50d8e199c01d8cb900fa03540e18183025e191467c44a394fa067c251454b8aea1692251c03b07be34ec67c8f4f1a220104364867302be0bc46a343a98ae616920a5cd3519ae34fc53e804907be34f4251814b0de638dc6a08cb90c9210ac35d86d708b5052e53e819f1a8200ec0c683df1a7a0ea40468d1117122e1467c80210d6a122409886b70d7a19043388e8700fe052a1d4c3df1a7a344465c83a919f1128e53e840b1a710ea6010807d08560ea20a5cf1f0296135426983510a1a06dc2a584a309ca19e21d4c1310912190435b83a89ecb166c1ee4f6387223c062a38e229c8714742234db3891a2a2a324c01f1c8515fe1788f00875b15fc1d640d78c92035a2ccc58f0b3236ca7b0c35d037d3d7e16881389ebb011c03a4f5b85aa04e27acc52b0379192633386489eaf125427c84489eab13cc2ad4f53808e1cb27a8c49707793d162a081d094fb3d347a28a7d15063d3e69d8d3f094e34427a6c04907ad3d2e2a381d69e8b34f47a280490e013d1669e83d70e01390620f808a9b5b0e1c7204a7d9e8a011479f8009030e060c1c48d3d004e008c6d68d3d1c46139c279844914fa34e42158cb89e8b34f479f8027004636b403487c91c6f335c07c8cb89b5b01141eb8e371b660fdc6d64f3f808a067c03b45b1810a10e42d84f338b360f6a772c58d07923abe761845c9c8710ac75a4e3787d60f846d74db18b020efa322c01d0c891d1e05080108e770e24399c5411c451cc6290836103811cbe29081bc8e031c046d883eb1b691cb6142871f8b3a07f238dc67100051c0e38c85de8e0310041f48db28dff167c1ed407b8a1a01ea37ec0511e890e861aa83a08deb0d5c77246f380463cfa374c6111d5d1b9e2918e42836b068c0da41c5834a07120e5c1a5039518963088624836f068c0db41b9834606e20d8c1a3036106ce0d181b2839306940e441c7834a071a372c38d1c6d18ae309862a8c43184431046238c22188a316c6130c591ad61fd8f328d071ad4341466f8d6a19ba353c6f50de519de37a86768ca71a9c32946618d4e1982325c6e90c95193e374864e8d971ba436546d38e3e1b4a346c71f0d1919ae38f866a8d331cc434c46958e761a52192c73b064913963a384e48d3b1d1c34e44778e3611da166c71b05991b6638d872e88371cb420d46d78e5a1b5a320c7330c81158e38185628da31c042b146cf8dfe158a351c6fd0ac5139637284e48d2b1b9c27244778db211da20dc6cf0835192e368841a864b1a8c19242cd8d2a0b32001c64b0005192632480028c831904001464f8c9e) (ReplayFast.packedGroup 6 0xe0470c8b2e96670e147fc4b2f8a7607240a784b69657145c8074b278a2e0e6c71c900e963f14ec39b87431c321d1435981cb1fae09bc7484b1d870218aa58dc51102820d640da450f8a6e143a58bc5131b4d1d5e28b8756962314cc2a74b0f86ca3eca585c5310a1a153a583c3611ce5053603e801d02992bee29c815503912bce26284d695db153c571ce9d0c552b7e25f8e3095bb14640db4adb894a334a495c52b03811d5e04b81b688870e447a541ed8052096c0f642f9886e110c28142f785f20c7c17b47278b3e0f742a28ee103a51c6e2bb86451e091b3620690468d87160c12c81e88d831b043618215041a339a361cceb041233a2360cc491896082c62646bd8b5619862cd85e48cbf00141ec465d8a9218fa078c04b01e10a060ca828089ef13dc3ab81410ed913de0a381430ea10cee2bb83aa866b1024019406d9cde188a019c43b1d15004e5d4801317222ccc8168055172240b4599804d00a20cfc27b833509fa00cc10a8c1116f62cf4036829b185e12f461a826f20a100ce5c88b33205a0144019406d8b560cec27e8b330b3a3a5c0198215041e2ef42c185f71d9100ce81a8b7117c22fa480e82130b1a2edc1e480190d9a2c4458b8661002a01840c78b5080630c2418a8184803300a45a54017805a412a009cba900da00640ec85832096094400981e705b6005c0188af315fe2bec56f8b070aee0fec77a86bd0e4e3c8c2f88b0a80632e941068b8c802f2ea400c858304a2079c16d904b005a004c01481d900da13dc27e8b87207612dc019801700622cf459d8b2f16862ce4819865f1e09005e5bd8b7516922de45c08b7d0aee005c24485f11e35092e3938602806300c41258c2317f22c745ad8c2b206603d40c7865d204d092e12584a9186a30245b38577002e197e7328f1e8497092c5b3865f1655092e018849903521b0c5af8b6316aa2c3c819858b1e0a121c125807d0d8224ac0ac86528d87197c58f8b27163640cc78285f10ca1197e0c9803101ea01f45c48bfd180a40cc78e865f00c100ce0098af315f62b7c56d8ae315ba3c7c098807d00721c6a00cc06d15ca01b45748b69006600140268b35003203cc07a8aed163d00660368ae9170e2dac5b48c230066015460883f1009a2cd45de801903261b0c5cb8bc2806701b45748b8716d62da45de80191846064c01984f709fa30d425b8b6d1736196c03083df07e21bfc6084b9b9d723b447368c1096db01b45748b69034e03cc5b68b3501ea03f458f8c1d04aa11040634b87835613dc27e81a900a240825b4c213170d2bb60d381ad16d12ba65768ae915fd19463288f22966b2cf41098b34972f16741428f0696d72dec1098b6a972301b45724aed95da2f4c1028bbc95db08341098bb295d32bb41038ae896db06b40d4828301cd2da612a80c09697160c12d81e880db13dc27e8b6d031a067c8298b91204a12dc03686ff17ea2da45cd8ba116962e5c5d7803f205501b60d581ad00da0042829c04717232e448299057170d2f1e25382f114692db65e3905520b2011c0228b6d16e2082c5bd5059a05a415682b8bc7035606a45b4804503020c0482a5057804a412a5e3cbc7004e2d2c5cb84ef09fa12545d08489032221b25e3d011008e2f1c82acb8720a72e341038ba4a0a312b44e74bc7a0962f1a827c4ef09fa413624b8f76978f2f1c816504b84a23f52824c3e70791411e08e802300e941160d581ad00aa0042821c28701d940ee141903aa08312dc1ee503f8a76072a81ec00501e140ee0d681a9009a03c281cc51906b2188a81bce1b073540d65f483f317c140ce1ff840717f13a6602a8e98a05f1aac1cb4bc39786084c6174ee582822732606c3eb1dc92f1e0238b9197222e941058b8c96672ccc5e3821517a52cce104820d17d1053638d814c962340b45c88b1101ee0404599804315c92fd65fa902f07ca0fec6064bf597ea2ff41f78bf8a05f40cc608501b8b02009c207901aa05b40b48088025174a40bc5c8503387c6308a818c2111a7940be1088b86a04b06ac0d6802700212eee8128b9117762bfa816d025174940ae244864ca0530a943c95027875a3c145ad502597220854572470980fa03dc38450238b563b22810c30103161cd425a501f83c6097280ec037006a00cc5f08bc70e6a2dc280dc43b077d406613989c4a02f01f407b809e977708245e94853885e0ffc1d54599885e1662389c71310a60eaa579caf3005a009c5744af395e600945dd50158a6a3932809c373073540460d581ad00211936252864d0b2d3dee2cf80551ef5403e04e81b6a01b1604249500b8a1638ec31150098a8a05f425b50078a1a3e62802c17502f60042801c5330c26068c2868694821b0ac402c810ca0030e242a2817d03a53ffe2868da69ffb0e240b481ce9ff715140b581d09ff315140b581d29fef0e240bc81ce9feb14346d38ff39cba153a7f8c50d1b4e3fbe72e85509fdb135c084866f8cde1bda7f5c3cd08213f9e27c84f3096d39360e58db78d0a153a6d3c355012a06da63fc08d019a04a2271c349054a3f9a247cc7f1b6e08346d342e79c9a0b9a212c52d1fc10a762718425091d0a6614e833305313fa61b081ba8dd314247d086e89fcf08741204fe58a42389a7f1c0b51ca13f861b481be9fbf38443154fdd816a06f27edc21d054e1bd27ecc4810271))) (q (q (ReplayFast.packedGroup 6 0x14242838aa2a1fb13a409c4e4d8a6a0dcc72650fb85520abc3c547cb89961f2a5e1c00b178543e615582a30f1d3a163a28e1904460ae41c38e84a1ef149c5a150f5965638e483650f38546087413b50f185964362831c5271ccd039e0739062a0e7001c83950ef833e074a074c007000a03a2876d0a3204143ae012807081cf003c00680e6a1bb14ac86e50e99c26143a873c34d169643967148738a1c7057476b4ceb8a8a33aa859c153216509f61ad8383056e09f2870c52706ca02e40e050df8a8a3bda86ec0bb0379436e1a6862299d313cc67450d9843a0d3c19250d79c8e38ba86acc0d16b538ae79384f921990b7e16f8e2aa19b148c22790cd0899434e2c185cca1a3003c00680eaa19f0ee401750cd875e11ba865c351027e1a645ad50c98bea120416c50938702424a171c2cb05c5422e1ba908aa18f430431650c59c321d1474242e58bfa14440a182e49e970d2c7a54e33859638ca861c5130cd22d2a860c359171142fe6d58b5a8187008c06150bd82ae3b5a32bc657063542ee17c8492a17311b466050b78656427a85ac38b0c6136fe1c48dbea1670de434e8e1905e607140f780cd052941ae835867ca1630a1c16150af88fa11ec16c45b3868a0a2e14585b29daf0dec3068ed70a1d42ae2c190aaa15b0b541a250ab804a07aa13ec2231c8a1d243438e8484f309f41908278a10b421427c8eb285bf0b7c2f6451386a2144c0a381b49f9314640a38fc89c8b0d6428c867b1c3e3912742c3811d092df61bc8b7c9c8b2b747228622a15311e477550a78cf606d2852c02d1ca51a6633e869905c138ce1cb8e3305c5428e004800d00e1189628c83590c4a2b72850c0fd18d1419e83386a8973717845cd509f85360a5c0268ecea13b002c00280c4a13714ec1c081c8a1330d8c750503f870240fa84bc3b91ce142561c6903501ca01140e750938736386c7e05091809201d2847c4f103ad42361e684148c3f08a40548e40846b08d430f508b971218b2844c5830b9d421e23c90858a460ebc24950838ad6173a840c745210217647eb50818c260de40d28e190e8a40fc17780cd0d42086c14d417982f205cc008507fa0f6014414a507d8a463882177c37b0a762c7417781c897fb18645fe507b85360a5483cc59d03fd3a362918e8ca0ef31cc633820718c941d61c88e30a0e7001407545b3810e16ca838d0270046002c060506f8902140a836c349073941ae33a8198a0d3174c6b14c2f985e0d12833c745163941961ba839ca0c7012c0c050618a8a075a82fce290bd9416e1c28e229b7f15140be81d68c4b1a0c3124dab9c720e6a6d1c51320b531e663c8dab1b7e325a63ccc79041a084c6d1505d8a260d2c82dc141036941262368d5c99070d7c174904898f331e41038c82a03b0d7c0f1901c8bcf16742f35059801607e282ac4f3014e022a829c3590ead41461ac8e2a989711fc62546258e861892824c2490689411e0e9804b1c4540ee05c81baa06b409c0dd50338e6e40ae3a2850ea05313c40e94d659a92336c1398d649dbf3b7c0e75027804601c2812c0450301385e29c83810a1e057470b5021808a061a17bc69f05ed4076011825ca01f011c0ff500b8a4e07027e0c53b1d613e6e28a842d0c453e6600281f89f1339ac0fc805109713dc61b7839a84eb09d419182f29edb0d343104f4b9e621d5a673c3910a8e339a7a0c097073d3c8e19982649e3f0d2c3ab4f1d8086012c0d04b8997121d3a78dce5f09713c2e0b783cf0971385e70b81c89e0b13a427c844e9e0319ec159902e9deb0dd471d4e859fae3a1481f4ee38cd22b72113c61b044e0d12770c1671e813a7e02180749d0305847d64e7588f2255a737c37d039539b670f86229ccb06ac1688e2c99af039466b4e358be21942718ce2301022fd269dc5470bd52ece2918bb29a73386c0e54ceba00a074a674c41f17e9339e740804d1e0107f602881fc99af038c0084cd3882a10ec2094c4d83a638d40c34c4b85a617da328c651075919de33b86b098930b440084b7b8a460ebc5bd8492986b00641764c11852e304414d4c2f883a107c1164c2b9b0e34f41038d4e9847336466b820719c130760158416982301340ff4c0d9c720c6a37ac2b30de930260818cba980b0e3c73a4bfd85a60d125fcd0371d612fd60e98e23009603aa5f4ce1b072d2f861af82e91ed92f4e01583c29787003c0c34bbd888211b25dbc04703f12ece1d7844697530ba41a24ba58a8e0e443184b9b8bc615c25cbc2e904c92e461568e908b6b089c2da4b8d86de38ea5c4c6b307352e1e29c81ca8df319ec3ab46f5869a3f3437a874306421be25c0c0291a712df60ae853903912dee27c844696f314646d34b75875e12625b8c26104ca088c16242418d220902086c09902192db63098e9e8e37101c38d428187fa0a0226dc0ff18190a7626d829c96d70d348054b698b3e3dc256fc53115bd1c9e02a872696cf16241d44b63855a40a201bc0372091166607b859896bf14ec7cd4b5b86a23e621e5c03f07952d560108ef496570d545954b1d8a762c72287c37b0a1d2b761ac8adc96a3013478546cd80921b325a5c5111f812d261fe8f04875b00841d64b4386ca3e2212bc02904ad2cf62c9826f0b4e177a372c1a90dc92cee1ae8e7283db160c0f64b39805a34ea37fc0550dfd2cd60168ee2965f) (ReplayFast.packedGroup 6 0x240028301030d2fee12585a48c032c245708645075916e62bb85f10b4a1c1c730872318420e9c30085b9160500de75c80368bcf186c30b82850bcd2d868c08baa9683048403c4b2d841a2f6a57cc61b0c3215c2429c341065e214a223c4ff09da112400c844690a7047409082628ebb03fc3ce46cd8d9a2d0413689d28d9b09ac4e9424b974e092c1ef84ed09f645f424b8f74866b0d0419781e503d6160c131424b8d9a2e64125875d09da13ec2c284970975092e36683df04962ffc745872b002e161c61683350af630ca395c5850d7e1c865ea820917d5161e27f84ed002e3c84226433584961b345ff917b0b3630c461b858707be3dd48528335185a169c619848505b61c462f887038c06190c390424b8d9a0f7c202840710a608341258e7f1795183e30785a70e061caa125c3c516721614852917b1d163dd411786bf05b6166c2118485230a2f745ec8f1317b61c442f8824a90a71b341e2885317f51d76580875d0aea2c223aec6cd15ea45ec2cd8b05161a161c1ef8b01165a2be419a875d16061c3c2d386a30be22c22596c40115f91d768bd859b160a3a2c2118b39045e0cd47898b028d9b2e9c1ff86cd07be0fec1fb8afd0d7e428460d812117ce082c5e846cd974e0fec1ff83df1ed2012457e412f868213fc19790a10d9a01dc090808b04c6004479481e480770b6c03b818d068213fc08b811d167e2c84045803b002204bc5b0814d0912309235fc61b0c321d722dcc5b90d7d096e30d86151b3a2cb412d9088984315dc1ff8f0890a715cc2ba8c3b18420cd460c45ef8c36185c2f74015802a15cc429442f885e0eaa8c2cbcf17962f3419a8bd6a303186c30a9180a307186c30b8660a3030944844517f984a0fcc57e517da2fa0f941f78bfaa2fb303c1fd8bf68bdf166c2f7517b8c3618642c28570a2f315ec2438429074d45de2bb8575180d45d67ba845f1eed45ce01e8f2a996f011c65b51718fda16ec3ea516f86ba06ea1f0c3e1085215f41e48001075545b63c982af0f8534d683b8213041a34d28b5cb111d4e3dc28b4c14120d6368a8b3c3730a6a3aaa03dc6ab0d6219ec70f86a700f617b28b2c6c9094e157c26986030e461b82716c35f1c5a089c2f45163883a1132790c24f16711c4e217801f0e263c828b0cf311c1944a625f8b0a9fbf0dd429b8fdf2251251629989451f85457e0908074a2bb13e42758492a2b7264c2dd8aa08f9b45643e684550fa9456622c845714fd455e42e881f013a200a43cc86d10f2132442a4ae38a662b8a675c38519d545560a983791b69403628d8e20972f0d7c19c8b968b5b40342e6861b0b591ae682886b9039142f616590bca2a70e342a38f6322a3074c0b08cd6a29f14343b9514d8b8a18a2248cb4b0bfa12428a5c351036945261bf8aec89b700f426d496f869625ba803c351200d451e19f80130b6e0cb4131406d8a1601b2529c36118920bb2422d14714a6132c4225147899e132442549ab86f626aa893c34b224d451610882031b8d2c7e1b88b1e9f6314cc7d8854e936f0dd41b8836f136d327664e83f7195d450e1aa81b692df0d544b74e6d869a39b28a0c00b000a0322893cdab036d440664982051b753aee06891008cd319a47e64e6f86e62bea6dbc3731d75311e0688e6e94ab12fc52a46858d0a15423aec59f0ae1111629a86790cf6386437681cb01fe1542081c4450205041e893875c81f736dc07d8c47020e3372891c3e7224544ae1a58eaaa24732748958cae990f448c657820b190d0f6e2b283daa27f13e42758496928b25143a64ae395c615427d8cfb10dd5253615682b31299031629983751d55003e0078009018944f62178cc0a277080c1078c84a27314b4314513798f22ea489acbeb15e208345e4513386ea2db2043c0870689304619c82cf182125be1ac896ea2630d84805512f88fa3d7a6a4cc691ac208346a447cb87fe37aa3aec7cb0eb944b60468de7869606da1f3cde71bde0f9c6fe512b87ca32926f3c3f307fe379a894c34d20c9449e26784c90ec53ca62408f28a24b142428387d2a247082410a8dc894e3142c2838a70a243386c836511f918a297c04b87c6a23b447443784c51591447626584bf10e9446e3cb87a5054a1f1a465c50d0a12141c4654b2786aa2c9a88cc3630c511d4e3a984cb0f092bb62998aec9813040460451178a56111a88ac36f1d51071e29a8659038d02c60588010a227160c7c14f2985a23ca2888c373073903ee6db80fb01fe31ba467c50b0a1a1424467510f8a1614243eb48e18a16143428388e0a21b37dc70283f319553e5e1af8f96988336342c68d7a97a716041dd41038b022f4a07ec34b06920d3444c40f5820603f466080f518dd03f607c80fd188142860248cb7804a01d2342c6850391040e66e8cb70206311a6dbccdb214235726dac5351b6e07225d4c2eb175131ee6da8c7b040e084c6434c7b98f608346d24db59b6a32bc1028dc882034434660810118dd443608281071881442e19c832b05d930266ae8c0918d143ee285850912411e6687d8798a2130d840d38c49068943e6024812a9aab09bc1358d54928b1a9c2a84799a1f2251415887989b9709bc1358dcaa1f70ad487d5107869a19b47b6492b816a24aa882c53506e6154434281caa20740dc0e5510186fa4052479c3711d2241b447950ff8a16)) (q (ReplayFast.packedGroup 6 0x86135800105e20cf40108c130e56005c6164021867a0004178826b0042305400b803a8043114c00083350002429419e85850d7e008219ec00105e209ac2c28b0315ee005c1d342f1878a0bc2135c0010b0a0d0c1d4826b074e0cf457b43a795e22c0435f83ac867b0f1413582f188a60e9a135c001167216dc1a0832f0752098c8bd84930abe16741358c1317c6082c5e6426b800245ec2af859d167216dc1a0832f0752098c249802d09da13ec21784d119f20cdc1a0829509ea0cf427d81d7097a0c0c2ca859705e21d7407f826b0f061f6c0ae8b6e85e32cdc59882f1168d165e4d682ab0f65165619b833d06062f9c5e48bf3178e2dca2afc001167216dc1a0832f0752098c19b842f0536274c2af87df05562e522afc001167213b427d84d1816e4132217c001005a0cf427d842e8927000459c840b214202dc745444789162aca217c043021e020476780711d1e3b8409c43ab885a2a621a1c05708a600041a183a90e560e9e20a83a68753000422983358b0e0cd21a1c343074f000427d8e8b1e4e3dd21a1c05708a600048528585082a1afc1a18f2100410d0e00084ed09fe114c2db844d066b3ddc097c4ed09f6125a010c05706820d0c19b8215226d00060008453025e015c2af8021082e39fa010c12f00421c841068b8e80430e9c2af812f0002114c223824b00422ffc5ea801b0afa10a41d586b71866460c61883350b2a0ea219acb3f17aa0d0419b833518610ea65ff857d075230c42d386430be230da1d4c2870bdd00860978021041a2f2a010c00100420e9e09783a7185a0ea41068bd687530e9c2af842f1872015439683a8885f0e9c6008c2d0b1204bc61d871b184d0ea61d4855f025e2fac5f6820d0b061afc5e443a9825e00042298447042a165c61643a78002114c2238596825f157c1d3812f07510eb61058aee825f04bc5d5800108a6111c30d86190b0610bc35f85710b360eb21edc59b0ae104be0008453088e0f6c6008583085e1afc0978bde87b7092c2c480010aee16943838e610c92114c2238bab0032160c21786bf0ba90ea61d3800108a6111c125861b0682186419b84ed09f630b45ff8b010032160c2178b210d7e15c45f5842b17aa166c0828c31052e09b44e0879b079a01bc61289c9104e130424989c6874f0ea45d38b99074e01242cf83dd09ea13ec39a84b6806f00dc8bc43ad97b2082c5f743a7800200862148573171e163c000824b0042191475a402184960084322824b074e2d742438b64875300041258b0115ea2c241d683a90e0e39848bc8afc875b2c042c58b0c866b0a7c80c412f84162f2a01bce610e0e0ea2000cba7000200dc0978bf72306300a097c037173e04bc0008b9d0c36185c19a866116090cd62068f11175904be000824b00ae04bc60c84ed09f6303c2098493066904be01b9183175900de5cf812f0abe0f6c2c4824b006e1c1c730860109a22bd458483ad15c11346730824b041a2f2c5ed83ad169d00de01b857317f50f6e01b800104960f6c5fb8c0f16ce1c1c73086b516b10f6e2f38b94825f2e7c01b85b70abe13440128049081a428408b8853025e0f6c0f444d189a2085457a460189ea13ec2cf80550e6a4102268cb9f006e16dc10a8b090b12092c57e848709a1157e0008b9c806f0004125803717ee30542c18c130c022bdc01281eb05b630642af8b588c03304c8c0803b842a2f8a01bc03717fe30b42c191810d7e2fac5ea820916020094024840d214200ec0f5403796c200da2f3c40d0242428201bc5e70d7e160c73f840d006d179e5ca820b171d157e2bb83ad0ca239842af86ba8bab2c641058b14800300041e2824b08222a1a2dcc10f204d165e30d861521a5134e2148a98885f186c30a858304a217521f0c3010df9007e00f842e802b1c1c3828e611d720f82000c01517fe00045808ba318662d2435b8eb91da230da00ac0011746092c00a8af5041a08545e58bdf0bce46046018c0116ce1c1475c8ed1181500565d180010b1a15dc12580152302180410a871b17e100565d180010b1a092c00a84d3161208545f844d3890e1c6c268c5b9161900de581821517d900565d1858d0002005461d8b03169200dc35b4015974613ec276849300020f14209801509a22cb458444d184960cd200acba309f613b424983c50826092c2f3801516120cd62438a8c802b092c19a8c3d16ce1c1c3828e611d7200547878b2916a22d1219ac58d0e3500065d38ba3004a092c1a083370b1a45dc0008c07066a1b645bf8c2119f22f6c090820b17e10cd612586c51cc22d545b2400197462d5c72a8f6909ea0f145d184fb096a13b4249802504962e0c2528a8b00022ddc19a8cf88003129412584d10dc21b7c7308eb91d7a00042cb44d189ea0f1427d84b5049613442694b8397062f7467c820b02422fca269c02504962a2c78484d289a3185430b804517062dbc10584a516e613442a483a30c7d3da65d191770b1a092c77d86d89cab2e8c2c684fb09da124c0238e551ed22d5e243848b16ad3da625384f5078a13ec25a802504961b247848a8a9cab13d41e28ba309f613b42499177096a011c012824b06820cdc6108b8316ee12942438a8b1caa3c260c68071066b048419a4e55894a39543264335804a185430b8465023a18fc18983349843011c67c8301022e048483d8bb69837) (ReplayFast.packedGroup 6 0x450a32ac5330a0e19545a54b7784462dda5c7c22316a20ae45bbc2951c7e2ddc12e46bb86961aec59b4677833a19dc1cd4b8b86ea2d361a38519217d2c961ba8aec96471cd42084b1986022eda12cc24904b20d12589c58d0aee0f942d24af78a3e3f82577c2231c960c9c12f45ab809e0f5a1edc5ab07b52b86283854e829b41440a68adc8dff14f47a146cd82c605b405842858b3a0a141e281fa8c37040c314451187d63abc8b944f580923cf2276c50b0a662c62107c20f17291246288849089ab009c1de43418d663dc20ffca1512aa16ec4ff403b974e2f245ca8bad040e0e8c30a8617007618fc2a48bad03fe0d045c78ba304262b9c0238b4102422d340c68d4509aa2e621a0c4f509f613b45e8861b22fe0d0460744ed89ea13ec1f783fb080e13b430d834115ed186e0238b410242067c6a28b2322f913b65e68bcb15de0124013915e80772e9c01d8001171e081c5c54267822a099a19bd0d90d5507fe00085790aea2f1201dc1ff150e00ec73f8336807713d427686150c2e00ea1a0c7350dfd00ee1d1803a866f2fac5f283eb17c507fe30d861505422f1c5708bd703fd083e5d68211174d07fe5e3820f004e13fc276833716261b347ae807703fe11341a046cd8d9a2eb2589c20f175a011c366c21104062f5219bc20f066e2eb4024804704061b3219bcbc7066e083a366cbd5179a0fac5e74337866e092a1a0c4ed09f63d4219bc02705422b841a084f5066e13ec79f8ba716462c9458982950d9a12dc7994b25979e10045e84b2389ea13ec37fc4b70dfd2c4e1508341066e3e0414b8b1309ea0cdc0878baa962713fc276844d1626260c4a5826d1872307c2168b24841f00041078bbf042a2baa107c211041e2c02589c00116462c4c5e04b23847608e45914bd78b02173a570c00106820cbc12e86a515c12f1e5d38001178e40c25e4c21117592f1e1fb8b98975b00045c543f787ee2a1a5d5c07321de3b72589c23d16252e76101820f15dd2e0e19381be888b0dcc1a5850d036e19ec222902e96ff00b459c8f671ca502c605280b08e8f02b43a34b778b06408a53fc0091de50cd619a8a7e96e711545434b6f9a922dbc63982091aa52dbe10a820b18cd2d9e157831a96cb0ad418d4b61895613925aec2b320d92d261118b4896b303847fe4b57812e42e2429c3750a66142c4294b558a1a2c445a9cea7166d2d4611182b905352d3e1a3839a96930e347c54b47869a3b9a5a2ce4d1dce09bc7d84b3f8a8a161a59bc34b09a12cb60668b2c96630e0c15b8e4a965b35546b24b2981660972330c5330cc12c861aa8da28e2703347f6457d8afa1c4a58cc6550c452b861a08ae0962b34f489d9100961b083c101821119112c260708dbe960b2fa47374b038cd2401a2c3c0e10b0d2bf6215842919892bd605f846c95e335b489e8d8895c3000412f49c786aa08f40db4601856e18024e0c0e11ec5214e1a68ea8904f39bc70d90128ebb142c8aa472b8a1a0d2c8b347238a160d348b3472186de3ab238dc4c502aa36d2386cea707351c16273849a874314341d0470180023b2a2d9c2d90b651bf62368d888dc309ac68146df87223fe2362c52b1fb91afe1c88bf48cdb0d4c3368b4a8d7738e40da4685869a3dc2334ce5d09ad19963768e1f1695198622b85508ca314cc7e14649856e395a322c53d0969190e10882031b91116e22d8dd48c330e147be460187063afa2f7c38d1ff1175627381be87cf0f9c1f8840707fa37a22e8c5430a0516f61f183ef193d165e1fd8ca68b2b14d41bc86848b17191400f4587871a388a2b0c6691655157e1c681d289a30dd41cd44bd885a35ca25dc3590cf6387c7cd8adc8927023477190388913008c60e445b9bca12b469344478c920fdc322442f8b160fec33243c585fa3cea1d6c11d204d0ea62d585af05350e9e2b2856b0ba10cf6383870d0e4616f42b0860284b7067c810401f8afa007a125c25b1b1a36141f58d7a83ff043c0cf806f03fe046c08e8e7f0972092c19e804105e22a2c1d382111a0a122c6cc43a799f6122c6b342f185e234542548d82867b3dd41358a8c85e3129c2528d1c84d709ac67e84871a1109ae24584891ae9092e25c824b1af634fc6818d951a323dd42568d6f1b66364a0ffc06f021e047473f81ff04960e9c69f41ff823a0634135819f00de39fc023810f0972046c01182f11afa356c187821103fe01042b2833c85e31214178864d007e00f466742f19e5a3472135c06f021e0474135806f07520e9c17843a9823a34f403783a789320d0e74580b716710cf60f481eb225e3eea19ac45515310bc673f870084d739fc125825b84b6361c1f78d7884b710041f48d7c849735ec66f8d85078a363412583eb1df245ca125cd8d1af60fac62085790b4900860168001208a3dea000c021173e000485284ed09f6125c8ba83130c2a185c31f412f86b238ec81c4021825e00820fac40b1e9900ee2ad863e804313d40008585004212ec27d803b096a186c30c8ec9157207d460b8c3f094a30a20facba70002161401084bb08a63ddc2c3917b007613d427d84b515720bc430b8ac3084609ac852824b066a09a40fa8a390c1a096c082845a866b2edc4e982a9060a299a178cbe317e612945f3403b88a600047bb858700762f9c5598bf109162d4a01dcba704162f445ed8447169d)))) (q (q (q (ReplayFast.packedGroup 6 0x15dc5d7800b0e5a367c2c48c890052162c663400b839a35dc5d78bb100160014026805519ca360c126814b049e0914663828501ce007a0a5c24d03ca07a417485650ace09fc0fd822d0789006e0e68d771b3615dc5d78bb104ce31dc00d8215041a084c6b48d571a8e0cf40a58d8b05d636742d287071cc20cec00f8423198e00a4127811f213a3222175c58304a2412c0f38007000a0bac1748f3504fe15ac11683c503f1052e1e38d831b3608546b4833d039a35dc00d8577088e2c4c6638707068639840a58d9c878f366c10a8d69067a084c6a3820d1aae07346bb8577175e2ec45b48257088e331a1a1cd9b042600646a3433d867a366a133cd950686355c6cd840f1a8e342c1088d691ea6367c1e38d830b1a07346bb86b50d6e3ae436c8f0f1a3a099c672440f878e07340128d951e7e0bc424c826b09722a2a1e3c343078d0f8616a8fd88687366c0e68d770b1e0d0c6a3820b1ad2415c6d08d9d07c2360c2f380379b1600dc6ca43e1839a35dc1a18d471b36082c6b490571b3a0f84663801f0d6e3ae40128f3f1a3a163c36c8d9487c30d0c6a38d9b041635a40e68d7707c2046c6c18d451b290f866cd90a10236082c6b44343840e366a073c6711b3d021e025808701cd0cf62c683431b0507366cd8baf067a31dc0e68d8307c2351c671820d1aad0f866cd833d0797084c63b43438b1e16246ab8d9f00aa1cb20e6cd9b0b1a342c6ca833d18ee101c0e68d69175e084c6a3802d1b42122c688820d1a3a355c0288c88867b365419e8d470796360c6cd858d068615e477d8d9b0b1a009c0e68d690db2347479f8cf9081e04546c58ccf19c90f2e19e8d471b36102c10383c79cfe355a1a1c027039a35a46cd83df07de10046c18d8b0092457a19ecd95039a35a46cd833d07de10046c185e71b150cf66ca81cd1ad20cf46c185e708160f1a19ec1cd1ad2415c6ce85851702331c1a1802703d60b6c0f4822f1b3615cc685858d1b42122c19e854a878f07346b490570b0a2e047ba8e8b0a4644fc2264343884610b4745840f1b1507366cd84f51b0616340e6849f1b2a0fbc1f083c6839b13d438c86c71a8e00b41a18ce50aea103c6c58d9b1b0636541f7858d039a34741e583e18d961c2c2a58da0839b366c1f08cf8810f03ac0e6808687c301bc1f08d548aeb1b1c6a38f75090a13d46c18d9b1b2a0fbc1a18ce50e32010c2c2802d1b4215d479f81eb00ee347416d818d22c913d638c8d9b09ea167c6aa47199aa631da204c4091de11b1e1088d9a8687366c1a182111a8d0d0e2c2802d019a0a846cd8baf1aa631dc6b2804700421c046c1859d007a367c137834307be3cac38486c7198e1c6400c8b3d1b390d0e65b83430252406c5bf89d29acb366c6aac20b1aad354e10a8d9a8e4b1c3c3924d498e3e367a6a1c0270092102c03a4015802a2c4a141cd9507be35dc6a18d83082204846a28d571ea6367c2c68d0b0d6a1adc75c86d91e1e34746728283163135162c682071a8e009467c8da11a3a121c36481911a15350e1ef840d1b16350c6ab858f040e351c82b8d9d006e36826a1c5771ea6367c2c485a50e0e398435a8d0a9a830da489c4d39801200140c34d3786020bec09c4c1d983a401a69ac3750a66431a5c7c38704460a540f9861506ce2e3c7dd81ab21592e3e1b38615070e088c8a38e95171d34561a58ea8836b0d2c35486ab1c3219ec2aa8191036932661a38c9884b3000412c4d09868e209a19acb730669338e0008f7a8b7b0fc42de4cdf8a4a38825d3c545174d336628d8e66999f0fac8b94cb98a5245322dac5c30b692ed60008bb495d700045754bb980022ee2626d047189932661b78e3285bf0d4416f4c1186623042641c00119052f860008be0991300047b74ba980022ea2633c37316b9311e1b48ea116ea12643528e50988338c478b4c3f88fa125261ec70d0a9d30ee1b385cb1f3d30e673686aa986f0e3c1a24b2986ca2ca2619d03f04de3f5a618c2cb21c52cb65968d6519c609b466c4c2d8a2e449a5f4c37317d22df207cc34b06e614d4395839d01f234e2614c50d0129309e1a59160984b0d443ab4c219e823c7a60fc34b0a2e06d260ec67b0dda2e8a60cc4c316150b762318bf48467068c35486ab0d4219ec1199142847b175c28d82dc847308e4662823d197208ec65d42e597da0c7c1724c1785960b9260ac5351d61304e2858f6c981f417c1cd4c0b869636ac82e4c078a6a14341cd91270d521ac40468e190d4e072c2a880cd08a6049a601c4cb15c13006285910697ff14d4623428f851e06e25fdc4650bad15fe2bf8da497ef0cbc0df4bf58a3a3e8a5f9cd3520ee354c1028d4097e30b2c7e44bef86ea2fb65a58e29169d2fae1788d7b1b2a12b468c4be7864a40ba5f2c351217d08fe2a18ef6847308f46a182391ac508f611f823d1a6d2f8e3e48bdf88b21f7a5eec099012e226a337d1710f250a6e14d90230529042e085866f0aa12f6e2de8c9897b340dc0e44bd78a2e025c8934bd586e20a9487a4bd186e60ab45f48c46979f0e343994bcd86ea0dc452689c113652f2e2618bc988b2135a5e3c50908ae459a5e2c38d01c2073a35fc5470d7d07160a781c497830a9439c4bbf898a153a5d6c35d1f652eae2988ae0974f12040ba84b6974713145854b998a1a2c425cac34d1f6d02561a580951e02) (ReplayFast.packedGroup 6 0x5dc00840f99556272c07c891e8e3f1c7c71647d783be39423e7c3750e191e163f387d70f9e0e942648dea8f031e0426487849bd711546f54e4b8ece132c3f34e3b8f821f145a587a69c73077c19d4e3389d23daa716c2cf0605170e2e485c30ae136ce6d980109c53142c28387e69c370dd45a74de988ae2a624d5c37506fe26aa6d2c0a71b4937365a5887089eb0e3427a447f88fe12da6c1cd8314150c860a183209b930edc7384db39d9a39026d5c3c71531369605c90049b4339fc7c08e4a96d31cdc3a087431c321a9c3598b689b3f0d1c7b8465382de194a0efc0a703bd183e2c88c1321b617c43074d9d86ca13a40df4d9b899629826ccc45715391c3e2d38f130b221c3a6cac45710ad362e284891c9b0728f455b8c1715893606212865c9aef0d340624d758666411c7664d699696298264cc3750a660d1c15a8eaa974f115c48e42f383e20bca329c1650021181e053808b09d60cea2ffcd471ff605ac25c8ba71dd6013c274801101020cea2b1c87309962b1a0f9c1f31b59103e65e829485df0d2c20741e186923aa20a4c34706ea0e743548745163a386484d86ab0d2e05242ff81e11931077e05c801082931d147eb85910c0e05640ef85630292194a0efc34f0e8a3f5c2c88e190c0e0bbc0ac82e103be07847e246738ce6000a614c3751851171e2e385c10ae1196629a865917fd0d061a383409acb0e3411183651a8e005436c8cd71dc24154711401582c2005217bc2f70e95355e1a881b69aab16dc7824d53864e38c26a4c6d909e23d6a4f1c37513c5351e1b2903a9a8b1c3c7894d1d8c961b425cbc50b0aa2396c7e645e98bd22e92590cb21159129261ba836f14911c0e2bd8702926f0dd41b989368e1f1c3c3514af1972e38b20f2c1e515e1283609f8141141934460a086b89a17147422f8fae873f0e7c56e4ce59ef21cba4f1c37113c5338e66b861e8e4b399434081868c07115c37444459e261c9430140f9869a073207bc44501f203dc0829104999f391437642d79c7e09745bb82d704b1331e1c69151179d08de1c4823701021cca65ec133196f01440c34c8b8702184c0d28e190e8a0bbc3504c89a14a12624e3c5190cf21cdc4e390388df714ec1c08347073a1aa43a2862d0c56164460080e70bf217ec37d42758d3a1a4c1b782a903e209d263bc6790dd61cdc56e8f9b0aa130e60a7823e8bef0b5c2fb4c358c8e388a619c34b02ba14e45ec46298b8e18a2612c4790a8e12da5f4c16b047d2f9e29b908a9763151480281d6975f30e45a74b8f815202ec0084b8d875e11847ab458b8a4e162c8024b7b8d6e12d25b4c5350a160d341b98551073a03fc0e547099ce63c5c1948327015a02843844b3d9e523fa43a3816f00c60682141c16b1ff23fec1418331064e03740df90fd0e8d2c4e80290de95fb14b47104a8b9f9a0a94872472d890205d47af47198c2a11e485d8ea08e170d940dd47099d02191c77081ce8e0f456c311464781ba191a380ce7321ba3c5c19480a91d023b8400883271e3a073a36cc38d19ae073a365c0dd1fed1b26285854e8c370da4296861b1ca109fe1c2827f1ec11b1e2318ed48d8710742b846b79ec63e045d246b580220ee424a467189522c72321c03b0a0519061ea83d70aca00141df45e780a60f622eac365037d16962358f0c8b33009c02480728b1f0d2c7988b5a8b170ed47334493875e2dec8ae85b709263aca2c4c6230aff16dc5bd457d85722e3a2bcc34d202515de290855a8aeb147473d419d80b206722b9c9d301a224922a5c6430afd13d666b81d689bf30d484c44bd86ea184c10e834917cd123e70c87451865121e1e384479cba3092036c35900d90c862658b4b09221d0426f86a7180507ee1a68b8d1ed907960f281fa846f15040bc81d284630c8411b8231081f3cc40db43cb9636132c33443c78a1219821d6cd391e7d0d0e14b8115053d0cf608d822901150cee1b281c085d7088c14f42e99b0212946c84289871e0ae4725428584b207a2141c1bb037a0c9c13fc4e703a5099e1a380c484af1484776424d891e09346e68205196509361098207191509261b0892a848b3ac470d8e0a845b0d1c5f441fb95fa32f20f2caf115fa12f20e6c53517a1052e2858fa11695039e2858b9481af397c25a404d8a5218a2023c1e3189100de1048d4e803f04c401c8640803700e403e80d68017366c0e68d7700160fec6ca40158baa074a005c00b1b3a006c00a8c768037007c6ab8d9b175e2ec410a82131ad20bac6a340158036366c0e680151a8e08441418d68802b002c6ce801f1aae011c00a8d9f175e2ec482b80190b0600948898d69198e07ac38086c30492167c6c18c83078a1c245db828d19c9007e6cd820d040e082c63b8d4720ae35a200acd9b002a35a400f8d57041a081c63b90571a8d007e00a8d691b362ebc5d882eb1ea60f2c6a340159b362ebc5d882150416084463b8d571a8e009436182888017366c0e68d77001635a410a820b042231dc6ab8d47002a331c2cc857d1a92339200acda1008e006c6cd81cd1aee2ebc5d882570512367c2c480151b06103401b40159b3616240e68d77002a362c1d68d95031a067c24386c91a3900566cd8589039a00546bb400b803607346cd800b1aae083400f400b803607346cd800b1a8e084c00fc28318ed002e0e68d771b36)) (q (ReplayFast.packedGroup 6 0x30245b78291213d2dee11181a90a8a1a6c6d084b48c033a94300859d061a3a5c78d4af580e62bd45bd8073151a01e45efc30d1f122dba546c3a300e51b862658a8c891b1b846c9848d1add2bd62a4846f00e618643c08af4977b361c6a7820b1ab92dee59980ec8bab01cc31d85d490bf142c284885e963731141058c42962b343c655818f1a5d233e6498c85041632b2307c2630b0609722eac0bf034e01cc31b835b0a9217543078223056e0e0c18683171bd211b45cf8d85068a0b244678e730a6a43fc2a886eb218a21ac26590b31489233e1ad8811099639cc496469b89f643241a2460f8baa15246f4846d17bd181e11286068bab01cc2a2838503a636948b743b386a60d4446142e1880e0fec64d428785c21a6c37b41c79806397458d407380e6299a075c411004e1052039c0730fbd021e23c84b500a63bda039c549010e03ac83e8cdf00e618fc2a485d520fa337c6258f391bd22e6c61b83b3093101ce075807301f3337c32e407380e6021c0758633047e233c0a7860f119e03e46d98889038e1c8c06888a0810f17540758cdf0a92021c31f838d0a8a11e430b8f631cca335c5bd83b50931021e2ea80eb19be152431f83090a8a06a423c835f0c2e2fa411f8f6307222e9425a859b010e38c478383391c4903de1ba836f122103ae5f1850d01ee03ac492420186ea0dc44eb40eb81d62f8c2868201050e394c2e4c6f70d662d92143c2871c7a2acc2e48b648df30dbc51e45c98d5619ec70f8e0d0916304c560428786962b0c6d586ed0df22a62100c5d506120d7c0d4838d04462ff42a486171ec63ce407d8e6501ca038c1438b9b0402011c66b8e1504ba40742e48bbd1bd22c52729cb111585392e1b78371135919868028f0281d703ac3308e2d9c7a1972075c5d51ec619840758e3d17c6392c72b8e5281d741cc8688ba502d638b425c8f0b0b3603ac7668f070102389272bc34b1e06053c72b84cb22d1395e4348b911051394e55a8b911399392e2ea8be30d5619ec18a834b10ce38ee6d18ab28cc32f8c1a585d5061238ec4db86610dda1bdc33d86b31e3e0e7415689ca8cc317541848e3b136e2f8c28686611e9636ac54e4661855a272c33089e69c772f8c2a480731ec637a423690731da61b7c66080971a022a5c0a088569b670ab444f473988ae23222eac7df0baa299a314c2ad0e71175631480730baa392c46b8db31c7a37a26d9ca070a1a115c2298db308f238ec5618e5309262b02729c50d06ea2f9477588569c9b430c56045d580e61754725c8d70a1a183e07b89248bab281c314854917c6183c725863308f21752725c50d1c9614cc24385510dda19ec2898e3d152d392e3198ab70a2619ec35586ed1b3e135c51e84cb061e21aa307c50d093e392c299837516da099c2438551055a1bac37686f70e8a19ec70f86b30ca2144c6cf860f156a421c54d4e4b8a1a36cc23c90091c7628f41b78bd7210e2a7271dc47920122fa451c886706de2f926d9cac11b03430c5594be380e6235a334cd3b116518a631487bf0c522f8c03986290cd2453c29a85510dee1acc6c08d9d868e404a6c0cdb70ed919a603986290ee61ea46c08cdf0f921f6426486689b031dcc8a787830fc2430c3ec847920121ecc1b78d9f17ca1ac43b086a717d2154429987e28f0b143407b46298f0a337c3c087850a9218a461b4cdd8a1614344614c3788f211bc31f8543047e12d40298ec71e722f7e0768af58ae633723f4c50d0a0e22f23ebc4b7096a05bc76347cd94322b4c28988ec8f573dd413046298a92151431487858f0215242378d85150e1324559478197be2a1a334c6690a251dd622b86588ea71bdc35985788a4f149c3f4470b876a104a317c0271b6118a623c8b7b0bab18fc29284968ad31dc428987a68a4f1dec3d790c30fe106ae0d5906e89ef009c0d044718b42170a234c32704b910fe21f850286770d9c31442819022132c49641339b6602ac00840cb89ee1dd43b1813f0f5501ce1b28d81019601cc29390e10382029c329823e81f7185c1118c3680e7032c18780cb0a920c5457a80cb1b021b7c2a1861706ca069c0398f0b05021f5c0b281df017e351c76686530c0e03b41c78e9b0bc20cec14385cd1c7d01ce05f80cb1b021b7c0398d470c6603ec1de87850f9a38a43c085350aa21bb437b8e1f0d6615e471d40cb9cf2032a083c5650785032e0658d9d1b01032e2ea84e908d210941b281bb017e01cc8928d81029e150c0d384b500a6077c09987bf020e0f340658e4b0ea60d3429a822786e62f62065c0cb0c620db46da87828197185c317822701950cee2b2833a820f041c07d44699b4a1c2a19dc5690ace0b6406540fb8a9202fc23887cd1b0901ce73c836500e603ec0b78e4c81f7360403984b90502013c0248e531cfe38cc2a48469017e0cec07d9159049e39566a78c6f040a34f2234c0bf08d1394e6c083651e160a04726c16503be06ea140c5431c6612dc2408e3880e736042a183650a9202fc726915908d236146ce81bb037e340405c8f7909d235b425a828100a601cc6374d9d8a863672726c0bf1b02150c1b28d9d1c9a06ec0df80a7017213a425a805303be05dc7298f7714a60c62729d0a3082d393605f854908d936766ce84b69c5b12e45d28f8108851f5e0b781650fad37ae044842081f3115c07c417f82fe) (ReplayFast.packedGroup 6 0x4044d044e1854e18dc3f742a78202142429985510dda387c27086591c4a15144c585090aa21bc433582a7013230da270c7ed1f9a1e4a1e5c4e10f4500de0398037151a385447b83850a8a186406c81d3200a02b48b74037951a385443c807311ee0e142a28619200203640e9900500d60f2c08c803687972f745468be313ca20bc44f83cb13b52a3670a8073151a249430c90010232045401b4a8d80e618dc70a892501de2a345f18d51934a219a5f1c87900e6385449283850a8a074c30c80d9200a01ac800847917c62dba546c38520022a346a84e3b8a6624a2712c93f1f9a23c270ac5090a6a15443758e1900e6219c7588de9861a28e269ec4cf150d21e669e8878951321ac2678a8890f3152443c4dbd8642248a6d9ce1f1b4b2b046cccfcd1315083e1ac820e9b23207c7e6887a9aa3357c6a8826d1b2121e62338d848dc3152443c84cf0dc134f654384cf10cd259e45c8b2b12cd30de08480cd20b52f7631d807296072f743bd809d0f2d1cf65038b0311ad00de39e83a3006d30ce22b87648c0318043f1437986f230ca5c6c52317190eb60cf83ac89bf0d8c26f42858b060a120dac50d0369303e61b8f8897db37a43ef4bab897e2eaa1d9c347076503de1b980f68b73040455c4599881616621aac0430b7108ce1aa823297b30d2c607407b86b201ea0f0c50703c12f361b8837311f1171e1b78bcc80e701cc2e383348f17142c2fb45c79532219c533878b0b8e24942a48ac10c7e2bf61a683730a6a142457e823f029e2f6257ec37319362acc5f6861b8612281a2fbc34d1879171e039878b14ce114c3198867040214244928ac313a634f446b85c713160d245a284cb19be2aca2e3c3690a5a17dc1a38a0715fa312c88c861b1fd6171a2fbc9d3158603bc1008b452126132c51c8ab308f23a842fb85c7079a30dc2d04d3d8a120d2c5a281b51b25326e4928a39156631162659154982f36643f1478b8f162a62578c50d153b0d2c61e478b953a01cc22b8a6715e204043ce87e10f161e42578ca9d00e6299c578872d200239d46228a391582281c60b8ab2988b326c4144af191ae274c5608371069a12ec35582a907392a76533842510ce235c4e9834b1b561aac66f867b1c7526a609f86b8934b132c559407393a601cc2848a9880e7299c03989250a6a15443cdc6f70d66364a3c5c371135113863c5879b15e21e92218cb971f9a16ec2708430851f0a9440f40af843a0a3a039ca991a7a299c0578073134a2a744a389d713aa2bc62998b96953b14246228af11b7a15442998a9d0fc52bc61b88e7515e131165628da5131926960398a671a7a02bc622894713aa1bd47e6879d0e861cb435990011c9626926c1c3491ee131160398a671a7a02bc6c18ac11b6631126dec6ed0dee387c3598fcd17221e426d9c371072215143968f03208e05d43a38f171b66135c2658dbb9516261a6d9c6ed0dee387c3598fcd169e254a6c1c371103221a44d4c2a50b76039a039ca671a7a01cc05749a5969e269434289a895e34004396850919362bc46c185330aa21bdc3598b4f0d0a27aa578cac514122ad451d8347099645aa039cfbf00e502be05785091b6608044eb889d0a662bc42a84db39b66236446d82a9190936ce1b8850915e235dc2a84af186961c32057c0af15e2251c4ea856111392bc64c58bd511ad02be4e98073015e219c46b83710a120d2c5f28dab0d5619ec70f905d140e2e941c886170a8a06a45608ab321b611e42db84b50b362bc26d5c371073536a63428a389b270aa418d4d3d884a18cc5338d931192143469e4da586920a940624d938a1218cc5338d3d90ce235c69e8d778a662b0a6bacc2702822ada69ec5510dda19ec66f8ceba0ba2aca330c34b1ee102be05780a30cc1326e4348a8b1f7e20625e0c34917812a2e1a68a8a8e5b15143968fe9015a0284323900503a10a3e1aa81a305960a3a642c50b1aed31163ef8de902021e64080854905864122621ca6914b63f6c4b44a9d958a263c37a8a9c8d37025c4c145d18d361742612c17d18492a3639e8a8c96f72dec5b74c379d320c0425c46d38da634f2609c02707852a366df905915192fa61e685a0820304043ef4be39cd612d2369d1451b76081c6ee46278c4e17043694bdf975209725bdd0eb1d6d174630b85d09663139c77e4af58a8642d201bcc6f006e3572546cdbf1f322ec2112c225011527ee22b89fa87c305dc1f048ad9006132c46f454b8a9636a46de82071bc1180649480d113ad17566c68d510416357a21fd0390c46083e1a988ac820301cc107831302021804074843f1d9e013c02584b8887f0adc111835b1f521922080c073041e2f8c07181010a8a06a41c182b70626088c31b835b061a1a6c25a8ceb01ae02f459886490c1e39241ed410197c6083c0398af504460adc07280e30a9211b46f48b3306b633ac6ae8489020243ac12e420f96f603b45bd8073166641cc53e8b7b00e62a342ea907321a20e142a281a906b60c341898ceb1c6235d40448c09041e1a6c21f82628bab2dec83985d5151a15242368ed318112dee039831700e62f7c18690a31f122f8c8128b7b21d6012425c4bdf80e62a345ef4be38c3201ca5bdc0730c3215cc61146678aca199a27ec4fd0d352bd6039831700e62bd41c182b70626088c1ad854900f218041868b7b08de))) (q (q (ReplayFast.packedGroup 6 0x1bdc70c86b31cde19fc5b387968cff19fc44889408cff275c1b88bc1169e2562218cfbf0fdd0c762fb8afd006e0c7455c845715e61bb433d8f1f11b50c7601b8afd0bee0c742848abd0a6213142a786f70d6610c45b3889a886317dc57e8037063a2af42848531098a153c376867b0bee2cac4d0431d8a12284c33f8ad70a6213142a786eb0dee386434e86b31cde1e6c218877b111a228c45c8223071a038415c836f02ae0a547b881ef063910c62a786ed0cf60d7c1a581b71b4602344578a9d06da0dbc4db80f70f76291411180e1057206a484c8bfd086122be1a5854f0dda0d7c61e836f136e1eec52782b91c891e6e29884c50f3519fe4738531098a153c376867b115e0dbc33f88b8915f153c37b86b3169e30f41a588ae91cf29244734a138612284a3cdc79b0a9d284e55e88db0a1214c4262854f0dda19ec5ad8a0a91cf284c5f288e694230e5432e46db859a1b3a2fbcafd006e17dc55c8509098a2c943068a388bef0c2457e85f70b920f1a2fbcafd006e17dc36d8a110f5a13145638baf0692254a5d7c50916230dd42998c3c958f3e94563834b114d2b1e2998509098a0dd461e4a11940a1b6e1ba85330a120d1c61e84c5157117de57e8509006e1b6c2628b110dee1acc70d8a090a120dd429985f68db70dd428487db0db62b545088baf17de16ec56390f713311b6e56a88e51716284214ec6db05391e3e3c78b2b0ee12dce1848a1a870b055c1c244af8c1a12ba5abc6eb16531d14581c50f14712bf657e8ac2912303844484afd9462299c26285310a12153c37587450a1e37a2518c037157122461c48e23039e139c44849c781c241fc5e249678a1e22ca448c6cb02e6205e3a381bc8f2b143c50d478d87021c6a3b5c53115791bf61be871a84630dd432b834d1dea322c11890388caf1aa44e3906c89c30dd41b78a3089a30dcc5fc41b58696143429a8373036a30f21e5c34917f10e1602c819a806f00dc54c410d902e1d7c7f887fa82170ac4085403790ce00dc2708bec806f00dc08686330c6e13841c28b731ec603343ef80990566195a1c2c10112d21efc04c83cb14d100de2708bed158600dc28485330aa21bdc3598385069213421c2c0370a1214cc2a886f70d6613845b2838486bb0d241a3878c806f13845f68037084a13840808549018e0d7437e809921711bf61ae84e10202031c01b85490c762d5c448435d806e1384036c63b0f8500de270810d006e152403686fd0c7e0d74236909500b231ba37ec1010ba6152433786fc80db138408085d3018e01b43b5809907961e547f8853315b11e5604c8f9319891dae2708b7280db19bc036876b0a662c0c1e587f08ed72e5c3f6406d8ed61e543cb853300d915f62998a6a89c304342a28587006d09f633d8966821b219c086827d020215242be84e108ae18cc23685d31b121bc647885bb127d15f613e810109c215f4284853508ae154437b86b31316319c533457d8c6e0432270c27d17da043413e81010a9218cc2368afc821b09f408684e108ae1e1a270c10d128209f408087870a1214cc2a886f10cd61382086c27d17da09f408681010fde142429a857d0aa1043629a85090aa21bc4335827d02022ca4086898a96e704044c54b518c762632594c5090a6a154413e810116521e441c086f70d661f0c8b6906c9653152413e846d020218ec57ec5d3151b19bc6c4457d88ae1bc4335810d131d0e0e1b280b3057238fc2e68365044602cc30742d784462ca213ec27d12490a9e06d80df002109f61c1850904fa39d464d427d8a6a0e0c13e8c03054d09f613e83730a6a0e0c01b86eb0dee386435981cb169e033416b830912aa0abc83642d7870e069c1b2822301660ae416b8b5084fb09f453344318c1e0a6a1c1c27d08622494284853514ce0e0c2be854e87070dcc29a86f70d662d3c6db83830612404c1a4888e8863249413e8037086218cc5608afd14cd10c629a85090862153c533857d836a235a218c5350a121bac37b8e190d663ac45468373039636dc06688b30afa10c2546c5350dd63864758850914361bb433d86eb1d0a23145ad830913e921e686283271c8906d61a581b5202510c615c86eb0dda1bdc74286b308620dcc5a78db7061222ba218c67b118a29ec5ad8e4506be27d213ec27d061a18ec21889250a6a28e47588db30d0d09f613e88790c7624fa44fc63b15b121e646b863b0a6a21e470c8eb1061a292a43cc5090cf22d6c1898a148d2318ec46c43838dd638647588a3884fb00dc46b82bb124a0d642b08637070614d413e89a10d22420418689648d230d642848c7684fb18dc13e8ac28cff2d6c4f7462586ee07c487941ab8356004230cc5bb15b1090e1ab85bb0c222cac04e86790cfe189435086910485138608688f0886302cc8b7407386fe184c8784037953201cc01b8637158500de01b8bdd10ce2b042b083570b76235c27684cb054f39d45594037806e115c153838582021e42153c0730c6e2b0c01b845317ba01cc5b9886713162b0415e8431070a151430c904703a603640ba82a7200910c62848925086212ec46b90f7061a326a218c6871f8237a2153cfbb00d604b201bcbdd054e138401b809913aa0f2e2848430806f0a9c01b810117ba01cc31b83ca89c30a9c01b8101128d0a9e01b8bdd00e60a9c270863710f23f6c56c48798c6e) (ReplayFast.packedGroup 6 0x3b1c78a471f8a6221920bec3911b7e2bd40be871e835f18945088ac3035e0c547d28abd1c7a1fe255ec34b1c7a0c241c58037107e2c1443941af862a06ba347ca390a1e2392271c4bf157106be0d78be309c63f8c46d44e386e2263c43582a5178235d435886a71746337c55e41af835e2fbc1c5803710060c246a08e510b6e023440f84e310e628e4815868e97df3f8c46b41af97de024e0d78371072a0e2c8ab828f012621725f7c53306e2262c43382a5184e1a140a084cf15662dd45434be3871621f25eec53105522f261a5850d01262e542168eaa95bf11f479347f987161ff2380c30914711b761c588688d7f142c25f84c30ffe16243fc45f38be605ac03481a08bd30d2444a456f8c1a143c36e8ade89073c0c0b08f630dbe151c30b81a90a561c0435f80890a06120c2b6856f0bd12c16287874f0d6636aa429c3150f5111161ba850b10a6321425f8457069a14c41ce910701ce1aa43a2857b1fbe18b430284448c4b281c18a8624934f03f44708ea8906b0d24410471989962732312c8670c361892342c50d1a2918963128a0715820d8c1ca81a9071614a471e86330f321a144d989e71c1614cc1c186b115721a9c2a28c030e32276a342c8350d621a9c3428ab914720e0c56146858a5206a42a287190d0920d67058bc112c91a1656185330ca3300c55946258c4a194418488348ca318943288309134d194632883090f5919461b8850b055a2e4460080e70d521ac43a286930d4e239c3288ab90b720c246df854512aa285c06690b50bb209ea312c86714722c145d285d913a61a1435486930e2216e4312898a960b0e5444dc61d0cb91c46298836f069a142c44d4697899e2f22328c57b0a6618b43288c030bba176c38842e386e62c1210bc543042e3ce211ac2cb069e1aac11a869705c51ad629186b48d9b1b3416a80b096372c6c1048215199108d630886a90d561a8470f82348dab01a436a42cd9dd20b32173cb4b0bfa051c17346c3863e432a225c44b1d260edc36148f585c223d25edc32902712efe004800503152ebe08c8f62972704547b142e197260b844254b9387ea10042018c9e96b7363c63a81951a0d012e02586e301e12cd66818cf30326313a54eccad221a0fbc65148f5993a32aa455cf2504951e6e02981828da3001c81e468d80d60194008465b869a2d6a088c1111ec5193e5e988aa82c705b40b18fba8be73fec794864685ab0b547d645a3a0ce2cda227c45302490bbe2a28718859b2cd47e8844e853701bc230812484330b045c94217a10e1f5a0eec33905a60a6a098c2b904461e6a04dc37521d1024e28b82ee80c30d2c54e400385520d2c29d83750c260e7424786a90d561abc47a8c1f1c321d1434680930136426c0e58fd7163a04c401c801f0bba176c13882730c9e000c32d8325191617cc36882cd03ba086410b85a300c12e2629d834b0a2e0dd459b9127044e1aec354809b0262386400d81ca8f372d643cd4b5b8a2a3eda0e2c0cd038a0682592d0331f990a3e147884c9077002c435883b0c1a219257ec2b507312bb628d8496958f3eec13048798af21aa443c86aa891f0dd433c867b091e40ba195c32b037d1cf639e83d4953b3cc4289433786e20b2c19b8bc0897b0a9416584bc94272e247e14a0d857238fa4e3c2cf05d924465be887291eb145c6f348ab9eee0992425cded1c0a0ff4656483387b23bc487c473d8b561cf23f9d12307ce2f6a3aac7f71096051c419473d8b3639fc14c40978e7a026404b87f28e7b1d4404e8754873f025c066839e8cfb0ce41764631834e0d9407d429d853a2d6a2fbc6170722151c7df8f03208e3d8c5e18d3922120a2c5d244f59e061b2c0b987471fd1136628590da87071314299837b0c1a0e0c26c8aec895f14343c6438b808e2a621c1c50f02ae12ba18ec22900210a7609f906a814f19e433e829d09c9011e01b873d008e2ae428488e70dda387c2128da4808f142401b80470d621a9c4738ab8808f00dc18e85f70e7a011c212854706ca069c2848ab90a6213142a786ed1c3e0e0c07d8ac106ca14246d490db05aa16dc0538e3f05420c6a053c0b9014e05e427a43838a1214c4262854f11561bda16bc2ad0fd9011e39e85f7063a00dc16b8383016639440234383806e152455c846d17da13146c242d78d52386455c8e6f1249011e0598365034e142455c8531098a153c37586ed1c32387c7378d9311f203ec15c838305ae38fc2f08c050b6e0e2c06f80db21b6011c4828d9f121d0e2e1c5863109ce2d0a473c531177d22ae3598d9313a51cf618e86330e79103e1c8840f08851eee1c881a90c2e088c73282b901c21a042218cb705291cf62fb803715722b042848531098a153c37b86b30f76235c2848531098a153c37684bb0e791eee1848da88ef7456c56746f9941a22ac0a188dc85e70ddc179467f8dfa24522fbca670c6e0c72218c2b313410c7657e831d006e2ae422b85c915e50c7618e85f715fa142401b867f08621be455e8531098a153c37586f71c321acc73788e711ea1dec3cb8d830f7523d647a8d831221239e4db8531098a30f41a4834d084a268a37cc8910a122af429884c50df230f2457c5311137131461e489186920d1c4ac479b871a271a33fc3090cfd1dee2c384e71c4d19fe01b8afd0bee0c742188509157a14c4262854f0dd6)) (q (ReplayFast.packedGroup 6 0xb3c207467f97562c2c46943118f023612148c29117490c1620f8bb0851f03841c681a90572088c1af8b49016e2ff45bb42458572088c1af901e83e3014c39641c9845239020adc479212d055e285850d100903f618980fc829b24341c1894081fb013429889d3012603f40ab814d10920dc40ad8811100621ec3c28af10eca12fc261886d10aa2a440f8415b90922c1c408887b10da12fc1548818829b056c0a681c90dfa06d40f0c50b11b107261b8846111ce20b449f415b829a337433f415790ce03f471e838a829b02fc1c540fd809a14c44e9809302ae09140f0828f109a0dc407e839d0d521aac3588e190cf61a9c5d58811170e0724069815b1006053443d41e1848a0784285850d08c2337444c8af506fa448473741e18dfa0782122c245060a0a3c122837d109a0c44583886c862314c428384bf1d52206441a4305960e0df457d8e190dd61aa437e8bab0a1629c45e08994848b20440f08b07106d078641588e70dee1acc479891482af01344e980930c66055c0f0824506120a3c1be880310920d2c1ce86a91c322df441f424586fa13140aa8afb1b6a1a24286874d061214c424f868f118a22e443a824483c320ac40883090a62131418883710d0a22341c1888082af0c244e9815706fa18cc02681e1060a2c1c40443058a0e12fc1824809907a385c43841e193a6055c1be8633009a14c437e8afb160e141c70c86890d521d340f082a110120914836896090131e5453941e1809a055c0aa838b0126127c0c283631a2624ac3cc415786c6013458383090126274c41581e10716055c49582c283c314c40f0431192120e0c48c415793a6024c415853102ae07860f084bf101d055e049849f030a274c41584c51a4e055c51c43059b6a057451c41e190162024407837103c1013655c804d0622013442d8873060a00dc433907d13490c1628583051472455443348738c762b0242dc093124920be1c5885a905b0d3438642a3843a0a8c7e744618a161434445404d809a2ae21b0c38b10e501360268315006d013604989d314ce24941b0804d20fa11841548371073a3a44370c34b11d1118629a88d7156601ec560404d98960d8c71e8633009a03bc2e285bf0ae222bc417831520fa11821b0c09313a6299c49283610dc22cf473a8d5115820d3429a882d0dee1acc1848f7114711b8629a837102022d8c2b981cb1c321aa45e08e91133d0d8673a83611896274c0498e3d0c6601342e285bf0ae20c5449780ef08c22acc28382a9133511863708461079a2fa425c8b190829266e7738349131524be71e88af96c60b0c0768cdb0ae715cc3ef48578cde41a241bc50b0a0e24ba418c0b704c120be46b837d0a6a266a416cae10d922b3a415c915054a23c2414c7811ab9209631d89d4903b0d3428584bf055e3b9a0acc5351c3215540e591270d76056400e801a8b2b05742ca48198a162d1a3fcc95513fe3f3450a41bb86ca41d40dd45f58bea0b623c5cff512a5024e0498a068e5b3d945d247198dda2eaa38ac63714cd1b3e56e9039011a355235fc8031fea207a351c8d31fea261a34ec4bf14c1198689487d88c4b12fc7fa45f798861efa2b1c8571f9a206227fc4a3006d13d627f8c2e891729bc83e8a7488ef18ec53344438a1e20da049c0930626299a20dd00114c50c8e1c5886685e71b3c351847708361c5213cd087150d05f61dc8b128127281c049817d062a0e2c417417d862a1894049817d049222720bec0930c4a05f413c82f30646122c27a42f3861218cc22182f309eb2c2c4e74443888611842b184f51059158e262856284f317dc19182790917122c37645f786122dd4179827910522e8c2b1c4cf13850c8e19184c509962762221c443106220b424984f589862092221c4c5099e278424989c2864720ac25f882c82fb024c221817d0c2e15140d48ba50ff20c8c245c67b1c1a3b944144443a002110c13c82f38dee1acc1794443905241f438c43238d560bce33089ac84f32e644eb4277965620720d7c53311b5024e31281af0c660c54049803709ea0e2c36e87fd071607c601b837110e62f7442e40938126122c0f880bf11ad07c60f8827706e221cc29882a9063601ec3c5886d09862dd442a427785523a4435886a717462ae20f8c867174a17640d486170a8e1fe4154830906e2309c74881410d522904349869d03e209e413b80cd0646110c0a782f2891702fc46c848b10f60d2c2868371115e2b52245c5470c2e06a45d287f910d20dc46058ace8127122c01b84f50716024c3fe44f589ea17da245c24909161cb41b88875142203f474886ab0d62387c3538563115a269c29888e48ac7142c59086c90aa2114c2c485630d7e2002508c6c511b11cb6245872d11ad21d6152889689172af443a8b211422122a590c531157128461a5850d06e20e54508828f172a0e7475585b70d56114c89f867b225a3a4a508ca110ac62a46230849294230dc44cdc2a90d09158e26284cf151d122e1a5850d06e20e542b1828f220e309c754848b10d9158e1b881c70ac628443424563898a158a43ac37115ea21d45ba899b0a622aea4cdc37106960e7435886a70a1a21a47548ba3099e2a4243ac34b073a1aac33d911d0d0a14c44cd8b2110e92bd6152899e957b151c30b81a9174a1fe4559886706e2302a508c2a513251fe67469087010e) (ReplayFast.packedGroup 6 0x8ac14382cf0dd615347518a54859f1d1414042978a1e298a143c09713ea289452c89710596051c1a781db050e3a8a140c79514c509de17b850e8483143c3d941dd86ae18740ee891f0e7e16ec7c3824084c7140427a424597da2dd43c0422998ce1fb2109c90f1286143c49a41dd9c4a247a0e4cb8f03810566286878506e605620d9c0f70739061e68e90028037426c00d903e82bb0574113417b9cbe10520adc5351c7505365e2816702c2161c2798b5901c20e340348ee1067a0c7207dca430a1e2b4a04bc315012d037e3c787bc812f219c03dc07b05b603f41c5814d01be16e42628617012e2e84340409785b603f403d838b029a037c05f809681bf185c1c78e6506be0ae405b80df228e03ea04bc09700f60c4c0ad85b9020213140c2817b054206cc262846111ce1bbc37b86750d660c6c48483850efd05ee04b807b020206142dc84c505b603f4189815b029a0d7c0c3808d02f606ce0aa8d1882f7118447386ed0cf605ec6f3888b0e2222020c3c38f06be088c8a38bde82f7220c722891681bf0d7c11182b9016e022c12282630c1e037c008415b8c6605361c5807b1c7a05ea085c5911c3e17b42f88e1f0c220d6481c85ed0d4215ec2d386da80f7025c085807b071628c442e88111b221cdc70c830916fa28e203dc4510216025c189814d02ae204440f880310f621341ab83730cae38642aa815b10fa0c2441f8911029e14d411f886d00f6404a0adc231061220fa0a6c313021605340ad81870a1606cc47288c106e61c6a0d9c1870a1606d453a84c522aa2dca0adc09706260534085893f122a24cc388830912190536189810b029a061c0d988c10612056a0e3c14f044d06ce29a849f036a071c245418791d206d453b414d812e2492085c097021600dc1c5863306120d8451c88111c2e21f2085c86708a20c2431d8633021605340ad8187143e22c42578a24830f061c45f8e171189061e60a8e190dd62e8c531414d82160c2431d815b118228840a6850d210e45542678a5682b714d40da837314720f2c44b414d8fd228846228a6e82170c24319809702160534499410b8c66025c71d83090c7618cc04b8915111203dc57884cf0502421c48d40db806e20bc13b8800814b14347f981b2811708a406d841f014a022a06fc0df03b903962a4846f0621025e2a482db01fa0e3408580970352056c01b838b030e0ae420781c901ca11b42dc8b9f1b0a1c9468b84a90015072616d80fd02160e3471184f109ce125a0c3c0370a92061c07087bb16920c241118313059e18fa0c3c03703520c241af8223071a061c07180e5175209740e490e114a507267698d390056074c2788704830f0c241f6415b85b603f404b830902160e340ad81c9030e15247b1829683930b6c07e809702160e34184815b044607240c3cadf19ad056e29183b91cce126c69c90288223143428487fa812f0c8c04b810b030e056c3198baf02222e9424c913f1c9e3a4a0adc15b02f715240bd415b85b603f41c6810b012e056c0c3830906c60384178909920960ea469f8bc51b1a0eb41098c7087530ea42618ab887532a0c2628850874f429c37643638a460ebc738915d09e213ec6264187812e0b6c07e89c1030d0c1689187f307ce16f42cb41878a920c4c0c3863e85e3148c1dc8d39211e126a115c5330ed505ee189863e82b7056c0bd4097812e08ac01b838b081e217c55c85310ac508ae0858b0705e2025c08582db01fa0e342a4830915be1b9c36c8cd7060a2f0c71181c9018213c4279822b1b92173c8664305871a06a42a2908715be00ec66b83051d19025e31d82c7021618cc84c82db01fa025c8988c47074e3a0c60884de812f15240c380370716103c236871f012d061e085909906c6185416d80fd071a06a418482ef030e2b7c1a282290dce1b640088fd500a23ada0c3c3631972149484c838d05a207740728cd7030e0ee436e42ef8a4a06a417740978716025a167c38d052a16740d4861506c60d1465e82cf03ae179427383a922310fb611181c886731a2c38b410b82160c8a148c3ed1bf90a3e2748fb483930e3483f81ce82f703841c6906102f605d45d880b10391042e18482db01fa042c30b85470c6e27047b18f030dca0a3c14882c716f50a3e1c681a902021c92085c2db01fa15240858bc50b0e0a3c59f8d3909ce0c4c31f836322323f5417682d1197a096c5f9410b85b603f42a4810b052e0bc618982c6852f38f415b863e82170b6c07e838d0a920c4c31f8e3d0a52446408581cf03a60394279854508a22ae414b907114fa01e4875802707be112420682f106710a5e407872716dd042e1898529223217142df8363001638f416d80fd101603340728425052e015c53e807921da43ac01383df189615c41e6841108a60ce4135810b0afa0ad48b6457d9ace356471a8cfa82171fa42be87c1021625aa19cc75f1b1a084469f429785b603f4189838d101e206439a86bd052e0ce44048c4b17d215c240cce7f16dd203e2a48cd308de1e041258d5d1b0a25e4422480b85b603f41c68e2303ba1514404cd391faa0bb23afcd0d1ba2378c71a8de48e5b204c28788228887110c427410d897e21b204bc0c7021a025c660431d863a41ea37ecd2f095a37da36ed02909351a3e2298eb30f01158e2a886ed1c3e158c36e440f986636543af42cf8672))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc04b89fb0a9a1bb470f87f883830cf43f08b4b0e6e1d14287830f0f6502a604a827f002a43742958f59037e02a41938ee1039e3c7476f4109884a025200ad0dd002a05846718ee0802b0e3436c81d3002a13c45ed409984fe02540e0809902122ccc2f78a5f0f8e25c44df84251fb629ea084c1c104fe025455c84bf0a62305c21282bb02962b1204cc1c104fe025404b889105062ae47fd8ff90bde0334212836d01260a8c4a6839d0d561abc70f866b182e04245a589a301322aba151c39505461fc2141c1c104fe0a0c04a42a38f4a446c8734283897e14c460b82bb0296109415187f113462abc7fe82b301321c4a0e0c27f012a14ac1418ffb02d63fe42f790d1064e070418ecb8f009e12e2141c52b05063d845354283957212fc11590dd0a0e0e5421282a30506024c4eb8371063a446c33687f0863b025c448894d1d510a8e283831d05462d2c3a1834114790a8e04b889113461fc41518a4e863b025c44887af12b227bc151c2b322290a0e2f581691a9109fe04a828304fe261c558809504fe0c3c05380930d8a0d3c1518ab7063a0e1439b431d863a3f34567431da1fe1c1c55142a3854609fc31d8a6084ff0254141827f15710b6631d8a6284ff0a8c187827f05b20c5c50d42d9897e141c561860d229109fe04a830f014e26b41518095014e26e44eb856f029e09fa151c0950546261c05386c505060b644ec8a9f084a2a2c56442d9861e029c04986c505b2109451982a5068e026c5698a8b15490b661a389dd135e0abc04d42a3812a0a0c1518989014e251c187895f014e024c1a38b05131d0a8e04a80a701260a0c15182d9084a0a948738aba85b3029c14189ce85470c3c05380930d8a0a8c21282d914562a2c51d42d9854a0d1c04d90e715890a8e4e980a78b0e2f14273816702c2205a04ac2a305b20ea416c82a3014e34ec3f288df1326143404a836f14810b6616c82a31ec6025c59983910c662e941b58eeb051634ec27e42d98546029c16c8361157214c45d586ed0cf6144c31b831c86c30a8c31b88bb05b30b6455c8531097e2eac376867b06c2144c7fa839b812e25521b0cab917561bdc35983611b3e19a4151436195722eac37b86b305b20a8c04b888f16ba0dbc69d88a485b3029c3ed8bab0dda387c33d82a3012e0b6428987ac85b31db45a586330ef10a8e55980a711ae0b6415185130cf61bb45d58ab91666299a151c2a306c2025c59989f086c3025c3d48a050a66025c25f878a863b025c55c87a70c4a253a151c2a3166629aa151c097054619ec376831197562ae216cc8d70a0e029c16c83cb012e0cf4614895285b3025c151867b0d562d9c4c742bb812e282a151c5130f5e2c5c4ac428786e20dd4451427d8d662d9a062c8c50a1e22c2053c0a704fa03141ca83a884fb029c4e080930dbe0a1c28990c30cf61bb45d583611382024c289867b0d5634ec36f86ed175609f45314287814e031431d8f63019a27040498d3b05462272062c0a71ec63c0c0b083911a76270430b81a9012e02c65d2828b093a0b641a2863306d5029e18780c50162029c1438b331562029c05880c5156e0a1c15d8a97146614341bd860d0a1e18ec571874909762ad215dc0a701620314143831d01890a1e143829b9ff20cc40b58ffb1fb20c440d04287812629840d18287159628fc4c884bd13b10a1e55b8a3304cf143c7088d9e818b029c46940b1814e025c2f7814d178a03845ac822b029e059c0b082870a1a02c415d8a030256048c229808d0aa239746ab40b18456025c05880c5153e26445368a49164d0316530850d018a0dd4133855108a6049414bc08d224d099e37586ed0e8a19ec2878de712c2027451640c5932e2914552836f164d02c6286822b0162049409184530542154437586f70e8a1acc14b834b018a099c507429794e60a5c50e42679b3e099c52242879152238c45a88dd015f0b2c76b40a78a0e02bc04988d70a260d44861867b0d561bb45d5829b050e029c59983618c762b52143cbab06c20a1a14dc0af11ae0c7404985130cf61aac1a8829b14ce0d867fc836d07350c4603486468537024c289867b0dda2eac355835114ce0a1e4f1839a84fb367c4d88bc112c502be28385ef029a038411588d704fa0c4405782bb06c204ac28984531fdd09f646b8bc502c2059c2f7822b16b203840a68507012e0a1c05383e704fa06e4289867b0d56367c51a427d97560a6c376837506de09f21f3c50709c20a6c55489fd0797051c35d429b8696141c25f8bab1d521bb4150867b225a048a143c22b0a0e025c058829b024a048c22982a10aa20a1c376912b0cf60dd41b7851313dd0ea631b8a60870b1d142878a3286c70a9404d4361966606e604b8a04815f12fc23a80af028e124443940af897e2ccc1158097012605345e280e116b20aec0a7812b08a602bc2b789ea815f025c4ac8a010dd218ec50c40a7814e29ac1b0841b012e06e452d89691356184c50d80af13710d862f78a628373024c2f789f2814f29e404b89f1028e184c23a84bf0a62068c1b08a5b12d2029c0dc43618a9a1bb452d89690cf606e219ec0970f510c7631d8ab30622024c59984e31572051c23a849115810a8e44a88d916961cdc34988b306ee0a8a188c14d178a038415d816702c202c409142f7854a439a178c49d0b650b3e2988a62850f) (q (ReplayFast.packedGroup 6 0x319c15986a90d561ac470c8e1f0d4e0d84560872301ce114c22c85b7048a15540a7852b069e2ae42a184b71fce12042268b8f1e1627dc5a58a80870b2adc2fe8a0a837302440d383610c2e0e142a183a1047e11e4043816503710e8613f8373064a0d043f08325012e1eb43f285fd22da30021c2c27f064a0d043f08ab9103a1f648b682450e450dee0ae87b886c719945d543618cba0d0613f8091012e18cc1a08c47156614d41b98c670d5238640e580cf0aaa00e41a482b3140e2b0c1878a39191608840a4434f97562aca1a0c3250fbd09f613e8742867b10f424a4337864e42da192c6c501210bde48382f58cda24c216aca7b14e6430c4fa426fa18629a20d6c5090ee905361598776821322dc5a588b481a7115c0a640c78e921a1c37680d30a9d0246533809100e6235c49287850fbd029e882916704de44ca048ca671316029c063827f0212235c04b8091035a0b542918e2115710b562618a871522085e3198ac0835b274c5ea8a988123274c5038091158505660d681b8821309fc053821711ae262c16c810906960dcc29a8227164e053c11f8aa68213042413480e106e6056416a42d986f20382166c34b05990b565938aac842f235c13f80c7014e0b5431982d9042e2ae216cc37905b22a4415142d986f2130c1878a2885ab04241348ac302b20382166c2270952168a10bc479042d031e13f80c70383143446b40c78a6a153c06380970382255215dc07311dd029e0538a6682bf38643a280d38ce2426a048c2bb069614341b9853517820a9424786a9184e06dc70c8745028a04f40488555039618ac25480d30ce6057a15dc1a5097a05666cf81590d51029e05388d702120aec4c3834b0a2619ec35590128577029c46b810915660dcc0a382af184d0a0e31989e483830dcc04b86f70d6641b41578954814f01cc05381c11246144c33d88ef0d562d9a13fc073124907060398888818f0dcc29a83471879029e04b8902813302346ab40958a2629ba039c0990c6e02641c8854700e6025413f8c4100e6029c5f681c1014e01cc063827f0132152423685d305861e646ef8ccb0cde3d8c06688d71d120e844c1427f8132025413f91531e2e00ac24c427f814e01cc5f6854908da09fc0e0809501320a0c8a9802709310a0e053809900e62e9485885d3018e3024546427f9ec6026210ccf051ce1070631980988373148c281841f0d69037e1db8b9a8133025406f809882d3337c55c414d888e154206fc0950a92037c7e58b3b0c7d037e18b80a700e62fb42a4846d018e14c446b80df1fe21a6c66040df91ae1434053807317da15242368531029a361451c855102d21bb468b867b0952037c4a287e2829b0424561826714cd042604b8a06816342bc73840a7862e025403980a70f320b0c5ba854908de20a2054cd311c0e129c6fd40a7812a1b9c0538adf0db1029e1c6816119ae3c9c2788e2280e701cc4e080950e12025c7818161072234ec7b18617035218dc058407381c202548548ab9014e02a40498ac30a1e1d2470f837b05963664053861101260d4c04a870900e6387c08481a3064a272c10e897c821323347e68896815302a4084831714d504261ca889b014f029c070c30f1471029e05380e105362662070c073014e2b0c08480950372038485482d915a9038628681a306f614cc14d84bd224e2c9c5a9808d13921544070814d089d06e604a870911ad04260498b3f0371029e053826901260424287874f0d6607046cf8b5112d1070604a8709014e0ddc13480930596042428787490c2643640d1834f06c61a444604109931e0254053810904d2024c0e0889f14f107060d18269072a0a9410c833682131c2446d40a79586143c3a786b3014e367c0548825137102a605382cb0a1e1d2c34f860d06f62f140a782f4814f143c3a4867b00e6025c04980a712a6229c59589fe80e702540398099a1522ae2039c073012a025c0548a3880e70254362809901262b0c08488d70346143c3a480731315042604a809913a502a629185eb1ffa1b2c0b484f301b21b3416a82cd002201a4867409b868e026a04cc587178a022c278816702c21ad204ac09501321b7c0e084250152042469d8ab90a6218dc5f68acf04fe2e5c4c9427f8fa625fc5168a5d05661c820e0c27f012a026421281091e0605841c88547208e1d1c8b781c1156a36ec530427f812a02640548109152d070604a80a7139a04260848095013202a469d86df084a18dc0e08ab904fe12fc2988507012e0a0c2fb8189055a392c7544283897e14c44e289470c06275213fc0950132070431b8109084a024c3df879d0fc20bdc3c841c18132025431b810901261b7c21281c1139e298c55d82f71311070604a80991e0605847b1864700d20e442a390470e8e18dc0848093084a14c425f81c104fe114c160812c84ff141c2a6814b0dee263453486b3178107064e98109812a026436f89c1157212fc2988507015210945f6854d0dda387c084814b1581042604c80950152109404b87f881531b1400a848281332acc13f809901520a0c08481c1157202547fc8327037e13a477541c1897e024c0e082bb08ae195454d42bb897e024c29985070a9a052c37587450a1e0a8e1878a3a850702a404c827f021217bc55c84bf0a66141c0e08283061e2fb42a6814b0dd61d142878a3a8507) (ReplayFast.packedGroup 6 0x457486641bd808a060a0b7c2db1911059e1a381cc82c30d1c57e414b9dd206f2098c699229503e609f8143117903c67a683d701bb013c09140d9814e024c60e88d6816302dc2e583671419029e00f8866813f3f8c017407d82be2c42026c2670fe900d62a390b4805f0c8c00fc317003b299c0178073014e00d4211801d057208ac229814a803b029c017803508460dcc0b7834b0a6a14341d380f3009a0a84613839d0d521aac70c867b0aaa072c6f3801d00fa007c04f404d874e05bc01780a7006a108c039863301b2114c05b8373069614d4058804d00de049c06681cb1c321aa406e839c809b03c4560849f009a2acc8618a06816300bc0b780a7006a01cc31980b701622e34078cac106e62a1c55c882d1831036629a850d03e100d606c81610a6a05bc28680350aa103660b7863301b20a841b9853515822f2454c40d981e2059a053c0730a92029c15c822301f201cc05382b9005e0dcc0b780d900de0d0206cc0a7005e152431f807304460ae429a816f0a1a15241b38467066a44142a880cd0dda19ec6f3808d141a09740938069062a3e9a053c02f01b2029c0b78131062a2acc7268a06845705bc29a850d074e07c6882872b0aa21bac3768e190cf615546f38e0d00fa007480b801f803e198a0b3c16f01ba1caa053c167093e01341b9816f0696029c07882a1073a1aac33d8ab30a26281a0b3c16f0696029c1b980f105420e7435886a706222aca053c16f0a1a0d2c4e980a7158503e661d863e81b303e406c414b86e605bc1a585350a1a440c63f912681b300bc06c814a82c305bc19a806f06e601cc15c8340829705bc28685350a9e2ae418782cd06f22932078c33500de0dcc1a0816e81bb0aa44e940d982de00d637b86b31b6d00be4928073006a02dc06e81a905760b6c098802f061e03c47b18f0307222e4c06c826f1dc103c6098865c805f037401a807305760b6c0d480b70572052c7b18f03072234ec5c980cd01b203c40a7802f02de0d4403982b90542274c1b88c27073a051c35482751481052e2a480350c7e04c671e8072806b299c06e8925006a01bc098814b1e061b7c5d781f10829052e1878073057605bc15c82a1136e309c0a38ab282630a84854814b164204c20a5c30f00e60ae4725413180de05bc28680732256114c0d0816702c2105c7dd83b50c8e049201ac073057605bc15c82a10a1a15242338335006a04c436f8d3b052e0dc48958c270a62051c558413180e60ae41e58ffb022a08fa01ac0730572063424290a9061e36141e58ce717261adc6a78c6f1af200d41f8864d0015037606e80730262249206ec22b124a01cc0d482bb1ec63c0c36f83911a760b6c31980d901ba05847708fbb00d204b4140814b04df00bc530826f02dd052e16784531e063b840f8854908ce1c2c534829b02962982140c06905010a5e28682970dda096433d836f0a2626ba14bc5510a62273a140c16f00e60aec1a88b210b8e1c3414b422b80e638b4492828104550a6e34e8a628503299c187806f02de01cc15d8351136e1c346bb829684570a6c19a822b07960c3c0b7850d05021bac1db42818e8a0a0453543cb82de0c3c4db8a8704562ae42618af086ef26ac4df837714490ede2a68a510986298a14bc16f0a1a15442298297025909661a8870c847f05ac0d040f19dc203c210cc3471b5505be0398fbf11ad056622985888163185c2a18479047e05940b781590d6900be1dc802f043202c412c42778c1a09da173c35105cd0ea67bc864e87330d1c1cc4111871604421d3c22f00e501ee0c6807a81fb0b6c07e404d85b6013209bc1370be9011e2118046871706341c5439b86e22d121aec6150c4d0d061a58c06857704c4049427f88ae3fbc829427d88a61544376867b1c3e1b3c24b41fb88a6124c5f641c79c3e09fa0dcc3510a0e051c0734073862e01ca073c535074e153a048c5bb14ed01ce53380730576024404b81b90312039c4be8535076e14240fd41b9838e142404882bb0a6a01cc0dc81fb8aa2115c3c941b98dee1acc1e5834701220aec039863303720d743cb41c780e6039c4c14091812201cc04b83a9038e0e6c1e583e704fa0c3c0fd89610682367a0fdc509133e17f40fd8a3887cf0f2c1cd8509038e0ea404882bb00e639d41f3897b12ea17f40fd830f12b50f9e2848097031214d422a83e68797025c03989528737071c1d4809100e6039c04b8951130a142c1cd827d12fe17f40fd83ec8737025c073807312a20aec29a80911cea25cc1e5897e838f025c1d48189057614d41cd806f038e06821cdc0730576103c1cd85090a6a106c4bb84550aa21bdc359830f1b3e258a20dc07305760ea42078509012e06241b9853502ba0c3c61e84c312b5103e04b83a903120aec29a807301ce26040ae83ed861e25721f3c551076f1bdc359901284fb418c13e8f17076a028432942bb857601ce1f383a900e60edc560427d88f239cc78b81a10652028403186d480e70ea41f38073124e09f47e643cb969613241e5874087cf039c54c43b786e60eda1e5c6a70d910e661b78398876f16ec5b543a9884a02421d0cbab15410d862d485df0c961c72073c0e714cd0d7604b835d0f9d039e073898a864b025c4c68b6906490d063558e1f064b263413fc9531696261a0dcc37315f9039e13f8373064a024404b83410372))) (q (q (ReplayFast.packedGroup 6 0x297424388bc842f38f43f6420f868e0dfc38641d983b202640e58ab901262cec0efc34110e507660ec82c910cd07660da886701e60b3455c817d0132024c10b81d90dee1acc0b38a6683b30f1c1d041cb966613fa0dac0a70fbd054e1b482ee82770074568410b803a00bc30e82cd157214c42858aa50a4e09fc47140fd99be21da069c2630a250296052801d005e0b3440388610ed208ac06940a5803a143428488d0813f14c400e802f118a29cc88f8147097e029204cc92513a614d40d28099003e03f4017837d013e142c0be81d906b2029c3c681cb02a6281484389f7099e039c7d8854f22aa452480a813b0dd61bb4138810a82a702640ec809f014e14d40e5850b036a0d641be802f027e1ae40738153099e2a44513830d14a1072e00f80fd0395076604c801f01fa281c04c809f02fa007c07e80a703b22acc1a988d70a161e3401782751572421c5338d3d073507661908a06813f026404f80a7158206d423b41cb90ce281c2868351027e2694073409f91ae2b0404f80988377007c00e886a811f0dfc29882ad17223f7c34286ab0c0a18242508d352006176c70f867b15ba17b40479038836f007456240c78a6a031a0d6ce17061e1ec2047c08f0af634720c3c01d0a1a141c4714099813224920bcc3590a160dfc299855116da2b8c37685dd0bb6181433d8e1f092e06dc2f68473011e17ec0c34167868e18a204cc097013104de00e865c8133274c04c850b15821f7c503816708ed034603982c91c7a23a204cc7df17fe1a243a6817d1fae03445af8687026e3aec32c8459035a02640bc8ab9210e1e020bcc4c510cd026622985db0bba184c29a81a5074e01cc16485b90c0a128434a84190132172c5d98a868133114c70f8099142a27e410785888133114c70f867b084602641a9862102f210fa04cca9311d2026475941ad97fe38643758535035a194443341ad80e606661a785b882fb0074561414d803a236a09bc13713a60b340a641798bf635120a6c0d1035a0e2c0a68b5f154e2174306830f145d05360d6801d155904de3d0805b029a0c5c16687db0a161f0c1a680df026e1ea20a6c7a10fda01b43ea82cd0fb6142406f87ad068e04de1cd815f0d52086206fc01d0fdd016e1c58764806b0d940ef8e3e803b025c5038035003a0e2c0dd850d183a401c34187430e2a06d45f290d5063e0a8486581d901be0c8481c85b7047604dc045883111e2266402d8992826f06ec00e80df06421c542868be506e2307409b8e4b052e273a09bc715037600742868be506e206d447b40df8e2a06ec00e850d17ca0dc4803867b0d56367c0da8c1d006a0a0c3198ad5127e2c24525405b803a0e2c23c817c806b00741c580df05b618dc38a822907223c0c7b1814f006a143460e90d5053a2ae42dc84cb174a18cc800836b05160c4427e8f26806b037c31b801d04523d8c1c8838b05b618cc01a8ab90b722e94800836b051613f4793826e806b037c2a4801d04523d8c09b80e3071618cc781814f0e2a14c4262819905021c443648a390dde1bdc01a81790dae19d435985e303360c6c0e5877700b605345ba889283970ee405e85c303950a0624f82808333131433f86ef0cea0664172c14311bd04de06f8637003a08a42a383911ec606a438a838b05b6185c6748e3121a218cc1728ab90b722e94800813685cb0e2c2a4826f219a1a3c2db8af30dda1bdc70f86b309b22d3c1b888a084df23a419088de84531c5400e82290a1a06d460e90d50b720c943c34229803a0e2c319871501be09bc55c907d04de16e4114832105ca221a137cd091111007600e8866826f0dac178401d8c6e007403985b90a6204dc2a48715068e18cc0dd850d1a762b04137827f1b0207ec2a886ed04b219ec70f836f1aae188c1918a2e868b0dbc12c426f80e616e41b1850d0a621f943db836f04dd0c8e04685b71c5509be0fd82590aa107ee0fd87808377037c46b4137814e04dc2dc807310cd04de09b8715124a037c13785310a1606ec06f877284df1e1446b41bb8ea615443c081fb0cc104de06f87150c66249c3f6878511b1037e06f86c5005d037e1a281370a8e1c541a381a70c2e09bc0dd838b06422acc1b3838b0a1618dc2a488e70e221bb437b8a391c3e1acc01a8623063616dc3cc86d701be0c8a0ddc1370376219a1b3cab908f23a3420f817c868b04dc0dd8867017e0e2a137c4251581085e73c8072826f09bc09b821712490c9615988f0842f01cc38a853510ce0d1c684822718722ae209bc26f0e2a0d1c16d8101017e2ae41c5853117da085c28585510dee1acc1928787102218a447c89570c620c3c09b432597da142c2a886f70d663672137c34502021c54319822905ca36f413742e585ca2da45a58ab285cb01cc3f282e50ec908a63f0892700e614d419282290d621a9c4348c0315690d1655c863315820d061b18ab2866b0dec3c443239ce22dd427c846f222d06ee2a380731aca06ea164c0bf00e5098e33d87188107262c3c083af08a6274c1b890d905920d14131868f0106445a188c7e50566264a167c7650566207a166c037020201ca15dc073102a3fd43fb429b8ad21f0214bcc25139905f60be8e70850323a460e8ad484eb3964017426f80e62032115c5310a6621da106cc7b0952316c690820d1a3d07c66d38513132d073633d8d568397) (ReplayFast.packedGroup 6 0x23c0698b0b0b920b5203dc06d0202007403d80c70d061d0c04c801d1b9a21fa069c10101060074039808f056e0d6c0698b0b199e2b4a080c047003a238c476832106c6023c40340e384ce28e2036c17d0a66011c03685b901f2040407140f98b72023c023850d0a9e1bb433d90072296144c0658ff51035038e02380e30c761fa2071c06d02fa14cc2a780e30c7614cc2a786ef0cea023c02387f701f20672071c6ed0cf6011c31d829a80db05f403680e31c7a011c29981018126141c351914e81c718ec07180d314c1038e31d80db808e22ea06cc047003a22e41b781af187901ee00e8c1d00f5033e023814c818f16e40478047030e007480381f10ed101ee069887080db011c16688cb00da2ae4298854f0dda19ec03d809300da011c46582cd157214c42a786ed0cf601ec0678317018d033e1668ab90716011c06883630ffe1d8c2438858818f0b3455c807b008e0a6c10c80d306c6230a03dc047003a1f341b1810a80db011c465806d0126011c465806d0a66153c376867b00f6027e1c58047011e16e406d407b80da18ec02388cb0a66153c376867b0536086406988ba80db011c465838b014a023c298854f0dee1acc31d809f1b3e01b4023801d1172034c522406d808e0e2c18780a4808f01b4023807b140d02660db8321156d011e0238395003a152431f806d07163f8c04c80cf008e01b41c5808301b204040be8e1b0d621a9c0a8892501c6031c34b81530f022a4c4bc8c8482a715142c58ef6818f386c35886a70a660dd41c587ed0a162dac063855081c7038c30f415181b20264036838b06d20bbc067892481b3011c55c817d00da386c35886a715e6091404cc06d02fa14cc02380991c35033e036838b01b202d478b80ce81b3011c036834720261aa429a817d2116176406784d11a120e541c580830b722ae451c81c301b20b1c19b8f16819f01b40238347202614d404cc6b10d4e1942023c06d008e13141c58ab9099e09e406f809900d9031e229857f0f0102661908ab2808f037c1a9806d0642142c0638a6702fa14cc1c5852b0a9e13b43768e1f0c4217ec2fc80991572072c0238e211259011e299854f0dd61d1470c8613031a011c0d2903f21363f5c58e80cf02a216442d382f28133054c036809902f9054e1868a6681bf21cc53340d98e8a3864295903f21363f5c066814f0bb207cc1f081c8818f299c13a87de813342f451c406d80da219a03ec01d08860364423406d80da01f404c82c9018e020c0398d65011e0e9c0a990fb01be05740bc845702b224820bcc37515c618340ac890e82bb037c063808f010601cc6b28153074e0c1c4828159856a11120a9c15301be031c1ba808300e635945d381590a120c5447e4159810601cc6b2808f15c6183418a88fa82a7037c30a808300e635940d3868111fd037e063808300e635945d38d8b1931036674e83c6818f020c0398d65062e245204cc01d00fa020c0398d65125101f6164806d00fa142c2848425155501f6047807d1c2e038203ec07d011e036404c8097018d036603e801d01b20c1c50b40d9803a0d1c55682b5178d031e00e89fb0b2a27ba04cc531003a0d1c0ae8a4c80fb007403e830b14d501f60478317003a297c51284570b2901b60538761062e214c06f808300e63594047807d04ce0c3c3be808300e63594047807d068e14c403682db01be0264164910f061e0cd41b2822304d2031c70f86fb0c460a842db8c8904bd0266047826701320d8c18787b48133023c71483470fce12fc588407d81be020c0398d65011e06b43bf406d85b6020c03983650a5a0cec036807d20163a844ab85c103da095423e847b0ae238e40fb8eb680fb01cc0418d650f0601cc05f9125011e037c1a3853117da154403e86ea81270d1c588408f80e6007c2dc408393a6020c0be80d901e6023c29980990126054c0ac8c03156618ec560850b0aa207ec46b41678382153a0acc6ed0cf6401c46b41538106023c251838a810705f404780990126059c46b8099012605f4299808f02b2300c559801d0716152404184c51572054c31f40838132024c0be853301b2023c0ac8c03156603cc1c586130352153c26b84dd0a16299c5608e1b0c2a0da471e86ab1316020c25e83891471056637b86b31c36299a06cc08f071605f42998099012605643ef817901b2235c28690070cf61bb42a78ab9099e09e206cc0d9013105e6047817d0a66026404988d7200e19ec376865082b30564047838b1cb21f7a0acc08f02fa0264049815911ae059e1bf850d17ca299a0acc01d011e0e2c2a487df1fc618fa047c86702fa06d4079808f03b2026404980730b72056431d81670846148c56088d703f605e20b3ca99090e235a0acc1b501e601cc2dc8099011e077c04940d1900a144c437408f83b2083c433817d01e6026404980730b72299c1a382ad02ce1aac3588e1f0d4e0f1c5e58bab01a2142c0478c8511a623240ac88c681a303cc03985b90132024c0b386b10d4e2f2c0be83c70a660dfc355867b055a066454c80d10a1a44ac6ab8453011a4214543419981e60662107c1d90452219c04c809302fa0dfc2998073003e16e48a7820f042e0d8c3ec877304b230642a8845309261f2210bc099012605f4107801f042e01ca115ce3d0ef1083e00f914f0a66083c5f685508453212400f87be8433)) (q (ReplayFast.packedGroup 6 0x357c1b9839d0d5238640af8601170d011e01b8353009a1f7c0238373056a0e743558e1f1696273202dc01b13a200dc02687df0a720d4c5e8404d809a18f4533404d862e007a01bc03713aa037c01b834700b6013429b8bd1127d013606f8347006e013431a8ac480b700dc3f6404d80361fac49d80478a722f4201bc9d30c72006c06f80471272006c29b8347006d011e00d80df008e18cc49e404780360d1c29c803797a21f72017c01b0fb9007e00d8a64803b0c9c0e9401b812e281c00f8037003a00bc00d8047099e01345488a86809b007c6c08036808f029c00e401f803e2b0201bc01b003a00dc26784cb098a011c02688c7005e421c04a403780da007600f801b00fa007401b80731582016c55c907d1b01016e8618533098a130c43188510a46143403d4037803a01f401b805b090e0e2c42e405b80fa016a01bc38b0131007603e801f0036007401b80cf036e430c0418ab90276421c5444083803a131443e407d862e007c09b407b875e09f4249404d808e237a01bc0470716029200fc63b0036020c0be803700fa00bc0588a67011e013403d8cdf0a1a0dd45f28347003e184c40f883f10da0b2c6cf8147046604c2047c01f008e131413380930fe901f601b817d0036299c047809f1572013466f807c809b299c0be80370036023c026809f811e1314133883e811f038c04740938a1a0dd45f280a680f714341ba8be5003e219201bc17d006e0c3c03d850d06ea2f94433407d8a1a0dd45f2801b00fa024c0a382cf184d024e3b18c29103501f608685b880f70c3c00d807b02d21314426407b9b36213201bc01b006e023c026cab919be011c45640378036011c262830f0ff9006e01b8093003614cc03e401b8126006c0268037008e020c053807b0706025459f8888812b011c46a4093806e020c00e80cf0a1a024c803867b0dda153c297858702b5024e05380368037013401b80f3008e024c00d809503c203cc00d809f01e6006c1c08535003e011c04187f502ae20142a78fb1202a0d4c37587cf0bb2033464587f704363e3a00dc535010609a4286835101ce153c0a2813d0dd61bb400d81cc812b18ec04a409f808e45544594095806e0134049806d01b6386c35480471c3230544594093809a00dc00f804701260254286835101ce04fc0dd4095803a201c45c875d11d9024e29a801f003a033c28683510372039c2a7813f0dd6210c4388e1916fa03f2026c037009a14cc039807d8a1a153c376867b200e029a00dce19003501ce02388d680db007c04c404d806e020c00e80cf0a1a0d440dd9007027e19ec07386ed0a9e2c845848928806f01b40268073012600dc29980950a1a153c37586ed0e8a19ec803807d018a031c04f801d0a1e1cb47ff8758818b14cc286854f0dd61d143b388411fea143c2dc882080fb14cc286854f0dda19ec80386f70d661bac3a28047003a01f45aa82bb088616e204ac0370a6601b402680950a16153c376867b018a027e55c907d013d03160268073006e025428585330a9e1bac3a2804712cd01ee02388b2806f01b402680730126031406781b7018e01ec01b40c580da01340398093018a034401bcab920fa00da068c01d183a2c2c4218345109d031602383b3003a23b4462850b01b1024e18b808f01262c2c376867b1c3e0344047809316161bac3a280c50a1e2d4c51140c5862e024c0478b0b0dda19ec37b86b31c3e0314068c2df019705bc69f40c5803a29ec6cf8a4e81270c5c065808f0a62011c00e80d10a16153c37586f70e8a1acc28780c501261dba068c8c304ce22da065c08f0a62011c00e88b911da142c2a786eb0dee1d143598d9f062e0312063c0830b720adc1ad8ccf161501ce18680728133011c4014095808e2362049c37502c101ce09b804d8c76024c0be8533008e01cc026850d0a9e1bac37686f70e8a19ec359900700fa3fd424380950576367c40940958b72143c71e883880fb1d6c6cf8758809b05f4036809300e602540268a3900fa2ae401b908701c901f685e8533008e1fd413382ba809b18742dc80991c7a011c1c5804d00f90266023875104560e2a039c073011e02640638b0b090e1bac3a2850f1c7a28ba063c099011e01cc0238e3d0e722d5c26b4099811e14cc023914f0a9e1bac3a2850f0ede2d543d840938c760c3c0be8533008e024c04c850d0a9e1bb433d90070d7e1434299854f0dda19ec8038b550eb502660be80470a66036c0b386f70d66386a049c30f02fa38f41c5809300b6121c42e4093808e0e2c08880930fed0256023914f01261dc203dc01d0a6230743b48ff5104501b60238083003a01b4470809500f614cc2a786eb0dda1bdc3a2867b0d6602641a880f9200e355c289850f011a20f407d807309da16dc59b864914390266023806d11c201ec299854f0dda387c04a810911be011c47085330a9e1bac3a2850f011e031a04ac04700da2384041807b0a66153c37686f70cf61acc04c8351200e355c8a58513011a025406880cb09da2de42db8b37103619243aa4095808e01b4470807b01320d441858b11008e01b4470807b0a66153c376867b012a026602388df00da011c470807b013214cc2a780c78dde19d4376867b0caa03443bc81430339026602388e10126011c04c830b1179026602386550616230a03dc06d008e0074293810100f6) (ReplayFast.packedGroup 6 0xe241d48db10a36001c69c847906ba16b209bc2b90a8204dc09e835f06120bb419881d30e663f4c09d413d8a8204dc00182bd06320e240e98733060204ee08a8bf2826f16140168ed91da904c66c681311c0612a46964131894a129c69941258006219a06dc3271e45020e59a8083031e065468c408398e2064462c4003857a299c18a82b905420af4001804d1f5601fc06d8a0711ae2f34041410d86e6379c04681c5024903e63238f4480070af4088810d0012001402680f90342000c187900d0315000e0018a668223146c026410d809a04342788496821b125c18a80f9034204d42eb811f023213e4112801102da3b8423c8b43057a01fc085c6350213281c48a8a79144230c453a40f9824201347df82bd01f1040603f8a6681fb13ac7aa40f980de0c540cf80fb00fe3d3407c40fb9c663bb207cc24b14a103b631a804c81cf0dbc57e40e585ca281a071c3751425037e5f88a3881b73fec775811909d23b52001c70921520c5400140d997a61eaa069c54117f503462b29082819f157404c40cb9342186455640c78de2247a062c8971f262332061cbad009902c603f8318814f067c36a40a58a7e3b642ad409f8a720554688401b8036144204ec01b09b5026e00d89488133006c22e40978102043c06140378a42389c01b40958a7a15d2049c3271c6d01fe02680038c6a18e400188d700fe068c1a48ad715b2285c308809312820c3c7c6808f136e29344f38aad05960a9410e809d0b763dfa049ca17055e08b41878a4c80ff000c46b807f15aa024c4998f8d011e277c5458aa681271464118830f148d01fe03f80931f1a2492049c07f15820254049808f1249024e04989cb061e2c944d9409386ea068c1a4822f054a08740ee824301250256481830f011e27b459289fe80ff0254134807f06f20a8a03fc53706ea184c0d185190cae158470c8745213640fc58e8fd70c1212ac272807f06c102565608375045e195c160815f055e357a001cab911ae000c0478639012a268456c8941016e0dcc16e85b7025d02564c58639016e0b742db8375025e2b02001c6390005020e0308ab28007235c00180831585024e7c6830f13962c1451740839f1a0d2c4e9830f160a28e2001cac311ae000c492837905460de4187896504460ae443c40038106000c48f8aab1396430c0498aa08007068c0c680f3012a24fc00189e4812b249428b853706ea184c1a581a321822c7459b812f185a089c354842716c1024e1a58b1f091e15e416f86a902be032a041c0831205023e28e86c680e7005455c8ffb02d63fe42f790d1064e0c747c24037806e299a01cc01500722ae201bc01515720134290803700732e0c7fc4037802a2ae402685211dda023c039830f006e18e40c4863500720c9447f81b30d56387c4918b4b124d01ce23c80728073013418780370c7200e44c6809312aa367c51c4039834a013431a8015157214f40478575061e03dc01b85210c72062463386a91c3200e404a909b029e12e473f82c702963ada04aca3d14160e1411a403998ce1aa470c82b314122ad451d8ac51916426c81f821f044200e40a4408f806e013431c8097011e025204bc0151cea2ae204ac8ef124e1bd448e408f83120dcc047898d15fa024e0e386aa811f0dcc159906d0d56387c5608a070dea2d2c54b407d91ea0b8403e884b07f237ba03ec4050f95016e00d8a84806f0c5c01acb0f006a109431f4035802a2ae401b830f1aca088c6a383650c66150c1c78f3909fa1f5c25b8f0b0ca600d43034037802a2ae42ff80ed002a2ae46a383650c0e194c71981be806b088c1b280151572069c1c78f391d823b3c73b85e1208600d4307830f0b9a14ac2e84015803600547f28abe802b013431e805b009a01f401b80150c6a23fc50580839c2e0c3c4f5407d80b601ec023804d0a420cac31a807d11fe0b1c041407d83fe174c50b8d8f02be1cdc3fc407b8c72013202dc04d0c7a016a039c521067a3c5a02dc04d0a42016c0398f171e4e1264278843d0ab501ce026805b017e00dc00a8639061e18d403d8073011e00dc00a87b30596438c3c1407b94d603dc03d87ef147a10c411682f480b70c3c0268521006e011c19582c700b639cc78b8499064e42740158edb20f5016e0268521008e0cac16380830c720c3c31a809300e601f4047805a80e7013431a830f0c7201ca049c09314f1020e01b849f0a820e345e780830b4a43bc19c841300561cba049cad901ee1fbc51c82b5045a0bda02dc05b0481023e51c8c31064a026a03dc7f113460acc03d40838a82331a039ca6b00e629a203eca39186224fa03dca4f045a250a039cd6916521cda02dc7491c3e2d2c3f24047961e013201bc04d1fca281c023805b006d01b65c181d280b714842a0872f1aa606fa023c01b13a2011c30e803700da0e5431f801b06e234ec7b180cd005e0ab402d90e707321aa43498ba50bb209ec5668e79133901b6023861d00da0c5c31f406d803618dc532405b803628da023c037008e016c7ce8bad0c7218d458789b5137a27a43cc809a80b7006c4e88047808e00dc0268f9d175a18e431a8a69055a2b1404d8a3a809b006c55f40478036011c3d186390f3d011e023802f006e3e7431c86350f720b5c04d87f0808f00bc5d686390f8900de4928047009a0e5401b835300b618d473c87990586)))) (q (q (q (ReplayFast.packedGroup 6 0x5245ce913483e701645738c6915ca093c1298247078a2fca0f8c593013103fe0f780ff015302a437e84a9094a34aa0f7c1ef03e212a42568cec83e32b6c66841ef99de33c42538cd483bf06ec6354015802a2ae2042c08503bd07b615582b11295078e15a8a6683c30ad4158896883bf10d421041c58da20efa04cc0990389077629e8e8c81333b0c04c418b9ae2062c6c641cd9e9a16ac09541c99c321aa42bc419f8a7e3ef208cc11900f9025e59c8e430032398a034c35906ae2252033c317006b01340cf803500ce3d1403481c91d3d019e01a819f00ce009c04b83c10aca3c94057c4b90345025e026819f201a0772033c499039a248c02bc26b091900d60cf804d00ea2ae403380350c722fac206840b015e3b547a2851d012e0f743338056815f01340cf807515722fac2058499061e397c0058635039a0c540ef82a10baa09ac254890b120202bc49841df833e01340e6830f062a01d455c8a6706361aa43a280f70c722fac48682130816143c24c82f683bb3d340d141cd839a037c7a6819f03472fac55c419d834635f46c6819d1ae107660ec83f7037636120eccd6f032e35b20c5c18b1b0d037e187804d0c72403418a8035140e2acc46b80df1581068e0d181af037635aa0d1cd7b034635ba0e6c035039a2ae40ec81dd11b6385c18788b283bb07740e682d9157107760e68ab903ba385c1878a1a83bb07640e68ab9009a067c5f5840b062a18e424c82d483b301bc3ef8a67009a00d446b853f0aea0ad41a58373072e1aac33d8f1f15310736026819f00eb14f425c84b7081a001a01ac04d033e1cbc0118063002a00d455c8095212212e2031c521037e0ca4397811d0142001c0314035809a1cbc0118035033e005484e8ab900ea12e42068256839705e43ef41c9833e0134034854103a60e348398f4480d315040e983311e8a01a408b8647000e04e20e3c54b0da6065c0c58dc31ba6080c6d7409987be02620e2c3df0791070e1fe8a8683830ffc54341bb87f62a1a02ec05d150d06e62018a86836f131c54341b587e62a1a0d9c3f1150d06be1f78a86835b0fac54341a587d22a1a0d1c3e5150d06761f18a868337101c5434199880a2a1a0cbc401150d03667bc80d880ff0e5403f403781e600da0c9c9b706ed063e7a6807c83170fd4543409b855e0aa404d41878582000c1624183899a2a1a0c0c45b094e1294694417f9a4a116c2548dd882fb12c425982f880ab167c02a853d07b905e615a82ab137505be15489da82db0114810873b030504860d0812082d312c4181416780063eec153812882bf2c540af8191032a317a0b0c92502aa2ae20afcd0f19ea064c629407d80fa105c54340c183a631345fb8bc31a7203020aecb7f04c1017e02f8a86819f10540678a8682b70c145434159874a2a1a0abc4790b59038e1ba834d169a038a0a9cc8d09523172090c08310cd016e680842919f900d67d58fe500690146090805106021cd40bd80cf00b614f400380d680a30484180805101ae04d629e804c80a30c0402881211632067c09a818102a6067c1808051026a060409084791d2e159458c873501d62c8c8028b8501160f0a0a9cb3f00f104be3d887c10f8a1dc45f887a682433cbc076812f082a048418081ef029e2a3c5148277152905461c78fc6825f0c040cf825b1632061485181259f1a0132090c30107be0eb4067411980e201e4024841081c72f64605908b01c604bc2f885a70c161c0a053c53b044d018e03180a6819f033c0908119024a32920a6c239131505265da8bb904122baa0a3c51f009904fe31e804c81cb281c09f80e4828b31840c88c5682870d7c00181e30cfa097209ec06f08ca04b2092c12107d632ba090c0cf023210041f48ca6823310142018290819f2a74886840707e237e2001c04d0c6a033c0018a98819f023c067400385720af453381250402000c15e8a6705420c6c35487450c723eac08c8ab9024223ac60584991565048615e8a671f560a842878ac10a2a28e446b858f0c3504665338cd9022b2acc60588d6819f04947d582b9057a0a8431a8a67124a0c6c3548e191cde2ae429e80cf08ca2fec0038b2f022a23aa067c125124a0af453382a106361aa470c8e6f157214f47de863900062a1c02f811900fa046c0678667115504660908c6b18e20fec6394115979a0d2c1cb86ab0cf633aa067c0031e9e015e0f28a98800f13a478c40038572046431a8007214a04f408d80fd022a08940138057024a3eac00182bd05420c640a18f3f163205fc1ef840b0d1a04d40a780ef01e6002c6158c23028a125c067414581de03cc28d80cf819e19d4356831b14cd033e0cb819b0df212941748d4d1afa09cc0674143804e050c274851b0a3a3d6c34683bc8287009c2ad84f1092e3d6c34683bd1f720b72003c13d0236046407e8115044a001c15c82bd0c6a0c240778393176e050c1288be117ea413a0a1c35f004e442c176826505a20b4c62485810d1a012423883be827b0464003812500060ae415e8083027a0d7c31a803106123bb429e839309d213bc5f084b505da014c73e413d8106429418c813b86022fca09bc35f138d046609081250106118c2328121000e000c15c8119077e159474581fd17e504667458a7f181e2fca003c0030352150409b811f0232118c232873303a20754745833301b6) (ReplayFast.packedGroup 6 0x1d603a804c812f025c02641dd83ba013202ac0550099025604a804c82db05b402642199cc60132109ce430099083e576804c8407095c02640fb81f601320fec577009903e607c804c800f001c02640a5814a013207ec0fd0099034e069804c827b04f402641fb9f7a0132047c08f009900de01b804c83e7339402641db9a1601320eac5750099073e5fa804c837f1bfc02641bb979e01320d8d00d009906968ba804c833f3bb4026418d8e6601320c4cf0d00990606777804c82ff3b5402641759cd201320adc53f009905562a0804c82a3118c026414b88be01320a0c55b0099047e2ab804c82371484026410b8a3a013207fc0670341037606e8d79032e35f206ec1a5035e361a068c0d11ba2070464a40d1833606ec64740c380f6199a060c151009902fe322804c8017365c6b98d8f085e002a05dc0491ec902e607f87de8167104c0ad40ad8b36029e1ec800300920372050c0450245027e1a680a68137000c6af4091852604a2021c003004e010a044c19b1bad01ce04480811cd101b62c08c1280bf066c0cb8c9280b3325c6ee81b91bc1010e015812c8073017c6328c73042231a2017c2231b420a5200fc53706ea384c7e1401d830205fa007c04d001e1b14039800f0a5606fc00786c5017e15042958327208e074c00e80911da900767ac800f801e01342a0852100721cbc0df80ad01423b8400e400f809a3f9406183190712007c07980c110ce00bc02180c303c603cc02c81f31dd2003c15f813b0db1016607980c301720b1a021c0c1003e03cc1c4802f0186078c02c8866805f0d540118cf9039d007e060801f00da013200fc01f0182030c01780b9084a042a017c02f0a4203040218edb0175010e587802e803f030402180b3024a01b404d801e80db02b406182370631010e0178b0f005e010c061806d15ee027a060c0c31ca203040268e0f008601b404f80d1009a383c0608e510186042e163885681a3013470780c10086219c06180c583c60b1c02cc05918d103060268e511f5614842e9814b000608e47d5898a817707540df409f8a4207840a583190602174c337824c80db14842a0806c812314842a080bb171e10d411b817517060302021c043008a409c39740438a823d140e98043064e40d200fc0c3003d0236232804c80d3000c0964061864e3e5201ac5590c85000e01a8ab9027e299c03d80ed009a14f40fe800305423ef456080611282032c1b9814080c30dd41008140806b0184026809f02361cc40488061000601ec03485d3006a02340aa849f03fa00c468d409f806a027c260806900c201ec04681fd000603140488b070ef5031603d85d302aa127c0188c63032a33da04fc49f00c2023401a8155013d0246034807b011a00d40018091018a39bc4c586870cf62cac54c409f83fa00c468c4069806a027c08583af036e2b7c0468155093e06340fe8069037a3462034c09f009a042c1d7849f000601ec03482dd01a2118c0cf4069806a027c08583af036e2b7c0468155093e01a401a818d03fa1e6c68c410b809a118c11e40f780a6020a04fc0610492023401a80030542027c73781f70215027e076807b006a023409f8a691176298404f838114d501a602684630236033a030c2a1006a0234001813f00f603dc08f80690312018400186c50ba50186026803500c22d6a0c4c04d0b6e024405a82dc823f39bc1a6810b9c321aa488840698542000c09f8035011a01ec07b806905c603b41508003027e00d4046807b01ee055429c810b006a055429c838103f626a4503410b821625c446281db0a321b0c4d4410b827e03b44fa40f794d20624171408d81ee02340fe88850c3a07f400182a102161b14063811f06ea050632d8a98823f07f40768928821b3f9402640f783fa01ec49f408d893e00d40fe804d0542047c03d810b021a0504491851b01da125c184831b01ee1aa43a28213054207f4001831b0d5619ec026851915ba2e5404685b7018e118c147410d806a000c09f896f03fa0a840868923181a368a086c035000604fc4b781fd054203b418d86ab0cf6307c82881b11242250c0468b8d06ea06dc086419f87aa033a08fc0ed009a00d40fe813f0c72244c47f89291716249a086c05f0ced00d643383150069042e0fe813f122500d601a86c5009a14742318eed027e01fc0cf81fd061e042201ac867061e00d206fc15b1b62085a06bcf491d0e36b2037cd2118c20814691406182361cba01ac03500c2047c031c72f00990186433804d006a018c29081fd1dda001c107807d019e255c1e1856507ba014c0d0403590ce042c01a804d08ca3bb428f800700de000c2e980df01ae105c59c824c806b013431c810b10ce013480680ed062a04fc01a80030ba607f4150810d0406024406281ff01ee01843bd410d827e00d40018b39077606842b28e9717e5037e0268eed0a0a07f409f80030542024406380c506361aa43558e190cf6037c0864217842e08640d781b519610866654819b1bfd035e29e80d68217219c02681fd027e0c54058810a842f32cc70481b31c01083e5df84f700f9080e1018cb1194206ec6594203840637c40cd8df4840707040e18e0884032a647c88ac083fb049409f818683f704fc45d4091827e000c4b68091153107de1a585e883bf31c40d78c6c83b331cc0ef8c70831715640ec818a8293)) (q (ReplayFast.packedGroup 6 0xd455c80810072219a006c0731cfe052400685b7087610dc3528013010a3dd40ee8077009e01647438ab9006a01fa042ce7f00e631e472a8b1b020a1f7a006c0731cfe003404287df00ba233c0918c79161a016463e41239cfe01cc7ba81b100ee024e74380351571021604280731cfe3dcc09181a5005a07a45bf8093041e06c427885ab1d0e1b040eb8572824702147b9843300e639fc0a4810b15d20984091873d053204d47468503078212c42af80e8824731e40f687de810b39fc03985650b0a3bc463c8299027e072a006c00d0ace166c07685e4801b3b1c002800d1e9204d473f807302920f040428bbb1d1903762c083da816307843ef407f9b8e08244674059809e01dc0cb8215119d013e027805880ef321c0278de080e7012402fcd430816009c0088076809f017c64a81991bb5004609f80030012019c014813d025601fc03e80cf0912013c008812301ba0c5418780730162059407d40738012019c03e8315214a00a4001812b019e0c3c0bd807b027a122409180dd027e29a463c8b0d00e5048e0048007041d01be63d806f095232d46e782051b710476053811782160502084c0a30211044e4728a75126e302a086c00908d5032e03e80cb019d041e0bc815d03c104062b685e708fd03e606c8067168103d607e821281e32b444758c0b14f103260c2810d026e03248a086e281bb002408d80b5033e0372073c00300da1ca408186d1024d010e0218416806b06e401a819709523182070cb31028103760838716803f007c7ef86e0815b0dd45eb8a96814f01ec54c80ad014e219a056c13f15322b0406e88d706b21f7c3ab86791c3202b4492845314ce39bc55c8135000e2cbc06fc0ed1585037654c87df158204fc53386f5008e262a063c1c91cdd02b622981890fbe04fc5338a9911ae3c7c33d86ab16c9029e09f8a6701c21f7c22980a711ae3c7c33d86ab15820d3407340a784060052050c3890202074a046c0a318e5022662a8c57035e3142042c41d083e15c41e9801080d30b1c175818680c300a403c4035832e06e465a4029805201847a6800901ba00a40308f4d006a009c033800300d237546fe8f3704163712034c0091b1a06b46c24061805200d409a806103f61352030c009030100e60cb81b9028900a601a800900d200e401480ce807304440858f78806b06740c580298012000c0a081350399003e01480de801300d40048151011a003c01383bf006703b4723400f801200cc0468151000600d400788671d1600e201ac0f100660022017ce7f005d00ce042808d015900a601481b3011100a664881af192d00260538029006a05440468e8b010a000c0638009131600cc11c4009814200240a8808d1d1600cc03040c78006054404680a71d1602146d8826102990286007886702a20234745813f010a000c00283bd1b620984063847900c6028411c896d133223c40fb882681430014006800301f2191c05040c7811a0544002820f0779003e0a8808d001d029e01480f1006b021404680a6805300a40468e7f02a21594007803501e20eec1df81bf004e031a078c08d033900d604680291cfe05442b280350776067201ac08d1cfe054400781bf006a02cc1df8c1b024100d6088815502a2023408b81d102da00241df8c3e8053000c08e8029022e2cb2014c11d04d205442b28085011a000c09180290352071408940298b4205442b580850006048c6f5811d04d200a443385651532023407880350776034407a8ab2806b04d423c8034805305442b28085011a000c007806701e20f4c09180290be61b441df80d8823b0544046811d022e044c7458bf2823b000c14c89d2810b021408e8113811a0362042c08d02a2000c042811d01460474046815100060214084cc731b1a06cc6be40859e8e159c04285650d4a3a2c7bc83d90c8204d423c8035034e0cb419f825f228104061c48173186903d60c181591b8209b46f940df9bc232540da8dd481a303446e98de10386325a063ca7f024100ce019807b0cce3c94019862f033900ce019846b019e01f40638bd281b3076406c819b038235ba06ccd8d038635c2051c1df033606d46bd403380f616dc06c80f502120404051800f0166037c019813b1a71028e2db8013020201ec07a80a317a602ca080c0d900f603d4080410980f6036407a81210203406c0ce40f58cce3c941ec80530241036603d80030cce20cc0ce80431b61032e06581b10c81032e1dd84d5077a159432f80ce818f0604320818e814704d408881568103019c0d0816b02e2014403e83150302067c3948043021603a42c08103028e14142db8203027e03b42e68e2f0b5e0204150818704d20a7c1b680f50fa204bc5ca87890ef22e243f8408198121f7a03fc13d010204aa015c003058d00a6014830f005500a60078067000639fc1ec8565018607ac0f380290246024c11f802f0da101860018ac68057003c72f80031d6d003e03d800f00ce02cc0678003018e0364088811f027e018400980df042e00ac2d6814308f20402030c0031d1616dc1308113005603fc00185b700c2063413080a302c6194c7cb807f01da0422063c0670ba6080410b400f80ce02cc7df800f021a07cc78b8e75061e3f2c3528ab9042e031c0ff8a3901da30c40654073940e23041738a6e809b01cc0264035806a01320c5c18b0099) (ReplayFast.packedGroup 6 0x67c0a38095003603b486b401b8052002c00d8007012a030c0328009033e051c2e9806b02ce05dc8078011026a07f40c0806d029e04fc1118867001a0d0c144836d01e2015c5378acf013e248a00dc02900ea0482003c009000e000c0968029082e083c081400b80160074041800b001201440018b6e802f24945338ac1018e2ae2005c027005201ec00480ed027e00b4079800b081600840cf801b1afa338401e8a6715862b0455c81f1002d006e00d802d00160024010819f006a108c0038211209a0102010c011003600b401480270016102c0108003001204a401a8423004601ac0888f77001a03240d140218222046c0108d05199a027467f40238052102c011400b804e00d40148009082200ac0cf800b1b2e10a46b8402b8022219c03d80ed027e00b400680031e5e02ec14c8b2d137627940b08925013e279a005c009005210440138035003600ac0058d068057044408d84290056082c6a583091cbd00d60148003001200b4094801b01fa2a6404a80b7012e262c020823b0422365a016c009021e073c54c807b001203b4014813f021e07942058027005a00d42c6800d005203cc04c892514ce2b0c560803f013d00d66bf842d197d00b600481cf1986361c1d58d968037000c6b080031abe004400d8c6910ce065467d401b8006358c0048d5d01fa00a4032801b1ab6017c6ac821309a5006e0018d6300123574079801b19b6043c0e783ab197500ae00880090042016a006c02b01da00340088867005204fc092819301a60454533400d80520024006806b008500ae0048188804f00246c28027003a00240c88d00804f009c0048d16804f002402880031779008e0048007017d0076008886680270d2c01d400f8012000c6ae8d59085632ea002c02300c500060078001000a052c067400f80020014051801d00ba00140168001027e004c06780b3087610f4007802708662c0457f8caf03ba2ae40db8866801f02cc014802b001d009e05980cf034a00a45b8835f003a01740108088803b00a43ef4013804e000400280b3087a10ec014813f003a003e009800e804f000401a401d808e00aa006c155014100060138005007200b4030804d08220ebc433801d00022ae404d84c1156500060168039000a000455c800d00962faa006c001007200b40308005009a10441d78867003a2ae400183b101d6013c09f804509822c642a581db01de1684006404f80060194816841101d607bc02781f9026208440208b3905fa0bec05b813302720a14147404f88220ebc0ed813f01de01142608dcb13a501160b78a6e80770d6453b401d805a007401cc135005a00ea013c02d009a042c0bf4001805a0134085817f005a00040268038800300b40008003003b428c0de8ab9000a2faa000c01d00520074016808b009e009c002804d07621a34022809500b204a40008eb700a2068a02cc01d009e00b40268095000a011401383b1014a0ebc4338125027e0d5405a829900a22fac0898ab080030034000828d0b41011602c804f003a022c3468387000200b403280451d6d0166027801d01161a34016804d00ca41e475b8b39000202dc0484001800242947328b38808b013483c80071a6d00760278027000a00b4026807114fa011401c8ab9003a02e455c404f800a00b40268411005a0182026c009029601e201dc1d500c100d600280ce8067013470e402d800a019c00880cf02961f7c02e808c8027041c3ef4005802600d403980050b3e2fca00bc34d17cd001601d8011027e001401a83b100e6005c009814b021615c4016841d006611340408f2e8077001401a80730076075409a83dd01ee219a01dc03500e6167c0098bf2806b001400b814b01fa05d2010c0e510cd005e0028013002e04fc0104033805602c463c40218056075402a8eb6802f02dc00b804900ce409a00bc017000a052c03e401780e6004c002810b029602f405583b10872005c7978bf2802f04d484683cf15f206aa009c013002e3c84039802116dd00b608585710b86458a00bc013000a01cc010814b039e005c5b74013800a052c0168565079a0f4401985b70032004c0ba84f9083e01f4033802500e23e0c34690ab011e0b4409c8c8305fe0612019c14b01e900b6002814b005a042c2b8858301c100b6085841d0aa6006410c400d8ae216d40f440058052003400290a101b100360148005005e003407c807c801b00a4017800d0b36001409f802c805f019c03c402d9cfe071c01480d1039600b4577802f04461104234402d81a200a4058400d800a3c9406c400580520034016859b01ba001401980350216113476380531fce3d2201ac073007616c473f8ae91e9204d408580070a0500ce2c28f751702112a002cf49000a06c40d24005a30610cc76380051e9201cc73f8ae903ba00cc1e0402d801a01cc73f8035005a31ec0278e87157201bc0cd8153040e0834640404f9cfe01cc574843d087610cc085813501aa036c1d1806916e20ca42048565065e077428183c102d2013c074823f0631013e1af831316e100b601a8433001a00040d2802d009e04d40ee80872021013e09f8e870b5601cc73f818701ae03040d08083107500d60068035009e16145c081ce809f01cc73f8e5518f6024c01cc10b033d00d60398e7f002e39542db801318f606e40398197160200d40be8e86806b))) (q (q (ReplayFast.packedGroup 4 0x3633d88670012001c1a58da300020754515800d0159004e001800908a60472008c0df00222494009814f01fd004e03d813f2136299c0e48ac08023037c46b8925027e299c03d8ac100f604fc009886721262e2c3808a06801f0024003800f06da0dc41438e23073e27a2007c0071e9623aa006c0e30a6e06c455c400b827e00da004c155124a056c561807b09ce13c400484971565002609a8ab91c2e000c09a8009002a235c51c8ac121860c1c503400989ce13c424b815500160034433813500620022005c00d00aa219c09a8155001229fc02983dd001615940f58bf28013000c02a813502aa13cc0418f4d017607d420680490012086402b86f300660a6459689da801b003409a81a2801b047c067813502aa002e00190a30379002600180a7001203ec005800d0b3202a455c400d800600240008411023201540128c2a8017000c053800902be219a004c30f00ce0c5403e80cf1cbe42945f94001801200040844009800600ba003c0030fbd0006004800b07aa001c2b6800080173d34004c009000604d4080800108d5002609a8117000600bc0654007800611ac0654003827e01ec001800d0022005c43340038016001c09f80290036002c04a80c31d8a00240c0819f001a039c0018a991d6e006400780570089006e00580090052) (ReplayFast.packedGroup 2 0x4fc0f18009000e00040ea801300f603b400781bb019a308454c400f801e2a62006c007027e078c46b8011027e299c03d8ac1000e0d2c83286ab06ea1aa43a28f4b00f6005400680ff02d62c0c55c4015800e0d2c83286ab1c3e40e42f6857b0cf62de41ba86a90e8a3d2c8008ab90a6e007c302870f0c59)) (q (ReplayFast.packedGroup 1 0x4fc057840d001d000e0018007001600440028efe8023001c0058867027e011c007c003018a001a000c00903aa0002006c13f14ce235c003800d0022) (ReplayFast.packedGroup 0 0x68009000e046c0a08001021a002c4338003008e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25964 : (runProg 6 (evenMask 217) (s25964,get4 s25964 0) p25964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h39 h56 h74 h80 h84 h92 h103 h108 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u64 := (R u128 Z3264 128)
  have u17 := (R (R (R (R Z4633 u39 39) u56 56) u103 103) u120 120)
  have u81 := (R (R (R (R Z4634 u39 39) u56 56) u103 103) u120 120)
  have u33 := (R (R (R (R Z4635 u39 39) u56 56) u103 103) u120 120)
  have u97 := (R (R (R (R Z4636 u39 39) u56 56) u103 103) u120 120)
  have u20 := (R (R (R (R (R Z5393 u39 39) u56 56) u84 84) u103 103) u120 120)
  have good : Claims4 f s25964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4915,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z988 u81 81),Z5624,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1835,Z6552,Z1835,Z1835⟩,⟨(R Z2967 u60 60),(R Z7782 u116 116),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z5061,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1179,(R (R Z5761 u39 39) u103 103),Z1179,Z1179⟩,⟨(R u109 Z2122 109),(R Z6804 u123 123),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3456⟩,⟨⟨Z365,Z5240,Z365,Z365⟩,⟨(R u92 Z1394 92),(R Z6008 u116 116),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2326 109),(R (R (R Z7194 u16 16) u74 74) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3773⟩,⟨⟨Z559,Z5475,Z559,Z559⟩,⟨(R u29 Z1569 29),(R Z6286 u123 123),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2554 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4774⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4964,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1051 29),(R (R Z5659 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6620 u122 122),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R Z3181 u64 64)⟩,⟨⟨Z275,Z5113,Z275,Z275⟩,⟨Z1201,(R (R Z5798 u56 56) u120 120),Z1201,Z1201⟩,⟨Z2192,Z6843,Z2192,Z2192⟩,Z3589⟩,⟨⟨Z398,Z5283,Z398,Z398⟩,⟨(R u29 Z1474 29),(R Z6080 u116 116),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2359 109),(R Z7314 u116 116),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3842⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R Z5505 u56 56) u120 120),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z6322 u16 16) u80 80) u108 108),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2626 u116 116) u123 123),(R (R (R (R Z7486 u16 16) u80 80) u122 122) u123 123),(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩,(R (R Z4822 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5000,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1119,(R (R Z5689 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1966,(R (R Z6716 u16 16) u80 80),Z1966,Z1966⟩,Z3317⟩,⟨⟨Z294,(R (R Z5144 u56 56) u120 120),Z294,Z294⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R (R (R Z5833 u39 39) u56 56) u103 103) u120 120),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2246,(R (R Z6938 u16 16) u80 80),Z2246,Z2246⟩,Z3641⟩,⟨⟨Z472,(R (R Z5309 u56 56) u120 120),Z472,Z472⟩,⟨(R u93 Z1497 93),Z6156,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3878⟩,⟨⟨(R Z721 u80 80),Z5542,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1762 u97 97),Z6384,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2769,(R Z7590 u108 108),Z2769,Z2769⟩,Z4852⟩⟩,⟨⟨⟨Z163,Z5028,Z163,Z163⟩,⟨Z1144,(R (R Z5725 u39 39) u103 103),Z1144,Z1144⟩,⟨Z2069,(R Z6773 u116 116),Z2069,Z2069⟩,Z3359⟩,⟨⟨Z334,Z5176,Z334,Z334⟩,⟨(R Z1328 u28 28),(R Z5964 u74 74),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2303 45),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3726⟩,⟨⟨Z539,Z5447,Z539,Z539⟩,⟨(R u93 Z1532 93),(R (R Z6212 u74 74) u116 116),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2499 49),(R (R (R Z7428 u16 16) u80 80) u116 116),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R (R Z4743 u39 39) u103 103)⟩,⟨⟨Z901,Z5575,Z901,Z901⟩,⟨Z1819,Z6458,Z1819,Z1819⟩,⟨Z2828,(R (R Z7667 u108 108) u116 116),Z2828,Z2828⟩,(R (R Z4881 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4922,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z995 20),(R (R Z5630 u39 39) u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1845,(R Z6562 u123 123),Z1845,Z1845⟩,⟨Z3016,(R (R Z7818 u108 108) u116 116),Z3016,Z3016⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5069 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1187,(R (R Z5767 u39 39) u103 103),Z1187,Z1187⟩,⟨Z2151,(R Z6812 u116 116),Z2151,Z2151⟩,Z3465⟩,⟨⟨(R Z377 u16 16),Z5247,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z6020 u122 122),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u45 Z2331 45),(R (R (R (R Z7199 u16 16) u74 74) u80 80) u122 122),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3795⟩,⟨⟨Z563,(R (R Z5482 u39 39) u103 103),Z563,Z563⟩,⟨(R u93 Z1591 93),(R (R Z6295 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2576 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4782⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4971 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,(R Z6640 u108 108),Z1936,Z1936⟩,(R Z3209 u122 122)⟩,⟨⟨Z282,Z5120,Z282,Z282⟩,⟨(R u20 Z1206 20),Z5806,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2199,Z6851,Z2199,Z2199⟩,Z3614⟩,⟨⟨(R Z403 u80 80),(R (R Z5291 u39 39) u103 103),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1485 93),(R Z6092 u122 122),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),(R Z7341 u123 123),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3848⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5519,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1734 u33 33),(R (R Z6330 u16 16) u80 80),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2693 49),(R Z7505 u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩,(R (R Z4830 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5004 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,Z5697,Z1128,Z1128⟩,⟨Z1972,Z6735,Z1972,Z1972⟩,Z3321⟩,⟨⟨Z298,(R (R Z5157 u39 39) u103 103),Z298,Z298⟩,⟨Z1254,Z5841,Z1254,Z1254⟩,⟨Z2253,(R Z6965 u116 116),Z2253,Z2253⟩,Z3647⟩,⟨⟨Z479,Z5426,Z479,Z479⟩,⟨(R u29 Z1502 29),(R Z6170 u74 74),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R (R Z7411 u16 16) u80 80),Z2435,Z2435⟩,Z3882⟩,⟨⟨(R Z747 u16 16),Z5553,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6404,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2779,(R (R Z7612 u108 108) u116 116),Z2779,Z2779⟩,(R (R Z4860 u39 39) u103 103)⟩⟩,⟨⟨⟨Z178,(R (R Z5034 u39 39) u103 103),Z178,Z178⟩,⟨Z1148,(R (R Z5730 u39 39) u103 103),Z1148,Z1148⟩,⟨(R Z2078 u103 103),(R (R Z6781 u16 16) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3393⟩,⟨⟨(R Z348 u103 103),(R (R Z5188 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u92 Z1335 92),Z5974,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2314 109),(R Z7101 u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3756⟩,⟨⟨Z544,(R (R Z5456 u39 39) u103 103),Z544,Z544⟩,⟨(R u93 Z1536 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z7432 u16 16) u80 80) u123 123),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4750⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5586,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1823,(R Z6470 u116 116),Z1823,Z1823⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7735 u116 116),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4888⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4933 u56 56) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z1002 20),(R (R Z5639 u56 56) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6578 u116 116),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z255,Z5091,Z255,Z255⟩,⟨Z1193,Z5777,Z1193,Z1193⟩,⟨Z2159,Z6820,Z2159,Z2159⟩,Z3531⟩,⟨⟨Z382,Z5257,Z382,Z382⟩,⟨(R u92 Z1451 92),(R (R Z6042 u16 16) u80 80),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u45 Z2335 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3814⟩,⟨⟨Z569,Z5488,Z569,Z569⟩,⟨(R u93 Z1595 93),(R (R Z6302 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2586 49),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R (R Z4805 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4977,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1099,Z5679,Z1099,Z1099⟩,⟨Z1948,(R Z6660 u116 116),Z1948,Z1948⟩,(R Z3263 u123 123)⟩,⟨⟨Z286,Z5127,Z286,Z286⟩,⟨(R u20 Z1213 20),(R (R Z5817 u39 39) u103 103),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2230,(R Z6864 u108 108),Z2230,Z2230⟩,Z3618⟩,⟨⟨(R u1 Z408 1),Z5297,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1489 93),Z6108,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),(R Z7375 u123 123),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3861⟩,⟨⟨(R Z692 u16 16),Z5526,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1750,(R (R (R Z6344 u16 16) u80 80) u123 123),Z1750,Z1750⟩,⟨(R u113 Z2719 113),(R Z7532 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4838⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5013 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1134,(R (R Z5709 u39 39) u103 103),Z1134,Z1134⟩,⟨Z1976,(R Z6755 u74 74),Z1976,Z1976⟩,Z3326⟩,⟨⟨Z308,Z5164,Z308,Z308⟩,⟨(R u93 Z1286 93),(R (R Z5849 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2263 u60 60),Z7059,(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3668⟩,⟨⟨Z513,Z5434,Z513,Z513⟩,⟨(R u29 Z1506 29),(R Z6186 u74 74),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7416 u16 16) u80 80) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z4733⟩,⟨⟨(R Z772 u80 80),(R (R Z5561 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1801,(R Z6424 u108 108),Z1801,Z1801⟩,⟨(R Z2783 u120 120),(R Z7645 u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R (R Z4868 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5041,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1164,Z5736,Z1164,Z1164⟩,⟨(R Z2082 u120 120),(R (R (R Z6786 u16 16) u80 80) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3417⟩,⟨⟨(R Z352 u103 103),(R (R Z5218 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1380,Z5984,Z1380,Z1380⟩,⟨(R u109 Z2318 109),(R (R Z7156 u108 108) u123 123),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3761⟩,⟨⟨Z548,Z5463,Z548,Z548⟩,⟨(R u29 Z1555 29),Z6246,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R Z7447 u16 16) u80 80) u116 116),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z4757⟩,⟨⟨(R u20 Z941 20),(R (R Z5600 u39 39) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1827,(R Z6484 u122 122),Z1827,Z1827⟩,⟨(R u49 Z2895 49),(R Z7749 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4958 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u20 Z1011 20) u28 28),Z5652,(R (R u20 Z1011 20) u28 28),(R (R u20 Z1011 20) u28 28)⟩,⟨Z1871,(R Z6592 u122 122),Z1871,Z1871⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z263,Z5100,Z263,Z263⟩,⟨Z1197,(R (R (R (R Z5792 u39 39) u56 56) u103 103) u120 120),Z1197,Z1197⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),Z6839,(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,Z3566⟩,⟨⟨Z389,Z5267,Z389,Z389⟩,⟨(R u92 (R Z1460 u84 84) 92),Z6056,(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u45 Z2339 45),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3821⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5495 u56 56) u120 120),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z6312 u16 16) u80 80),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2591 49),(R (R (R (R Z7476 u16 16) u80 80) u116 116) u122 122),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4815⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4993,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1107,(R (R (R (R Z5683 u39 39) u56 56) u103 103) u120 120),Z1107,Z1107⟩,⟨Z1957,Z6676,Z1957,Z1957⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z290,Z5137,Z290,Z290⟩,⟨Z1230,(R (R (R (R Z5824 u39 39) u56 56) u103 103) u120 120),Z1230,Z1230⟩,⟨(R (R Z2239 u108 108) u123 123),(R (R Z6932 u16 16) u80 80),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3633⟩,⟨⟨(R Z455 u74 74),(R (R Z5303 u56 56) u120 120),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u93 Z1493 93),Z6130,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3874⟩,⟨⟨Z696,(R (R Z5534 u39 39) u103 103),Z696,Z696⟩,⟨Z1756,Z6356,Z1756,Z1756⟩,⟨Z2742,(R (R Z7555 u116 116) u123 123),Z2742,Z2742⟩,Z4847⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5022,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1139,Z5716,Z1139,Z1139⟩,⟨Z2048,(R (R Z6764 u16 16) u80 80),Z2048,Z2048⟩,Z3339⟩,⟨⟨Z328,(R (R Z5170 u39 39) u103 103),Z328,Z328⟩,⟨(R Z1304 u81 81),(R (R Z5871 u56 56) u120 120),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u45 Z2298 45),(R (R Z7069 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3703⟩,⟨⟨Z524,Z5442,Z524,Z524⟩,⟨(R u29 Z1510 29),(R Z6200 u74 74),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u128 Z2475 128),(R (R Z7424 u16 16) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z4739⟩,⟨⟨Z883,Z5566,Z883,Z883⟩,⟨(R (R Z1814 u97 97) u103 103),Z6436,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2787,(R Z7658 u123 123),Z2787,Z2787⟩,(R (R Z4876 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z5047 u56 56) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1171,(R (R Z5749 u56 56) u120 120),Z1171,Z1171⟩,⟨(R u109 Z2110 109),Z6794,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3451⟩,⟨⟨Z357,(R (R Z5231 u56 56) u120 120),Z357,Z357⟩,⟨(R Z1385 u28 28),Z6000,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2322 109),(R (R (R Z7188 u16 16) u74 74) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3765⟩,⟨⟨Z555,(R (R Z5469 u56 56) u120 120),Z555,Z555⟩,⟨(R u29 Z1565 29),(R Z6266 u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2526 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4766⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5613 u56 56) u120 120),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1831,(R Z6542 u108 108),Z1831,Z1831⟩,⟨Z2953,(R Z7770 u116 116),Z2953,Z2953⟩,Z4911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4917 u56 56) u120 120),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z990 20),(R (R Z5625 u39 39) u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1836,Z6556,Z1836,Z1836⟩,⟨(R Z2970 u60 60),(R (R Z7785 u116 116) u123 123),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z5062,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1180,(R (R Z5762 u39 39) u103 103),Z1180,Z1180⟩,⟨(R Z2133 u97 97),Z6806,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3458⟩,⟨⟨Z366,(R (R Z5243 u56 56) u120 120),Z366,Z366⟩,⟨(R Z1412 u123 123),Z6012,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u109 Z2328 109),(R (R (R (R Z7195 u16 16) u74 74) u80 80) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3774⟩,⟨⟨Z560,(R (R Z5477 u56 56) u120 120),Z560,Z560⟩,⟨(R u93 Z1581 93),(R Z6288 u123 123),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2555 113),(R (R (R Z7459 u16 16) u80 80) u123 123),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R (R Z4776 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4965,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),Z5661,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,(R (R Z6630 u108 108) u116 116),Z1924,Z1924⟩,(R Z3182 u64 64)⟩,⟨⟨Z276,Z5114,Z276,Z276⟩,⟨(R u20 Z1202 20),Z5800,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2193,Z6848,Z2193,Z2193⟩,Z3591⟩,⟨⟨(R Z400 u80 80),(R (R Z5285 u39 39) u103 103),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1477 29),Z6084,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),(R Z7326 u116 116),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3843⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5508,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u128 (R u92 Z1650 92) 128),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u128 (R u92 Z1650 92) 128),(R u128 (R u92 Z1650 92) 128)⟩,⟨(R u20 Z2644 20),Z7489,(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z4824⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5001,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1120,Z5691,Z1120,Z1120⟩,⟨Z1967,Z6718,Z1967,Z1967⟩,Z3318⟩,⟨⟨Z295,Z5146,Z295,Z295⟩,⟨(R Z1251 u120 120),(R (R (R (R Z5834 u39 39) u56 56) u103 103) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2247,(R (R (R Z6940 u16 16) u80 80) u116 116),Z2247,Z2247⟩,Z3642⟩,⟨⟨Z475,Z5312,Z475,Z475⟩,⟨(R u93 Z1498 93),(R Z6158 u122 122),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2420 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3879⟩,⟨⟨Z724,Z5545,Z724,Z724⟩,⟨(R Z1763 u97 97),Z6386,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2770,(R Z7591 u116 116),Z2770,Z2770⟩,(R (R Z4855 u56 56) u120 120)⟩⟩,⟨⟨⟨Z172,(R (R Z5029 u39 39) u103 103),Z172,Z172⟩,⟨Z1145,(R (R Z5726 u39 39) u103 103),Z1145,Z1145⟩,⟨Z2071,Z6774,Z2071,Z2071⟩,Z3372⟩,⟨⟨Z340,Z5177,Z340,Z340⟩,⟨(R Z1329 u28 28),Z5966,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2306 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3729⟩,⟨⟨Z541,Z5448,Z541,Z541⟩,⟨(R u93 Z1533 93),(R (R Z6222 u74 74) u122 122),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7429 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z4744⟩,⟨⟨Z926,Z5576,Z926,Z926⟩,⟨Z1820,Z6460,Z1820,Z1820⟩,⟨Z2831,(R (R Z7670 u108 108) u122 122),Z2831,Z2831⟩,(R (R Z4882 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4926,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z996 20),(R (R Z5631 u39 39) u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1848,(R Z6564 u123 123),Z1848,Z1848⟩,Z3017⟩,⟨⟨Z244,Z5071,Z244,Z244⟩,⟨Z1190,Z5768,Z1190,Z1190⟩,⟨Z2152,Z6813,Z2152,Z2152⟩,Z3467⟩,⟨⟨(R Z378 u16 16),Z5251,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u92 Z1445 92),(R Z6022 u123 123),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u45 Z2332 45),(R (R (R (R Z7200 u16 16) u74 74) u80 80) u123 123),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3799⟩,⟨⟨Z564,(R (R (R (R Z5484 u39 39) u56 56) u103 103) u120 120),Z564,Z564⟩,⟨(R u93 Z1592 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2577 49),(R (R (R Z7466 u16 16) u80 80) u123 123),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z4799⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4972,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),(R (R Z5672 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,(R (R Z6642 u108 108) u122 122),Z1937,Z1937⟩,(R Z3234 u64 64)⟩,⟨⟨Z283,Z5121,Z283,Z283⟩,⟨(R u20 Z1207 20),(R (R Z5812 u56 56) u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2205,(R Z6856 u108 108),Z2205,Z2205⟩,Z3615⟩,⟨⟨(R Z404 u80 80),Z5292,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1486 93),(R Z6094 u123 123),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),Z7362,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3853⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5521,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1735 u33 33),(R (R Z6332 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2708 113),(R Z7506 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4831⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5005,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1131,(R (R Z5703 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1973,Z6736,Z1973,Z1973⟩,Z3323⟩,⟨⟨Z299,Z5158,Z299,Z299⟩,⟨(R u29 Z1255 29),Z5842,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2255,Z6974,Z2255,Z2255⟩,Z3649⟩,⟨⟨Z481,(R (R Z5427 u56 56) u120 120),Z481,Z481⟩,⟨(R u29 Z1503 29),(R (R (R Z6174 u16 16) u74 74) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2440,(R (R Z7413 u16 16) u80 80),Z2440,Z2440⟩,Z3883⟩,⟨⟨(R Z748 u16 16),(R (R Z5555 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1789 u33 33),Z6412,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2780,(R Z7614 u108 108),Z2780,Z2780⟩,Z4861⟩⟩,⟨⟨⟨Z180,(R (R Z5035 u39 39) u103 103),Z180,Z180⟩,⟨Z1154,(R (R Z5731 u39 39) u103 103),Z1154,Z1154⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6783 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3395⟩,⟨⟨(R Z349 u103 103),(R (R Z5189 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u92 Z1344 92),Z5976,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2315 109),(R Z7112 u116 116),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3758⟩,⟨⟨Z545,Z5457,Z545,Z545⟩,⟨Z1552,Z6238,Z1552,Z1552⟩,⟨(R u113 Z2511 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4753⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5590 u39 39) u103 103),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1824,(R Z6472 u116 116),Z1824,Z1824⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7741 u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z4896⟩⟩⟩,⟨⟨⟨⟨Z35,Z4954,Z35,Z35⟩,⟨(R u20 Z1005 20),Z5642,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6580 u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z256,Z5092,Z256,Z256⟩,⟨Z1194,(R (R Z5784 u56 56) u120 120),Z1194,Z1194⟩,⟨(R (R Z2183 u108 108) u122 122),Z6821,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3536⟩,⟨⟨Z383,(R (R Z5260 u39 39) u103 103),Z383,Z383⟩,⟨(R u124 (R u92 Z1452 92) 124),Z6048,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u45 Z2336 45),(R (R Z7295 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3816⟩,⟨⟨Z574,(R (R Z5490 u56 56) u120 120),Z574,Z574⟩,⟨Z1604,(R (R Z6303 u16 16) u80 80),Z1604,Z1604⟩,⟨(R u49 Z2587 49),(R (R (R (R Z7471 u16 16) u80 80) u108 108) u122 122),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4980,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1101,(R (R Z5680 u39 39) u103 103),Z1101,Z1101⟩,⟨Z1951,(R (R Z6664 u116 116) u122 122),Z1951,Z1951⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z287,(R (R Z5130 u39 39) u103 103),Z287,Z287⟩,⟨Z1215,(R (R (R (R Z5819 u39 39) u56 56) u103 103) u120 120),Z1215,Z1215⟩,⟨Z2233,(R Z6869 u116 116),Z2233,Z2233⟩,Z3619⟩,⟨⟨(R u65 Z446 65),(R (R Z5299 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1490 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R (R Z7386 u116 116) u123 123),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3866⟩,⟨⟨(R Z693 u16 16),(R (R Z5528 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1752,Z6350,Z1752,Z1752⟩,⟨(R u113 Z2720 113),(R Z7533 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R (R Z4841 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5014,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1135,Z5710,Z1135,Z1135⟩,⟨Z2030,(R Z6756 u74 74),Z2030,Z2030⟩,Z3327⟩,⟨⟨Z317,(R (R Z5165 u39 39) u103 103),Z317,Z317⟩,⟨(R u93 Z1287 93),Z5852,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2266 u60 60),(R Z7061 u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3675⟩,⟨⟨Z518,(R (R Z5435 u39 39) u103 103),Z518,Z518⟩,⟨(R u29 Z1507 29),(R Z6188 u74 74),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7417 u16 16) u80 80) u116 116),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z4734⟩,⟨⟨(R Z773 u80 80),(R (R (R (R Z5562 u39 39) u56 56) u103 103) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1811,(R Z6426 u116 116),Z1811,Z1811⟩,⟨(R Z2784 u120 120),(R Z7646 u116 116),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z4869⟩⟩,⟨⟨⟨Z189,(R (R Z5043 u56 56) u120 120),Z189,Z189⟩,⟨Z1167,Z5737,Z1167,Z1167⟩,⟨Z2083,(R (R (R Z6787 u16 16) u80 80) u116 116),Z2083,Z2083⟩,Z3427⟩,⟨⟨Z353,Z5220,Z353,Z353⟩,⟨(R Z1381 u28 28),Z5990,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2319 109),(R (R (R Z7173 u16 16) u74 74) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3762⟩,⟨⟨Z550,Z5464,Z550,Z550⟩,⟨(R u29 Z1556 29),Z6248,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R Z4760 u39 39) u103 103)⟩,⟨⟨Z979,Z5602,Z979,Z979⟩,⟨Z1828,(R Z6488 u123 123),Z1828,Z1828⟩,⟨(R u49 Z2908 49),(R Z7750 u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z4906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4959,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,(R (R Z5655 u39 39) u103 103),Z1042,Z1042⟩,⟨(R (R Z1894 u33 33) u39 39),(R Z6604 u108 108),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z265,Z5101,Z265,Z265⟩,⟨Z1198,(R (R Z5794 u39 39) u103 103),Z1198,Z1198⟩,⟨(R (R Z2187 u74 74) u122 122),Z6840,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,Z3570⟩,⟨⟨Z391,(R (R Z5273 u56 56) u120 120),Z391,Z391⟩,⟨(R u29 Z1468 29),Z6062,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2356 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3823⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5497,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z6314 u16 16) u80 80),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2613 113),(R (R (R (R Z7477 u16 16) u80 80) u116 116) u123 123),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4817⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4994 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1108,(R (R Z5685 u39 39) u103 103),Z1108,Z1108⟩,⟨Z1962,(R Z6680 u122 122),Z1962,Z1962⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z291,(R (R Z5140 u39 39) u103 103),Z291,Z291⟩,⟨Z1235,(R (R Z5826 u39 39) u103 103),Z1235,Z1235⟩,⟨(R (R Z2240 u108 108) u123 123),(R (R Z6934 u16 16) u80 80),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3635⟩,⟨⟨Z460,Z5305,Z460,Z460⟩,⟨(R u93 Z1494 93),(R Z6142 u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3875⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z5538 u56 56) u120 120),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R Z1759 u97 97),Z6362,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2754,Z7570,Z2754,Z2754⟩,Z4848⟩⟩,⟨⟨⟨Z159,Z5023,Z159,Z159⟩,⟨Z1140,(R (R Z5717 u39 39) u103 103),Z1140,Z1140⟩,⟨(R (R Z2053 u39 39) u56 56),Z6765,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3351⟩,⟨⟨Z329,(R (R Z5171 u39 39) u103 103),Z329,Z329⟩,⟨Z1307,Z5954,Z1307,Z1307⟩,⟨(R u45 Z2299 45),(R (R Z7070 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3710⟩,⟨⟨Z525,Z5444,Z525,Z525⟩,⟨(R u93 Z1528 93),(R (R Z6206 u74 74) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7425 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z4740⟩,⟨⟨(R u20 Z894 20),(R (R Z5568 u56 56) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1815 u97 97),(R Z6440 u122 122),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2802,(R Z7660 u108 108),Z2802,Z2802⟩,(R (R Z4877 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z5052 u56 56) u120 120),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1172,Z5752,Z1172,Z1172⟩,⟨(R u109 Z2115 109),(R Z6799 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3452⟩,⟨⟨Z359,Z5235,Z359,Z359⟩,⟨(R u92 Z1388 92),(R Z6002 u108 108),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2323 109),(R (R (R Z7190 u16 16) u74 74) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3767⟩,⟨⟨Z556,Z5471,Z556,Z556⟩,⟨(R u29 Z1566 29),(R Z6270 u116 116),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2527 49),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z4767⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5617 u39 39) u103 103),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1832,(R Z6544 u108 108),Z1832,Z1832⟩,⟨Z2964,(R Z7774 u123 123),Z2964,Z2964⟩,Z4912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4919,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z992 20),(R (R Z5626 u39 39) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1837,(R Z6558 u122 122),Z1837,Z1837⟩,⟨Z3011,(R (R Z7797 u108 108) u116 116),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5065 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,(R (R Z5763 u39 39) u103 103),Z1181,Z1181⟩,⟨Z2136,Z6810,Z2136,Z2136⟩,Z3460⟩,⟨⟨Z369,Z5245,Z369,Z369⟩,⟨(R u92 Z1440 92),Z6016,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2329,(R (R (R (R Z7196 u16 16) u74 74) u80 80) u116 116),Z2329,Z2329⟩,Z3793⟩,⟨⟨Z561,Z5479,Z561,Z561⟩,⟨(R u93 Z1582 93),(R (R Z6293 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2558 113),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4777⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4969,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z5662,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1925,(R (R Z6632 u108 108) u116 116),Z1925,Z1925⟩,Z3183⟩,⟨⟨Z277,Z5115,Z277,Z277⟩,⟨Z1203,Z5801,Z1203,Z1203⟩,⟨Z2197,(R Z6849 u108 108),Z2197,Z2197⟩,Z3595⟩,⟨⟨(R Z401 u80 80),(R (R (R (R Z5288 u39 39) u56 56) u103 103) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1483 29),Z6088,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2361 109),Z7334,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3845⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5509,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1723,(R (R (R Z6326 u16 16) u80 80) u116 116),Z1723,Z1723⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7494 u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z4825⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5002,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1122,Z5692,Z1122,Z1122⟩,⟨Z1969,(R Z6725 u116 116),Z1969,Z1969⟩,Z3319⟩,⟨⟨Z296,Z5147,Z296,Z296⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z5837 u39 39) u103 103),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2249,(R (R Z6941 u16 16) u80 80),Z2249,Z2249⟩,Z3644⟩,⟨⟨Z476,Z5420,Z476,Z476⟩,⟨(R u93 Z1499 93),(R Z6160 u122 122),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z7408 u16 16) u80 80) u122 122),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3880⟩,⟨⟨(R Z745 u16 16),(R (R Z5551 u39 39) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1765,(R Z6392 u122 122),Z1765,Z1765⟩,⟨Z2777,(R Z7598 u108 108),Z2777,Z2777⟩,Z4857⟩⟩,⟨⟨⟨Z174,(R (R Z5030 u39 39) u103 103),Z174,Z174⟩,⟨Z1146,(R (R Z5727 u39 39) u103 103),Z1146,Z1146⟩,⟨Z2074,(R (R Z6779 u16 16) u80 80),Z2074,Z2074⟩,Z3375⟩,⟨⟨Z343,(R (R Z5179 u56 56) u120 120),Z343,Z343⟩,⟨(R Z1330 u28 28),(R (R Z5970 u16 16) u80 80),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2312 45),(R (R (R Z7080 u16 16) u80 80) u123 123),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3733⟩,⟨⟨Z542,(R (R Z5450 u56 56) u120 120),Z542,Z542⟩,⟨(R u93 Z1534 93),(R (R Z6224 u74 74) u122 122),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),(R (R Z7430 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z4747 u56 56) u120 120)⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5582 u56 56) u120 120),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1821,Z6464,Z1821,Z1821⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7671 u108 108) u123 123),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R (R Z4885 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4929 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z999 20),Z5632,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1851,(R Z6574 u108 108),Z1851,Z1851⟩,Z3018⟩,⟨⟨Z247,Z5072,Z247,Z247⟩,⟨Z1191,(R (R Z5770 u56 56) u120 120),Z1191,Z1191⟩,⟨Z2156,(R Z6816 u123 123),Z2156,Z2156⟩,Z3512⟩,⟨⟨(R Z379 u16 16),(R (R Z5254 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u124 (R u92 Z1446 92) 124),(R Z6024 u123 123),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u45 Z2333 45),(R (R Z7231 u74 74) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3811⟩,⟨⟨Z565,(R (R Z5486 u39 39) u103 103),Z565,Z565⟩,⟨(R u93 Z1593 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2578 49),(R (R (R (R Z7468 u16 16) u80 80) u108 108) u116 116),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4800⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4973,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1091 u81 81),Z5673,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1940,(R Z6656 u116 116),Z1940,Z1940⟩,(R Z3235 u64 64)⟩,⟨⟨Z284,(R (R Z5123 u56 56) u120 120),Z284,Z284⟩,⟨Z1209,(R (R Z5813 u56 56) u120 120),Z1209,Z1209⟩,⟨Z2209,(R Z6857 u116 116),Z2209,Z2209⟩,Z3616⟩,⟨⟨(R Z405 u80 80),(R (R Z5294 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1487 93),(R Z6096 u123 123),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2365 109),(R Z7364 u116 116),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3854⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5524 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1736 u33 33),(R (R Z6336 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2713 113),Z7522,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4834 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5008 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1132,(R (R Z5704 u56 56) u120 120),Z1132,Z1132⟩,⟨Z1974,(R Z6742 u116 116),Z1974,Z1974⟩,Z3324⟩,⟨⟨Z300,(R (R Z5161 u56 56) u120 120),Z300,Z300⟩,⟨(R Z1278 u17 17),(R (R Z5843 u56 56) u120 120),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2257,(R (R (R Z7038 u16 16) u74 74) u80 80),Z2257,Z2257⟩,Z3651⟩,⟨⟨Z483,Z5430,Z483,Z483⟩,⟨(R u29 Z1504 29),(R (R (R Z6176 u16 16) u74 74) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2456 u64 64),(R (R Z7414 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3885⟩,⟨⟨Z767,(R (R Z5559 u39 39) u103 103),Z767,Z767⟩,⟨Z1799,Z6416,Z1799,Z1799⟩,⟨(R Z2781 u120 120),(R Z7618 u116 116),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R (R Z4864 u56 56) u120 120)⟩⟩,⟨⟨⟨Z182,(R (R Z5038 u56 56) u120 120),Z182,Z182⟩,⟨Z1155,Z5732,Z1155,Z1155⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6784 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3397⟩,⟨⟨(R Z350 u103 103),Z5192,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R Z1358 u74 74) u122 122),Z5978,(R (R Z1358 u74 74) u122 122),(R (R Z1358 u74 74) u122 122)⟩,⟨(R u109 Z2316 109),(R Z7138 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3759⟩,⟨⟨Z546,(R (R Z5460 u56 56) u120 120),Z546,Z546⟩,⟨Z1553,Z6242,Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4755⟩,⟨⟨(R Z934 u81 81),(R (R Z5594 u56 56) u120 120),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1825,Z6476,Z1825,Z1825⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7742 u116 116),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R (R Z4899 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4955,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1008 20),(R (R Z5648 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6584,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z261,(R (R Z5094 u39 39) u103 103),Z261,Z261⟩,⟨Z1195,(R (R Z5785 u56 56) u120 120),Z1195,Z1195⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6822 u108 108),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,Z3559⟩,⟨⟨Z385,(R (R Z5264 u56 56) u120 120),Z385,Z385⟩,⟨(R u124 (R u92 Z1455 92) 124),Z6052,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2337 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3818⟩,⟨⟨Z580,Z5492,Z580,Z580⟩,⟨Z1606,(R (R Z6304 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u49 Z2588 49),(R (R (R (R Z7472 u16 16) u80 80) u108 108) u123 123),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4811⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4987 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1102,(R (R Z5681 u39 39) u103 103),Z1102,Z1102⟩,⟨Z1954,(R (R Z6666 u116 116) u123 123),Z1954,Z1954⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z288,Z5131,Z288,Z288⟩,⟨(R u20 Z1218 20),(R (R Z5821 u39 39) u103 103),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R (R Z2236 u108 108) u123 123),(R (R Z6872 u116 116) u123 123),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3620⟩,⟨⟨(R u65 Z447 65),Z5301,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1491 93),Z6114,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3868⟩,⟨⟨(R Z694 u16 16),Z5530,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1753,Z6352,Z1753,Z1753⟩,⟨Z2731,(R (R Z7546 u108 108) u116 116),Z2731,Z2731⟩,Z4842⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5017 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1137,Z5711,Z1137,Z1137⟩,⟨Z2041,(R (R Z6757 u74 74) u108 108),Z2041,Z2041⟩,Z3331⟩,⟨⟨(R Z322 u39 39),(R (R Z5166 u39 39) u103 103),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1292 93),(R (R Z5858 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2268 u60 60),(R Z7066 u123 123),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3689⟩,⟨⟨Z519,(R (R Z5439 u56 56) u120 120),Z519,Z519⟩,⟨(R u29 Z1508 29),(R Z6194 u74 74),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7419 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z4736⟩,⟨⟨(R Z774 u80 80),(R (R Z5564 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6428 u116 116),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2785,(R Z7653 u108 108),Z2785,Z2785⟩,(R (R Z4872 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5045,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1169,(R (R Z5739 u56 56) u120 120),Z1169,Z1169⟩,⟨(R u45 Z2084 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3434⟩,⟨⟨Z354,Z5221,Z354,Z354⟩,⟨(R Z1383 u28 28),Z5992,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2320 109),(R Z7180 u74 74),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3763⟩,⟨⟨Z551,Z5466,Z551,Z551⟩,⟨(R u29 Z1557 29),Z6254,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2524 49),(R (R (R Z7450 u16 16) u80 80) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z4761⟩,⟨⟨Z980,Z5607,Z980,Z980⟩,⟨Z1829,Z6534,Z1829,Z1829⟩,⟨(R u113 Z2939 113),(R Z7754 u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4960,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),Z5656,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),(R Z6606 u116 116),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3158⟩,⟨⟨Z267,(R (R Z5107 u39 39) u103 103),Z267,Z267⟩,⟨Z1199,(R (R Z5795 u39 39) u103 103),Z1199,Z1199⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),(R Z6841 u108 108),(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,Z3572⟩,⟨⟨Z392,(R (R Z5277 u39 39) u103 103),Z392,Z392⟩,⟨(R u29 Z1469 29),(R Z6074 u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2357 109),(R (R (R Z7305 u16 16) u80 80) u123 123),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3824⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5499 u56 56) u120 120),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z6316 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2614 113),(R (R (R Z7481 u16 16) u80 80) u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4818 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4995,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1111,(R (R Z5686 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1963,(R Z6692 u122 122),Z1963,Z1963⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z292,Z5141,Z292,Z292⟩,⟨Z1241,(R (R Z5827 u39 39) u103 103),Z1241,Z1241⟩,⟨(R Z2241 u123 123),(R (R Z6936 u16 16) u80 80),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3637⟩,⟨⟨Z465,Z5306,Z465,Z465⟩,⟨(R u93 Z1495 93),(R Z6146 u116 116),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),(R (R Z7403 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3876⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5540,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R Z1760 u97 97),(R Z6378 u116 116),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R Z2757 u56 56),(R Z7571 u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4850⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5025 u56 56) u120 120),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1142,Z5718,Z1142,Z1142⟩,⟨(R (R Z2055 u39 39) u56 56),Z6766,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,Z3352⟩,⟨⟨Z331,Z5172,Z331,Z331⟩,⟨Z1316,Z5958,Z1316,Z1316⟩,⟨(R u45 Z2301 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3722⟩,⟨⟨Z531,Z5445,Z531,Z531⟩,⟨(R u93 Z1529 93),(R (R Z6208 u74 74) u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2491 49),(R (R Z7426 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z4741⟩,⟨⟨(R u20 Z898 20),Z5571,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6444 u123 123),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2805,(R Z7661 u116 116),Z2805,Z2805⟩,(R (R Z4878 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5053 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1173,(R (R Z5753 u39 39) u103 103),Z1173,Z1173⟩,⟨(R u109 Z2116 109),(R Z6800 u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3454⟩,⟨⟨Z360,Z5238,Z360,Z360⟩,⟨(R u92 Z1391 92),(R Z6004 u108 108),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2324 109),(R (R (R Z7192 u16 16) u74 74) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3769⟩,⟨⟨Z557,(R (R Z5473 u39 39) u103 103),Z557,Z557⟩,⟨(R u29 Z1567 29),(R Z6282 u122 122),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),(R (R (R Z7455 u16 16) u80 80) u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z4772⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5619,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1833,(R Z6546 u116 116),Z1833,Z1833⟩,⟨Z2965,(R (R Z7776 u108 108) u116 116),Z2965,Z2965⟩,(R (R Z4913 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4920,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z993 20),(R (R (R (R Z5628 u39 39) u56 56) u103 103) u120 120),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1838,(R Z6560 u122 122),Z1838,Z1838⟩,⟨Z3012,(R (R Z7801 u108 108) u123 123),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z232 65),Z5066,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1184,(R (R (R (R Z5764 u39 39) u56 56) u103 103) u120 120),Z1184,Z1184⟩,⟨Z2150,(R Z6811 u108 108),Z2150,Z2150⟩,Z3462⟩,⟨⟨Z372,Z5246,Z372,Z372⟩,⟨(R u92 Z1442 92),(R Z6018 u122 122),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 Z2330 45),(R (R (R Z7197 u16 16) u74 74) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3794⟩,⟨⟨Z562,(R (R Z5481 u39 39) u103 103),Z562,Z562⟩,⟨(R u93 Z1590 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,(R (R (R Z7462 u16 16) u80 80) u116 116),Z2575,Z2575⟩,(R (R Z4780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4970,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1934,(R Z6636 u108 108),Z1934,Z1934⟩,(R u128 Z3198 128)⟩,⟨⟨Z281,(R (R Z5119 u39 39) u103 103),Z281,Z281⟩,⟨Z1204,(R (R Z5803 u56 56) u120 120),Z1204,Z1204⟩,⟨Z2198,(R Z6850 u116 116),Z2198,Z2198⟩,Z3613⟩,⟨⟨Z402,(R (R Z5290 u39 39) u103 103),Z402,Z402⟩,⟨(R u93 Z1484 93),(R Z6090 u122 122),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),(R Z7336 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3847⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5517 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1733 u33 33),(R (R (R Z6328 u16 16) u80 80) u116 116),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2682 49),Z7496,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4827⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5003,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1124,(R (R Z5694 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1971,(R (R Z6733 u16 16) u80 80),Z1971,Z1971⟩,Z3320⟩,⟨⟨Z297,(R (R Z5149 u39 39) u103 103),Z297,Z297⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5839 u56 56) u120 120),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2251,(R (R (R Z6944 u16 16) u80 80) u123 123),Z2251,Z2251⟩,Z3645⟩,⟨⟨Z478,(R (R Z5423 u39 39) u103 103),Z478,Z478⟩,⟨(R u29 Z1501 29),(R Z6164 u123 123),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),(R (R (R Z7409 u16 16) u80 80) u123 123),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3881⟩,⟨⟨(R Z746 u16 16),Z5552,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6402,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2778,(R Z7606 u116 116),Z2778,Z2778⟩,Z4858⟩⟩,⟨⟨⟨Z176,(R (R (R (R Z5032 u39 39) u56 56) u103 103) u120 120),Z176,Z176⟩,⟨Z1147,(R (R (R (R Z5728 u39 39) u56 56) u103 103) u120 120),Z1147,Z1147⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6780 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3385⟩,⟨⟨Z347,Z5182,Z347,Z347⟩,⟨(R Z1333 u28 28),(R (R Z5972 u16 16) u80 80),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2313 109),Z7095,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3735⟩,⟨⟨Z543,Z5453,Z543,Z543⟩,⟨(R u93 Z1535 93),(R (R Z6226 u74 74) u123 123),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7431 u16 16) u80 80) u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4749⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5583 u56 56) u120 120),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1822,(R Z6468 u108 108),Z1822,Z1822⟩,⟨(R Z2835 u120 120),(R Z7734 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4930,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1001 20),Z5637,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1857,(R Z6576 u108 108),Z1857,Z1857⟩,(R Z3023 u60 60)⟩,⟨⟨Z249,Z5089,Z249,Z249⟩,⟨Z1192,(R (R Z5775 u56 56) u120 120),Z1192,Z1192⟩,⟨Z2158,Z6819,Z2158,Z2158⟩,Z3527⟩,⟨⟨Z380,Z5256,Z380,Z380⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z6034 u74 74),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 Z2334 45),(R (R Z7265 u74 74) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3813⟩,⟨⟨Z567,(R (R Z5487 u39 39) u103 103),Z567,Z567⟩,⟨(R u93 Z1594 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2579 49),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4802⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4975 u56 56) u120 120),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1095,(R (R Z5676 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1943,(R Z6658 u116 116),Z1943,Z1943⟩,(R u128 Z3246 128)⟩,⟨⟨Z285,Z5126,Z285,Z285⟩,⟨(R u20 Z1212 20),Z5816,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2212,(R (R Z6863 u108 108) u116 116),Z2212,Z2212⟩,Z3617⟩,⟨⟨Z406,Z5296,Z406,Z406⟩,⟨(R u93 Z1488 93),(R Z6102 u74 74),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,(R Z7370 u108 108),Z2382,Z2382⟩,Z3855⟩,⟨⟨Z671,Z5525,Z671,Z671⟩,⟨Z1749,(R (R (R Z6342 u16 16) u80 80) u123 123),Z1749,Z1749⟩,⟨(R u113 Z2714 113),(R Z7525 u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4837⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5011,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1133,Z5707,Z1133,Z1133⟩,⟨Z1975,(R (R (R Z6749 u16 16) u74 74) u80 80),Z1975,Z1975⟩,Z3325⟩,⟨⟨Z302,Z5163,Z302,Z302⟩,⟨(R u93 Z1281 93),(R (R Z5848 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2260,(R (R Z7053 u16 16) u80 80),Z2260,Z2260⟩,Z3665⟩,⟨⟨Z512,Z5432,Z512,Z512⟩,⟨(R u29 Z1505 29),(R Z6184 u74 74),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7415 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3886⟩,⟨⟨(R Z771 u80 80),(R (R Z5560 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1800,Z6420,Z1800,Z1800⟩,⟨(R Z2782 u120 120),(R (R Z7621 u116 116) u123 123),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4866⟩⟩,⟨⟨⟨Z185,Z5040,Z185,Z185⟩,⟨Z1158,(R (R Z5734 u56 56) u120 120),Z1158,Z1158⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z6785 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3399⟩,⟨⟨(R Z351 u103 103),(R (R Z5214 u39 39) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1376,Z5980,Z1376,Z1376⟩,⟨(R u109 Z2317 109),(R Z7143 u123 123),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3760⟩,⟨⟨Z547,Z5462,Z547,Z547⟩,⟨(R u29 Z1554 29),Z6244,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4756⟩,⟨⟨Z936,Z5597,Z936,Z936⟩,⟨Z1826,Z6480,Z1826,Z1826⟩,⟨(R Z2839 u103 103),(R (R Z7748 u108 108) u116 116),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4900 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4957,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u20 Z1010 20) u28 28),(R (R Z5649 u56 56) u120 120),(R (R u20 Z1010 20) u28 28),(R (R u20 Z1010 20) u28 28)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6588,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z262,(R (R Z5098 u56 56) u120 120),Z262,Z262⟩,⟨Z1196,(R (R Z5789 u39 39) u103 103),Z1196,Z1196⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),(R Z6823 u116 116),(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,Z3564⟩,⟨⟨Z386,Z5266,Z386,Z386⟩,⟨(R u124 (R u92 Z1458 92) 124),Z6054,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u45 Z2338 45),(R (R Z7299 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3820⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5493,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z6310 u16 16) u80 80),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2589 49),(R (R (R Z7474 u16 16) u80 80) u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4812⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4991,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1105,(R (R Z5682 u39 39) u103 103),Z1105,Z1105⟩,⟨Z1956,(R (R Z6668 u116 116) u123 123),Z1956,Z1956⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z289,Z5136,Z289,Z289⟩,⟨Z1229,(R (R Z5822 u39 39) u103 103),Z1229,Z1229⟩,⟨(R (R Z2238 u108 108) u123 123),(R (R Z6886 u16 16) u80 80),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3632⟩,⟨⟨(R u65 Z452 65),Z5302,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1492 93),Z6120,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),(R (R Z7399 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3873⟩,⟨⟨(R Z695 u16 16),Z5531,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1755,Z6354,Z1755,Z1755⟩,⟨Z2734,(R Z7552 u116 116),Z2734,Z2734⟩,(R (R Z4845 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5021 u39 39) u103 103),Z141,Z141⟩,⟨Z1138,(R (R Z5713 u56 56) u120 120),Z1138,Z1138⟩,⟨Z2045,(R (R Z6758 u74 74) u116 116),Z2045,Z2045⟩,Z3337⟩,⟨⟨(R Z323 u39 39),(R (R (R (R Z5168 u39 39) u56 56) u103 103) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1293 93),(R (R Z5859 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2297 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3691⟩,⟨⟨Z522,Z5441,Z522,Z522⟩,⟨(R u29 Z1509 29),(R Z6196 u74 74),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u128 Z2469 128),(R (R (R Z7421 u16 16) u80 80) u123 123),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z4738⟩,⟨⟨Z776,(R (R Z5565 u39 39) u103 103),Z776,Z776⟩,⟨(R (R Z1813 u97 97) u103 103),Z6432,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2786 u120 120),(R Z7654 u116 116),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z4874⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5046,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1170,(R (R Z5748 u56 56) u120 120),Z1170,Z1170⟩,⟨(R Z2107 u33 33),(R (R (R Z6791 u16 16) u80 80) u123 123),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z3437⟩,⟨⟨Z356,(R (R Z5227 u39 39) u103 103),Z356,Z356⟩,⟨(R Z1384 u28 28),Z5996,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2321 109),(R Z7183 u74 74),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3764⟩,⟨⟨Z554,Z5467,Z554,Z554⟩,⟨(R u29 Z1564 29),Z6256,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z7451 u16 16) u80 80) u123 123),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R (R Z4764 u56 56) u120 120)⟩,⟨⟨Z981,(R (R Z5609 u39 39) u103 103),Z981,Z981⟩,⟨Z1830,Z6536,Z1830,Z1830⟩,⟨(R (R Z2942 u122 122) u123 123),(R Z7769 u108 108),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4962 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1050 29),Z5657,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1906 109),Z6616,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z3180 u64 64)⟩,⟨⟨Z270,(R (R Z5111 u56 56) u120 120),Z270,Z270⟩,⟨Z1200,Z5796,Z1200,Z1200⟩,⟨Z2189,(R Z6842 u116 116),Z2189,Z2189⟩,Z3575⟩,⟨⟨Z395,(R (R Z5281 u56 56) u120 120),Z395,Z395⟩,⟨(R u29 Z1473 29),(R Z6078 u116 116),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),Z7307,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3830⟩,⟨⟨(R u92 Z599 92),(R (R Z5504 u56 56) u120 120),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z6320 u16 16) u80 80),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2617 113),(R (R (R Z7484 u16 16) u80 80) u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4821⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4998 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1114,Z5687,Z1114,Z1114⟩,⟨Z1964,(R Z6696 u123 123),Z1964,Z1964⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z293,Z5142,Z293,Z293⟩,⟨(R Z1248 u84 84),(R (R (R (R Z5828 u39 39) u56 56) u103 103) u120 120),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2243,(R (R Z6937 u16 16) u80 80),Z2243,Z2243⟩,Z3639⟩,⟨⟨Z471,(R (R Z5308 u56 56) u120 120),Z471,Z471⟩,⟨(R u93 Z1496 93),(R Z6148 u116 116),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2411 109),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3877⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z5541,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R Z1761 u97 97),(R Z6380 u116 116),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2768,(R Z7572 u116 116),Z2768,Z2768⟩,(R (R Z4851 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5027,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1143,Z5724,Z1143,Z1143⟩,⟨Z2067,Z6771,Z2067,Z2067⟩,Z3355⟩,⟨⟨Z332,(R (R Z5174 u56 56) u120 120),Z332,Z332⟩,⟨Z1327,(R Z5962 u74 74),Z1327,Z1327⟩,⟨(R u45 Z2302 45),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3725⟩,⟨⟨Z536,(R (R Z5446 u39 39) u103 103),Z536,Z536⟩,⟨(R u93 Z1531 93),(R (R Z6210 u74 74) u116 116),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2496 49),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z4742⟩,⟨⟨Z900,(R (R Z5573 u56 56) u120 120),Z900,Z900⟩,⟨Z1818,Z6456,Z1818,Z1818⟩,⟨(R (R Z2810 u39 39) u56 56),Z7662,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,(R (R (R (R Z4879 u39 39) u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5056,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1175,(R (R Z5757 u56 56) u120 120),Z1175,Z1175⟩,⟨(R u109 Z2121 109),Z6801,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3455⟩,⟨⟨Z363,(R (R Z5239 u39 39) u103 103),Z363,Z363⟩,⟨(R u92 Z1392 92),(R Z6006 u116 116),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2325 109),(R (R (R Z7193 u16 16) u74 74) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3771⟩,⟨⟨Z558,Z5474,Z558,Z558⟩,⟨(R u29 Z1568 29),(R Z6284 u122 122),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2530 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4773⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5621 u56 56) u120 120),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1834,(R Z6548 u116 116),Z1834,Z1834⟩,⟨Z2966,(R Z7777 u108 108),Z2966,Z2966⟩,Z4914⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25964 ok25964)
