import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s33282 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140753998954686) (lf 57349) (lf 57349)) (node (lf 972878684850667656) (lf 13087801408) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1581245) (lf 7822239238048180518958) (lf 1581245) (lf 1581245)) (node (lf 135804116164759) (lf 140747555733526) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 40133852274697) (lf 3326247) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 7822230214356251344912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 8265042170506912530496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510338135) (lf 135253218738246) (lf 6510338135) (lf 6510338135))) (node (node (lf 25840603750411) (lf 3178841) (lf 25840603750411) (lf 25840603750411)) (node (lf 11142328850567594819598) (lf 117657945423896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758980235) (lf 108860778528776) (lf 13758980235) (lf 13758980235)) (node (lf 16443613413) (lf 127555697705016) (lf 16443613413) (lf 16443613413))) (node (node (lf 954846693886673028) (lf 83568118751256) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091751) (lf 95668786282536) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912724066449) (lf 140746884644876) (lf 114912724066449) (lf 114912724066449)) (node (lf 7449976913) (lf 8781623070961850581072) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 122058542669974) (lf 116561319460942) (lf 122058542669974) (lf 122058542669974)) (node (lf 12819292319) (lf 11677581358) (lf 12819292319) (lf 12819292319)) (node (lf 48934106505241) (lf 91270471270436) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 92918464454789) (lf 3359031) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402149) (lf 6641539518842936737816) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852103) (lf 123158187999296) (lf 48933703852103) (lf 48933703852103)) (node (lf 12987084341976450695248) (lf 135256305746036) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 783713206245908618) (lf 3514795) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12148170899) (lf 8264916051025648255006) (lf 12148170899) (lf 12148170899)) (node (lf 112713566560397) (lf 107761266884616) (lf 112713566560397) (lf 112713566560397)) (node (lf 6912794663) (lf 118761215164496) (lf 6912794663) (lf 6912794663))) (node (node (lf 100615582834835) (lf 89620801503262) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 7896161319033439420456) (lf 1515577) (lf 1515577)) (node (lf 8929188018558074372242) (lf 114358739402766) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16443662515))) (node (node (node (lf 11074117765) (lf 3490065) (lf 11074117765) (lf 11074117765)) (node (lf 99517413531813) (lf 5829855753602429288464) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750441922744) (lf 109963242962996) (lf 140750441922744) (lf 140750441922744)) (node (lf 119311307448473) (lf 1507384) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 2885804043) (lf 3178821) (lf 2885804043) (lf 2885804043)) (node (lf 11745468587) (lf 783709903281045528) (lf 11745468587) (lf 11745468587)) (node (lf 99135754527527676485877828) (lf 116561923440716) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 942181) (lf 8560262117887677497380) (lf 942181) (lf 942181))) (node (node (lf 79724123619464) (lf 3252619) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337380) (lf 819741998834958366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61028331806791) (lf 7969876220142187741192) (lf 61028331806791) (lf 61028331806791)) (node (lf 128108474212521) (lf 8560172056890246201400) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7896026205551489900690) (lf 954870334929666092) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107875993) (lf 7084369473998944649260) (lf 101717107875993) (lf 101717107875993)) (node (lf 134705007239381) (lf 127553281785876) (lf 134705007239381) (lf 134705007239381)) (lf 2023543))) (node (node (node (lf 9597689991) (lf 3408159) (lf 9597689991) (lf 9597689991)) (node (lf 88858040197222780681601030) (lf 711647911196475408) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747322053) (lf 8265006136212335362102) (lf 117111747322053) (lf 117111747322053)) (node (lf 1728715) (lf 134152767569976) (lf 1728715) (lf 1728715))) (node (node (lf 112709673787531) (lf 3457357) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125901) (lf 7822284261949826400280) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906181) (lf 78074452492296) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990819) (lf 8560181054193896308774) (lf 1990819) (lf 1990819))) (node (node (lf 3556941843) (lf 918841536031588368) (lf 3556941843) (lf 3556941843)) (node (lf 9002857885867424759972) (lf 8265060166213724373022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436465225) (lf 78074720927756) (lf 5436465225) (lf 5436465225)) (node (lf 13429720636300764741676) (lf 7969930296323065118788) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10330573011789929414664) (lf 13087703092) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564861) (lf 8265060173910305767468) (lf 1564861) (lf 1564861)) (node (lf 48934106488855) (lf 7969822183543728963604) (lf 48934106488855) (lf 48934106488855)) (lf 17248919741)))) (node (node (node (node (lf 1138821) (lf 8657838145) (lf 1138821) (lf 1138821)) (node (lf 156136825651220) (lf 109964249645128) (lf 156136825651220) (lf 156136825651220)) (node (lf 1564735) (lf 7527136368864564609070) (lf 1564735) (lf 1564735)) (node (lf 9076798002144061571270) (lf 107762206408726) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 79791760533807327459983364) (lf 3391789) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112241189) (lf 7527136352371890192400) (lf 57727112241189) (lf 57727112241189)) (node (lf 127007083520135) (lf 7896125303430559924288) (lf 127007083520135) (lf 127007083520135)) (node (lf 6376054815) (lf 129756331606096) (lf 6376054815) (lf 6376054815))) (node (node (lf 81604190059559036492267526) (lf 3342681) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 7084306415907579953182) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162629) (lf 129751499767816) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443547813) (lf 114362363281476) (lf 16443547813) (lf 16443547813))) (node (node (lf 954862087250813060) (lf 10201096216) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135802102669463) (lf 100066832859176) (lf 135802102669463) (lf 135802102669463)) (node (lf 114912656949392) (lf 7674521152677973508110) (lf 114912656949392) (lf 114912656949392)) (node (lf 8657936489) (lf 8707908156658962727000) (lf 8657936489) (lf 8657936489)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 639011) (lf 319523) (lf 319523)) (node (lf 1564831) (lf 117659421818926) (lf 1564831) (lf 1564831)) (node (lf 12691792317210438565912) (lf 108862657576996) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 110512261111941) (lf 3359035) (lf 110512261111941) (lf 110512261111941)) (node (lf 128105521160357) (lf 86871619387416) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964745) (lf 963880277192065096) (lf 48933166964745) (lf 48933166964745)) (node (lf 141302345490649) (lf 7969741127546529169444) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 9346855575561) (lf 3260777) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308920467) (lf 783713201815928862) (lf 16308920467) (lf 16308920467)) (node (lf 114912724033677) (lf 127552476479496) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257831) (lf 134154378182736) (lf 15638257831) (lf 15638257831))) (node (node (lf 118208171548823) (lf 10603749406) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558553) (lf 117659019165736) (lf 35737953558553) (lf 35737953558553)) (node (lf 48933972254741) (lf 7674728318260832927758) (lf 48933972254741) (lf 48933972254741)) (lf 1108019665060905138))) (node (node (node (lf 13221798021) (lf 3277077) (lf 13221798021) (lf 13221798021)) (node (lf 125906229469349) (lf 6641512492847125954576) (lf 125906229469349) (lf 125906229469349)) (node (lf 614467) (lf 112162266251316) (lf 614467) (lf 614467)) (node (lf 977398781112287384) (lf 1769560) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 11476787339) (lf 3342661) (lf 11476787339) (lf 11476787339)) (node (lf 15772016811) (lf 7527082313574408159256) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125765) (lf 963886874261880910) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925349) (lf 107763280150566) (lf 1925349) (lf 1925349))) (node (node (lf 114358941237384) (lf 3449251) (lf 114358941237384) (lf 114358941237384)) (node (lf 101716973740181) (lf 7527136360068471586846) (lf 101716973740181) (lf 101716973740181)) (node (lf 100949364644900102929465414) (lf 7969885227341442498568) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 128108407095464) (lf 8560226100085774745656) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1253401) (lf 864786796906020910) (lf 1253401) (lf 1253401)) (node (lf 106115288604825) (lf 7896026213243641315372) (lf 106115288604825) (lf 106115288604825)) (node (lf 134704738771093) (lf 7969732111551181389844) (lf 134704738771093) (lf 134704738771093)) (lf 16577880279))) (node (node (node (lf 10134610055) (lf 3522847) (lf 10134610055) (lf 10134610055)) (node (lf 100617059377319) (lf 756683907470262288) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907571875973) (lf 7896125297933001785398) (lf 125907571875973) (lf 125907571875973)) (node (lf 6510321741) (lf 114362363281476) (lf 6510321741) (lf 6510321741))) (node (node (lf 112711552868493) (lf 3440975) (lf 112711552868493) (lf 112711552868493)) (node (lf 846771849111306380) (lf 900803493592891416) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311039013001) (lf 81372987424776) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315726437) (lf 8707800042780114944038) (lf 7315726437) (lf 7315726437))) (node (node (lf 3556941829) (lf 10939924496) (lf 3556941829) (lf 3556941829)) (node (lf 9002857885867424645268) (lf 10603839518) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436465169) (lf 108861046964236) (lf 5436465169) (lf 5436465169)) (node (lf 15906676941) (lf 9002947964452679057476) (lf 15906676941) (lf 15906676941))) (node (node (lf 101715094462613) (lf 963877534855512118) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564843) (lf 1008900880974069804) (lf 1564843) (lf 1564843)) (node (lf 103366625961301253300994070) (lf 8707800032884510294036) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 140753864720572)))) (node (node (node (node (lf 1138823) (lf 17248821441) (lf 1138823) (lf 1138823)) (node (lf 1288063580368977934) (lf 13422362691) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4228309039) (lf 105564793733166) (lf 4228309039) (lf 4228309039)) (node (lf 9076798002144061472918) (lf 7674674279463350894614) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 79791760605869320014209028) (lf 3522861) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833158153) (lf 900799095546380304) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035937878814244998) (lf 963875879145553984) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15101321375) (lf 127557845188696) (lf 15101321375) (lf 15101321375))) (node (node (lf 87420906365063) (lf 3490139) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071952929991475342) (lf 92369580261406) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344237589254090412032012) (lf 7969732104954111623176) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449944167) (lf 134153572876356) (lf 7449944167) (lf 7449944167))) (node (node (lf 30238650343447) (lf 783715955963707422) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322663) (lf 7822320299542938452008) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728595) (lf 108861181181966) (lf 1728595) (lf 1728595)) (lf 1657395038999380072))) (node (node (node (lf 2483200005) (lf 3293449) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 14228676692) (lf 1400995) (lf 1400995)) (node (lf 11806492703664705601592) (lf 8264961099116549947444) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123709622509781) (lf 1359910) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044936279962468516) (lf 8264898033328603856920) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120437257) (lf 117661166649416) (lf 44535120437257) (lf 44535120437257)) (node (lf 141302345474257) (lf 118758262374436) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1224988445433233416) (lf 3457393) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339638579221) (lf 6715425577628246376478) (lf 31339638579221) (lf 31339638579221)) (node (lf 121509793800333) (lf 135249057988616) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781959) (lf 135254426697816) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615985488019) (lf 810742494416699427) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638497305) (lf 7084333445201925619756) (lf 31339638497305) (lf 31339638497305)) (node (lf 102762089264516544363790356) (lf 82473304375316) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443662549))) (node (node (node (lf 1543577607) (lf 3424537) (lf 1543577607) (lf 1543577607)) (node (lf 125906229436549) (lf 7822104113566684741648) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663171) (lf 116560312827956) (lf 1663171) (lf 1663171)) (node (lf 761931) (lf 1998964) (lf 761931) (lf 761931))) (node (node (lf 3020005387) (lf 3293511) (lf 3020005387) (lf 3020005387)) (node (lf 59926403915789) (lf 98966247473176) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 14362001486) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925351) (lf 127554489745446) (lf 1925351) (lf 1925351))) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447589) (lf 8265006123018195828766) (lf 103916265447589) (lf 103916265447589)) (node (lf 100949364644900102929432590) (lf 8707800026287440527368) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 9076734934150581715000) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759301641) (lf 11678277678) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845361676440) (lf 864785691690139692) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9003002018649834406084) (lf 101165002326036) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577781943))) (node (node (node (lf 13355901063) (lf 3260709) (lf 13355901063) (lf 13355901063)) (node (lf 127005875314855) (lf 7084324422609508073488) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 1008906378532208694) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 761933) (lf 134153572876356) (lf 761933) (lf 761933))) (node (node (lf 7527046280383705464964) (lf 3178833) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 8265060162915189489688) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7969930299079227113608) (lf 82472499068936) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693605) (lf 9445669805729839185958) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516071190675) (lf 878288798956634136) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 117658348077086) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750395921) (lf 91268860657676) (lf 53331750395921) (lf 53331750395921)) (node (lf 1067481769849749676) (lf 9002947965552190685254) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715094446217) (lf 918839888039215168) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575925) (lf 117659287601196) (lf 4362575925) (lf 4362575925)) (node (lf 119311441748119) (lf 1228822) (lf 119311441748119) (lf 119311441748119)) (lf 17249001695)))) (node (node (node (node (lf 1204363) (lf 3227907) (lf 1204363) (lf 1204363)) (node (lf 105014031999119) (lf 954875284275494988) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575599) (lf 8265060175009817395246) (lf 12953575599) (lf 12953575599)) (node (lf 48934106603593) (lf 9076734915458884042774) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 92919001325703) (lf 3506479) (lf 92919001325703) (lf 92919001325703)) (node (lf 10920940896786378440740) (lf 116557896908816) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535120453701) (lf 8265096213702441074752) (lf 44535120453701) (lf 44535120453701)) (node (lf 1843297) (lf 129757942218856) (lf 1843297) (lf 1843297))) (node (node (lf 96217938911367) (lf 3408225) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 7527046288075924013086) (lf 1466419) (lf 1466419)) (node (lf 114912724082885) (lf 7674593206973476683784) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927751) (lf 118760544075846) (lf 7449927751) (lf 7449927751))) (node (node (lf 47832447049751) (lf 900827138461597726) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 8265060171711282511912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916691) (lf 90169483231246) (lf 14295916691) (lf 14295916691)) (lf 1990771))) (node (node (node (lf 10000343173) (lf 3375377) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044227608610) (lf 15033172003) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115624304824) (lf 7822284277342989189172) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709622509721) (lf 114360350015526) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 7379454317793297612932) (lf 3473729) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044936279962452104) (lf 7895981166252251250712) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333810761) (lf 1008918473160114252) (lf 57730333810761) (lf 57730333810761)) (node (lf 1153045214564942040) (lf 140748495257636) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1225023080250834952) (lf 3195253) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64325255864357) (lf 8264952079822667284510) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707800064226900869260) (lf 7674674271766769500168) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908841) (lf 130857722298476) (lf 1908841) (lf 1908841))) (node (node (lf 118208171532423) (lf 864785697394393132) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107974313) (lf 7084360466799689891884) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311307530389) (lf 107762072190996) (lf 119311307530389) (lf 119311307530389)) (lf 16443547829))) (node (node (node (lf 2617368583) (lf 3473693) (lf 2617368583) (lf 2617368583)) (node (lf 8412526037914533249156) (lf 6346391609265000529936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926090784102505085681668) (lf 7527136373262611120182) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1810643) (lf 108863999754296) (lf 1810643) (lf 1810643))) (node (node (lf 42334217707533) (lf 3457353) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068532865973856059404) (lf 8264961083723387158552) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147913) (lf 123159664394326) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990891) (lf 140748629475366) (lf 1990891) (lf 1990891))) (node (node (lf 12013723795) (lf 878296495001272336) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 109961766567966) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412365) (lf 8707836055084459556872) (lf 53331750412365) (lf 53331750412365)) (node (lf 1071986469458493610) (lf 7674737355146901635140) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 48929945329673) (lf 918841538447507508) (lf 48929945329673) (lf 48929945329673)) (node (lf 516147) (lf 105564659515436) (lf 516147) (lf 516147)) (node (lf 9003002017000365523092) (lf 118757188632596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17248985325))) (node (node (node (lf 40133852209159) (lf 3211559) (lf 40133852209159) (lf 40133852209159)) (node (lf 6715398561535624495238) (lf 6715425569931664982032) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670172895966150788) (lf 8265105215404137693238) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832804045) (lf 118760544075846) (lf 14832804045) (lf 14832804045))) (node (node (lf 1171471) (lf 3539285) (lf 1171471) (lf 1171471)) (node (lf 11142112669538808283150) (lf 10201186328) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262142083443753096) (lf 91268592222216) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906709733) (lf 107764488110136) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108257235077) (lf 878301993096364056) (lf 117108257235077) (lf 117108257235077)) (node (lf 93694038668630720082395158) (lf 8264916056523206393896) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5436416017) (lf 114358605185036) (lf 5436416017) (lf 5436416017)) (node (lf 16040911023) (lf 9002983994349209714758) (lf 16040911023) (lf 16040911023))) (node (node (lf 828746454143238280) (lf 1008913531800387648) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499765) (lf 8264952088618760306734) (lf 499765) (lf 499765)) (node (lf 119311441649815) (lf 118757322850326) (lf 119311441649815) (lf 119311441649815)) (lf 16577847519))))) (node (node (node (node (node (lf 155653) (lf 140753462083774) (lf 155653) (lf 155653)) (node (lf 972878684850651272) (lf 918844288233209928) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058221) (lf 7896026214343152943150) (lf 12685058221) (lf 12685058221)) (node (lf 135804653068487) (lf 7305649325995941199894) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 40134926016521) (lf 3424553) (lf 40134926016521) (lf 40134926016521)) (node (lf 1384489) (lf 98965710602256) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 109964048269376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6510338127) (lf 140750776959046) (lf 6510338127) (lf 6510338127))) (node (node (lf 43432789794827) (lf 3211609) (lf 43432789794827) (lf 43432789794827)) (node (lf 96218744414351) (lf 123155503644696) (lf 96218744414351) (lf 96218744414351)) (node (lf 1053954476615417994) (lf 114358336749576) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676933) (lf 129754720993336) (lf 15906676933) (lf 15906676933))) (node (node (lf 954862087250813074) (lf 107212584894488) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015777091735) (lf 98967321215016) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085556881) (lf 7969885229540465754124) (lf 123709085556881) (lf 123709085556881)) (node (lf 8657952873) (lf 8781713142954398154832) (lf 8657952873) (lf 8657952873)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 122058542669966) (lf 117653516173379) (lf 122058542669966) (lf 122058542669966)) (node (lf 1564855) (lf 7896161322331974303790) (lf 1564855) (lf 1564855)) (node (lf 53332287332425) (lf 1343524) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 110510650499205) (lf 3424567) (lf 110510650499205) (lf 110510650499205)) (node (lf 128105521160359) (lf 7084261376612771282968) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874311) (lf 918844280381472840) (lf 57729796874311) (lf 57729796874311)) (node (lf 12987084341976450662480) (lf 140753998184566) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 783713206245908614) (lf 3539297) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16308936883) (lf 94568603549726) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871693) (lf 108860778528776) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040927463) (lf 127557308317776) (lf 16040927463) (lf 16040927463))) (node (node (lf 118207768879251) (lf 107212987547678) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 8265096200508301541416) (lf 35737953558581) (lf 35737953558581)) (node (lf 1744981) (lf 129751902421006) (lf 1744981) (lf 1744981)) (lf 16577880275))) (node (node (node (lf 13221601413) (lf 3522833) (lf 13221601413) (lf 13221601413)) (node (lf 95119098552453) (lf 6198790635077291409424) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441906360) (lf 918833285265195060) (lf 140750441906360) (lf 140750441906360)) (node (lf 123709622395033) (lf 1605700) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 9597722763) (lf 3195205) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 8264925054926368129048) (lf 11611234443) (lf 11611234443)) (node (lf 99135164195684672269221896) (lf 8265105227498765598796) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 843843) (lf 8707836070477622345764) (lf 843843) (lf 843843))) (node (node (lf 936828446616682632) (lf 3277175) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593337364) (lf 7896026205547059920926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523106831) (lf 8560172030501967134728) (lf 44535523106831) (lf 44535523106831)) (node (lf 128108541542600) (lf 7674737348549831868472) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7896026202252887867526) (lf 11544059948) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288703145) (lf 7527091331768779194412) (lf 106115288703145) (lf 106115288703145)) (node (lf 121510599237781) (lf 129752305074196) (lf 121510599237781) (lf 121510599237781)) (lf 1684411689229664310))) (node (node (node (lf 10134560903) (lf 3440927) (lf 10134560903) (lf 10134560903)) (node (lf 88859811084653856798556166) (lf 86871082516496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840344261) (lf 105565330604086) (lf 125907840344261) (lf 125907840344261)) (node (lf 122060556353738) (lf 135252279214136) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 112711552835723) (lf 3490125) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915460010125) (lf 7896071238244798824472) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502109321) (lf 78074452492296) (lf 119310502109321) (lf 119310502109321)) (node (lf 1597603) (lf 8781541983078813581350) (lf 1597603) (lf 1597603))) (node (node (lf 5704425491) (lf 79170072240144) (lf 5704425491) (lf 5704425491)) (node (lf 9002857885867424759956) (lf 112160789856286) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535523123217) (lf 82472767504396) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906726093) (lf 8560226106682844512324) (lf 15906726093) (lf 15906726093))) (node (node (lf 10330573028832560988180) (lf 864791188308672547) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548467) (lf 112161729380396) (lf 1548467) (lf 1548467)) (node (lf 65426915254295) (lf 8560117993903508357140) (lf 65426915254295) (lf 65426915254295)) (lf 16443613405)))) (node (node (node (node (lf 1204357) (lf 2105569) (lf 1204357) (lf 1204357)) (node (lf 156136825651212) (lf 954873077803057219) (lf 156136825651212) (lf 156136825651212)) (node (lf 4362592311) (lf 864786791201767470) (lf 4362592311) (lf 4362592311)) (node (lf 8191327264458147414166) (lf 114359276273686) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 79791760605864921497911300) (lf 3440941) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 864770298527350800) (lf 31338833174537) (lf 31338833174537)) (node (lf 127008023044231) (lf 8265060184905422045248) (lf 127008023044231) (lf 127008023044231)) (node (lf 6375989279) (lf 130855843250256) (lf 6375989279) (lf 6375989279))) (node (node (lf 81605370723237347941498886) (lf 3359067) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403384938639) (lf 7822176178857304195102) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 135249057988616) (lf 44535388872717) (lf 44535388872717)) (node (lf 15369543845) (lf 118760409858116) (lf 15369543845) (lf 15369543845))) (node (node (lf 1237015) (lf 13087473688) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 7822284270745919422504) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159329734800) (lf 1163278) (lf 123159329734800) (lf 123159329734800)) (node (lf 7315726417) (lf 8781713147352444665944) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 4630585349) (lf 4630585349)) (node (lf 352291) (lf 639043) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 123156980039726) (lf 1581121) (lf 1581121)) (node (lf 12691760790363645214744) (lf 114360215797796) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 92919001391241) (lf 3391803) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447385737) (lf 6346436649659320827928) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 1008916274136858696) (lf 57729259986953) (lf 57729259986953)) (node (lf 141302345490641) (lf 8707610890496253411364) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 44531361898509) (lf 3309929) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929043885775664726162) (lf 7895990176750040891422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510062301325) (lf 129751499767816) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577847527) (lf 135253889826896) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615582834823) (lf 13087522846) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772715033) (lf 123156577386536) (lf 31339772715033) (lf 31339772715033)) (node (lf 64327403610133) (lf 8707800029585975410702) (lf 64327403610133) (lf 64327403610133)) (lf 2007157))) (node (node (node (lf 7231862348606289805445) (lf 3162391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 6715299469142098378768) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 1008905279020580916) (lf 680003) (lf 680003)) (node (lf 1008925627905540248) (lf 1900648) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 13624270987) (lf 3162439) (lf 13624270987) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 810731501045317656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 1008922871206674510) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990885) (lf 108862791794726) (lf 1990885) (lf 1990885))) (node (node (lf 114358941221000) (lf 3187075) (lf 114358941221000) (lf 114358941221000)) (node (lf 134702591025331) (lf 864777995108745246) (lf 134702591025331) (lf 134702591025331)) (node (lf 100948774286038799349235726) (lf 8560181037701221892104) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925227) (lf 8707800052675719594040) (lf 1925227) (lf 1925227))) (node (node (lf 13745439023113) (lf 107214061289518) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845495992488) (lf 8264961094718503436332) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 134705007206597) (lf 8560027921910960783380) (lf 134705007206597) (lf 134705007206597)) (lf 16577880247))) (node (node (node (lf 11208351879) (lf 3178789) (lf 11208351879) (lf 11208351879)) (node (lf 96218610196615) (lf 7822176171160722800656) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377247941) (lf 8265060179407863906358) (lf 125908377247941) (lf 125908377247941)) (node (lf 794717) (lf 118760409858116) (lf 794717) (lf 794717))) (node (node (lf 112711552835717) (lf 3457359) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674276) (lf 109961363914776) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035209) (lf 8707529810309797806088) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852597349) (lf 8781587019075087368230) (lf 7852597349) (lf 7852597349))) (node (node (lf 5704425477) (lf 9664225296) (lf 5704425477) (lf 5704425477)) (node (lf 1499191) (lf 8265096195010743402526) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 114358605185036) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676909) (lf 8560262135479863541828) (lf 15906676909) (lf 15906676909))) (node (node (lf 101715094462601) (lf 1008913531129298998) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466539) (lf 11543363628) (lf 1466539) (lf 1466539)) (node (lf 103367511432038939215151126) (lf 9445669795834234535956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140753327849660)))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1204359) (lf 1204359)) (node (lf 1288081172555022350) (lf 13423370312) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4228309023) (lf 8265042160611307880494) (lf 4228309023) (lf 4228309023)) (node (lf 9076798001593970114710) (lf 7969885235038023893014) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 84122371432583) (lf 3359023) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999397) (lf 109960827043856) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486466154191170060422) (lf 1008911876090347584) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1827031) (lf 129756868477016) (lf 1827031) (lf 1827031))) (node (node (lf 96216999387271) (lf 3539291) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664260750) (lf 6420241643651337650206) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827885064449117683724) (lf 8707601867903835865096) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047274567) (lf 135253084520516) (lf 7047274567) (lf 7047274567))) (node (node (lf 47830836387863) (lf 810737553727979550) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 7896107275837910876200) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839167571) (lf 114358739402766) (lf 5839167571) (lf 5839167571)) (lf 1657395038999380048))) (node (node (node (lf 4630683653) (lf 3162383) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 14362632278) (lf 1466531) (lf 1466531)) (node (lf 1441222253865320508) (lf 100067638165556) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 119311441764553) (lf 101166210285606) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 6198790635083801870468) (lf 3375425) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044928033423917192) (lf 92369177608216) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745221) (lf 123158724870216) (lf 57730333745221) (lf 57730333745221)) (node (lf 141302345441489) (lf 127554355527716) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10035389073414974177288) (lf 3482023) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 29140480991253) (lf 7084360459103108497438) (lf 29140480991253) (lf 29140480991253)) (node (lf 130305886822541) (lf 140746616209416) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781927) (lf 129757942218856) (lf 16577781927) (lf 16577781927))) (node (node (lf 118208171532435) (lf 810742501865848876) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953443865) (lf 7822203208151649861676) (lf 35737953443865) (lf 35737953443865)) (node (lf 102762974726248130400632852) (lf 82473304375316) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443662517))) (node (node (node (lf 2617319431) (lf 3375389) (lf 2617319431) (lf 2617319431)) (node (lf 6641602578041397330052) (lf 7895891089861657165840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 8265105214304626065460) (lf 1728707) (lf 1728707)) (node (lf 778315) (lf 2015350) (lf 778315) (lf 778315))) (node (node (lf 1140957189) (lf 3342663) (lf 1140957189) (lf 1140957189)) (node (lf 11068316684945203691532) (lf 7084369463003828371480) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614601) (lf 15033172046) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990887) (lf 129753513033766) (lf 1990887) (lf 1990887))) (node (node (lf 10134659219) (lf 734173610343907344) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 105563719991326) (lf 103916265447573) (lf 103916265447573)) (node (lf 100949364644899552838074382) (lf 8781587002582412951560) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726059) (lf 8707908139066776682552) (lf 15906726059) (lf 15906726059))) (node (node (lf 48929945346057) (lf 13087653934) (lf 48929945346057) (lf 48929945346057)) (node (lf 516157) (lf 7822284272944942678060) (lf 516157) (lf 516157)) (node (lf 8117540287063797563540) (lf 107762072190996) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577650871))) (node (node (node (lf 13356032135) (lf 3309861) (lf 13356032135) (lf 13356032135)) (node (lf 100617059360903) (lf 94567664025616) (lf 100617059360903) (lf 100617059360903)) (node (lf 7822338331541218279556) (lf 12214452278) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305045) (lf 135253084520516) (lf 15101305045) (lf 15101305045))) (node (node (lf 918828891648401546) (lf 3244369) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1062952877763625100) (lf 112160387203096) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560226109437932765320) (lf 7305586267904576503816) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564549) (lf 8560262118987189125158) (lf 7852564549) (lf 7852564549))) (node (node (lf 117108257235091) (lf 774708756306296856) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508503) (lf 123155906297886) (lf 65424767508503) (lf 65424767508503)) (node (lf 5436448785) (lf 101164465455116) (lf 5436448785) (lf 5436448785)) (node (lf 1957999) (lf 8560262136579375169606) (lf 1957999) (lf 1957999))) (node (node (lf 119307280490633) (lf 918841539252813888) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575917) (lf 123156845821996) (lf 4362575917) (lf 4362575917)) (node (lf 122610110881991) (lf 101165136543766) (lf 122610110881991) (lf 122610110881991)) (lf 17249001663)))) (node (node (node (node (lf 1335435) (lf 3260675) (lf 1335435) (lf 1335435)) (node (lf 122606218043535) (lf 13690830915) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575583) (lf 112161863598126) (lf 12953575583) (lf 12953575583)) (node (lf 48934106603545) (lf 9445669796933746163734) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 110511187370119) (lf 3522863) (lf 110511187370119) (lf 110511187370119)) (node (lf 10920940896786378424328) (lf 117657408552976) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 48933166964805) (lf 116561118134336) (lf 48933166964805) (lf 48933166964805)) (node (lf 106390194929471084095537232) (lf 140753058660456) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 6420178585566483398790) (lf 3440993) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 774706002561171486) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323595) (lf 7969741112153366380552) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449927719) (lf 127556637229126) (lf 7449927719) (lf 7449927719))) (node (node (lf 84023517438318590189256710) (lf 918823944785068062) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076626847213796245654) (lf 112161460944936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309215443) (lf 101164599672846) (lf 16309215443) (lf 16309215443)) (lf 7986913395))) (node (node (node (lf 11074084997) (lf 3408145) (lf 11074084997) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 15033720928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 7896071253637961613364) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 119311441666201) (lf 118758396592166) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 7379454317793767399558) (lf 3506497) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1400875) (lf 8264916047727113371672) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 13690847308) (lf 48933703852041) (lf 48933703852041)) (node (lf 1153045214564942032) (lf 7305739405685070168100) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 114908697059469) (lf 3277173) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538661720085) (lf 98966650126366) (lf 33538661720085) (lf 33538661720085)) (node (lf 8707854109071898132620) (lf 8560117987306438590472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7047028777) (lf 134156257230956) (lf 7047028777) (lf 7047028777))) (node (node (lf 118209782210711) (lf 878307491996762156) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107974297) (lf 7527082324569524437036) (lf 101717107974297) (lf 101717107974297)) (node (lf 134704470319301) (lf 108861583835156) (lf 134704470319301) (lf 134704470319301)) (lf 16443416757))) (node (node (node (lf 2617434119) (lf 3490077) (lf 2617434119) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 6715326490739862650896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 864791189248278582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810635) (lf 114361557975096) (lf 1810635) (lf 1810635))) (node (node (lf 3020005381) (lf 3375437) (lf 3020005381) (lf 3020005381)) (node (lf 11068532865973856010252) (lf 100065759117336) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119311039013061) (lf 76974940848136) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925315) (lf 7674674288259443916838) (lf 1925315) (lf 1925315))) (node (node (lf 14161207443) (lf 819744752043212816) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 918821190637289502) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436465229) (lf 8707908112678497615880) (lf 5436465229) (lf 5436465229)) (node (lf 1941613) (lf 7969885260326791331908) (lf 1941613) (lf 1941613))) (node (node (lf 48932092846101) (lf 1008905279020367907) (lf 48932092846101) (lf 48932092846101)) (node (lf 516139) (lf 109962706092076) (lf 516139) (lf 516139)) (node (lf 9003002018649834291348) (lf 127553281785876) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17248985309))) (node (node (node (lf 40134925950983) (lf 3227943) (lf 40134925950983) (lf 40134925950983)) (node (lf 8486322024707362447522) (lf 7084360451406527102992) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 117659958689846) (lf 1630279) (lf 1630279)) (node (lf 1810645) (lf 127556637229126) (lf 1810645) (lf 1810645))) (node (node (lf 25840603766799) (lf 3359063) (lf 25840603766799) (lf 25840603766799)) (node (lf 11142328850567594852390) (lf 8265096191712208519192) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1663051) (lf 1114120) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 108863999754296) (lf 16443580645) (lf 16443580645))) (node (node (lf 117110136316053) (lf 864780748853870616) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855654) (lf 94569274638376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510223377) (lf 127552744914956) (lf 6510223377) (lf 6510223377)) (node (lf 131407344877742) (lf 9003056051943247773766) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 972861642219094152) (lf 12885426211) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499757) (lf 98967723868206) (lf 499757) (lf 499757)) (node (lf 135804250415255) (lf 127553416003606) (lf 135804250415255) (lf 135804250415255)) (lf 16577847487))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 135255903944894) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 156134677839884) (lf 109956397858851) (lf 156134677839884) (lf 156134677839884)) (node (lf 1548469) (lf 8264961095818015064110) (lf 1548469) (lf 1548469)) (node (lf 122609976533143) (lf 7305658333195195957270) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 40134926082057) (lf 3457321) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174565) (lf 7084369458605781860368) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023060679) (lf 918839882334961728) (lf 127008023060679) (lf 127008023060679)) (node (lf 6510338079) (lf 118761215164496) (lf 6510338079) (lf 6510338079))) (node (node (lf 43432789794823) (lf 3277145) (lf 43432789794823) (lf 43432789794823)) (node (lf 131403384971431) (lf 6420223629252828135454) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 118756383326216) (lf 1679437) (lf 1679437)) (node (lf 15906676901) (lf 130854232637496) (lf 15906676901) (lf 15906676901))) (node (node (lf 7822230218758660702340) (lf 963877532842246168) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 7084369471799921393704) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085524113) (lf 8707836057283482812428) (lf 123709085524113) (lf 123709085524113)) (node (lf 7449944145) (lf 9003074071839315427408) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 999903581552427150) (lf 117660831105102) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819226783) (lf 8265096203806836424750) (lf 12819226783) (lf 12819226783)) (node (lf 53332287332377) (lf 101166076067876) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 92919001325701) (lf 3211577) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402121) (lf 711652309242986520) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453641) (lf 112163608428616) (lf 44535120453641) (lf 44535120453641)) (node (lf 12987084341976316444752) (lf 91270471270436) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 783713206178758790) (lf 3342691) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282388627) (lf 6715398556030482104350) (lf 12282388627) (lf 12282388627)) (node (lf 121510062301381) (lf 114358336749576) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577798375) (lf 129756331606096) (lf 16577798375) (lf 16577798375))) (node (node (lf 87421443301511) (lf 1008895937332641822) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813337) (lf 116559507521576) (lf 31339772813337) (lf 31339772813337)) (node (lf 46734814781461) (lf 135249460641806) (lf 46734814781461) (lf 46734814781461)) (lf 16577880243))) (node (node (node (lf 11074183301) (lf 3178773) (lf 11074183301) (lf 11074183301)) (node (lf 125905692598437) (lf 6346364587667236257808) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 7822338320538517733428) (lf 565315) (lf 565315)) (node (lf 1008925627905638600) (lf 1622086) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 11476770955) (lf 3227973) (lf 11476770955) (lf 11476770955)) (node (lf 15772000427) (lf 95667712540696) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485877768) (lf 117661435084876) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 106994141370981130044981282) (lf 8707908128071660404772) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 936828446616682632) (lf 3309943) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593222676) (lf 8264961087021922041886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 61028331806735) (lf 8707745983091911983112) (lf 61028331806735) (lf 61028331806735)) (node (lf 128108541542568) (lf 8560181064089500958776) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7896026205551489900678) (lf 13087637548) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288703129) (lf 819749695416352812) (lf 106115288703129) (lf 106115288703129)) (node (lf 134704738771141) (lf 134150351650836) (lf 134704738771141) (lf 134704738771141)) (lf 13798700558169410289718))) (node (node (node (lf 11208302727) (lf 3473695) (lf 11208302727) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 6715371526736136437776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713432342661) (lf 109963377180726) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810525) (lf 140749837434936) (lf 1810525) (lf 1810525))) (node (node (lf 95117487743109) (lf 3539277) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884133) (lf 8265006119719660945432) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 8707502788712033533960) (lf 128106595131529) (lf 128106595131529)) (node (lf 8929278100447367282850) (lf 7969930279830390702118) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3556974613) (lf 954870333050617872) (lf 3556974613) (lf 3556974613)) (node (lf 9002839869819446395028) (lf 963857187447881758) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223439) (lf 1146892) (lf 6510223439) (lf 6510223439)) (node (lf 15906726061) (lf 8707800059272789360708) (lf 15906726061) (lf 15906726061))) (node (node (lf 10330573028832560988168) (lf 864791194952532022) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548459) (lf 954857684640317484) (lf 1548459) (lf 1548459)) (node (lf 47834326425623) (lf 7674737328758622568468) (lf 47834326425623) (lf 47834326425623)) (lf 140753864851676)))) (node (node (node (node (lf 1335429) (lf 2105537) (lf 1335429) (lf 1335429)) (node (lf 1279072875734794252) (lf 954873085252239432) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4362592303) (lf 7822284274044454305838) (lf 4362592303) (lf 4362592303)) (node (lf 9076798002144061571222) (lf 118757322850326) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 79791760605869319544422404) (lf 3457325) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 7822284257551779889168) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575462789314) (lf 112163071557696) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15101321431) (lf 134154378182736) (lf 15101321431) (lf 15101321431))) (node (node (lf 87420906365067) (lf 3391835) (lf 87420906365067) (lf 87420906365067)) (node (lf 855780147877691534) (lf 7895963155152276619294) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59929625468997) (lf 140746616209416) (lf 59929625468997) (lf 59929625468997)) (node (lf 9003074085041038983332) (lf 127556503011396) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 17044108140563) (lf 774708756708950046) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968418983) (lf 8265006128515753967656) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159329702032) (lf 101164599672846) (lf 123159329702032) (lf 123159329702032)) (node (lf 8657936465) (lf 9003074076237361938520) (lf 8657936465) (lf 8657936465)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 1597518) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 7527091336166825705524) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12691792317210438467608) (lf 118758262374436) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 110511187435657) (lf 3473723) (lf 110511187435657) (lf 110511187435657)) (node (lf 128105521160329) (lf 7084306412609045069848) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852101) (lf 13422411848) (lf 48933703852101) (lf 48933703852101)) (node (lf 123709890961617) (lf 101166076067876) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 44531361898505) (lf 3244397) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482805) (lf 8264925058224903012382) (lf 1482805) (lf 1482805)) (node (lf 130306155323533) (lf 130851011411976) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911047) (lf 140751448047696) (lf 16040911047) (lf 16040911047))) (node (node (lf 118207768879239) (lf 1008898681950502947) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542185) (lf 6641611587432091074604) (lf 35737953542185) (lf 35737953542185)) (node (lf 64327135043605) (lf 8781587005880947834894) (lf 64327135043605) (lf 64327135043605)) (lf 1675403390463279188))) (node (node (node (lf 1105927) (lf 3277079) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 7526956208386795044880) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 12080234548) (lf 1614019) (lf 1614019)) (node (lf 1008925627771322520) (lf 1933420) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 909820592747806859) (lf 3211591) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1417261) (lf 7896017195049270280216) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 14227767374) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876163) (lf 114360350015526) (lf 1876163) (lf 1876163))) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 7822284265248361283614) (lf 99517816152213) (lf 99517816152213)) (node (lf 100949364581849158054887438) (lf 7969930263337716285448) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449976939) (lf 8781587028970692018232) (lf 7449976939) (lf 7449976939))) (node (node (lf 31337759301653) (lf 1008901984982138926) (lf 31337759301653) (lf 31337759301653)) (node (lf 864792845495992472) (lf 100067101294636) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 121510330671253) (lf 91269397528596) (lf 121510330671253) (lf 121510330671253)) (lf 135805995245751))) (node (node (node (lf 13355835527) (lf 3195173) (lf 13355835527) (lf 13355835527)) (node (lf 127005338443943) (lf 92368640737296) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747289221) (lf 112162400469046) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241820749) (lf 127556503011396) (lf 6241820749) (lf 6241820749))) (node (node (lf 774698310208405636) (lf 3490127) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 918817892102406168) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906121) (lf 82472499068936) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047258181) (lf 9002947947960004640806) (lf 7047258181) (lf 7047258181))) (node (node (lf 5704687637) (lf 13087408144) (lf 5704687637) (lf 5704687637)) (node (lf 31339772796967) (lf 116558836432926) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436448841) (lf 129751768203276) (lf 5436448841) (lf 5436448841)) (node (lf 130307497500845) (lf 7969930297422576746566) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 119307280507017) (lf 12214362166) (lf 119307280507017) (lf 119307280507017)) (node (lf 104466222563498) (lf 8265096202707324796972) (lf 104466222563498) (lf 104466222563498)) (node (lf 119311441748167) (lf 8707836061681529323540) (lf 119311441748167) (lf 119311441748167)) (lf 134156258083004)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 1288081174635470870) (lf 112155421147171) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4228243487) (lf 109962840309806) (lf 4228243487) (lf 4228243487)) (node (lf 1777753) (lf 8560181045397803286550) (lf 1777753) (lf 1777753))) (node (node (lf 92918464454791) (lf 3408175) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112224777) (lf 112159850332176) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575395639430) (lf 12885540928) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 14967038111) (lf 130856380121176) (lf 14967038111) (lf 14967038111))) (node (node (lf 96217938927759) (lf 3318163) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176664227982) (lf 6641602572536254922782) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114947084) (lf 91268592222216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047274535) (lf 140750642741316) (lf 7047274535) (lf 7047274535))) (node (node (lf 47832447000599) (lf 819744752982736926) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 8265042157312772997160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430150867) (lf 118756785979406) (lf 14430150867) (lf 14430150867)) (lf 1657395038999347280))) (node (node (node (lf 4630814725) (lf 3211535) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 14362001475) (lf 1351717) (lf 1351717)) (node (lf 1441222253865320504) (lf 7527136372163099492404) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 119311441764505) (lf 107763280150566) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 7379382255801213173892) (lf 3408193) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 6641602569237720039448) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166948361) (lf 954875276826361932) (lf 48933166948361) (lf 48933166948361)) (node (lf 9445746397716005191888) (lf 129753378816036) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1225023080250851340) (lf 3506545) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64324987412517) (lf 7527082316872943042590) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132676) (lf 7231952413996934955016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15503777959) (lf 130857453863016) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782145171) (lf 878300894926897196) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511025036863824265240) (lf 8264925065921484406828) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311307530437) (lf 1212436) (lf 119311307530437) (lf 119311307530437)) (lf 134706483601589))) (node (node (node (lf 4764803079) (lf 3391773) (lf 4764803079) (lf 4764803079)) (node (lf 8412526040113757855906) (lf 83572547584016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 117659824472116) (lf 1613893) (lf 1613893)) (node (lf 1558297154291384394) (lf 2097280) (lf 1558297154291384394) (lf 1558297154291384394))) (node (node (lf 3020038157) (lf 3375433) (lf 3020038157) (lf 3020038157)) (node (lf 11068532865973856059428) (lf 819738700300075032) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668906183) (lf 117661971955796) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892547) (lf 130853024677926) (lf 1892547) (lf 1892547))) (node (node (lf 12013707411) (lf 711647910458277904) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 7527172388865490616350) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 9445669789237164769288) (lf 1712209) (lf 1712209)) (node (lf 16040943819) (lf 8781695115361749106744) (lf 16040943819) (lf 16040943819))) (node (node (lf 48932092846103) (lf 864790095440904244) (lf 48932092846103) (lf 48932092846103)) (node (lf 499763) (lf 7896071249239915102252) (lf 499763) (lf 499763)) (node (lf 9003002018649834406036) (lf 108861583835156) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 135805189939383))) (node (node (node (lf 1122313) (lf 3326245) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 7084333429808762830864) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 8265096208204882935862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101305037) (lf 140750642741316) (lf 15101305037) (lf 15101305037))) (node (node (lf 918828891447050372) (lf 3391829) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1433647) (lf 963853888912998424) (lf 1433647) (lf 1433647)) (node (lf 8560262138234951729288) (lf 8707538817509052563464) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564517) (lf 8707836071577133973542) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136283283) (lf 878296495538143256) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 6420241649148895789096) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510223433) (lf 107761535320076) (lf 6510223433) (lf 6510223433)) (node (lf 7449731119) (lf 8707836089169320017990) (lf 7449731119) (lf 7449731119))) (node (node (lf 119309428007061) (lf 963875879145439267) (lf 119309428007061) (lf 119309428007061)) (node (lf 532541) (lf 6715425586424339398702) (lf 532541) (lf 532541)) (node (lf 122610110881943) (lf 108861718052886) (lf 122610110881943) (lf 122610110881943)) (lf 17248936159)))) (node (node (node (node (lf 1597579) (lf 3293443) (lf 1597579) (lf 1597579)) (node (lf 104464276177038) (lf 13691805772) (lf 104464276177038) (lf 104464276177038)) (node (lf 1581247) (lf 954858784151945262) (lf 1581247) (lf 1581247)) (node (lf 53332287348809) (lf 8707836062781040951318) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 110512261111943) (lf 3391797) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716168335525) (lf 123154966773776) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 8265105220901695832128) (lf 57729259987013) (lf 57729259987013)) (node (lf 12986944728738600517712) (lf 135255768875116) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 711647915559436422) (lf 3473761) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7717953587) (lf 7822194193255813709854) (lf 7717953587) (lf 7717953587)) (node (lf 114912724082829) (lf 8707610875103090622472) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798663) (lf 129755660517446) (lf 7986798663) (lf 7986798663))) (node (node (lf 84023517546404981246148614) (lf 918821190502998046) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 1008898681950814248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134419) (lf 107761669537806) (lf 14430134419) (lf 14430134419)) (lf 16577896691))) (node (node (node (lf 13221568645) (lf 3440913) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 15033172035) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151800) (lf 8265006135112823734324) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709622493385) (lf 127554489745446) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 7379454317793767399556) (lf 3522881) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3154485291) (lf 94568200896536) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 7896161338824648720460) (lf 57729796874249) (lf 57729796874249)) (node (lf 1153045214564909264) (lf 7969885242734605287460) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 114908697059465) (lf 3162487) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 7084369466302363254814) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854107422429315212) (lf 7305793433487435923464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282128667113555558440) (lf 7305793459875714990136) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6715326495144419672198) (lf 900814488306475052) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719529) (lf 8264952087519248678956) (lf 106115288719529) (lf 106115288719529)) (node (lf 117112149942421) (lf 114359142055956) (lf 117112149942421) (lf 117112149942421)) (lf 134705544077493))) (node (node (node (lf 4764917767) (lf 3522845) (lf 4764917767) (lf 4764917767)) (node (lf 1368103) (lf 7084261372214724771856) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 7822284278442500816950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827027) (lf 118759604551736) (lf 1827027) (lf 1827027))) (node (node (lf 5167751181) (lf 3391821) (lf 5167751181) (lf 5167751181)) (node (lf 95119232770189) (lf 7527136356769936703512) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 76974940848136) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925283) (lf 7674728331454972461094) (lf 1925283) (lf 1925283))) (node (node (lf 945853788350218387) (lf 864780748316999696) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702322458773) (lf 7822338308443889827870) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535523155985) (lf 8781713103371979554824) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315693613) (lf 8560181070686570725444) (lf 7315693613) (lf 7315693613))) (node (node (lf 48932092846089) (lf 1008905283517022260) (lf 48932092846089) (lf 48932092846089)) (node (lf 417835) (lf 918828887218683948) (lf 417835) (lf 417835)) (node (lf 1761367) (lf 7231952420594004721684) (lf 1761367) (lf 1761367)) (lf 17248985277))) (node (node (node (lf 40133852209157) (lf 3260711) (lf 40133852209157) (lf 40133852209157)) (node (lf 8486285992611741450374) (lf 7527082309176361648144) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834058006599) (lf 123157516910646) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810637) (lf 129755660517446) (lf 1810637) (lf 1810637))) (node (node (lf 43432789811215) (lf 3408215) (lf 43432789811215) (lf 43432789811215)) (node (lf 11142328842320922066958) (lf 116558433779736) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5302231115) (lf 101164197019656) (lf 5302231115) (lf 5302231115)) (node (lf 15638241477) (lf 114361557975096) (lf 15638241477) (lf 15638241477))) (node (node (lf 117110136283269) (lf 878307490654584856) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 7822203205952626606120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 101553310987325458780586000) (lf 130851279847436) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449976937) (lf 8560262142076933308496) (lf 7449976937) (lf 7449976937))) (node (node (lf 972878684850667668) (lf 12886237248) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559221) (lf 7084369475098456277038) (lf 12953559221) (lf 12953559221)) (node (lf 135804116164807) (lf 129752439291926) (lf 135804116164807) (lf 135804116164807)) (lf 140753999085790))))) (node (node (node (node (node (lf 1106053) (lf 2105473) (lf 1106053) (lf 1106053)) (node (lf 156136825323532) (lf 109956397858883) (lf 156136825323532) (lf 156136825323532)) (node (lf 1548461) (lf 100067235512366) (lf 1548461) (lf 1548461)) (node (lf 135804116066455) (lf 7674593214670058078230) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 79790579942186610048679940) (lf 3375405) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 100065222246416) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 7822338327135587500096) (lf 118210990497927) (lf 118210990497927)) (node (lf 6376054863) (lf 127557308317776) (lf 6376054863) (lf 6376054863))) (node (node (lf 43433863667727) (lf 3293529) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384971407) (lf 6715371534432717832222) (lf 131403384971407) (lf 131403384971407)) (node (lf 42336231399437) (lf 127552476479496) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547845) (lf 108864805060676) (lf 16443547845) (lf 16443547845))) (node (node (lf 954862087049461892) (lf 1008895936929988632) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669479) (lf 8264961092519480180776) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159329734856) (lf 82472901722126) (lf 123159329734856) (lf 123159329734856)) (node (lf 8657952849) (lf 9076870055333542608976) (lf 8657952849) (lf 8657952849)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 303139) (lf 123151745400899) (lf 303139) (lf 303139)) (node (lf 1564847) (lf 116559910174766) (lf 1564847) (lf 1564847)) (node (lf 53332287234073) (lf 107763145932836) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 110511187370117) (lf 3277113) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716168319113) (lf 8264852997332330070040) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745223) (lf 954873077803106376) (lf 57730333745223) (lf 57730333745223)) (node (lf 123710025179345) (lf 7305658340891777351716) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1187857) (lf 3178857) (lf 1187857) (lf 1187857)) (node (lf 16308953267) (lf 7084333437505344225310) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323589) (lf 118756383326216) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257863) (lf 130855843250256) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615985504407) (lf 10940039198) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558569) (lf 8265105207707556298792) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327403610181) (lf 7674674275065304383502) (lf 64327403610181) (lf 64327403610181)) (lf 16309182643))) (node (node (node (lf 13221666949) (lf 3195157) (lf 13221666949) (lf 13221666949)) (node (lf 99517145063557) (lf 6420151563962208682000) (lf 99517145063557) (lf 99517145063557)) (node (lf 581699) (lf 8265060178308352278580) (lf 581699) (lf 581699)) (node (lf 1008925627905638552) (lf 1704016) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 13624254603) (lf 3293509) (lf 13624254603) (lf 13624254603)) (node (lf 11745452171) (lf 6715425574329711493144) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 123158993305676) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892581) (lf 101166210285606) (lf 1892581) (lf 1892581))) (node (node (lf 114358941237388) (lf 3342711) (lf 114358941237388) (lf 114358941237388)) (node (lf 101716973740197) (lf 100066161770526) (lf 101716973740197) (lf 101716973740197)) (node (lf 61028197523471) (lf 7674737322161552801800) (lf 61028197523471) (lf 61028197523471)) (node (lf 128108541313192) (lf 7969930289725995352120) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7896026205551422750854) (lf 819750800632234030) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973658265) (lf 7822239236948668891180) (lf 101716973658265) (lf 101716973658265)) (node (lf 119311307415701) (lf 7231862348601457147924) (lf 119311307415701) (lf 119311307415701)) (lf 13798700558169410289718))) (node (node (node (lf 13355786375) (lf 3490079) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120685952352403462) (lf 7379454313390888255504) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 7822338321638029361206) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510321749) (lf 108864805060676) (lf 6510321749) (lf 6510321749))) (node (node (lf 112709673787525) (lf 3359055) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 105563317338136) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668971721) (lf 81372987424776) (lf 128107668971721) (lf 128107668971721)) (node (lf 1876069) (lf 8560226090190170095654) (lf 1876069) (lf 1876069))) (node (node (lf 5704458261) (lf 1008895936393117712) (lf 5704458261) (lf 5704458261)) (node (lf 9002857884217955877012) (lf 1008893184392675358) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750412305) (lf 101164465455116) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307900154029) (lf 8781587035567761784900) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 84122774184073) (lf 878307492667850806) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 963864884029276204) (lf 1564851) (lf 1564851)) (node (lf 65426780905495) (lf 7969885233938512265236) (lf 65426780905495) (lf 65426780905495)) (lf 140753864851644)))) (node (node (node (node (lf 1597573) (lf 17248821441) (lf 1597573) (lf 1597573)) (node (lf 1302559) (lf 963880277192015939) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 8265006131814288850990) (lf 4362592287) (lf 4362592287)) (node (lf 9076770979996205891734) (lf 129752439291926) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 79791760605869320014209030) (lf 3506477) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241161) (lf 105562780467216) (lf 57727112241161) (lf 57727112241161)) (node (lf 963880284776317062) (lf 954868679756595264) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1843423) (lf 140751448047696) (lf 1843423) (lf 1843423))) (node (node (lf 96216999387275) (lf 3473755) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176664260774) (lf 8264898036627138740254) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939109294114947140) (lf 90169080578056) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1892455) (lf 129755526299716) (lf 1892455) (lf 1892455))) (node (node (lf 30238247673875) (lf 878296495940796446) (lf 30238247673875) (lf 30238247673875)) (node (lf 135801968418967) (lf 105564391079976) (lf 135801968418967) (lf 135801968418967)) (node (lf 1008921229187940496) (lf 107761669537806) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8657903697))) (node (node (node (lf 2483134469) (lf 3260681) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 14227767363) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705601592) (lf 7822239241346715402292) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12691792317210304249880) (lf 127554355527716) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 110512261177481) (lf 3506491) (lf 110512261177481) (lf 110512261177481)) (node (lf 828755251310133384) (lf 7527028270378879615000) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874309) (lf 116561655005256) (lf 57729796874309) (lf 57729796874309)) (node (lf 141302345474265) (lf 108862657576996) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 44531361882121) (lf 3285391) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638579237) (lf 95668115193886) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306960629957) (lf 134149546344456) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911015) (lf 127557845188696) (lf 16040911015) (lf 16040911015))) (node (node (lf 118209782161559) (lf 11275624488) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953542169) (lf 6715398563727063498796) (lf 35737953542169) (lf 35737953542169)) (node (lf 102762974726248130400632900) (lf 8707836058382994440206) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13724904574675183108148))) (node (node (node (lf 1006706695) (lf 3326231) (lf 1006706695) (lf 1006706695)) (node (lf 125905692565637) (lf 684626313432203280) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 8265096207105371308084) (lf 1630403) (lf 1630403)) (node (lf 778333) (lf 1949806) (lf 778333) (lf 778333))) (node (node (lf 1155085) (lf 3260743) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 8264952076524132401176) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013063) (lf 1008923970718318670) (lf 119311039013063) (lf 119311039013063)) (node (lf 1876131) (lf 118758396592166) (lf 1876131) (lf 1876131))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573477) (lf 7896071241543333707806) (lf 134702322573477) (lf 134702322573477)) (node (lf 100949364644900102929465358) (lf 8560226073697495678984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960235) (lf 9002947957855609290808) (lf 16040960235) (lf 16040960235))) (node (node (lf 48929945346069) (lf 1008913530592428078) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845495894168) (lf 7527136367765052981292) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 134704470204565) (lf 7305658332095684329492) (lf 134704470204565) (lf 134704470204565)) (lf 16577781975))) (node (node (node (lf 11208417415) (lf 3227941) (lf 11208417415) (lf 11208417415)) (node (lf 100616656707719) (lf 6715389541134645952528) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377182341) (lf 963870381587415094) (lf 125908377182341) (lf 125908377182341)) (node (lf 761941) (lf 129755526299716) (lf 761941) (lf 761941))) (node (node (lf 918813498284261508) (lf 3539279) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062952877763674252) (lf 7896125281440327368728) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262142083443769540) (lf 6124994647185017716744) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258149) (lf 9076734924254977064998) (lf 7047258149) (lf 7047258149))) (node (node (lf 83418980840614172431630340) (lf 734173610880778264) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 8265105202209998159902) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223437) (lf 90169349013516) (lf 6510223437) (lf 6510223437)) (node (lf 15906480301) (lf 8560226107782356140102) (lf 15906480301) (lf 15906480301))) (node (node (lf 119309428007063) (lf 13087719478) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548349) (lf 116559775957036) (lf 1548349) (lf 1548349)) (node (lf 135804250415315) (lf 9445705824631253565460) (lf 135804250415315) (lf 135804250415315)) (lf 17249001711)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 1288081174635470862) (lf 112163272900684) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953575607) (lf 7822338317239982850094) (lf 12953575607) (lf 12953575607)) (node (lf 53332287348821) (lf 8707800033984021921814) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 110510650499207) (lf 3457327) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999369) (lf 9664315408) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 7896161332227578953792) (lf 1646665) (lf 1646665)) (node (lf 1826975) (lf 140751984918616) (lf 1826975) (lf 1826975))) (node (node (lf 96217938911371) (lf 3375457) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 7084324430306089467934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 7305658325498614562824) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986864231) (lf 114362497499206) (lf 7986864231) (lf 7986864231))) (node (node (lf 47830836371475) (lf 864780749256523806) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 109962437656616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309199059) (lf 127552879132686) (lf 16309199059) (lf 16309199059)) (lf 1657395038865129552))) (node (node (node (lf 9463472261) (lf 3244303) (lf 9463472261) (lf 9463472261)) (node (lf 29140078370853) (lf 14362894422) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441222253865304120) (lf 864790089736650804) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 123709622509769) (lf 108862791794726) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 7379454313395251101828) (lf 3440961) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044936279962468488) (lf 7084324427007554584600) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259970569) (lf 963882476215320652) (lf 57729259970569) (lf 57729259970569)) (node (lf 1013431976714764496) (lf 130852890460196) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1225023080250851336) (lf 3178869) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339638464533) (lf 810734799580200990) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117504253868195217548) (lf 7305739390291907379208) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870068535266164902) (lf 140753058660456) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 100615985488007) (lf 819749701120606252) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719541) (lf 95669054717996) (lf 106115288719541) (lf 106115288719541)) (node (lf 134704738771155) (lf 101165002326036) (lf 134704738771155) (lf 134704738771155)) (lf 16443547861))) (node (node (node (lf 1543626759) (lf 3440925) (lf 1543626759) (lf 1543626759)) (node (lf 8412490009117514285188) (lf 6198817656675055681552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 123157382692916) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827037) (lf 107764488110136) (lf 1827037) (lf 1827037))) (node (node (lf 5167521805) (lf 3408201) (lf 5167521805) (lf 5167521805)) (node (lf 11068532857727317475340) (lf 7822239225953552613400) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119310502125705) (lf 123159530176596) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892515) (lf 134151559610406) (lf 1892515) (lf 1892515))) (node (node (lf 14161191059) (lf 774698305241579536) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 900806792127774750) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535523156041) (lf 8560262102494514708488) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943787) (lf 8781713129760258621496) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759285257) (lf 878307492533633076) (lf 31337759285257) (lf 31337759285257)) (node (lf 499755) (lf 8265006130714777223212) (lf 499755) (lf 499755)) (node (lf 9002984002601856041108) (lf 114359142055956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1112522164304265398))) (node (node (node (lf 22541666164743) (lf 3162407) (lf 22541666164743) (lf 22541666164743)) (node (lf 127005875298439) (lf 95667175669776) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670170696942895236) (lf 116560447045686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843421) (lf 114362497499206) (lf 1843421) (lf 1843421))) (node (node (lf 918828891648401540) (lf 3424597) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61026049777679) (lf 1008889885857792024) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769480) (lf 90169080578056) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6778560549) (lf 8707908129171172032550) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516071190661) (lf 878297595049787416) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 7379472340983537303592) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750363153) (lf 108861046964236) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943791) (lf 8781623065464292442182) (lf 16040943791) (lf 16040943791))) (node (node (lf 119309428007049) (lf 1008911880586788928) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074925) (lf 7527082325669036064814) (lf 4094074925) (lf 4094074925)) (node (lf 135804250415303) (lf 114359276273686) (lf 135804250415303) (lf 135804250415303)) (lf 17248936127)))) (node (node (node (node (lf 1335443) (lf 3326211) (lf 1335443) (lf 1335443)) (node (lf 122056462221454) (lf 116553870327843) (lf 122056462221454) (lf 122056462221454)) (node (lf 12819292335) (lf 1008901980485697582) (lf 12819292335) (lf 12819292335)) (node (lf 53332287348761) (lf 9445705825730765193238) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 84122371432581) (lf 3424565) (lf 84122371432581) (lf 84122371432581)) (node (lf 92919941079177) (lf 6420178589958019465240) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 117660629778496) (lf 40136939708425) (lf 40136939708425)) (node (lf 12987084341976450695256) (lf 140753461313646) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 783705509597364358) (lf 3490145) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282405043) (lf 7895981169550786134046) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871749) (lf 101164197019656) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798631) (lf 140750776959046) (lf 7986798631) (lf 7986798631))) (node (node (lf 87421443301523) (lf 918841536971112478) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 11274928168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16309182611) (lf 108861181181966) (lf 16309182611) (lf 16309182611)) (lf 16443662547))) (node (node (node (lf 10000375941) (lf 3457297) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 15033983072) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922748) (lf 105565196386356) (lf 140750441922748) (lf 140750441922748)) (node (lf 123709622493337) (lf 130853024677926) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 1006739467) (lf 3547567) (lf 1006739467) (lf 1006739467)) (node (lf 3020251147) (lf 7084333434206809341976) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745161) (lf 8265096220299510841420) (lf 57730333745161) (lf 57730333745161)) (node (lf 1153045214430691536) (lf 8560181053094384680996) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 114908697043081) (lf 3211639) (lf 114908697043081) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 7527091324072197799966) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898083468) (lf 7674728314962298044424) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 128108608430249) (lf 7674728341350577111096) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7895918115861830975622) (lf 107213927071788) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719513) (lf 98967589650476) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704470319253) (lf 118757188632596) (lf 134704470319253) (lf 134704470319253)) (lf 1103514964915290292))) (node (node (node (lf 4765048839) (lf 3359007) (lf 4765048839) (lf 4765048839)) (node (lf 30239724216359) (lf 7526983229984559317008) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943859833552900) (lf 7896071254737473241142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827019) (lf 127555697705016) (lf 1827019) (lf 1827019))) (node (node (lf 95117487743115) (lf 3440973) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 864774696573861912) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 8707493781512778776584) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990851) (lf 7969885243834116915238) (lf 1990851) (lf 1990851))) (node (node (lf 1220629) (lf 918813493921603600) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 7896125284738862252062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750412361) (lf 9003074032256896827400) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315497005) (lf 9002902928456405270596) (lf 7315497005) (lf 7315497005))) (node (node (lf 10330428896601853558792) (lf 12080930868) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1414164371881738282) (lf 7822338316140471222316) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 65426915254343) (lf 7305739396888977145876) (lf 65426915254343) (lf 65426915254343)) (lf 17248919773))) (node (node (node (lf 22541666230281) (lf 3309863) (lf 22541666230281) (lf 22541666230281)) (node (lf 8486322021408760414342) (lf 810727102998806544) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217785703672605851654) (lf 900825483825446976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1826911) (lf 134153707094086) (lf 1826911) (lf 1826911))) (node (node (lf 43433863553039) (lf 3424599) (lf 43433863553039) (lf 43433863553039)) (node (lf 11142328850567594852366) (lf 8265105198911463276568) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772262603) (lf 107761266884616) (lf 15772262603) (lf 15772262603)) (node (lf 15638241445) (lf 118759604551736) (lf 15638241445) (lf 15638241445))) (node (node (lf 810731505810817156) (lf 918841536568459288) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957911) (lf 8264925063722461151272) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 135249326424076) (lf 123709085556937) (lf 123709085556937)) (node (lf 8657952877) (lf 8707836094666878156880) (lf 8657952877) (lf 8657952877))) (node (node (lf 7969822186296669536392) (lf 12885450816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559213) (lf 819750794927980590) (lf 12953559213) (lf 12953559213)) (node (lf 118211661586583) (lf 135249997512726) (lf 118211661586583) (lf 118211661586583)) (lf 140753999085758))))))
set_option maxRecDepth 524288 in
private def p33282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c5402d8264891b113c246512990fa449e497884ca24b01b42484369848e05f41b2c36907c60d92891c67322431a3435b48ff80e623fa88fc1a90d2a183288ec5f70919446e26e86fd0e8544662118800838b07146db81d91cb907160eb81dd1b7d07060e280130381445e1d69110a22b445488b8e2f0522397a88bc295052e389288acd0719fa0a4c67b5113881e1a1483e511195a20ecc61f510f82a605fa6becd7b1af21e146be510d8d7213a435d510b87c2202c40151098afe19d429f488d92662232883c68f0d6d224645f8890a20b1c4c39e5103857a0bfa880c70b04b543fe2de8662a1fb030c07650fb87c243e63488222a1ef06c40ac836707990a062108425050143d620f8394a1e7054c0df50f19e923d343be8f4aa1df15a42bd8573197143b62ae8cc68477089c01782d1047543ae061811aa1d31e743df50e79e4a3c9c872c77d1e453f9e7f38662a1c71ccc14050e1883240ea86fc11f0586030c17846bf889a19cc33a84788d7b1afc32b86bc9147252445150dd85d60bcc16180eea1b71a4435b50d9818603ba86bc5970f5124e64a68938a1ab030c08e50d3869205fa868c2310586008a85ec0552179433e1b88264a19b106421c50cb8e4211fe223847e92771bd411f87af8f5e21c4497893aa1930c7c1f650c7845e1cbc37250c580a6015477050c390ee20aa860c15b0be2168285fc08b10db21b44a6882c924f21dc49348f1a15623c285ec44708fe42ee04588cb9196252c41550b98026006408e50b785820c3285ac5650af629a2859c2c10ef523de4a488f6a1631134271803d08ed42be3918744a15b1034217445b888a116a855c94b119542a67118e4b051238c2853c2270475429603180b494a7294c52581991481428e3918742a14308bc39786e5002e09fa84fc77b05820fb284ec79f0cc5426e19b86ef006208f284cc2c10192046a84bc7bb0fd142560a98180a12710a4110509189fa19a4288508f8d2a089207bc6970852200a079c0f3001203da846c57102693f362108fcca0fb41f434f508b8cf2118429b50898d261f4c40050878826064410a5085882a041c10b50838f6e1ec437250818d0241fe350907d886641ee48f8921117541e620e868f101e200439584010cee1fac3a781888a2f1a3c83c45138a26194428b5079901e41de20e8802a0eb17ac839c82310c5110e33e87ea83131fa43f5879d0e021b920c1c18300160622220c22d00761c241ab82a704b102f622183e1088102ee05e8007017541c60238472a0df006400986950239205e4168815800a205c40a449580e21252428c94910a1125622786070e621252836c427100941ae1178385054609fa834c4230ffd172e2dd85cb0cc5419e19383eca0cb0c7c1cb4185808e0612452d0571149418e00c81bea0c3054c0e148a7925e229a82fc5950cc5417616082e8908f2534423505b8e16012423a48c7922a231a82cc90320af253443650558f3a1f5a829c727209d41460aa83ec90eb01141ae81849043208443a4929925224164978904891f113c247504f889e1242823c44f208d21a61218022905321a43508829124540fe342868b17d1217e81f885ea09b152c412c82510c9412e3828770a0930a0439787331009411e39a8490a08b1ccc13f50438afe1ada820c6830cd6152c35088e791ce40fe4a88916a07b05cc0bc8022a0770b0418950398cf2174a81bc8070d4140d62278494a0670f248035031889e1cd424a502f845e1cd4140502d8cea15fc29b502b8b2a1762814c401087d409e443902592a2239a424c92f109124b64a0892ca04719d429b50218cee10143f5501f929a230a47fc73504fd23ee4a888fa91d7215448c4825904a23aa444c94f1111208e41188fea03b1da4372501b918e245443950198cfa14f2315c62b202f230c4a68902a02b227c4a48856a027146c331501185820c3a807c7250e851d26160876d048a0baa3a3c7470d8e1d22806c3ed046a0c641a0500b80fe33ea804c17d08da176a498c8251261401e1ff8438a00b0f147d65003873e40061f583169fff08c411983ec9ffb0b041774ffb8a02198a7fcc4070ede1fb27fbc06902393f462058fd09feb03e47f9c825107e04d27f8c8b510ab253c42a4fef81f2210645d8135104f209c4204fed879a39027f5c24108060ba27f4c11904453f9e0ad8220913b253c44e4fe588a2114c3314fe38b2617aa7f0c0eb04960bc27efc3471fb53f7618f8fdb8582100c1f64fd98c9e3ec27ebc40305dd3f5617f83dd06f93f4e12f8e309fa30c6c1be4fcf878208027e6c1a704413f2e38384769f9321ac43bc94b10ed048e07d8d8a8243048400881229f8f22cc2174fc5885e22f641488bc913720a444d48979266225a7e1cc6507463102449c95111253f060a980229f7f16542ea4fbd848e0ad27ddc40f1f7310cc7dbc2171f6b22cc7d9c95110bd219e49088669f6319442a74faf87863eb61fe84389f57100c1754fa98d061a145b44fa7881a3e961fa843301aa22ec105882710b53e8e06a820b1f4304d47cfc855129e20ea7cecf9d17c6035c5394f9d81aa037454a4f9b8aca3e6634186a0886f1b6436882210352069c3eb4435886e0f4c21a4f978cd60fd41044f958d0a103c10a4f938eea1e52352c4ff0a691a8e352864f0d453e461d4840b08693e3e2b2856f1975) (ReplayFast.packedGroup 6 0x251229fc84910e114e629c865b0a7d47a654d8a9d0c2e2a62179c15305e643ca8f3c30b1fd1464e21083988b87170c8c951e5877e10e28f1c88d07bd478634f88ab1231477e18f835ea3bb1ccc13e51db8c3e2a6a8ecc32721ad475e16486e4a3ab178c3e240c5818a0b2a8e9c41d087d474639191cf8df21d128e6c42307d9455e45783ce919f455c2ef88cea39719dc3f251c990aa3e5a1bfc37f0385452602d91489187230c45f51c78e5a40d28e2c42923871a5c11151c182ea05728dfc3e1073d206640c810aa37b00f437e8474919f233c482862ca013108410e4ead818e03ba41bd0091d59206641b8818a3734534240519f8cf2461e2e9913b8cc214da479c65f0d6d231647988c48b9f173c7e5513980ce123a89accb1033231927e8c0671fa1445e28080cca007107c801510587d60e7a87bc81d10fd424637c8742a0f31c0c23a5049884243e2469c8d31102098a804ceb3051a3a927f4c72f04f9124e39a84929fa31c9c2494fa382a643da4a8cfe5233d18463958610929f12ac882493b844e24ea4a5c3fb1f45151e38c854691a301744684949845e41224a1c44d23712506226913a9267111c89a492f80be461a492c42b222d248683c8516923f156484849158cf2402211cc227047108fe113823e847b089c11e4459888a116222fc44508bd244e1d18fd084cf08a4133426184520982240c4470901098e1148262922310947f44483888e120a45fc4b32271217645f885c908722fc42148ad924222b2476c921123d238e49088ec91632484471481f9162207a40ec9151039241e48a890691c324cc47048d992662362442c933110920fe499883e913f252444f48839292220a455c94f1155206e4a7881a91bb253c46e490b92a2242a450c9511141243e497894291e7250447948139296204a362c9250d8919564898654921b243c32a490b92161952456c9110ca922ae486865487bf22b41ef481b91560f7a002c81b0009206640c80049027204c002481d903a001240fc81f000946ee396848ca24718c4891515b80be456a1cec44f073945b6254916ca24b113c8924281845e0a02880c22d220108ee378823aa183114c86050cb80be432a885c68f221542163459084a1370a4c84d5071889a41c2165c231059509f6117827c84f708bc13d450388a2140a12dc22d04b50966116825884ab08b412a4257845a095a13cc22f04f111ce226847288f3113423c4493889e124a195c2330655168622985a084a708b41294475889a11d2238c44d08e141160379044a3231cc48c8506b80de41aa844c423211140be039902ea0b7113482d4ff98cfa3fe28dcc52908e946de1f583e9072d46d62ca8608a353067c01142f3821a008a132c715045246a413242ed85da0f9417951b3899a413a895c067206944a602d8229232a44a48955139806644e28d8c17f003203b28d7c067235b1cb4827517389ae113c2fb839c9fbb1c0c8b948af883e3f7242dc85b07be24844574881916222028a4c28d229146ae280853aa353249c39e51a78166002408f5045845e0e4c822484f909e06728d2c387079d468e11783870e6609ea88ec731223923d64a788f4a27311143769138a3433fc4216519fa13a198c0ad85a0a06301cc818519d82ae198a87fc5cd21fd466e11482f704c51176222845ca2f308a4132514984521c548bc45478452151c17b9148a1c701bc117839321c5466639a919780da40d28cac14f039e06722fec6030bf9464e2dc8662a323113c0388607092512462278067092120ce4a58832a19f07bc867518f8b8a1922454c68f0d7521364a888a907bd20be426892f105d45a63939168a31b053c0e785a9006605ba8c5c6f90121151e38c854708fd462636c877aa30f0dbc8ad518583e600e405a4945889e1c9c26c849091ff08bc47f45db8f8a251444045d78bae19642ed484f909e22c44844477889a11da8c1c74523031b243bd517f8e4a1d128bec3eb061945ee1f2830c9097252c425517986de09928b9c44d008645ca867c5fb071207021a9c35306920fb24a6c229219d230e46185a9129a240c31751778f4a0fb28bac14f033945ce2998474a2e314c42908662a2d31bf48b445fd8bfa198a8b7c5fb038545b602a9156928f1e841f6438d871a0e441f649459162251a468c71d088e44d42f388d10f8e24544a2427f845e09fa49ec94b127945ae1148053219f1c7c86740918e9e1dc2047c42707d900060478001012145a62658742a2cf1114015845ca0c31d3c3bd41e983d241828b2c7230ef5458e42a8860a2c30b241f6515f84521c7c1bb8264a2bb1bec3df515b84521c84132506b8e5241aa8acc2f502494526468914904c5455e223871d0bbe12028aac42922a71a5c11051518bce1e6c3e2514f800e005c38385c508ed453680f88cca2971f5c3958516a293245443f51478cbe14d28a2c5f50be2198a8a1c4450de6169c22e51418fc20fb2308c7770dc9183e307865d0c21411e0399046a27f18d489ec5950c1944ee3ce87070dc944e62d4845ca26f1c1c2e290b09f9711347e551358e3a179c24050d3807e006406290d307d94416882805512560234418c915106144ce0f6806301710e76398806709250e6e1cd83e70739426e113909aa2631074802487b821221ec41bc941106d44be0058007037944b600381bea257)) (q (ReplayFast.packedGroup 6 0x424285ec5412179485637b9214a72305b40b38a48a71f0b3407a445b8dda116a9c6c72d0ef50b9e02082e6a71706bc0fe42e78e0a0b9c12b53898e561dea915c6f5067a48aa9b3c70726cd4e1e01f80eca17f1bdc01a90bf214d4e16143808aa707190c31c848ca703001c092537f9f6a10c2465c07311954df644688b88a0f141c485535f8e0600f426f935ea6f71b6c36685810ee14de62758746a6ef1b3436d8770a2cb1d3c8b25375878e0aba9b9c7290e894d9e26d9366a6e31c94402536d8e524db29b7c7270e8542f638c90bca6db0a8c3a2527f8df249fc3b850bb80aa42ec8b6536b85421d129b4c82d010d4d9e2e28470a21f011c887448180aa1202863c74f218d4d96226844f09e902260448932a6c7092c17453618e06136c9afc52708e9446e391911aa6bb1a14986517580a2072c8ba535b8e5209f29acc3f526af103c21853558326084a84bc67b080a425a9a9c73500e648f29a8c35704a94d3e135826d20694d3606e820aa69709a41e082b6a69305ec1e381fea68f188c549534588a6113c30553438ab219a406e820b24be4cb29a0c7030e02174299fc40b06f210c499ec8a3116d4cee3aa8662a67308c4117830ca66f19ac9405335836606e401153338c1e184c2ca864ca663165431985d2a65f0b1c189532d8cd24b22995c7b30f721b92994c07f02714c9e210869503760882992c6d30d8e1efa991c4f909e21c9c81a53218cd64c2a98fc421034e087298ec6950352087a98dc6950352088298cc421036e087298bc66b261623ac34f53158ace1a0c989c66b261623ac35053118d4604d4421c84312454c3e0418138a61b085c16dc85f0d3d0b5e16d83d705ad4c2e1fd80d504154c262c68538a60f3d8c6a7849f1edd4c163a88502a607164c30d85b29d8b0fcc9654eab9a263b141478eaaa60309ac15743158d262002188c31507d20c4297fc0cf02854bf62c9890aa5f709a41cd50ad900e42b2971c7d325c54be620f826925ef46dc18752f588461f5a979c42710054bc633b868f10161aea977c68d0c721ada96cc67725b14bb6399827aa5d716740ae4a918aca2a42974c4010fd549de2009276a5cf01ac13c52e5857a1d7c06e82d8a5c706bc1cc52e1883a4b7e406843ca5bb1c1412b526185fe49842a752db8832401296cc8110fd54b5e3d185a0a5ab0ff493948a9901e22a2969c86705fd4b463828254a59f1dd417f486790ce2262932c67324c94b3644982fea5970af416c52c989fa1452963c27321e94b162c3814aa3cb105c8f252c38b064962952c677080e1a3c40584230fd62004401876525494b062c186750d6d4ae607292b8a57f0b042138312a57b09041af52bb8e521d0a95cc0df00454ade12082aea56b0c7c1b152b38cbe14ea958c70308ed4abe330853aa55b13f428752ab8d1e4aa640586b8a54f1cbc13d4f938ab63e4a952c72b03114a8e2cc815ca5430a1c76848f990ba23e294fc70504b14a7620e83ff101a10fa94dc241252e4a663ec82eaa52f09041b0529587fe49ca949c5950c154a4634686390d714a3e27e854ea51b05ec1b1528b80d6008a944c0e905dd4a1e3488fcca50b1004939526b884a49aa941c731091949e61ff9278a5030594104527f8da21d0a93ec0cf1ff949ee1b383eb05d549e620e9277901e10fa93ac6530a2946268a5872b231149be06e926ea4e7106421f52718b6e198a932c68d24c949be22b926d24be144a288d25f0a2149b61fb866d01ba08360b6820ca4d7045487c52698c7e19cc35c5267879202f2932c6310d71498e08a8312a4c3226c477525f91c2216292ec7310921496e3848254a4b3140c331525791c2145292ac4550a1d423602390789f5b105c1db8fac84a701141294e0584d20c3268bc071091d33ce06c80fb042e4234677c83f10c9291e5238cf300be01746774cf3948e345c02d8cf2948f014402980551c0929065278a47020e2902929c6ff1fa300ec12b44d989b23f42928d22306722292927c03f030d49363bd86c90e853f060348fc0a4971c84131524982aa0caa43ac5c910e9225644a82fe87bf0bfc44b83dea19715a42b990caa48f1a3c400524580da46b28f3c06b23cd490e3699188a3f7009c25a91faa29b010412b50cb88b64534865522f8e1648ba920c6ff215d48fe3d0832aa47b1c2c02491f6a47709f4457827ea4730114384835d04b148de0218472a46b1c2c0248478a4671d5c16552318db21b243df522f809211da2f9c5f30bda198a916c5190cc548ae29f823c9287171c83844dd8dfa13744a145cf808e173a4a1c043128547e615091f8a4530d5412c52238672488a913c07120a5489637b845a89a31c9c26852238dea08f2910c4ff0eb1487e18f8398a43b01a486f48a5914a0ed229fc53f02dd486e273874689a3134489248cb8e6a09f2044c8cb01110b8e1a882e2a43307b4852521786de2e2290ac033066e08f2909c4ed00760aac899517980b60dbc8bc52118e120962907c31f083e0e62906c6570c19482e363904ea4131b1c12b520788063ff2902c0e90a71480e0bd8fbea403068c0ae51ff8dfe095a8fec65d0d6d47ee2d4845c85c70b8c12948d391a612028fcc7290dfe47de13f827d04b222bc12b51f58e1609628f9c3e905dd47c601e84df016d47be3858256a3db018c0f580b2a3d700ec129494580ce) (q (ReplayFast.packedGroup 6 0x2526214853f8d2e4a9c4a493f482a3100c96783a102a24e84a734151a59e0e844038435116a2154459943103920fd4a678403059a0cb47fc876f06ae0d6417582ed1c9a388c6da82bb019e1bc4018884d041608fc0a8866f0a7d4b3e967840307ea52cc9d0941b198e533c2b994e981ae3e82a59c3f5259e100c21493a1198e533c2b980d710b220fca598134a9cf0fd4a1894e5885a538e45a8855299d52fe2b48134a59f201ca1883f5086622d442a92cf297e0904a678375a8620fd421988b510aa22cc2018ff90ede1eec1ba82f1019e082c327866f184a2daca32c0fb1f750dd615d83eb06be057c104866f184a31d41ba8b6aa59f50c440383f5086622e441f88b510aa22cc44994bf0482533c20184291ff21dbc3dd92cf05e2033c10591c30cde03e4a328134a59f10a415d83eb06be057c8e1820901f219bc66592cf1849538609394df81e6331c06b8d6486eb03ec1ba54dd87ea10b2a6dc3f528524e7c9d98be0a9b30fd49cf54d78f761fb2a6ac66f0415534e3b987c127e9534632c860aa99f4e7c66354cd96fe03ec58754cb83de0882a64c40f2801531ea2d91c2a7bf0b1c1f6503f835a121c3074b21964240fc9ef54c58cb2198429e54c388fa3912a60c17b064252aaa5fd48b1c8152f61199450a97703e418952b38cae4acaa5cc2c507d90dd67d9889306ea21328d4c1a5235152de03080b6a96b10a4a59c0f9238552c6a0d812729453fce7f98864a95f209c44754ada926421466754ab833e4a8aa54c56308fa152aa53cfb50429529610181fd00c602daa51c1211b15528620a8216a93f0c847ed545b8232516aa4ec24b02ee0d92a4dc241056952663e98398a92f03f464954958c7607faa49c0fb082a4f9aa35d3a5034e51ac13e549180d6047aa47c88d10b1523607c939aa9172eac1d38c7ca9134e7c6355487a73e3062a42c24b21b1520e11180c32831520634b8fcca8ff336430d8cd6a8fb088c0649418a8f7224c4295445968a31c43458b45288a085aa3ccc7d07522c0aa3bc3eb061d51d67f88432a80b19e4a0254739f6a10ca9f2cb7327ca334a9efcb2127be2fa2a38c40d081e2cb2a37c74f05d551b620183eb069a0ba2871c50128312526871894928d701ac9cd5469929201ac8e154678eea2d9a8c0c6c7230151962b48ccaa8c7097c1d38ec6a8c30fac1f291d6a8bf2bfc0cc8aa6a8bb0fac1f28360a8b7045c011545984423f9c0e14c7995b231e40c98b44a8af0c8c3d4545586c20d8ca29c04504ad51461908022a89f100c7ed8fff06461b929e9c67908c24f4c2e852d3a10a1054969437585f20dd410853f18fa24fc2a26c30f28760c4aa25c4ff0a020b2aa24c2c7062d511e21387d10f96475e7ff91d707d9511663880fd1689510e207840b1689510602091fea87f03e48e1941aa87b010487e5431881a50c29efc40f27bd50ee035827ea8733fc421a543785760bc2a1ac241056550ce6b28e470256362aa18c40b180950be0978d64a85b0c8c1f6542b83320842a14d39f197d509e36586c70fad50969e78366a43b088490e8222a8470fb47ff82c50dc94fe620193f8a1db43b466954219b16506ea0d8c1f01fa2cb2a0fcbab283b01fc581541b81f603fc5b354198442088c034811ea82f3ed42165415808611e2a09c01903853f267e4823ca8231e8c372540f8b163a3aa06c0612735502667d94091c61502e2c58e46a25713e489584eea813019413c4fdf8582100c7ef82e8a80f062c1be540588c214d2a01c0c90595500607e868b042d4ffe9d3938901ed4ff612582eca7f7118432085d6a7f30bac9fbc34707d94fd634b842910094fce3bc86e4a7e31f2c37253ef8aba4b229f6c5970ba14fae1629220a7d30e2411053e78d12085a9f2c68b01fa3eea9f1c0fb032208429f0c77724414f7e07e8216a7bb22cc21653db917a10ca9ecc42107d94f5e0cc868904294f56201824127460d9a9e9c6610a694f461d98434a79f0fac17853cd846a0b5a458c5151162223a8c9c31f23254f2e44682d8a7930b041754cf3882a33ca865c57921954f169e193c4a78f19f4916534387f64d0a85dc4a92175230e25988c2a7531a049d4428180e60a02971c42325c54cb62ac932ca6ab1a249aa528187f24a0294bc403252d0dfe0ac837ea6a30fec9a65225806a4892925c05f24954b863849350a5571004970511d8cee4aaa171c04105c524ce227911c80bb017449951ef809247ba96cc40125b1494e1559252a37b13948de449380e6124a880c04922014f1634b80f7274e3f3439587d6a787106c98d53c1884e1de41369010a77f19a42b786a0a69b19c49a653bd8ce246849a653bb8d2218fc35c53b98ce210c47f8934c9fbb416c7ee82e8a76f10140bd87bb06c543d613490f4a2331a3c88c53b587e610b29d9c66f26154e7e338939ea76306447ca53af8d024eb6335869ea0eb41d410a4cef842e33bc09b53ab8d12064c10a53a98c2e3f8a702c41f1c094e9e34b84291001195627e866d0ca94e960d3842107294e8e1f583e304820baa945c30f0626030c94553a18ede110a9cfc0d704154e7612082b8a73710a410e436d87ba102c216836d05f14e6628f852f0cc51c0638090c685031cd481a8695050208829cbc193032a2d1a132c36f04c94e5603481248a8f017c2a35393806a1bdc85350918e4e) (ReplayFast.packedGroup 6 0x2dfe09390eb2a2254645bf8c0515862cb403f819119d92c3e1e283c3076e5474093824b0166544c558d00b15622e1ca6d8b0eaa3b049c89781bd0166006408d951baa26546680594cd1b15402e7e9900b15b1545e1108069044554567188d8b05ee393aa89cb7f20162b0aa88c0370165543e03181bca81342bc9b8874484f7097413d94090e520a5c725550d880610e4650550b8e6601ac13e550980fe0eac67e4e218b42198a67bccf705220a2c7104cf799f20a1467b4e3d9c7a0a341458d069c7b38f414b8cf8aa0f3a4c74a877d1d21541639287d70d961d12a81c34d07d9469e10e8061234d531e20180630166092ca6355018ee6200aa7fc5691925054e0a994fd80c6070aa7dc03705d153e6201843ea9ef0c4c186872f29eb019413f44838eea120a39ec4970e7953ce01c8364a9e309c41cb49eb884e27aaa77c4251fb53f8e30d8fe2a9db062c11254e583760e62a71c40d1855537620583a90861536e0c88df0a89f057ca2742f985f20f741bc54d581fa1a2c67754c780720d7aa56d4ad07660ea45c354ad95b20e9c55854698d2e10a4a3441538642054c1af549187ea10caa44c3eb06cd3f5634b80f7274e088411187730f82062c07c8fd4a8f71f4c402546b96060ecc5d55467916610d2a27c0cf04094f968d08204a79f0fd4a4453cda9c610ca762ccc707ea3b129d9d4d519ad4d161eb842ca38705ec1b24bb588064f3c1af4b9984820bb25bcc77920d92c862c68d9293d71de43bb944e939f519c59642fb8ad2500407e8ff282a3054417d83bb115e0c7c9db84050a5a2fcc5b98cd719a619bc2b480fd1295252606b8b988a5b107c0d393a507da0c0c9cd42fb82a20bec29683bb063e4edc20292e3139e2fcc66b894910c221549d949cf884603dc9d383ed0eae4e2217dc2fb02a11846a3a939e85f70eec18f92e3080a14b49d083f505f6533c8b1894885f70fd4211840507760c7c0d393a501ee4e9c34b8fff07da4e6c12e87330ee61d5c15d91e7203a090494b866506be4cac0af89cf04121034a3d82fa8a5b184440389eb28e20eec18f93b707ea10cc45988b51f6621545bc852d29b527ae21183bb063e101409381a7274a0fb49cd80c9292118461dd831f25c6201c308947107ea10cc4598fb3129330aca568b728c23108c20283bb063e069c9d286971ffe0fb41cc8733058a51ac94b87db1fca4caa0a8c15112922c844f58427212e10141d083f523861fa43d987b91ffe18445da51c3824e19f4a63501d9fca0622590c151129210144f593a107420fd4590944329c92c86213840501ee4e9c34b8fdb0ef21ddca65834b06461f9c3eb876b03524d14a2749eb824e27ac1d08807086a22d442a83f5273e2c840798be116d703546b24b21874210d445a885516f20fd444488b31f664074a21852d880a2c8429693b30fda1eec665940116d514b61fa93cd164203549d98d650a5a391c2bc8569199652cc655501da79a109c20283c70d2e3ffc7f294dd07da0aec5f980d527660b4c66b823517971eec1b349eb884e0e844038435116a21541fa939f1fb60d2c7fc8cc6929305444a48bcb13d6109c84b840527ca03dc80e83ed060e470a80ed48b024e4074a63c0f30b1643bca10cf9d1af1407633e901ca7cb510c5f98cd716e6334c9d9916328012f2e0a8894913d62f2a7dec7790eee06225e5c427212e2f2c8e180f917e6335c669866f0ad2252a5e5c3f5176b335ca218bf3085a3fc49d9461181ee4e9c34b8fe50c2127ae7208405100e4f947de93b707ea109c7ff83ed0576508445a84330816510c4f58bcb176a035442c888d05a608d41af817102ee531aa75c24706bd50861fa885511124f341af823517e6035416953e587ea533c1fa885910aa223445a843307b6102c6358bcb259f1d7c06b82d89f7b0fd4a4588070cfa4b3c3b1876927ca0c8419183eb04661a5c7f286e50ef209b49fa94210e4a02947de52cf8cfa522c96793e4a03b1a5c7f28405084e3ffc1f5832329ae4b3c3b1901ca59f0c841f584050fda4f841a792cea9bb101421383eb0646535ca2687770dca4cac3b487eca9af109c3bc830f293b1ccc9fa53cd82be05ec9e65421884e1a5c7f286e528b61de418b53cd8412081433780d517d94b3e20284271ffe1a5c7f2932b0ef209b49fa83170e4a516c05282b49293100c0a8894927424b3c20182c129160904175930f8eca1dac21393c1147e513a967c1270b1643bc72d4ec5a3424e7a609c7650ed61b924a4c2c10806049c720948b27823fac94d93a304660c8c3b787650fb21dac372949d003a03ba0a8c151129230ac2028c1310b222345f980d51d8a1d6c3af8443198d304e84b8bf32766335a5dacbcb276631d24a4d2cf28620e84a6e88b9107e22d442a83c707ea25245bf9487176a03549d98205184a057ca598c130af24c3a4a4d4310742537445a885512922de633e867b29b525261fa94310742537445a888910aa0f1c2028b7912922f2c06a93b325964f3463a494992923f4c9739420929325247e94b79880a2de406a82bd27660b645d193cd8eb6535a967c80728620fd421988b510aa222496794870cfa4f32967d431100e0fd421988b510aa22cc5f993b3057a4b3c66b53cd880a2ed406a93b3040a30940af87bb0fda0d943ad93cca59f4b3c42654b38f764fea967c319276d)))) (q (q (ReplayFast.packedGroup 6 0x1f5aa80c06f062153ae3f794eaa9f308c4117830ea9e31a4c4025339823a4ce2a76c35f25a6095aa75c305072d539e2ca86330cf211842e854e581fa15a47f99488a99b06dc0d88022a95b51aca51c06f061952661f58312a913104ca00548787d60b1c076803f29d551ae189830d0e5e09faa1fc27b287e51569f18d64a0bf19e482f543f824e52c434b842929055076003811ea80f035406b8be0a467032491953e381aa2fca9ecd511006e004407653d58cfa110c3b1901ca79f03e4a7653b3831652329b8c42903765262987c3f308654c0e42881e2a29b4b4c8a6835ea5a70d7c3848362a58f0c7c9ec52a1857a3b4283ac36107da08d415d82d48c371a2430d9074a43b0d8438294549b47512c1f64d999b460b446cc51fba91e0b628f6c069037943ae87591a7800e43f28d1c31f29c9455e3eb93f4a2a315e409c4fa38d2a06ec1124ed18eea4b4a759c4151f66224c10b82ff0cfe5402752d41b297e307a40bc817011938f620d90049b370a4c7684c8baa160e625c3cce31b360a446cc4af1a8060fb24a4c859111a0b5a49dce3d19fa38cc1478e5e8a7f1a5c7f244818e464dc21bac55d01fe04d213dc37519164c3c13d4375a58e0fd41ba8ff9024e14fc8d3827b0482100c24090970cf6201c49d83a1077210d4a1888b3116a31f47d98855273e521c57893e316c210a434b82232a2e08847d181c30b2a198c06594189277120484b88070b464b1c1fa83751ff2469c13d8241059a0cb494b836506320f9c18f815f286210cc45988b51f66228442a93cf273e08144a48af101a60ea47308e2512761a5c3cd94070441120696383f506ea3fe48d3827b0902215445a8b87252e0c7c7524c8b824e09ec1ba8ff90482100c9ea8c8b17310dd61ba88af0a7e469c65094791c820d2c2138fda86eb0dd43b78eb2970f0ee47524375880609ec12093c9258e0dd41dc943107423acc9d088070f762e6406783f5086222d442a93b286eb09ec8d383750f760904201831f08460d7ca5c94cd22a2007c006818086eb100c13d824127923acc9d08127258e201c5c38374a2a3108c18f87b926564fc4a784eb384f64b1c75983a10772539a5c3c429170d43767f884309d674b1c3dd87ab234e09ec120840307ea120442c885710aa20fc47b88b51d4a0c7c1af815f1606331c66b867101ae15cc981813519b24c9ca0d4ea5a8f250c42164c8b807e43725c3c697243925261fa8209273e193c578908716c11f8e3378b8689030fd4a35866f28510b86875800721b109ee17091a704f614fc8ab42e189021dbc3b5853f234e09ec20182cd065a049c3f18e51079e0c7c21183ed161e0b8471183671aca1bd4017823f10d624f47528c8b12913a961b588cb23460e149b98e451ca637c4725871322a1322e7118e3121520a1c8bf8cfb073e00e48f647e389021dbc3b2853f234e09ec1d084030fb21f8c1e7870f08463ffc80e94711d891c3e7528ae48903469c13d83a10806322c2408ff90fce1fb440386650cf610d445a885528d51206645827b234e39341d08403059a0cb409383590f720d5c6da82eb1c460bb401883e904620b1437880cf047e21ac4378873215624b4463848121ba544c28288070ec210d43a688b91c9e20fc8578e4b0f1650fc09a44818f76003c01b8043265633ec721870f23f639243268647092e177424284811c89322e8d3827b0a7e100c0938b8d15ca01fc67d8ea51ff21fb4645867b01ae32646b281672a2200dca0e8db49d4b0d643dd8db502ce3262687cd0f1d664a846944d0f9a1e0a3c14a8ea4a8d70fd4a148209273e059c578529b882633ba877c66f07ea2e1e0b3820884f709ec457812704f643bc8d38b870a7e4a6c5c68ae52a1231825c3c2c1170e0184032830ca58f14fc65050ef84f60f9c212841f234e43bc94dd4ad1c8143be29f8127171a2b9463090ef16a1469e29f90e182a232820d5c1ab258d09ee13d950d1c820544a3550a187d60d3c175501da74e03dc34b872b203909ee29f8e4104f6402ea358ca084f714fc720827b0842049c0a88c0f16a22ac607d94a284f709ec0a894ac84f72e346078c6104f63f4a29fc4030a7e0f0c55884389b0f3c14781877d1e012ac61e1840307ce0fa494d80bc8a7f2eac955853f08320b049fc87650ed60edc7ed8b0f06462ac485790a121512ac6955853f08320b047ef83c5024e0c3c870806b2a22361a29fcbab25560edc1e2841d0a7e4aaca7c841d076e0f14201900b234e2ac43ec8b0f00725224a6d51a7a55610741db83c520162ac4125803705d9402e67d900b00fe2b0a558d2ab078a049c8f691a7156153e620e94f8aa27100c9d087e706ae437275ccd331db20a1c75c4b0f88060d1c5874d0f9a1e0a2468a54fb82ce4c0aa6dc403049653eaa66c00f00420602a63c16719ad50760098180a81b100c3dc876b0fcd4b9e06b8206a1df01fc0c883ab1be6531c67e50758b2641d284cc58b21de391a6c3d41d19f52e1e2019511170d301624e8d46970f4d8c0594b7f863e0e5229fc27925ce01bc29f8c7d1606506c5b981911b0d2d16031940c961f0b7c1f64ab1961e0edc1e183c516fe301455880611b16533407d8fd316892dfe03180692a352c3e20183b707860f14093951d161e2dfc17482ed21322e1c602cc051586536c5964b87aa2a362c8e890a92999) (ReplayFast.packedGroup 6 0x81442c883f19263064a5f49f78326078a361c3c906f6201c0a886c313ee315a420c841086927de66980d513f215a47d189f693f30fec41d883f10aa222445c8205086610d419b945493ef3a947f746c38792049c19880d502a230f464986c315ca35940b291b11b691b0e2b489f713f209a406a81a707824e949cd92fb064a03e408b811928b61f4c4a58135014a3274328864f0cde20e464c9025207a52a4640437b975603541bd81271aca469c5b9951d1b150dee75980d507920cc417a8151274e1f049f481c91fb231f420590eb074247149da80f9117220fc09a81311956125c8a6802781aa0fec20593b5116a215410280271166228418d93cb122605841bd822b057e0144046882d1056205443b86c304c543ae0a890eb18ad3fbe21a8fef23893f6607b877301aa324c2b491c501f23f629f4c3cd2a4543ae1d18e409d670354759812701e635927dec58b1ad53ace0a88c5706620f240938fbd01aa39546b2908916e6469c7598e05081e0aec1974fbd8cfa054462b841f02a23ef41e0869727d24e9a7dec2691c823a949d2869701ee4e9c11983e31fca3ef2869cb39081e0bec6254eb381aa0fec64e8c9318321a242b482fb129604d41ed8651107220ec81288890a9e1dfc16c4ea599420ebc5814c19a92e2d425dec0fd26a9273e0b28db487932eac198815118ae106406a84010872100409383c91aca434caa28db4910f19c49f7433197e60cc4615432f81aa0cba198cbbd110e0cc244ac42328f50cc609382bd02a203546b290eb1b1603ec59c8b5128e20cbeaa088b5276a0cbc198488781aa0fec2008bbd02a2225459c8bf901f60af4406841d1d66550c44392ca912b22545de80d507f6100440689cf07b6306416c888f104e3a924e7cb2d01aa0bec60f4895977a506c06a880d112a10544e78b670ad23f6244ad41b057a4f2c44a88610ee6273c83b867f042d2ef65de8bf285a721544448205066e0b4a44ac2bd279622529f4d3e907992ef65de91e382a2315a5decc2b01aa2ef409391e3238a03e4a03840d08222e3463083c115ca35940b29524a80f0e8415e80d507f64f2c41d88b5026a10b4a7f53cb81aa55028f1cbbd23c64f2a640cc810c8207fa9e5c2bd01aa39049e5833181aa0fec1988204a7970af419751e3881a32827d1c1a7291a04d25f0c4211f450cc619b833123c60b4a197c3f7065d2ef69e58151177a0fe4200841b1ffe20349ea8be1273e216441f94070ae6533ea5a8134a79730ac200880d08363ffc9ea81510802501ca6782bd07ee501c9e554cf97f2550c62383fb269b4b2ca47934ca797533c66388590ebe4f2aaa2c165160530663ad875f08863062aa1c75b0ebe110c623554187f62154444881b040a54fe19982d2a9d709a4702831107d653aa87bc05f21ee492aa3bd53f1c0943d6109818b25f643d43f7947686f3104c4508fb306f2084412e80f9061954fe1f590f4a6074c0c42b5387874631f2869d0d3270d46c601f91b0aa7b0c9487a553b8b32165c195552f88164ed2919c30724655496a928db4865f214c42c884d111a0f7419782d2aa4b00fc87e54e581ee4e9c21b9388903f05840b4881e99174c7c0d38c8b27490c06382830087170e2c18654df864a0fb2a63c0410dfe0962a43c0eb01c6008c81e832503424a8aa2ac3db05a520f6441883c860300ec12c42fd86020f6c17e54478dfe0bb2a1fd5110cc2422a99ec913267a10b2a0fc3f90cde05b410453df90aa22d49ebc40b086147d620993d6a29b15a462550e190aa082280ac04923e92fb680a834297af0bbc175870f8082484213dc4d30c150546a1f90e1083e0c7c202827b024e05441dd83b907da0b1c8a6867d17ae1c3c3f6945501da0b9c01f83668e1f201c20f831f080a0fb41638fff07760edc1d087bb0f661ee43ec83570e1e393471183f5086a22d442a8bed05a23594a9780ed288e475c9f9800704ea0c449fa90d497af10145eb87e8a29b049c13d94de97af425c1ac94c71b690546a1f90e102a2107c18f8269072e10148a6836104922f5a8a6c31f080a1ee45ebca3f288d05460a895251f5a43820a8c12704f650fc20290e1063e107c8a68fad04f605445eb8d64a29b521c8a653d9a28a3922870d0e104f65152870d43f27be10942028fff04f6049c079952f0cfa4f6487094790d2e4714488822121fa002c020803f03863904a7287ed06ce1da43b183230dca4fcca0f54e5884a10147ff87b30f720d2c9f991d7283f1f3c9fa50e1a1c24f66898812704f653941e193d9283d5396a1f840527be109421c4bed95761f8c5f64bd781aa2f5a9f1c12d19f54f7e63e827b16e64f8ca72514da7be4532a9cc3f305a94fce3bb93f2aa6f34943c78d28aa6b001c0c0521d880a48743f65095a12a53b28a6d387229954ce3c08f04aa630c4c187806b21a954be00e800f01d9521ea4383ecaa5b10143dd952b8cf61fb28d3d1a721a9531ea638b029fb33f6409a5529810204daa0fd41f19f532ae2b485791955549ea76803b06bd54968058e40a44b125c912512fa25e02d2a91ce4128f351e465050cd87fa4332a90c40b08595396a728cd2aa3f1bfc37d8364aa3b03f4669529b8d1603f42b4929aaa3706540c88b6eaa331b6436887d69fb320e44a590251fb1544e31985952a23118481c550da5e61ffc34995098e66)) (q (ReplayFast.packedGroup 6 0x4d42a8ecf6d1efa12ac6a6551b8846201293dc40324f551163818470a82b1c0ca0a542596a651145884c8188461f2c6404d6182ee012a66dcd6119b635ac0948d0299b704ac0968cdaa7ef217c10a4d619b2635840978ce0a7c7362c9f18e46a39b1a1416d82149de7103c7db4ec1a7e22012754c35127ed346e18f91cc84cb016c1324d119d82344414482951a353446688828f1d513b067608d57050e3bca021c4030086011ca1254ffa8262c0430b8afca9c3064c6fc54b187d60f941b3542f9c8e50bc67d541da83a327aa33cfb328cd52be36985a0a92f06a431d860aa2cf407c8b354519ffe51441f65347a68e2a62a46c69923d1521e554862516d94dd61209374a8f71a14207945f8d42217c10b54559936188c6415445874e2d1aa1bcae70c4a326aa14c41526b9507630b8c9aa61b1a14207930ca8372c0430e8aea9bb3383469381cb1bb1504e30f862519a9504630f8c9ea80f0044a0953ef8dbe1b543eb534d8026001c0c34ff1a6a23fc49874fef88523fba4a4c0dd0ebe25249a8533d81ba1d7c9a6525ba4b6089263cc67b21061fa2513d33d18f11e8651387a087870ef41e1832aa4b7223c1f651eda4b647b299ed51b28bd223e1c7888e97db102c5f64027a67a009a9eacd6519f604a46c553cd801250729d0c1eb04410476004800702394ca601d80b2a4b70064009811aa3c73f94a088662a30b059c62750ed89ea1632871d45b2711434e15882af01621d0a013c02705060544a70867d18ae434c711925b25a21f92869c23717e5407606a840f05f53fbe7ff93d49db31a4c979488f82b2222e3d2832a841b0fe4337820c910719ec2e8483d834254f205ec3bf01790de60c88378853708dc03f83b10535209e1d68ca08f1b0a3c76c42d78d2a44f214dc78d05ae222c4478883104e0a6c3c793288f1b1e243c6829b107a4ca2752c2371c4532661f8834295cb197c871481b857a0fdc40d433589d2461216cd4af05b10b56444881b066a0b523a4c4072741009e0138baa86eb0ebca1c9280804f0dd47f7802702a24f344038ae50e92324c65083f5288610c464c88b28e93049c2138c710fea478c203842705820fb4752867d1fca1d22752c12721d92b961ba8027084e0b047f7815121a63a9480e81511d4a109c1608127080e2b941f6874921d93a9621386970442545c1608151034e4c9c20383ed06fe3904609cea518ad2b961608427080e0fb49e093f5257e40443d2811715ca0cac00580ef18263ff23a4c4071ff21d243d0c7a127e54f36013933d824e101c9d090ed8b1643b472353398746505a8f1c01b002a4ce2875c1991be1434e2038ffea03b289c806c40707d90dd61ba8baa9f47056c331437586ea101c0134bed87464cf240bc6790a7a407429d47838e0e1efa361c7831c950dd6a5890eb07ea009c0a8881706ea2fe45f68fa3188d0dd661583f5081a0dd440393cc86eb3f6433d86c310b220fc66380d706ea334a40bd1e321d6205c7f7802702a2049c8064817a1d63fbc013881721a53b16a0f8c24902f30ac40384291ffe1a5c1fa840d086622d442a941f0cfa3f9476281a7102e335a869d3a1004d0cbe1fc832e902f0f047fc876f27421edc8698816a7971a2c65c5387846a50da197c32f283d4cfe7fc876f0fde1f3c9f59082a363006c00a811a9f473e8c9cf500d88521a5c8e2943107f24e843b78ff9100e1eac2198c93116a227480651a78eca1dac9f84fd988523ffc7ec87eaa29b507c66b4ec58d2e10a475291c529c60fe4093842d116a2274762876f1ff21eac806d51728fa403486f50f78032004c08f50eb9fde3282869c7ef27d64fc23e1c90f0f854076230858c9fdf4a740134131883a04c2572c74915c932667d98b7318fa104c64c4fd98eca40727ddc6790cc614842ec4fa390b220fc1ba8c4a9d671f4c89f4d8d81d60ba23d3c7a70b3a0caa6c0cbd70fcd359e4039294993350046694c93994208ac63e4c81864e0e5a638c269083e40425a8c31b16a12fb606b8c4696a30e8c99f4ae5858209b418586e50ece4882194c32907d9289e36f8021065527e600c80ee9227101c40393a0902f0e6c1cc826f07d6521c17746c387f2507ca14461187ea18422a9c3af21ba4a021e4c22d045e0ac21bdc0d71b010cc627e855d0a9d0cbe0b68bec85a7090c07582ec857f106c098c3ff087d009e5f98bab06f60f241698027026108ae1d18c5682630fec4038ca1288610cc4598fb3288a334ca448b72804f0b4c1bd880707920cc40a886c315ca315c9c380d513f207241fd82f5086a22cc45a902510aa4c2c10286510c9e05840b48b5108160c6c197822b057e244c9cd80f9026a04c46558497004e1f049fa87730aa6205c0298051267d154e2238553144d244e18d84351166228417a818b03520694489933f0f824fd43bc90351c8a306622390f696a331c42b494ce95cb05449f446c387923282169c6c301aa054416990d306620f241bd880704d21b0c1698ae50782107c1fd8b73081e10cc45988b51f6621549e5930b0576193c10b821501f2062c18b87ef25f52b9606a815121a603541fd8ea5086a22d442a930b040a193c0b28aa71f7603f457b42d387921b0c06a83fb02a22d4461e8ae5078232046498c1905f615a41ed813505a620ea640c1271ace30648d38d8c95cb054461e8ae502ca) (q (ReplayFast.packedGroup 6 0x38e4390805f11a557a636a86cd089e1134af484eeac5f162cb16c0ad0b0d40a620e880d205158ae2079490ac531decb13c115238958962c584f2ac4719acb0849e9aaf63ed49ab49e7a10e27a420789e693d3421c9d589e892f306644bc56218cd60fd4ad65597ab2e507ab0fc44d2ba239d2b0ec4ab1a7d586e470891cac2f125cb0b5619a57e2712b0bc64d2bbd41ee83d8430aa47548c48c5609880e1faa7e6c5590d4128b67e6960893a728b44d5908513a527664ec935113695856335894aa7df1a4c9f75613889e114c30a8eaf29fd268e34186851345584634e88eb266d583e42f869c887b0edc21e560d945a159c4b6515782ca078a69dc98b0c3e28da69ac6db0daa1a5c21491c51f9a088408a877b22ad16cea0f88f90b652e4e69a8b931a754b262ad92c89b8b37146df560b8d26184a8b7c021002e0e248b756098daa1b7cb03c7d72c0b10a498d4f3d880a0d8a69acd35095612dc79e5603889a114c3dd96018cf61762affce5919fa12ac72f55fd88a211343b780e92031525e34a9496abf7113422995f98cf6174aae8c44f1d06574424e8e9aabef4d44afac8eb0d4557ce2b78a02abe328640b3897e9c670cc4812885299ef33dc719559982ce5662af7c11f2389195642e8654abc719dc22884532bc5571633b95c4abdb177c72951078cee441aaf5c5850e8545b6855916cabd302c43a24f319e623c62af3c68d0c155796aef8a129d5f1a4c3054d779e3a3abc1688d76a16f106485b55dfabbe579c25395e5092e1b54366844d0e8639b2af3c44d2bca113c73355e5abbe126c259844f2ba239eaaf1c6910cc55786212931aabbf577cae88e90abbf578422695dea2f31c6c8bc54eb884653aaaf0c44f1cf1577e24e8e6a8f871f0c43e555baab612a425f84b51eb957763498662abb7126c2538d42abb3499c5004883889a114c44155d78966352a8dcce6b1cf2127c6824f458d0a104c7a251578daa1b7c0d4915688b746e422d55d58fde3a72ae9c4250445574624b95cf8daa1b343a14c05896e301295ec31f08064af22d2c5a51215144606b8510ab93572435055cd90ae23dc2d855cb87fa10fa512ca250d3d57263418a2c944b1a0c3408a24943b28742ac8a2cab8f159450455c58d1e3f92ae1c6a70d5a3f92798cf310bce3832ae0c6c70da21dc2adfc129010d02260288088aaef1a4435c528d974255da740c7bb251939c601e8fca8bc317846fa85e31d0117862f085df1bfd37167388db90b4e3712738c5ab0b5239c2651c56f0aca328aadec6730d6d56ee5d5873b1965204633b8810ab7324647cd45ad8b5a28c2899c03b09d244ca914c045245145ae145916a983308a460c46c584521e6c1bb86c51102099a7e1d047073d253e7e18c828dd31ba44a755b78c7244e2adac5f91a2d56ce917857f246920462008810ab631c1c7df52498e461cbc159434d869a4922ad7c679227744ec2ec438b87d60e2aad6c40f0d0a41fa950c10725413b0620f8ec0ab5703f42b3947a8e1f0d5c38755a988063f6ca5c877a8c07180c94155a789fe14ea030c06101694e1601493849ed30ce47b44e339c4a38cc1438cfc847f00d411f55a5a4d61deaad1d4751f2d568633c853cab3f348424d8d22ab3b198432d85d09d6b0a4475a559b8cf21742a9ac0132a695666103959791d61a72acac19108264732408c8110fd13efe33986311f7d4a3618f83bb2519564e1ff91e4ab23109434b91c50442067ca2d558f9f3656363c989311239562e393848ca4431d8c91055898ed21edc3f65587901a4222768c1071da156161fc820897432e8425b84ab1e0d4b9e33892e6a96705eca59542b882650aa41ec3c1107952ae0b994aaa7c30b249f053bb8ce64eea99bc3f9266d53e60148e2aa51753e494542f380d20bcaabfc3f52afd35066a084af1aad560e55e861f17e156061fd820aa8cf519c7ca557fa1ba082a900c171240155f669282871d9950a607d9428aaf7103c9d554a181f65282a0ac011000e03b27a2d3f70d413d0629994149a6f41143044d359a6a127469b4ba19e1a127c78d4b939e82127c7a24b9197422e4430b8b929743188c30e8ba08087010c239555daab65572abcc3f520fd55766a0955d1aad55de6948d21093a348aabac6610cb61752ab9c3fb041155c620287ecaadf1a8cab6d07b086955ae19190d6aad3055c0c0548588060baca4282ee88c713cc22684630dc9559e06483ecaacb0fac18f944caac7002c190817529d947062cc91c0aac333ec725828f1c611ed619187b49ec312dc7b053b987f64ee2aafc3f50415556eaad8f6b093e3dcaaaec49d1a91556e25584b71eb548062ce9200905f20bc0cd55599cb6555e74382971a05555682d847120e21c1c1b255538dfa11daaa8cfb5261d2b86aa88ae10c3e325aaa8c6250c2e2b8a021c0490085553e5b6861716e1428620190a0a77b0fec9de554d880a4cac3f64eb19d623b3c1438d26aa9719f429a5549aa922962a92c22d2a4955269a88a5e84271a144148212aa8f091c025554581ce008aaa1c31f08460e528e0c321238155063828fd0a4030c8490042db8d0a0b6c109541b87ea444a3dac7b521ad49c6a0d861f0c4e32c208dc009000e046a8edd1db14a917062e09270a3234fd421491910441508e2019422aa7b32349a88bd8aa4b08bc157552390aa) (ReplayFast.packedGroup 6 0x7630a8283092e113c2268a47105613cc2aa85810d46246442a844f1c8a38c4000801d1b16151c727401d8aaa02f40008017003a03e409284270cd64044aec947b131d20ae1418497024e0004227844d09ce0aa40a4882b1c7238d467c8e371c7e00ac85e482b9c4633ec2279385105621dc7228017003a45649254977892e113c226936509e21ce4154858112ee25fc72495c5147e113cb098d3b0d264a4a4bfc44f0042005c22981bd037e0e24349860892ef2704ae28a3f0cd602f4b19897f13063e6c48e962712623e4c4bb49c1ab8a28fc010800f089a3c0c8e2853f027619ec3ef87db03020bb44e081671b893c0e05e9636944302f45004a1981f2545205ec80d026202f24e2c5e71c8925d634b8a0c8cff0edc83240f183223d1205ed57d147e02f44ba80f10aaa000433589c5141a19fc3498d3b0d3a246442a930b12d928364069076936b1854af2497581e22834200867b12ea201c3f58a2126f657924baca0d2afa28fc05e866b1432246442a8f0312ea4cdc4da91f7901a425a781d57d147e19ac50680f10aaa02f450c891910aa19ec226845307f6560410480cf02be17647818581267a284c3ec961e9e0719ac1fd820902be57ec30a935113b23a8c4bf4a21880202f4078957d000220343f5907726f647da50cc0f10aaa55f4ae48a3e941b283405e957d2c2e284a506c0f100024dec200880d0fd6195c83b49c1938228342c08a190ff2288275ac3fb0fc53a7e7818eb51a55366e4c589ab032628da50bc37f07d920de41b8a17050a366a516ca310c2e28da4e5c00127ea1a5c51640bd901a02f4000841d10064fbc4cfc41d0ffd03c607889c492c300042278e830a823a7a078ce4701e215ac067844d08a2552c3ad84012afa28fc2b2866b07f6082c42c888d2596272c406927292b3201c942456b88a2113429b95a10a7103c6abe8a3f01e215ac4ac93771d1125664ac95cf01e31b6c36695990ee203c47928959a1ca000479340f1ab322564226844f09e2494c71586db0d9a1dc436a800f003a1d1405780f11af227141688f2492b3267c2769599001e0074078942f12c22564ae8c0dd1af1267e007801d01ea267a778cd55050e3bc2ae1c98b0c4a28c24cfc4ed0295263e4cf9351131d5666abe8a1d147d563602a90beaafb000428b516f894612f469e4ec7aafa38aa50bcec705123c02504d16f0441280e05a8cda8ad7280c50b856b1411280e2ac855f14054a56a0b957a9d4757d499b49998c4a566236fc1152ba50f0e06781468003266451f83c3143a00041e189991a6a28fc2aa86150db61b54228844d0dbe19f429b80cf01d2268c4df88072b1a58ca4dfc66b0d3e246442a820b07f615944df46df8786266436f8d35ac1a28fa4ccc3c311a7155497843c3ab8a34d4af48ea320520f0c0008615147e2714b1986a31232215422688d32b8619f494a8e752ba22662469c451089a57641fd866b11a6082aaf1c40f261d34d681483c300021854af18a3f0a7e19f4b19853f0cf634d2af4d0290786000430a88070fea3f943578a3f0cf619f4af48d358d46246442a95d9138a4c849a88f9712c234d4af855e9947e1a8c48c88552bb22714ae1c6a3123221549a895c2abb326ecae3d35113e5570eb10899e9d4740a400095c5147e1d6c30a8ea2933358844cc55a18db61b3433e8770ab1b4a143bd51d38802474a99ec451089a568294ac00f08a2113400e85350a7a160407651f78d26192a1e1c3c31c8d1b7e36d86d52c510f0e36d86d50ef64a541e1933d0db61b543bd8427147e000430a84070dbe1d6c751c7731d451b7e16083ed0daa1b340108017001e1b7c17782eb02760c348fb826904820caa99ec0012b86391a739c40d0865234e06790188787571420386db0daa1dec739801d001e03bc1e18a3f0b1658cc4698ffd0fbe3a3a751d63324cd0f0e16084270d9a008400786df07fe0ba41f68ea307863f7c12c48d38d3258cc2c588d31d1d4b7e40687489ce71d243fa8e72a52b203494a5267ab1a1a8a4ecc6db0d9a1dc4a9689d8a2db114422684530b861704b00514382ce4b9a85dc3fb26793a8e20092de8117113c226808a9d433fcc10b47f98ebe4d0a000c0011c921fe4739c67d1fc91fe62278e450d261fe4af68a3691a71fd47f2482dab8a28fcaef95c68003571451f95df000257cc2aa95c5147e1b54366844f089a13c42778745015e5832045d5e909e1000672495c50db61b543bd82f511a6162c0938587084e28fcaef86cd089e1134229962f26ca1d1414192672bb23a8c3fa86091a7607240458e671a0200ac0008fe5105a407c8a187db1cfd022eae28a3f08a6113c36a86cd26ca1d141418ea30fea182469d81c92bbe11347508001011620ac8b68e729d43114c22786091a16177c51b408b8fea1b5436687450506577c02a802b011642ec416901f1fca450c3ed8ea09d47113c2268ea31a1a39d4741802b21755766403880910021a4caec8d3aa4cf571436d86d50ef60bd4469858b0d9a161cb1793650e8a1fbcb1387f92c62499cb1bd5c5147e58d672a963390122802b18d5c5147e113c010801708a658c469d562fab8a162c51f844f0042005c229962f027a34ec8e286930c1258c630587d30379234eaef8a131d0a113c73b95c5147e577c36a86cd089a13c427795e90e8a34ec14182a50bba))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c73052218ab64a3a907c3f1075a10b2121c0a504860aba901c7d30d26435c4e0906ca3bb26fc8e251d78f76480a8e4c727232d2a462ba8a90a36709a483251a98af6159452751a78aca15bc57643138626262c1864d3dabb634f28b6c011000e03ba8b3d37f0429189e342866b0c4e584214fc29f29e9456618f83bb06c544b633880d72afd443e2068ff09c6738cc9cf50e385924882868c1930c3e4732863c425022a087285fcfb52109210e4218136a17b187c34f508399f2200281ec10d000128fe3408a3ea07716740d9860c9fcb1f3c3e486e49f83187c9d74f9981aa47ec990453f858214fa7c9c2c1207614fe1868ffd0a7e0ba2781c68f101e10744004ec18eb654b2732c5d5221e1742731cfb31f29398634987fc9c7f202c700c4050fd137fe7d990849b8b1a3c33b880119f2200a2d9c66f02da16ca30dc1930c35366e16f82e507d934ee39287a50dc924f6911879b10d624f43e24d35814e026c0114d0d818600fc0004d0ba8724c2a67cc72b0fd61d3c0c44ca382ca0ebca1c8204809f01b42474025809e0094adf4c798a7244047154a3f8cce1a7a51bc4291fcd28c634691b4945b19d42c186ba944b1a149fb869c9443346c3eb4a1d8e0e1fb2509c751018e140a000c0011f8128260008ec094030004ac849f38002508a4f7c0012a9927ae00094bc93d3000487149e7800251424f0c00118f1276600091a693af000499f49d3800253324e5c0012351270600093f2937f0004a2d49bb800227aa4dac00123ad26ae0009460934700049f8498f80024a2a4c5c001218d1c060008700930b000499a4983800240f24bfc001265525f600092b892f3000495242f380020bca4bbc00121a125c6000908292430004490418980020622372c0010dc9008e0008022905f413c3688502811b01440e5814f105e02324b6c13d296d259603391b292c3567c25a84a91ccd06162e3818491ef00f42394279a3ba0e6413c408d8052014404648df917a23461d193d6919f1ca415294f4919b015425488ce9107159c7cc4869881e0fd43359475041520b61d789e89057165431885d0840f059c10346e38af641fa36dc00105de0bac06188688dab0fac1f2835e8d83000407095448beb37cc67e81cb1b6d151e5598b83075e2e3a29fc0010e0a431a229c00b2259113e2ba8ca28117000464093f2801f0eb421a4001801e571451f853f0a8e288400086c10bea1a14986869f01f2245c4918fb3117a274caf19618801f151c4d595c5147e003c2278a2d0d0a288430a853f0cd6114c0af8f9710aa24643508555011620b2229c6152bf5113eae28a3f0d0a1854007853f1442113c22986930c16062c7ca8fb3122e26d404585550d821a82366c3bb241d1b06ae2866b147d17d64d585479396003a05ec421034e0eec90f4021822a4c7a00ec8f711bd003e05e800f2b8a58cc51f400f801e007200bc57b2add003e00b85f5001e151c366400f8c2a008400795fb11061eec0bf45478d8217d405e866b123221549858547137625f499b89d72c0654b40af876f25ce27ca2a3c66b1232215449188bd0bea0fd4104815f086a580c2a346cdac1a1a8a360c01712d917d64c58a2107ea570c34c80170bea25943f18d352be917d62fa8167146117d651095c31f2e215448c85ad8af61a8a2b5d1c9123114fe05e9632889b0fc41d78430837b109493140898d2a1b7a02ec68f0ff9005e00b801dab8a28fa00bc0170d320074aef96170c96577c349916c803b284c00bd5c5002e28fc00e858109d258bc724401d815e1b543668745017a58cc227844d09de18547238a1d2bfa19f42b5853f019e268c4df4017ab8a28fc00e80170bea0084007844d0fe2017472b8fe50cf61f6c0c08e610b5a36da02ec0bd140228fc4c580bd2c660ea44f7866b07ea1f4c69d8a25146e245c48c8fb310aa55ec3f189ab146219ec29f4017ab8a007424b808906d628fc000844f0042005c22693f5084620143498d3b037e487c0de85471cae396467e8df31cba01744688647119a1b042d191668a8f02f44c58a01075e27820dec021002e06fc6cd8dfe811300740008021002e02246858e6327ea06f46ff854703a226144bc897081130004010801701124fd40de4089ab8a28fc0448555017a58cc00093f51346262c2a38d3b0d46245c7d989e71355151e22784532c15022605e95c5147e58cc00e8497024e02242a38e011a1a39944b081d113050226227844d1cee39a46818df71cb600ac0e880888a8f201c226844f09e2185451f8001143a4fd4afe89a30ad6033c4df44518846200a00ec01d089e113436a86cd0e8a13cc27a85810b0a11442fa8a3e88a302f451f96330c2a15541e7800108461a8c48c885508a2195c33d88050fa6191a228c0bd079e108c2a386d507a20c7c19680010042005c22888050d2606fc323839f24762762228c6e30db61b5436684510fe2478a00ec977003a151e000842927ea1a5c504401d92ee1b342278021002e113400e85f5147e161431b84f3037e151a2fac0bd2c6900764bb80010042005c00e90cf037a06fc1c185f5100900764bb86cd089e113400e8a3f0b0a13cc2a3d36d148e20aa00ec80712ee18541d0844f089a0074151829d09e6155435189191246215445e8cfb1c8a1604141849700aa049c05e844d1c86388c21a95c7217d) (ReplayFast.packedGroup 6 0x22d442a957f040a19ac0b28986825703d4a5441238b064bc207ac80b1349006e4a989af024627f400d812b045e08b405582b312ce052a00dc23107ea003400d80cf01ea03b499e80ab0b060e840a480f9079221a4abf84310c9e22cc7d98217134d0f2633b87f2824727f41e48953135e1b5c367822f045a434c1d08a3b024625a443483f5086222ec476866b2afe033c055814b27e21554350868313410f264a989af0dae1b3c117822d21a60f041e389fd2c0a52a41fa8a3b146619ac34083c90dc625a21e4c697085246e436e86d70dc20f243bd83cd2c0e20124a9c9af0462254a4adc6730c91254e4a9895d081626544ad495da6ca25744f284131dee265a4aed32b28c1254e4a9936513662574006801f07920f041dc897b13aa05fc4e749539366003400f840f13a2254c1e483c1077225bc0bf89cf1325274620689d11def589c0954eaba1120f3a6adceab2a9a3bdc1438d5aaa9b0a541448d1caa4b10143df550d8aca1dd4083865128f526361f8898ca95352a44fe54df875a4ef2a54c8091475519e2018d1aa8b71654318860ca8b3041c54b5451884a4032a27c24527912e368f780450bad2e165c68b091e8a2e1269bc8ff1a6d4bb633e87eca54f4a9c97687fca24318dc89051ed849627aa13ec22d00460b1c4bb920904f9099637582649033015c05f8818843301a410c91eca3f301cc8fc4219823e0864ab3542389c21d1a915c14f24554fbe32f865d2116513ca8853eb800e123a9edc6fb0df21f92292c5250a324dfe2da8662a4230d5c90853398016001c0e152f58d66139c32552b9881e11327c9c41f05820c3413984071f26537c4be4f93880e107c16090671f2541f61fa907c9d671a4c75952a5916610ca944c3f5116622d47d988551f2a073c1045261883e0fac1938312a3af159caa64a378d2e28da8e9c63523ad20b61f8882c840f19bc10351b18952576a602c4af18090e2e1f3838a9d6706bc7594cf38d0a33ca69dc67327dd08ce1198d3a946318c4518503b8d2a40ea33fc4170cfd20ae339882a9d03101474051af8cfa562211fc6f7047d26ae1f489aa9427148c50951918ece4faa7eac4d3235d0fde2088fd485ab0fdc16a43d5aa2e51621b6c3d506d91e8611987a093af275c3a45153884e5432021d4450085420e1f3956497db0fc45f64b5187e22d4283dc687295140f634b91909fb3101c7ec50378d2641b48718fe49f6f1a4c7f288009bff1a4c6e2c401083a283640690831419273691c82ec9393454c81e91c48ca3103432786510a9e498447783d727b5271e83d869e937337fc48b499b901637124c8c4070ede4a22118c2310466005480649678dae1b3caf547f38dae1b3c117822d0d2202ac4c882b32bd61ada00ac42912ce26944cd822f002a006c21387f7024a362c50c87f293231b5c367822f045a02ac321937e8fe708bc718842708461fcc4058991138e394c4e6837106ee519a4d2c99b1ca90f2636b86cf079254940578742933721a440391d313f921a6404886914752636207933923e921a6403812b0dae1b8433b868f25e2447495c886908464a942f787d690d31b3c0958677100e28b400d86dd0a0608c411983ed254a101c2f7877128b61f92095c969024708c4091812b084a08cca2883ec825756444b3880912ce564433583f5025621a4105885512323e6c4d0412b92ce5644118822d019e035c06a812b131a266a095c3f5081e1a14b10843302563eda4b3d02913f9048eac890292afa048c4e489970cd61a149bb857b1f66269448b90371371048eac888092afa5644acc840d2b2255f497a81272b32048c3358231045a18444b38fa51336033c4c6c98d080e508a091c1272362048aacccff31321564697a8a3aaafb049c00a801b2bdd55be1fa95a2934b27244d28996aa9b03fcb0a49f187f24e7a4dcc0d501ae26e43a489f0aa8b168492c54e981f653362b994bfa9d25362a5ec41f073d51d61fa8ca2a8c3279420889c8a8b7007c37086b90b82388297ad2f528a3101c4d95439879a36da97ad4390d1e202c95c911d0cee1b5c36786e10fd21efc7ff863125e950e6347880b2572447497881270cee1b5c11886e1080a1fac51086370bde404c2c454238ede0bc27f9c57b2c4126969bb80fb1fe5259e1fa8433116622d47d988550416193c33589a5139a52844b353f78aca5882931c3f50ce208228d9c3a1072d16ce2c985b29adb0ee48d94b6b8d2208824dbc67521b5256e006801b01da256c5b589b69acb49cc6b692631ac92656205840d132a46e44e353f387ea437487753f18d0a19ac218957f116622ec0678fb311da085c35080f90aaa05124cac40f081626529f7c68d0c621ad28dcc22f046210948dc538581aa08129bfc74305654dee341869ca6cb10749b253778d0a52829b6c5b522e14d96118823308020fb22f0c5e11e614cfe14186d70d9e1d126b7cd7119ba0a1c6b751b9822a0c324b0c96123714ae636e86d710024ae43fe533d8156549299ac0fd297d4cae205840d138d4b0e3d58342a573109c3bd52a58dba006c35392c2a51715fc35a455387f2154a4eec66b13b9277e2bf86bc914b0cdc84d81db1149270e19b89de9367049c006801b138603b46b24973936605944b94ef39de610d2939ce4d24c70b44711525387c20e524e1c0d5138541a64d19068a477)) (q (ReplayFast.packedGroup 6 0x3e4910507382b241ca83dc40d20fd41ce03781c2a0d31cac9c495a9063e54627ffc40f2aa24212515c367046a54e2450d523277d0be645088930816097c17c49d98cf21b04236918693031cc47ff442f930210bc3358a2b0d062764adc503d8d2640f2826c6930b2a19ec3f287eb0f6e40f61f089972676200a81bc70708e133e63208cf89303260421fc41d0802201c21f50118cf608bc3f24981930210ba7ffd035092a3ede036939a9f2728048d74a3da00628d61cf83270fe528ce33d87e90fca0f8c3b487630dc2260c86b87f2945f100440687e89447190405684610b0213e250dc4230f962012508c59b28ad26f69fa85950d2e4e6c4de860c941f029441e80990045282e2c0943e844b1a5436e8224940f25f44cb8e61084e4e324ffc7ef12f514de23085812b3a14da4c9c429132527b6349859508521b749fa822505ae26f63098633248926de21487d3234526a62b2869a8b5b20242d649a1a38a2676088810d0045262607c854a930320244ff437d82224c621b6c36d06f925ae33d89a092c71a5c4d148d5807a4ac2217c42f1479208e2c190da885f08b421746d993864d9c3f245e986ee44a2289c677101d10be21789fe8a2312043a1450fa38a491481e44c38d1a516a225c6d7004611b42e944498b821f92217c42f0a26048c50d44478f763fe2222d0730bd110be4b5851111aa10bc28789a8885f144446a8449085e27b421486910a224c9c5088a2b131228d434384c2885f11241b5842f100e1a442888445088e10a48e2915501ee4e9c92286d90cea1aec35c85fb07aa1464783442f889210a422588b9085e0fbc4bc444ba38a03e428888d5107e2844a948988885f102c224842f07522622224c5110896111c224896312d6284451591c522aa581407c818b146a1a1c83d88e9104617a430a911c92c7144450889a912d615e4287c50f145523562bc8569140d130e22584470892188426188d5204a23ec2a593cf0bd1257e246848f0d8e001c23a490d88ea20aa287c40f0a1d235e30587312249234e2398471000e482a287c0fd1f25130e22284470102130a00ec50f003a16ba289c95f223a243446b88d30a25235e30a85112022235c5058631141d24364af911d0c2a15b428981c911ae28d43188a2e91af1a2451990732af5144e4af911d0a261a2c34489810c72288a289d11d0c2a144433b880b0a2619c4222844b088e1124455890d1216235c47088530a1e4d443ad87890fd6130420389bc8a27257c1fa8671081e112c224851292bf26a428286d98a22202c97880f7274e1cac2c495a50e9e03dc3aa86d9085245549d386910cee447499d87e51fce17ec2db85a092af4fac239495587ea0ebc8d09280915b0fd4952454d884e25e2289c8ad117610ca288c5110b0a4bc2288c511136e15fc2aa895512c6257c2228447089219dc4058fd901ee255c3b980dd0ebe144c46d9025296a15324aacfb7136e15fc7ff48fd832a2fb2288c9b70afe155447e8955133a14447db49b7a06e26da821c1bb0fa60b5a81bcfb70c2a18f43218a2f945e2624808c445089619bc0b395cd21dd400618f83bb25c526de47e89a91f6e25ac4db8fff943614442ae8a2a9fcb057c067943e9f6f08b44ff48f991f21f8a288c4450892536433885109f27111c224868b209a085a47ec8fd22393cf633a928a9def19d48214dff815a07ea6e2c7d30c1d34d605681429a1b0dbc76f4cf9815a07fa407c80f0d7123f632189890c2a111422588fd11ea33e433781670b6133e631e8a2e91fb18dc47e868b0d12288a47ec8fd0c2a28cc51a4a3b884625e2519c44b088e064c2f44a0d8d2a4a4a504c3fd2191280621383e307ca0e7c4fec7ef062d0f5e07f840d0ace1a0c328907f11060f5c966891693f30b7475449ef8fe625c24f4c6e504492496492854693cb2024b1049e1863e3cf24eec8eb13e12766224844b1155275e1f8816521ba08124eac763039d274e72b8e5f093a39624e8c9d1074a0ea461f49d195a20e8c57349cf8cee1fb24e5c03f13f206024e4c67713861fac3f283e1080a1c1c87492469387149ca2249c18ce2252a4d1c41d080219f44d149bfa7ea108ca78845293670f9c80049af884e40424d3c57b26251ebe19e87ae934b1e6c8ea47af8f5e08f2006c00d1f25268e0068a0c934300346e2499b801a37fa4cbc00d1f6d26560069036932700344e44987801a34324c2c00d2405260e006906892ff003469a497d801a3f924bdc00d19f125e6006899a92e700348ee46db801a1b6a360c00d0d81022e006808a800300340004971801a28224b7c00d140125a600689ee88c700342314967801a27a24aec00d23c5254e00689e0928f00344ec4941801a275a490c00d13a521a600689ca8fe700344e046e5801a26fa370c00d13451b7600689848daf00344c146cf801a25fa2d5c00d12f90f26006897885e700341794231801a2502117c00d12e108b60068920831300340c441cf801a1b92011c00d004504ae02d915e81eb251c3f4400d81ea0034116822f215103d699f800c803f073c0ec8cf0803716ac018922a802b16040a5400da6ca27f44a9801b01ea04ac00a86cf045a388c006801f02fe270c6da40159caa08c4006801f045a1b3c0bf8db512e60054939957f0792277200ac7e100291b3e2028015802a3ffa1e4c3f50862) (q (ReplayFast.packedGroup 6 0x189caa653098b8a4c22313c6850cd61a8448b8fb3192a320c61f94890c4e318c7598ae6aa9b068cae18b5283473fccae1869916aa19ec2ca858d0d26198c0d18e850c6a2cec7518aa883470fd4335867b0b2a18545b48b3b1106246442a939f1f2e4a040af85d30d262aa45b189410a0211b40d1913c96ab570c5aa85778ace15dc63f8ff316ad2d56ae18b5528aa1a8c48c8855187e2d76a0f8c9a96ab19ac7f986990b1a2d54351891910aa5364aaf80cf16ba1dbcae3853896bb2d74a0f8b3496ab1a645aa876f2a56246442a955f019e571c9844b55aa9a246442a94d916ba188c5aa55df893a3a0a605c0fb1815576e3068609035a46b2aecc6352ba7235c8e255cf88da03ac29c55c98cc2552aae3d22f05d957162c68e8491af06a434a88d7223d570e34c858d0af65814ade55bf8dfe1d0a922c5f7248956f69939564a8a30b04a2855b981ae3232ad4c5fb22a95696a0f8a98ab4739dc743849d095639a401e8d02ab43119c27a559f8b361d9aacec03d008e07ea9efc3f1283e0e8c9ef545b8cd64e461fa907a950357fc01e89d281c7516c071802294a34e4452881651501566616282ee811f0b040475591951e2a5c5318a77020e4c3284fc7c9213e0caca5c897cab131a0c910557d879a274472e509f8d8e1b2c364832b213d517e342945eaaeb183c922d3f5248a4e6aab3c709056542ce402900d0e5e42caab2c9d1079a396aaa8c76b131f26ec4c754f18eaa032c28149d1a9e22744631554d9f524e34350553f91062da2a84cb53273a1a1435089171f665422a95cfa90d4154a69c48802aa4711a40255509a6ee3042a78c9d115b60ebc61954e9875231caa5ed1e70ed952a62aa86a0a5732a3c5318a5525722a0a906c6592419295ea3d8a56a60f4c1c54c476d863e0e7a3b3c76d0ece073aa2dd45b00454c1e3128a549087210c3514f59a60e3014b0e8f58a90b25dc06649e9884a27a2a30c46b2b35516e4bb9116a8af12140e747a98b361ea29f5c0190b3a4962980c3c70482026498048d187e223420d1c1ad03454f96666862515f14f76192900ca79f199c3348cc0a78b2aa42268b3aa7770fa4a8b8976a73b159c2b88c84a71b159c2b88cbaa70f159453041a38346008a9b2c56f15294c662ac8a8aa54b49743065299a4ba44f2414c68510524dda945cb01266e315293ec6d525320d928eed02902b145464068158a03b4a740ac4ca984ea52f24e0c3af02ca4f920accca9193e2a6c4e0815910161d246688b71203a2fc2839c0d505f532a654d89c102b219dc40593a71fb23fbc4c083ef080a41cc9dd8ca917e2315458080d502ca081442c883f22a204e4658807521f715fc230863d09e132a62aa8ca90c7a441a839c1591382202c7f786771fb22a6c6688bf119aa15a4337894b01f243ea4e0ccc502b2202c64f8a9b0ae641cc2a68407299a03e487d89c09de703f477951b99f660fc41d793dca0e72a6c64f9073185253a45b8507382b219dc61490bb1fb22fc265bc67112a9328e839830c938333145f88cd116e203f44e0481ba322073a308c88907e2103415e953f1035056666c81591012327a0acca9b23ba2a6c64f857b2516056498c866b080e2a6c308876f193a215448c8f9b19a13276335927d2abd18463358c9d1f3632dc30894cd081603e498f8c6e993b246442a94d91989314e38482f096df062c5f648e791ce4882488c19d224e00120acccd9193e2a6c4888a9b02b2471407c857b2c2a2fc2448c3f30af619a406c875f18a64efc329851511ca22f44488b6e98a70fcc48c8923111222f45b7d2cf07b64c3a57fc77522051e8e3d189bf82b616820acca9b02b226fc64e802716de201cb15840f237126fe0ac8c9f15362446404857b2631056695282c115361094806831902b22bfc64e802702a2314c40383f1075e328c0b2843501ae22d4661889d25863fe20acd2a50582109480684070d2e47148aa891102b2478c37281c3111e26fc83387790eee1fcc8c3822f0ed654aa9a2c1c1144e37c299fd3c1267b1dac3b281cea65753fc86b5319ac422dc2966ca271be54a9666c928b9536327c61483d719a1237e3ba92208f4b248c1f888de871b0e343d29508a4eb54649c4527387f2082a8d1c88311d653628b6c6750d56198a86ac03d0405225e8b690d490cb190c77b48638c7e56f242fc68523450db6441885f29110bfe67b893b0dfe5022108c36d04221f044328fb300ba225c459877305fd0db620783a90322084443288631f66225c45188b306d949561d78c54a1bb1d6ca424ca98af215a46544819a1ba11da217c42f10311b1621786c4903f10bc40f4005885e0012409c42f10252076217881c902b10bc40a4e338d1603f4719515181024542895c4ef0e6244aa915c0fb026a20e441d8fb311ba49d4a50520b8d063342901d39d286a0ee4a3443d790121dd41eb42ffa68a0bfa8f1d49f115e070a57ac68315e94776668931517e14756230864b2ae92886a168a20a37322cc7d99401199d468e3418b64a30f53fc3238e48a2ef458c99b50f584d253ac07c90f4a2bf10a42008975101a4f149199177274d20963458824a253101c4bc48258eea041c842882524410d064269387068143a632786530f7654b42eb875b24a9437600585a0945710143ad87d91455435e3238e96a1a70b046388e050ee6) (ReplayFast.packedGroup 6 0x3ec5b44623990a27c461b445b8cd6188cacb4137897e12cc69f40e381c604dc106c809151d04de07188070e92038c4038699026e1c349ce867b209a3f643b2876b132e109c2c5845a826f038c4038699271a162c3868693041a503409b845b13764bca106c0e3100e1c34844938d192a326c6318c3f2b72083442988591f6620fca4494cf16a51c3640480e2826f03dc4dd870c81df577c74d40e3826e2a3c071874901dd1c3607b91c512ce4f3486c82c50e9e3f5a2f8c10728bd03be0718699026e4e74a0740e38be2038c07791ed2a5917c609b85f1151d193634a81a913d117c634980e3058204dc07784030d3236349ce858b0be2023c8f6864d1a3618ec38689bb20da25f43ac865b214255c2386c403049a1ee4a2782ed079e272c1b2464d8cd6193480095e1192a54ac5a9891901fa517c42a83d308264e7c62c464da86e3a122f8c6990af6163434980e301de010c8f68e890be226ec8368e8b201e43922f8c403049a1ee4a2787470e19038e09b80e3151d133e4dc8f9a843319ec8e940e38432581407784cf1ff21ee40d180e30af617c2071d2010c7640fc09080e28be3581409b869902422c9c59044cf8432581409b866b2a11116e0908b271b25086634c869301de08642ca87bb2a5a19ec7fc87650c1218cc2c786630a06284c00480110196280a10cc699026e03bc2ee94370be214143b78ff90f7208640908b2703463654729864d08b615ec6c9445b892e13a426784db09ce33846c88d8f1b2e015438e802b08b517c609b94370d3203bc9ce86a3122e24647d988550be242349bb8c0d1812450c55f508d969a2a8c8a18b488be317c42c58e84981715945454b27964e302c5a54b2781fa03fc5934fe188063f8209bd08d01de363409b51ed8d261d943b589bb12fa41b209bc13726ca437e34c940aa11b423409b866b21be1854ac89191ab524e9a86fd08d0c2a04dc33580ef2b2217c63498429238a4554a419517283243dc9e685f112ee032c33187df1fad42368c8908d026e03bc3a4960524021dbc7fc952d0f72068c09090df207e038e071824b01d611940538d60a1bf1a649a390dea323423409b866b01de1dbc7fc952d260e564410cc693264e08648e250df95225712846d08d026e58149b2962114c5423686f80ef0c1316543dd952d0cf61a4c3b2876b0ba217544be908d0c122844a2b50df826e4c1c34c858b26ca3a12021c4710e0e010a0d1c7ef03451ef63de9460a1bb16543048071227904de09b80ef088e2ffa4b3d1c5274e03dc87b93cd12cd2ffe34c938d28152d569a480b124b904de5aa80ef1b1a04dc7f98bff12322154820d4d916c52ffe3358ff316c615c4a954b55826e3fcc1fa8b550cd622ec47681371fe654fa5aace73165d04de09b866b1106246442a955f019e2d5407782c1080647140478119022e47b41744b5587ea19ac09b8883124622f49939190826f04dc16083f501de47145aa938d17fe246442a94d919752ffe33586a10ca632ec9cf80d710b2238486e8514826f0fd49938137124622f4219840b081a2ffa10cc42908064554a8b90df043104de99383f5026e46422d6c6dd22a904de8e280f901de410433588b51172215441f955f1f2e057c7fc876f0b5a06a42bd80cf0d46185409b807503fe0d5c17645ada7ca16b295cc7270c1d437e1a790dea32310cc821c40b081a301a820c699238a4e342c593cd21ee4364b028d6b0302035c6de8cb502ce2bb26c6cff90f721ecc2bb4b55884a0b0420191c5011e527c08c81170dca47b46c649418cfa25a20d1d19112f903be0778a8f01de068c5aa863320860fc44a090411232248c42a88bd1f2e23440af8a872572298c9c583a126ad41063358f9b25cd152e34184fd0ab2152a4a0cb550b2a1a5433d866309f6101c97381a30c6603bc8e295bd01f2525c88f847b12824d9482052e781de2a5a5aac0ef152e410c5aa866b1f35410e0778a82923f057ca8940ef8346410c48f80ef25ce19ac1fc888312322154ac2820b02be544cadc52e781de3252821c91f01de32543358883123221545ae491f81de30fa2d2c66b0d06035c27e92e70b4a247a077c57b01dd2b5e2b38c4c81df068c077866b1fe62b5c82193311106246442a94d91f2e057ca898b62a6633fcc5b450438cd63fcc5b48883193b246442a941f16d92b5e7f98b3a8aef1fcc4ca40ef8cd603bc4418923117a246442a94d90aee068c3198f9702be544c62488d1208631b22bbc66b01de220c48c8855124622f40d18c9d283e4cdc4688ad70c7619ac4418923117a234448c8855283e4cdc56b81a9122e40943418695238a03e42bb8c76993b19ac07788831232215420394d918921dbc1eb8c9d17f515de3e988950aee183a077c6950346471420393df0b2a18cc33d86632b7a032ca4b911f0e62121c4a087c9023e1b5c99e933108ce03bc7fe53df989a4c9c66693df18e556f68e286950b2a198c065904308524554a0c81b31cca48fc047554d8fa60e6a56bd32715ad189e20585528aef1dcc23d85508347068c54781a31522068c33585770d0a51ec35080f9122e248c7d988bd1f2a062c54183f111a24d5c5438a9707420eb40838a6d28ee29da2bbc1a314c615dc0d186272a9a1654aec554da68e1a8c5aac91910aa5692313c6990b1a56f22bbca830347570c2bb8b550346)))) (q (q (ReplayFast.packedGroup 6 0x3eae213949f084e0b048f692071f5603944c7c24d131d54ae34289171f66421c49188bd13a24d64631550983c2540e20f82c11dce1de4203800d0226023c8338325049d444648c885526a22c8a2a3c6852a050ec62a383b122211896312843aaa07245c48c8fb310aa421c9a88bcc8c4b25640f0443b8c4a10eca43cfa92a0510ee2b78693101a25ac21d94871d462ceaa81c8a116451896a8495870cd2540c349896b26a21894aca8bccaa13561ca844fdfa93e4fe43b58fdf285a16ac0898312aa1319a4a8192812a1206447c78f44aa1330cc406843aaa071a1442a8919277d2c5694093511629533e48c8855292f4a049a88bbe96431a4c4b5819116423e3c5125077923221544ded351157910ee349841d10021f3c3e49077137a4cf4162843aa9134d4406e91fa8ccb19944cd4bf7901a42246364653a5022fda28ac6530ebe1452312cabd0c4a2fbaa37c0e314e5516eab08b9ea8b333eca2bcdb5039637c25d7d351175d2c6e9a88b1a849f16ac99e82ef05da0b144bb824f039d506e34288a0a73b1a0c7e653658f4e29020f0d02903c115ae0e6856aa51f4e7494742f9874e0be200bc809002d14de33c853693af0ebc4eb52898cd64a227e6c6691f991b1602d86c4952315ec54852458bf2491251fd38d26c90d6e1ad95029413185c51f49258856249220bc41714114f7e37c900e84cb0a34132501d81c640726b6c41f1ad90fde21483f6a2cf103c8b346c58e3e1b12452c29311493e661fd8f98a78b0a4c92853b18cd61a72973c66b283548861d48c6ca1d310342078b2e95db1894aca4a4d95da159c526509f8cd60fd44e341e19f1e0782485d35117a116b62b2856f190907862d68809182216b44048c8d03c222564128c9483c307845a945f187ea3e5c0e693568b5b225460d85f10b5a2254a868cba912b43a42f885ad0d0a19a4350909f122e3ecc9d88693180e22543e98c210ee6103c34286690d42245c7d982150316409427e854908f6184c2c8890aa1d316b42f886690d0a4e4284fcac50be216b4334947b020e2be22d6c1e116c6078459786690be207842d6840d16460fcc7d4907e8b5b17c434981e1080e427c44a87d3084643a420686690d42248c45e8aa927a24f142d68b10a13f427c874c68316d1427e55486690d42248c45e8bf498b30b0c162850297eb3e445a3484995ba421c62c4005909200122f8c5f1182126f63f7940d12f917c664681e10cd20d3c2f886a08c134a0459945f1922e3ecc5a99085192916b61dc824120ca09c4973434f8d061a145a5434d882a17c21a0c40d05e20d021a4d35125022ee21a0c43107522f32178c40d261d078684f880903c2437c65d81e1213e0bc4610910f17d50bc60f0909f0b5a0a246108669081a0bc41fa8553189a10ccab788bb02ce23b466686a30c2a1822178c40d080e19a41fa907b086655bc45988b51176057c44e88dd11da1a8c30a93e521d2165433d933113a22b2c2ea8ad506361eac3ec834083c3427c40481e10d06427ca2d8c1a83c3427c40481e085134e9c3e487cf01ee10a420385ad1fb24cf43f383150cf61d5c91894b9069e0bc20f0cbff0cd21a0c7e6891910aa07841449351176d078633486831f9a245c8129221124622f448c8855213e4f7c14481e113a20fd494093d717e9078609386690d063f3448b90252442246c428891911ba215434c81e121de309a144d09f0d0619a49c841e18b2a19ecaee8fd9059a51a427e84290d2a54b43dd86090eb61d443b590e50c2a18cc956897d0586161c22a93f5137a284480685d90ee645940c58349069a057c2a481e11c560a2424f958ca7bf4e4456252b792322154a9e45ad81ca037c2d652218d2a22545f0877327bd427e646909f1821475e64a8a8f23ae2f628a3c4050f721f9a84fcae72442201c84493a701ee51a43e79061209a3254a1b880701ee1dcc33486830d3a245c48c891b204a2154428914701f24e6c0c581b3211210a434a953d18c6101c95b909ea443488464a52b7a86e326c0b381e303c20e841d58075256e2e3a910c6690d063f343ba8917204a52d491042218dba0882a23c0390281502e2d58feaa7bf03e48a348e78eea239a98cd07f07e629ca947d31915112ffe34c858b17fe4a3a9bbd51f0e89428e34988950fa6428a9a3c63322794cc60dd87d313794c1e531945914ed4b9e098877a9fbb416c7ee82eaa51f4d9472351d38cf211ac2e9509f9002427c401470d8e1a308407e8b2ea28f1a0c947443b87fe4fe421d4b218c4a3302098c2c528dd038e590813101c50c569c48314a2871a4c3f78612a1cb1f7c3b29258a1470c2c1cd4dc5835e37124ccc6830cd62662846c6f9288d40fe32b91469faf196432b860a9e930c8c99e4d8fa0c2363a4e6c76f139a3fe2773c69311293b3e27b84f10dfa42ba5c1cab31d462e0a6cbc2410dab1b547f54d958b2a36446c680b49b2300f401c85d29b1f56643bd4d8d80c6019c94947cd8f9a073a67ec24124f9339e823925d0735338615b95bf055d302615b82af0dfe428a590c80d01c52afe77f8f2f051a3b3a144ce2b05120a4c1428ee685133d241448eda9407074467341c5838a339c67e81db1a09272e72d8d03051638e24dccd2703aa33c24b3c2911c551e9e07d80ff15491d66342960f26ed0ca619487668e3b1e9c1f6470d81fe) (ReplayFast.packedGroup 6 0x3e446f8c5a94eb19a4340869f123621441e78c63032a2e3c1d581e503c601d40af8a74951b3d241b3415382a60aba2b5d05527e903c62018669011207042b582c1084e527c0788a8d04823fac9e480e52aa12a3630f8c63032a5654546456b8cd203c430f856b2b2a2d4a546cb0907560f3c6f94a7baa324fd253ac93b09024dda528c0890d32203484b932a869b15641a643ff81124a741ff456b97fa036459e40f18cd215ac07843ff87fe30ea304c3a125550ef648c920b277d09de1de88af0c120ef418f84030cd2022464f86810c3e1a7c48b891910aa23d413b8a75040e03645468a5d258e09348aa82c3124205f45e542778cd2187c340869f123223d442a8917080609dc963824d0586141c4cdc2071935251e18f84230772266a283c31f0f7629441b342778cd2187c340869f1236214448c88f510aa245c20184230112081c5fb87bb2a5a1dac3b2894723b2073c28392b520ca487c13b90f28a0f1eec18f8403074229ec283836697ef2d3406c8c0c94f7366ca96424d84820932528c17d02ea24844ce939a849b100c96382c308460c7ca5c824d04961b8449093f5297a4e6a4cdd2970d9e1f4413890648c133eb41dec3bd0cd202248148c3b0d02187c34f891910aa2944334861f0d021a7c48c8855122e3ecc00680f9022a4d54304499990aa266c64843bd877a26641ff83a10846401a4ccc0891d462fda283c15f13322d4a1dec669011230b475186810c3e1a7c48c8855077a141c528d28114f5141e30f86970d3220344b5818314a2191c6f743bd985a187c33486810d3e245c812891b10a20ef41ff42078b26081c0b3850687ff19a4340861f0d3e246442a9337187d0ef634b842307fe47148aa837d087203e40c581b1070a0e241de81e50b564fd403a8d8f0ee61204ac4945a9d47481c61dcc3b282215ac7515207901a0afa616cbf7185a19a4340861f1f7b1a7c48c885525022cea616c6690d02187c34f891b10a203644cc816517f52fde5e1885f03c12f0e48c8b5b90aa4a2a5a7c2c721912c861f583e506c52c1e5838b19848241721eec3f1046e54e41ee833e94bf425c86b49f7a6a229c22d8c61f256e1a7a283c5070b61271e3dd89e09333187c4fb40f1969e03c462f4985a946478a332c115295a431a2b5c559192107867e68cd081b3105486840898cca036404485f101b20784071856b03aa2614993866b24422a546858be2930b038c52f8b19262a2d6a2b5c0890d32078407180f301b22a245e780d5251e3ef20eac3f50cd61a1420781d50d3e271c2b591cc83c3022406c81e10be3202464641e18cd6078406c80890be204545f08c8d244210d445d88ed1f3632ea424c91910aa481a2f8c1e101b202242f8898516c6022406c8685109219ac4cc4849922e248c7d988bd1092578c5e1498583c2036404484270be20b042038fab13a20fb418c8b630cd6266448b891906f221549408c2c8be3540c5b1866b1332245c48c89231f66215445e85f10fa62f3c1fd8eb5250208246438c3502be1eeca968d6d063e10141b3898504a24b724ccc6850d3e075464640898112199606c8af281130784332808901c61a5406c8a3f12d6330465d8f9d1331199606c8b6301b219945fb841316412f0e58c908717852cd69408b34a40f4a04624513d90122b9a7f8c67b26824132525d1ed1495265e3af899681b33fc406c8a3ea20b55b47cd4ff18d3203642c580e301e6508258dcbeb179a1a0c7e686df87ea2c6a06cc0d90d2a1b7c0f04b1b9246102c1d48fc4933724649ce499787e63fc41ed948891231e947e6443b815e052a06cc0d908762aa22a4d5c1239d10ee06c86990a92038c2b78abd0b1610ea319c80d281d15260f080d90a922c6c06c8633234e152433486850d42248c45e8ae72bc62af2319c66901b2469c34286a1124622f42a481e11f56540c4e8935915cd189633d822f0c66399489e4549a34e078434986850cd2189440390891db2189c4cd896b0ee619644de885310aa3ecc81289190d3a18549f284fd0a9211ec305818b042a104c56d4625a34e1a14334862520ee1a82312c1e1101a189a2a3d1a70d41036606c854701c618944cb443b81e657421bdc0f31f7903662a380d906f610ec0718b2311222d4a1bdd10501b3151c07186690d0a481c2b886a1122e3ecc812908706f64a2433486850ae21a8449188bd123a24c448c88dd01b2578c3af932d0f261dcc7738c5aa5134a245e6437b8a8e038c903880d01e60dea944cee70ee62fac07e9588a40f151c34288a128dd444613482b4a20b151c53150c9883e4322731c3a9168d36060878bf58226008a598c269220a38120eac3f516624a249ab885303aa398a598cf9707ea4a240ed93568a8f18940f085471637201c3138997901232543fc8bd88c4f109c34992f30eee265c40087c90ef20b042038fab267a513c6c045478c4a189c598854722222c6c42a88b517e947b6205930e97eb2fd45a94b1ba77e1a0c58d45478d0a151c9df4b318c4e521c0f0841f0c4e189434287d31dce4efc48b891916623ecc42a831f080a54f47ca818b0eda0c141f64b31924622f448c8855122e3ecc33483490be317c47ca46278c4a19a40f0950923da3eac4e88b31277e1a0c1a78b370c4e2d02598c9191246215445e860907ea4a049eb8b30a3db1a147d5952b277d)) (q (ReplayFast.packedGroup 6 0x201c11980f10d3219ac662861f16c6064c1a481c1076e312484b86470c3e53845b143b7876e31b21a4c08901e204c4662880704662d8c30f866b06923eb46244349832618241a443b7874a0d2633f928082631ebc1a4813101e23f0449188bd1f223232098c089101a08cc329880d212e19ac1db80f101121a640e0891b0262187c20086471c3d04c60988b5e923719ac6348c67167e0e3c0b390d112320f4c87047f992360b2a3d7c0f1076e31b237ac6f50f5d10060ca8193167d0ede07880890802194c6628fc11232248c42a88bd076e3e5c877815f06d6266c1dc93d117350ede6468405258e20344ba83b7274e1d5c3e886e10d9e451c382945c8ca703c4044866b0ff110062008fad01e202243298a751f81100607880890cd61004329838f122e24647d9885525022992329cc8903aa2d7a200c66b084603c4044880d080233141c7891712323ecc42a8b352502434406c935507a6194c07c87e3188a310c33d8bbd145e4ba453e87b10f6e003493095c1136929d648b8fb3191a55ec5b14a65986a55ec59a47f98ff2331252fd52d0f761d4c1b08d9b2095294633d87bb2439266e63689c7198126164c28852887b0ff421e4849858e008a3fcc849071d0d2604480f1198904c65768cbc81e303c44048130857f0ebc1f8842c840f0ebc8ab4131857e03c40448131100e15bc33487f90d02187c34e89171232215447a834926a2081c84b8bd282630afc09880f1011215bc40386691fb219ec5708c9f0d021a7448b891910aa23d44cd42bf811203c415f8130930b23ec7f142bf900e08ce15f82328ff32f543fc8c90826304c45a980f1100e19a4044856f0d0a327c30f81930d3a588c512891907a621543f18c3f212e326a098c0f1100e022494e89850ade19a452886810c3e1a7448b891910aa23d458a9351040e04c2528cb1f0ff22d924c2c0f1253a19a434289850c3e064c2b7869d144a24641e98855100e19a49a894970fc6266684b8bee930b022494e8bf10ff2334233fc1652605188e4e883cd1be514560ca819316790ffe8b1953c877b24844f4438f8d0242f21a0c3f30ade56b20a9c3b916fd04c684b8b1c81e303c4098808902a63f0448c8855124622f41a0926302be0fd4a6e90ef0cd24a049a8838f077a4f44877935129b219a4539949717de2c6c5bd8115130a425a1decbaf175a2ecc20293d10f762dd41dc92b48683498c0af90ef26a20fd4334840d08620d04a4b8bef0742271a1c7c85526a20754591438b8ade1454450415397e24d4442a83bc826319a404480f10262187c340869f124622f41c593d107fe054c1c741e1880e07820a9c6690c3e1a0434f8923117a246447a8855122e101c1fa94d9040e557ca6e80cf0c46054c4578b1914c9188e334869f12322154931815f124622f41fa94dd180e10a4203831f049a52e41b389470f762df21c7c3ff0d2e19a404480f10262187c340869f124622f41c5891911ea215448b840707ea536410392812abe5374067838f011e188c6178a790cf654ec08a8fd91ffa4e6ca0390e48c4719a434f8923117a4f4448b90250ade31348698b8287ff19a404480f10262187c340869f124622f49e8838b122e3eccabd891910aa1a641ff8a5f080e0fd4931955f29ba057c0678623115e2c1a311c407160a2c941dc8cfc87ff19a47de438b8cd21a047c79390826310ac2b781590cd20ffc1c581311852054e214815283c30c7ca5c89468263217c09881e1122e248c81288bd27a2217c1fa81d529ba2d9458690d316850e2e1c58cd087ff10ac0ac83ff081a102c2078b71185231ec08a800c87ff49541fa843116b622d21c7c6690d3e246442a928117f50e2e1fa868320f504c60ea8b2a81e303c409381310ae21a64079858b28410cc69c4877b0e5e19fa0f2c697085251f2098c66901e215c4093901d0d02187c34e89171232079434c838b204a21542c58697085215c409380890d324554a8b8e850c8e19ec19881312ac90cc609391c501f2455434b842901120cc431188af07fe5062198c127203a1a0434b84290cd213f419891e10ee616449fa8663071e316480643ff8586519ca0341e581e2049c1c5880d0d2e25ac80e861f011207921c5c0f107fe2d4c1c580f1024e0ffc33486330c3e15c4340869d1232222448b8fb321a22ef41ed83d3259e2f421c5c0f107fe2d4c33480f10ae2049c31983ff0d32187c340869d122e3ecc0c9935523ea2ef407c8999080e162c62d8df70716023a4cccb2726a918ce04491dc87ff1a6409385710c65078e1e9939e81e303c404481e307fe2f544cc9350942f47d45e04985877253aa48dd23314f5078e52881e28b63425c04482778d324caa0f1c0f10112078c13b8c3b07ff19a434085b084ef0224119c6970852545c8aa91c5080225d49559233142d078e078808903c5079634c90d683c7078c334861f0d02533c34f41e390be078c5e18fcc83c722845f340f184ee0ffc8148669011203c40ac8a850c3e565452e84290d2e4554a8b8131a80e478ca0c40f181e210a4044813102a70b0408a8985273504c6044941101e21a5c21484030cd251a464f86810d3e245c48d902510a229d41208b0922aa054c1d081e503c601d40af9203090208cc09886cf151a49ea119c4290d2e12049fa90552a32509c11983669613062c0ca939b17fa) (q (ReplayFast.packedGroup 6 0x7d4a4c434599ae1914337858125fe082a18ec42b19260c5e207889a84f31d1c72f41f5a35e19f43bb87790fe6254c11785970fea4bb49cc85d882a7022c21583f707ea108c0fa8405063e054c1d089e125a61ecc61d87f3060a438c1cb8275039d054e202840f085a22cc7d9815304a608540c58b0322b21b343dc830482a722cc7d9840f17fa0eec0a9818b04a608520a9c31f080a108c0a994ed16fe001c13c4153880a108c33e81530772477c90f82a113fe319c6c341f588560fdc61d81f507422c0c14c80ab04d2320415b82af0dfe1fcc87186e125f10a662158c7a83eb094c20783f5085a07d4a5342538d120c720fac40f18760fd421688b31f660d1445c8885116a21540fa8c5701f2062c21583f707ca38141f1842316062eaca0f823719ae094c14c825d14020e7c18b8a330fa21ddc11741f5881e0fd421688b31f660d1407c81f518ad0d169f38217063b1a2c66741f58316103c1fa842d1172221445a885508560fdc61d8b030cfa07d42118bab283e08dc66b91af04a60a6412e8a3d060b19f44ff90e30dc1094e39c8a232b7507d61348b3113fe0c42045c40f07ea057c0458253060a4c3c403909703e90c16107815f081e22cc45a8fb310aa311410482150cde289c0bd8cd684a710ac0458c930116103c45141f599ae19bc104819790a63ecc63e91f519b1022e207842b07ee19f41fa842301160f942028c3b032e4c3c216880707422c0c62b8827015609a4640830f056e4f6c3f941979876022c20283e50856057c20783f5116622d47d98855188a085c07c8e0518f630ec1fa815f0116101445a8855111222744598fb3081e311410b821507ca03e47028c5700ae28e466c8cd31756065c0818205283e08dc1ee80db067e0d143ae8813063a24dc3d6408b88560fdc211840f0cfa0fd40fa930f085a201c1d087eb0ec61da44c18c3b01161fcc182906683eb10ac1fb815f081e0fd445988b51f6621546228215031607d458184230cfa05ec0b883bb16fe487c39987cb18ce16843f589690fe213fc33141f5881e22cc7d983f502be22d442a8c45042a062c10b80f9085630ec0fa8b03166a31ea0fac3f508560fdc45a88b31f66103c0af8855188a085c10a8c3b031603e40938b03166a094c62b885502be2c7c7298c8903ea07c44c782371c5a178c66c498f80ae2e9c4d68b9d032e178c0818205131e3412644ce530316389464482370bce2e9a58fc89d10aa19f43e889ff18ce438c3f687ab045e0d1411b8b1e99133964818839a98f7209c62b4c678ec61da43704c458c9e0822621c3a9085a22cc7d993cb210d30ee61592a119a530be5958cc6985b1da44a04bfd95ee4a845614bf7857a0bc49be953897cf22cc7d993ab19b12f2e2078cd923724eaa598c41f16612f0e8be839e963742fc58d4bbd87ce2ebe1f5832306252eb60fc85fb04052e8e27e8b1496fb04340558b5f03f12cfea408b7287ef0fdc663498f81b62d92010c2c100410fde1fb8ca08ccb101c16082eb1ffa109ca4f898e8043431c0108425022a067c0d286650b562df2121d1c522aa5204a348111021a067c12148ef8126008a413c827175523a634b842929c90fde1fb8b2a8487090c01143f785c20fdcb138b73084e093c59f82c1080e103c47486930c4e3eac38e88070ce255fc0678ffd05d24394004810f16fa4a7a474c40f049e228e1fa889b99b231f4a0b91f4849f109c1608407001a044c4ba9067049e09d43bc89ae87ef0b845d18c2b07ee50c41fa8b4316e6334c62b86972c0a47148aa84290512545c66c80f9021a067c4038b5f0b561a1c36a88df29163f1447743f798560cb464983f516862dcc6698c7d2c0a471466c80f90d0e237c47488ef114622f444d90ad07ed2e8e170948116862dca5c1d62716e52df6055814096cb20549b44b5f82e205dc0114b5b8cf60fe420395850416057c06785d50fb23ff25a1ccd3104a30aa59fc2c11926522ca4f930128152cf631a85951fe12cd61e0947696572fcc5708cd2964f25f450846d584820f1c36a4b258c6a46d258fd41f17452c761b287d917692c6e9ab8431081a2cb254fc00502dd1e9e3d38ac101fa2a7a58cc24b00452c5634392fc961b1d7c937480390062004921872b27121f5c2f7933a961310144bc42218d2a0882583d16329412c162068b04874f0e9c56d4b05874e10b2576c6e122312b86338875f01ba4d4492f92c89377328c8064289885203dc9d3940d13760a2483442e185c22c0a4dec6e110090b8611682e08d871b0c72742e185c226f2546c18b11723fd49cd49bd95e62af44de8af90ebe216433880dd09fa156c92b4a7d880e1fb4a968bd694f742845eb4a79880e1dac37d87ec94eb392472584b31c8529967b18f7d096a353a517c3d121920f3a4cdc7d927da4cf24bac2c1083e4f7248dcdb50b5239223d7d55d2ab634f2380c72d208e0c4233fc4f90e4e13c2311c92515cd0b86203880b0a9a0f243478ac50cfe188c38084070cee202c4bc83e91fb215347f582e126ca362a33fc3c90cfe1c064e88fec8cff4bc42c2880b080e19dc3f487eb223a1d944bc83e90a9a0f2434790970d9e1ecc324865324761c8c3118feb027e50d2329c7010e660172311cac5079e4a9c5738adb28c62aca304d0bb157910063278ea0876f07043114349826203c42f880890262) (ReplayFast.packedGroup 6 0xd0e1f483eb07820e5217cc1fd03f202b432242438cf629f2115c2430456022c3a4880d1941090e81483f6845708ac1a188930116101c3b780e91ffa50c43a4880707ea2c0c8aa91c5031603e4121856b173231f46158bab05f23f1a121c3a10486522a2b5d1c522aa067c4ce809f021a1a5c04584292a2e5814203876f01d23ff4a34867d1ff248fca5c856b264a12043c886d708da1604a6285d30a1e0b4c0f78b9312762e522b5c77b0ad508ae1a1889316e60fd4045840701d21dbc7fe8749100e31f46698c2b163608ac5cc948a86870d0c045889312260fd40458b73049e103c615889b19a522762309204913751cc842489388560fda444c24f011522169f98cd68e031c048274867821e4cba413c3e324a51ffe192817325451e4e0c181651b6d0ede51383b68f231b0419f46cd815a190410146218f7255c22e1c8b10aef0fec972442d87f61d7c06e88df204e4b2a1a2c7ef2ad61fca182d15f2389022e814808a820718d42ca81050d2626542bb87c90f62040a0a1c0af02850b3e33e8d6d0772319c0cb95708117022c65041b988160fcc21682cf116906de3668a330ec61da43d887f3130506ce40388e881172fcc1829627185e0c142148697036e50c404581c907ea10ac1a284051fde51e4403842d1166224c2e193f30c424e6c0dc81b319ae1b043c84621880a03e408681110f2654b482f944b0a36148c31089e68f27309457f8cca8f2354b482f85010a36188411245c387ea170c8aa46218cfa1eec0be846d2275170ea18842b039251e42028fef100e4fcc21688b9126210a499c94071856334c66b87752a5a1d6c3b187930f220b2c2aa85610e72279c6598b4500e211842794345836e50c404581c907ea10aca3c842d116a31f41678c56836f0c14b1381b6863b19f4ab889410f721de44b843178c4232ca0dbc3050d2e2cac0458cc70cfa10841fa8317080a0c7c68d8fef2896201c33183e522aa06ec0d885a12a5a46bc3b18c67039e4fd40db872f236610d20dbc4050cfa1a5c68d944b0cc645540dd81b10b4254b4210875b0f760c7c45a888920ea0e8445b8851116a222433e8697080a346ca25866305763fbc18f8421031606dc0d886c10b4254b43dd91af0ec6319c51581cf27ea057c2e190ff09021cb40ef8537174232ca18bd4e3104e1a5c33e842d116a21548778317068a201c9d380f71856315c66b8c6727120c743f284ff019e172c29e431797c24cc407c8316868b315c413842d116a215487788b710a222cc44989d7019e33640b28345040e077c30a862100ea32cc66b85812116118429b84ff0c4b19fc117434583164e6c07c8344860b022c5958867060a1892167c16506360b3a312c1c907ea18943ff82d526891ffea218b61188631aa312c1c908564fa2182c86701162cac1fa8305198e2dcc16a867d080a103c312930f085a201c1d081970fd118962078be6860b2dcc1fa8885104e0724207842d0ffe22cc45a86931dce1f4c7d988550eee1de4877889b1896313c3458595042e085431280f903164ccc82383049137103c21688b31f6622d420f81c9085605944aa82cf0c9e0c6410b821501f2062c1cc8b3107a1221620f8b61188e059420783af057e255445988b50c9e19bc7d982cf042a32fc9d583190316330c34990891dce1f4c2ca9143268e3f0a433cc3b16e5209e1d78c568fff2dcc5e58c568feb02b40a1c58102851ea633e83bb063e065cab8921d18ce35b20cbc405084e1ee40cb4305884e0c141f18a01073e319c3664305884e46bc1828a3520d90d0ea408b028117022c5c183428d9b4f8451990110f6e1de44c143dd8d2e1d8c3b48c6712e24e9c3f987d923b10d0e045842b07ee0d0c2028b03167e50c45b98fef238a201c07c930f1166224c1ee46118ec60b2a1f2d24314350d0e04583f5068650c42158c93085a22cc4498b73238a03e41eed431068b334c57f8c2a862f22d442a88b311260c5c57f8ec517f10d0e581948101162dca19fc5390a7611b42808022863b215430882048207539caed408b811610ac1fb8c3b02060b5616a87630ed215dc4be87b314210b5633e957127c225043dc87791329040e1fa8103081e10ac649842d116622d47d9885516060c7434986350b2a0cfc0af82090c9e08540c582d4867f165433e85d523a61ec42bb431d881e10ac649842d116a21548a68c5685ab44fc3e48577020b1edca3041038cfa3b9c3e987770ef2040c18f86cf12d21ea43b485768207103c8448807261e22d442a88b31f66040c10b868b15ee3acc18b4103881e4224403930f116a21544598fb30bba03e416a8eb3035e2cd418b868b020a040c10a8299100e4c3c45a885506d6335ca0f866f13b655fc10480db02c6244218bcc4b283e332a16acee70ef21ddc3e990890d262b3c57b941f0d162bec10a8595045e062c312861323b2411c7c98576859f227442a8205067e0d0c16882cf05a907fe4339102832f1ecc18287f320ca438c13a86ce82a747643f9408b881e10ac1fb867d07ea022c0a9831d080a30ec2138253062e0e84a3c948b050602ac0cb82171f6622cc98788070fd21fac3dc87b30ec6073c3f991530ffe1c9415b4197832e334c09380f9020a040c1ee8cd70cde0d14104820b03fe05ac0b180cf028a160468b8a3919b232cc5b2847d1a450f762138405276e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105e330841683cb40a40f244178cf247542ec433186621d5c20b489d8902460a0f2c0e70d2e10a48e291552a2e0794a0c90f70196101468d81c30112417c33e943727b1226e21480f7274e4e2439582c51441224e30f8ae68f2747fc67b46e9993e1874641425f84be1ba236fc8ed11c63ec434d444b88964c4a073c6df01ce2fea36fc80901ce31342d7c66b0f25089634a82252a5a146c82f444d81e2306a073c0e7089a16bcb0285530cd6301c61086dd081620242b295788b5f039c2d78809158a30a47e089191246215445e8f9721de3e449e8815f184e301c5c083b9138d18262028fee8b5f039c40486130cd62b146108c070dbe3e6a112c4050d2e10a43dd952d235e417c30494e70b5e1d8c280817d248a25f411247f9a6a22ae2304c67d112514de30a93e515d21eec29b455388420c7c98f83bb034e322c1be8b7c81cf11342a99605238a4554086886911d2201c073456b8cd63e3cabc40e78dba027c20683f50cd615ac83f80e71f1d15ae335907f0aaa052a2a9c40d0aa60224335834915e62c042b7880907ea42022a9c56b080a103421585531ff21eec0d194ff0dba0e520d1cff901d21dbc5cc87f90f7210147f786970852184c0d183cf0c124fd23fcc0e913991826074876f080a2ed412589911b1e0b0c39682248ad715ac1a4860915e515ae1fa84050aa615ac206866b086622ec4768f9b15f23f04668456b880a154c1fa86970cd6226c3fc856b15f1226e335867d081a55bc219815f117623b47cd8ccd11271eeca968595273240aa444d05f09fe0c523fcc40d02ce55ba3dec68115e91b76340920a8c2710a45f08ee7136e1f4c0dd876d0772479a2d7c69720be140427f85950f7a25f44f690dd207605f44ec4225844a1b74309859d133914f63209308889b11345fd8809089a29dc22687f9203a30843358883122e246442a88f529b2557c60d80cf0cfa3fe43b787ab0f76309c30b85930b5e115429e84fb1629221687b939a8ff32edc98a8c208fbf185c613444d889a2a0c1eb8c4c889b202422687db8cd62a5c3c9c3f50ad71a0c2b2907a889b20242b5901d081a1e4c20683d708991e4e3dd8ff90f251136340844d19991e4e80e8681147e19acabc456b880a10ac34c853f0aa603cc9c6858b0be2035c6bc4553900e3fba29fc3f50cd639cc45d88ed11063e9c5f545078b2a18d40d48a0d16aa447a226c6170729112e2b88af287ef0af47cc43b7901219ac1fa86e2872b19ac83e437f8ace4dea01fc03f288d0de61bf87f907d90c5e2079294851319e422542719c564b4463c41e1826e078212ec3e3237d09160058007038d04de122813714c9091625684b90976350a0ecce931a1207646e1422b80d2418c9ca42219a9e54742538d4683c335046a641bd808e11d2057cd591f120a3c77a40a380124e0204bc0a3012e008a045c08b037a4b7c04581e1037a1d24403840701d21dbc7fe822b05da02bca968b99049a0eda057c08b037a3fe4074876f05da1c244c882c3058a078434b8429080e3ff411581c9048a08bc240827105a608849dd915503620f34a3482b7015e192c12e957c84e3078434b8429011606f44c882c51ff2101c074876f1ffa0bb43848245045e120411581c918260f4480a8f01240a1604add425d862e3362122d3250f7e363c3ce93f483c3022c0de822b01d21dbc7fc81c903c22e64805828905da484472041e18456072460981e107a2022c0de876f04560fdc122858111390916add827883c308ac0e48c131fda022c0de80e90ede0bb4122899105860b141f483eb05a6101c7fc8ffd0cfa1b840f0822f04e246dc1cf82a7272a05020f0c7bf07ca197c959853d0b0211da0dec08b080e09741bc81e1058206f408a842528a250b429f830d293e03942d5872f04d601bc99e89e914f6195cab841e186f2022c90381e0803f376400f8db303a633a2144c0e527f907860f0828904b9078640381e10456097428383b70f76078411581c90a0e0f3c1bc84290116201c1db825d072a0c842b5824b13410ede0e4900b089a0edc20885528ad7078411581c906f2141c1e786970852022c12e840724fa0d84a2e905128da545c2d5450786f21a5c214825d0116101c18f92c7049a52e4161850706ce1f643dc82ed0dc2039485989210ed9141e045825d06f2093428382ed01ca264a283c08b080e09741bc824d258e0b0c283869722aa4c9c1f290e5036216820f0c25d03c20a26045828906f10786045822b039209741bc81e108521a5c1208407238a4554a8b856b17324e8c17589870b5631641b387db146d15ae8e2810d0d2e09043b2876b0fb21f7c2818a3707aa2674593897d01424cf492493f48aa72214650444d981e3094a1893f2876f3184a18844c83c310840f0437986f24a74045437984ba0edc1bc822b0392022c1608407084e3eaca3c8553079e4fe4a16933e8aa70704966444da7e631d21dbc25d011622bc1bc4395880e1eeca968d9b06c10de62b58b7284bb022c94e8ca10aa6222463e8c570aa6109c04582c1080e0de408a869727360c3492d818b04ba4e9c4038b5086f30c6c2058553084e08ac0e48c1301160b041db8627100e11341ca83791165191662c8662872b0e545b045539942154c115456b9686331a2a9ccc718ae30ac2068cb687ef07240c18793230a36da1cac6710aa5) (ReplayFast.packedGroup 6 0x46c4aeb498f826202244518537130f265c55c429f853e05124c1c5031f4525a62528f72928f19649574941a1fa50ba49bc9ab28992126212811702320c1c4f3478d9a661e3479b475381664ca4a79473f839a280a319c84928d510e621283eb071a0ff220bca4b14890c761fd866b04110b2639f8741039d065e0cb86330bba0cb406c842501ee4e9c3bc91c5060e101451041e982fa2e341b341c38ade29320cbc197065a03648e281150d32162c4038131234e391a0cbd155065a036434c8197059e1a5c31985dd084a4ce4a0391c50dca000420b419783d21a5c20286330bba0cb406c91c5032e0f3c51782c9060e0c743b48970832f455408c8117080a10948f181972672070cab18438832f19f418f8197243910e64f5909487fb0fac191821b8fe60c3a0f4d155065a03648e2811904360ff431985dd084a1a6421c8fad03d2070c20bc7530cf21eec20b8fe68ea71d4c3194935884a45843678362925b09b439f82b691972a447424633865a0364b1388cb0c65244e185949d287502366f58e1b1de202346aa48cb92c6232a488ca4303ca2aaa43dc87b04cd23d6160840326c523be038824a91d70b1c88b48cb91960cb4b1380d89197056419680d905aa022206cd02901b11e9e1fd948887331e9c52043318d02177433593af0d4215ec8ed42cb8cfa2034974833118ce267a06cc0d9227a0b2a1c7caa323ea2b4a165c0bd0482226416580d9071e0e6446584470aa22bca465c40d0d021774a7f8394873316bc552438f8cd62a8c2678ade81b30b2c44c85dd048202f434c861f0692111c3a48ff90472201c3d5838f0cd603621c7c66b071e2464491885511ea22f41cc93d121de2c2a1ccd4fb169903c6403874901e10b2e05e889904820e6416585dd0382238c0c98df08ea717741264399817a226412088eb0597108c18f84050bba1a648c3867b2a5a346c3a994030596362c0088019037e0e644ff8c6714320e1c52f43999be20c7c72983990eda179c1dc88cb1c8923ae05e88990bba070455493971be103c607885f091c743ac56d48df90122d4a451c34915dd227604f88ee91330de40ea489582622bba3cacfa90729075612080bd03aa201c4048b530f2a22542f847958e922f6429fd2a1192914de0988ae283ab1e5429f886f03aa3e3c4f241d584822264a8684150d0a19ac0ea83f513ca10cc2aa8575116622d47d98855042e557c07c80cf0a6e34d4656489b943e2a7a44cc4150d0a0e52437c2410f2a19ac421c4cf192920a645d88ed0fb73e6c5b44795817a09045a985af16d11d862b2857516ad1d2e2b28b688dbf4d740838c948c2315945a5453f817a09040ac853f0c2215ec3ed8c0a8c23105434280e30dbe19ac30846df8cd620a229fc0e314c614fc5a946d58af620a2308d45f020e4c6454543d787ae2da2304c3f328c9154e2bd93868aa319ac20786850ade55e2120c0e717f50056056801481cf090489880e6889b2d7c1014437a436392a073c0bd165e039c61093f7182109061208bfa87cb3e6c59443df83323d12120c24106f3107440695ca848302f40738c1107be0de40ea824087bf588459743798aca2b02120c565165108e61208283059a1414223876f0c8e3a4c71686f1047221bc49687610e961d344a089471d2a1cb40e087ef1e61068e16f82dd0a71039e4048c10817b039c05e81a317f638f460841a3834602f45628963089908ce4759320834702f40738c10817b039c05e81a3187e203447441a383460de4044880d04650de64b181a283cb19ac0f243198cd615eca5a894a85fb2efc98a8c4c84bf4c5461b41a3817a039c61f40d388fa3db205ec0e70852068c05e900501a5092e4c091c727e9034e8aa91c5021a21a404f84290d2e545c5af819f0aa651a498d80d3080616ac12586d51ac2226c58e94cb06f2097c6888b8e84bf507423386e881a7471421480f90aa6034c20283ed0632047e5ec8c9518c60af41fd877508220f7a069d1c50d2e10a4a019233086e4fd205ec1a30852401408f80e703462a3c05e857b212e54b464a88070eb619ac3ba958e817b5814a0e8a8f0af658140ac86810806072405e889b192a318c40380ff0eea4ec436f88432622499c48b8899126a034c81282fd0f2a097c2a8426f9232282208fc1a31c7a0f9205ec31f0776069c05e8d1b274a4e6c064950b04de047a1f2c0e723ad08965458bd103cb15ec4a541a381ce0794112920703450de634b84292a0a22749fa424d8d32461a0d1cae7044a068c201889b100e04c43b780e906f209341764379844a068c201889b100e04c47fc87bb01d21dbc5cc88de83471a5c04489a303450896214822506f20f94573422587ca1a5c04489a30c2602248e280f915be2adc56986830c1210443ba856515fe089444c94370dbd0de61fe8faf1f5a471408684290d2e545c8aa933906f2264c4f594ec87cb228c1a491c5021a455434b842907ca1014471952d0c22346a1f2c8a30692471408691550d2e10a4202867d11c60c7c1f281b11b463882471c67d080a545c99c83d52896279a451c8a312c60222451c089044a1824a1b866b114632520d1c1a30111237e34c8647286e10a434b83491ff21ee4a049469079e2afc5c748b18aca1dd493348898d2e10a407b93a7111249d2304c8070c11228e5ec86830d3e246442a8eb51935)) (q (ReplayFast.packedGroup 6 0x7a2123c32d002e05dc34c824709ce47fc67b9373015228fc4b38d02848f445449d945323de23fc0549624848b109c0fc8247048a1a4c0d6906d05fe1de413f4245884e091400594ed2a3e4dcc1fe4247884e07e45d69045048a509c1fe94ec8473185485a83310d4507a6548858d2ab105f61968017063e06ac2028b4f16be27843d9831f065a005c0d58b4f16be4b4c20f90c9136a09d43e891b68017445449d806f038e09fc0059208811b589c1968017011a03b45a28697084a4e840be8699238a045c5af840506c207a405880a515221634167823902b23c8430e835e83d3101408b8b45084a244ca9389eb07fa00ec3dc836481db07b48aa408da38a0cb400b824706aa109434c811702322d7c0f481a905aa0b3c079858b147e02349fa9575223e1de43bb83070b36073c7549522811b0b3c10c82d50352046408b8b5f06920f1c489820f0f921f3c128804b1c56023446b8471288a1964310408d8f9e177424b846901da02320f4c119065a005c08b8b5f048e0d240be8355078e244c20284250d320564125868103d24fd418388491d520fb41fe80a901e6162c51f804b1d9e3b1c37e846f172254741c741e9865a005c0be824706aa04641258349078e244c20294272a0a10e41b194c10f7607a4372436382b21a641b18a910b1a105c30e951c882f0d7c790438f9722299c98b8b7686c7056427a91ef21520cc45048ba484a310941a8834704a226d21afc617195d0d568e28117023211321a4c31f034e0eec0d5939b0406045c5af433186922462123c32d002e471408c811716be1a5c21294cb080a0cc4123835f06ca0c8c3dc87f308724fd2123c32d002e1a5c21294cb080a0d841aa824712dd0d8618f852c86ab05f419680170662056420291c50232045c5af8697084a532c30a891306aa1ee49d79409123224ec1a4c85506922dea1aac42516420d8c4f3825107f90d269908a6c866310148e28119022e2d7c34b84252996184c16a82190c760b3c07992452aaa012c198825112261d1c1fe89350f9e1de439b4331878e141c31d82cf2aaa551a167d2010c9908e6a608869004602649a4419793ee2a220bec425065a401400b406b979a2a1c98a8c72802f036400b80f100d605f411c913c82fb005c19680d9115e005c19680d900d60b044c8808901e2469c3de82cf01e2065c33586a1122e3ecc0be8aa8859f02240788b008473433420c840305823f7a035c32d01b2005c078806b1ace44f20e1ce531bee179c73b406b80d603c40e190de80d7005c19680d9115e005c3a4801720521a640cb832d01e2407407181c10692111ca7f82391bf20f3c5298e5d0cd62be403594252b560e3a078c2cf066203c400b42cf859e0cc21a4c4470c8d0cc600b832d01b204c4179c2c10ede3f8433242cf900e0cb496a80d885673ed4af1424d863a2f020bac6810a8d005e00b832d01b205d4403824d05660ade1a4913c8567106421e424d802e05d40448807212e53fc0cb83490cd62aa434291a70d3a245c48c8fb310aa0acc0bed1f515b505d615b8017059e0c7c19680d9083e04c4202824d2a5a1eec8649161058e297c3b883b90a921c140be836702ea008c13990a9155e2ab44cb8aaa849b005c044824c85b704c457342cf832e005c04481c1056e04c44c788e315510ade40680170b610ace04487f91145005e00b8807065a036434c909713390a861fd91fb2b01005e00b8e5481c319fc27c87450df61be49e94017802e065c19680d9133e038420f831f080a54b43dd91af05aa0b3c3b18c67068a1ed40e782750eda114c12b836705e60c42070c99f065a036400b82d5032e07048e0832d01b2033434c82a124e20aca066c2c7021e140407080cc8567192c72442a18b02025c0a4814b02261b02136c68110bd09ae47f94f50e66183a029c053050e3f24130411d88c617dc27c40ed884e1fbc3e4893681531b1c3648c2c802f395419680d9002e0b548a891db2b061a044d34017933e54b43b18405235e1eec19680d9084e065c00b8c671a361ed41a282c7039e09d43b68ff70621005e00b8e48813b1a642c688ca80d73ecc48b8330802f0cb406c8699134610144cf91af0f760d144d0915100d6065c0e091c1084e192c076809d002e0a8c97a8e47062246a42a980f9032619ac16d409d8152027200bc0ed0742267c4d086990c96118419680d9134610148d787bb2a5a0d148a8806b0ec6065c08e801723521a8c48b89231f6622f421a838e823b118433c826d269e073c27987b50a361fc44ae401787421a044cf8679032e0cb406c8311056603e408e90fd06aa1764ad785910cba155483686a30f82245c7d988fb0bd60adc00b851481db268434c864b065a03644d18405133e46bc3dd952d068a45440358197038247043b18681084e0da404e892d04d6073c97a8323285a0d8416382a101da0c44a1780f90cd61a7c48b89231f6622f415b8417071d0ade9aa8a62813b02742748023058e1404a98908a84d70adc496826b039e008c163942c80d71eeca96832d01b2109c0cb83cf14a22ebc1fe80f900d64dcc3a9811d04ae445448890b50d46245c7d993551621268e8fb899e93430cb416a80d892cf259c72d499f865a036434c899d85aa461a4cacefb1a460a5c78d423384664ec20bec17d04a252c24c9d0e112311ebeaae87af2ab6) (q (ReplayFast.packedGroup 6 0x2f4073869f124622f410c82f116a50406196816301e70cb400580e7082a023444c80170f7654b4740875b043219ac079861d020209141788bf7116608d47d991c323ea0e8463293b9296631b2122c32d002e3a042ee86e918c652cc1ff91f482030cb400588990cd603cc30e8017011a08645ec8bdb29660d8a079c32d002e023410c8e810016039c20a85a311321a042ee81c926ba1a7c8e68101122e246449181991f66215445e80f305e20934ac080db068903ce1968017011a3a040794219a3ee02320b8c2f114e50236196800b1132177405e808d2a9e4ebc49188bd01ce05c4178824516a50236196800b01ce22642ee8219011a185c122941d1ffe3332122c32d2262005a046c32d002e0864335800b11324ebc48c88552ae6057c34c85dd011a039c20a91cd0316091449188bd05e21b7a122c3c505f108661968017001622642ee82ff01ce1054335935d020e44c42ee82ff0d020e545e840f3865a002c44c80e7082a19ac8e6819926ba041c5e2408d865a002c44c86810bba02f4073808d01e6553c9d789191246215445e8219262e0bc452e82cb2a910866196800b11321a0405e80e714b20de458b840d076d03ce196800b11321a042ee80e7082a086407982451fe60926a468394848b0af4335941d28523b4454540f3865a005c079808c84330cb400580e70cd622642ee82ff285229ca079c3bb25550236202832d0016226434085dd017a039c046954f275e246442a817101e64c5c52e9549101a110c3ad88b114c105c61968163801602f4591408d8cd61054046816306aa2a1a0b1c66b0bba1a640cc91cd06aa47a2046c4150bba0bfca1491cd033229ba005c08d065a005c0b18e8100162d1c0b882192a5a1eec202867b048a05ec12483650c2a0d22079c66b168e03cc5314245865a005c0b18219212e45443408e8102e2002c04682cf1232248c42a88bd16464c848f68a5a82e30cb400b817100170cb400b81631d020c8c207827f06620cb400b816300161a140bd867b080a1eeca9683650c2a091498788bb11da4eb2122c685048a4eb21b2c4270bae17548f787030cba165ca5883670fe62014a8c838d0ee226cc0668915022627aa122c9171f660912191c32d002e058c740866b065a005c96d816304fe2f6434283230d421a7c37494b30b590c8e48c8855122e3ecc34285a3065a005c0e483fb0416082406d80d106460d1610b821500ae053c0b788451026278c0cc89f486630cb400b81630492002a191c41318c509261e3817b0f7654b49db836923862c841f38323064209243f9831310ce2fd213fc32d002e08640b142518af629ca005c163212e1eec342832d002e05ec00583c7276e470c59083e704920b3c48b82511f66103c10b83452975094613f8163065a005c10c909722a23a0448b8fb323ea47dc1288a8484ff058c342827f122e0b3e167832d002e0cc4a598a90866328fc167c66b0d4109fe196801702c608647408fb323ee09fa122c3311799058e0468163164609140b182ff05aa0b3c5ec83638aa22f8a1b0cf9b17d50916342866b048a103c83e4331a3ea2fc2122c33102c702340b1824506c2553c4cb82d516c50d86122808d02c60cb400b8349168e1ea41afc99716c50d26046840b0f2909160468163048905ae2b795f682173fcc335840f0d0a4c3c9fb956f116622d47d988551f2a085cac08057029e036c068816f021620cc4224163865a005c0e4834902c6103c3358685261e4fdcab788b3116a3ecc42a8f95042e56040a7805701b6034444d416386920bd47f9840f0cd61a1498793f72ade22cc45a816b02c63ecc42a8f95042e5604514842e86930cb400b92db0cd61a141af869f283a22841a4435f9232215448b8fb3065a005c96d835f2a7a327c3d4817686bf246442a9351065a005c96d834985aa323213fca1717a903ce2058fa480170cb400b800b080a09fc079817b212e54b43dd954106ca52c41b381f707ce175ca7b803d0e0652dca5983452b82420a079c08d0d3203cc1a48a6314e61a148f488a106bd0d26079832d002e002c202827f011a19ac53186850d3e245c48c8fb310aa0d2454d8a7326a20d7e16a8a94869347d454340f3865a005c005840504fe0d24342866b134e03ca1aac685134d0bfe17f8bf08693002c03a808d164603549908859107e154c09c427f863e0eec13f4331859e2f62183d315199903ce5e6841301e62faa17fc61717dd0b3e19692db002d09fe037952682e302340b84245865a005c0b8d2db16a5002e196801700160f1413f8a8f02e20cb400b800b078a0eec13f8c63082619ac122427f82e21a14196801700160e8420792e70c2a09fc53983f30862459c45a818b10aa07ec0af8f9684ff3fcc0b8c32d002e002c1e283a1011a05c2128d31518b5091e5e0836d17a109160798c9482e319ac0b842398b6a4e620d6c69f122e05f67d98177a3ea318a0b8ca6316a6342c59140f38ace03f4a2f40698332459a005c17d011a0cb400b84270402080c0b88177080a4aac037806900161a4c0d682ff0c664114185906c80d3062c213808d065a005c34c90b500d20b540d680f30cd6162c3198b85285e03e452b4069838e505403493d514d901be18f81ab169e2d7a005c1c7001601bc3c941e980d254020bec32d002e02340be84050d3208e412282470e8e) (ReplayFast.packedGroup 6 0x88e00582fe82df03b4111811f8cd6015e2d186850d3e248c45e891910aa103c8e6930d0392578c08f800580ae002c4d88f972abe00b40a7816f017e0012111c0ed00d61d2c33582228693057c067919e84471a8c1118345923221540358f972abe2d640af80cf0663190450542238aea088c191c06b1645088e3518923117a01ac987843508160e84111800f168e2c44a7581b684e31054083855f28bd069e0358b5281db069c03580ed04e22d345e9941b190d09c6335800b04e2216442a88e112320c8c34285ad0d410c8e58b8b4901ba0e2a15ec3c121e909c613882bc81db069c33580ed0646002c61c8c8f1f36246442a927328aa033c3fa4323834e19ac0058323065724647cd8c9481db069c64d81a70cd6002c03580ed0d0a1a7c48c832390aa507c61f4307a4da523c2bb4069874601a20d3c1a70cd60fd4183832306562f942b295ac865719aca0f885512320d82191c1a707ea19acaf188b52c4221542aa83c304150c1e00593f7189905ae5b1816b16450c1620683e4834f01ac0d3866b193a1f6a17fc2410b5e2cda167c68313510b2e1388bd3057b507c5dc4271a6a20c74643816d186909165ae8237801630fa076c66b166603b442a8919069e184434d422380d6069e0058b3a823f0fc4889410597a62e2c11b827081db507c5a640c9819e49ca046d19d030d01ae035808d17fd02764858c8480d70c1403581a9023e15ec15e806b023e0234122800b0d320274076822308c203249cd90f7279a43f40d38c67298a406408284ff0dc1069e2148889059e1f7417f40c9834e223ca8c94270191088e34c858d1e4218743748cad0b5e3052076c0ed238a19049e6858d128102768aa82cb057a2604035867908521a5c0d381a5033e5464a1382890cc22574240809d08c213d48e2811712fd027615e869700d619e40d394272a320694165819f051219844ae84290902260408f808d0d321634122896f013a568c374822318c90b2e15e806b011a002c8aa91c5022e26040d38869284e11b416542ffab361f84a6242f9a98a40e2167d51911162bc213fc8170a6a00dc876411f88521a5c046806b00161a6408f855515221184320827f130244ac27891c5014e02c487e94090ed214e208fd155011a091415e898100d6002c34c81a7111e5464a13811f019319e4214869715ca50644ae872b019203da08fc19f034a069c0c5866b0d021a8448b88fb0f821a04214869712de05e423682cb0512175c2c8822f0bd6120408f80a72b410b2e21486970d3203b432094cb0b1a396c8078f59129d0af6035808d00161a6413f42898cf2198c280828884ff4e9c9fa84290d2e4554a40819f04fe5064921832b019109fe9d393f50cf225bc3bc877702f211b411781f527f617643f0858d2b9106a631a85950d2a06a4305913f0e62417c27f822f29ce566c46b9399211e0f84976424d93ba1a82111c68102e3102c1db411f8c3a2a4a064c5010446520c0649141102d023608f91c501f2589ca40806b011a05c46018c6f17921a0c2d7842d18be258c634417180d6047cb1391c501f202340b88cc517e21b74614842d19a105c6b1380bd063605c210cc66b220905c621486972a2e01ac8e2810d0dae4554434809f033e1b04236804b046a047c07c9627290202345f886dd18520864126411fa902047c0b8830504bf31cc2d78c6282e3047cb139481180d047eb1391c502e202f407c948104be0c1418d811f08221a042b5425fac4e05c405e8305176e304420583a32772306a0b8c06b290210a434b951722aa067c3409627238a043436b8869013e11b4360804b046a05c4603825f060a318a12fc2190b5e2f1210cc40d0cd619e45fb95790eb615543c8417180d65204b1384290d2e545c8e280f922aa067c05e810d10d21b5c0b8831b04320936182811e843301acb1384290d2e545c8e29155033e02f408688690dae05c41828c1082e31a0420583a30cd6234484f88bb0c2a23b4a5489d8811b4c74088810d0dae06a431a8dff0b2a574a035c06b011a2a641838bee80d7023410c806b278632540b1ca8f262a2f62035c08d0cce0fd403580bd283e215445a891902c639cc4418c2082c705c453b406b843206a404691c50cce058c126941f10aa24644418beb283e215445a88d10cce342c1d090a300d5093607c800b15ae58540058bbe82c706a40b1941f10aa22d446884350742428c5434219811a002c10c82450d02185c504931712322154a0f8bbe848b0c140ac4219811a2a6c504891910aa002ca0f8a8282f7097c5dc416380162a0a080c3c125f502361829627020258140468cc9184616bc64b408d8202471407c9627017a52040b1808d1819058eb1380bd290205ec0b1821917ca443c65a42198d0208645ef8891178d08668878cc082c72ecc6008163182d05ee3409627017a0fe433591c5021a4554434809f2c0a23bca40817b081a41ec2d785550aea0e54653861508ca13c20bdcc1d02f63002080c3052c4e02f4a0f8855116a5204b028919141204043338f9b192105ee205856520fd058e20583a3277104064688c0305e22f22079c6170ab213f434d8917204a23ec2a794d327510236631831b023d002e335808d0f7603cc196801702f6002c44c8681017a04040b186150c3a175c5ac846111422d8a0b1c101065a03cc00588990d02)))) (q (q (ReplayFast.packedGroup 6 0x7560a28c151906088c6564145a05207541658271000a05140108fa9084e0b043358699080e084c4c8844f0b0e0bc4a2f891901f2215495f830d0ef20a7c067955f24e630fa14fc2c1053e0ba2165c005049e0512138c413081e318a0ead029000a051401081d504262cea0eac145000a00847d4866b16d2157c3508923117a2d4c468824f168d058607c86270e3a4afc18690472285051681481450cd605841388c1082c305142ba89e4828b00140a2832d03aa047c165868116a643a41ca41458cd605146088b53238a58140b080f9192a1b743748c8d11ce0b3a0a2c005028a2cbc182c22316d109c61388c9485ff047c59d42d3980e2cbc20583a32c0a1b7484f41458d3247148aa850f022204340cf88690b56027c96291c5021a4554434809f0ede3fe40a295cf08da258494682d324350bc62ba86a0859718740d38b3a8427109c109949f0cca36043b58bbd1fb5051e0a0962d028d034630e80d080df0eec03740538052014a15ec0890a6d09b633c833e84a7107c97b4251881e537a126c3eb14f5091e3698652848b20249fb423781122252112c66f29f5088e40485ae8437504ca3f41378c2a04da10cc8092a19085e8d382e08427039447a42098d0a094a078c1c901e1036619680d8802f0cb400b41a7865a2262073c32d01cd04c60e4813083430fd49f84197901241ea0bdc3eb071905be26d86d882d7202c4e4416990121b8a0b1c0310de90586002876f01d219f42038ffd1ff252048e29155028a51a40868111033e21a419f86d708da027c17c82d3243607bc49d8b8e828b48c421493252c0a520434b877b20aa201208fc0210179044e056864108c2088c27891c909f103862c0846101c1043e82390a8813b0fe4333816d0139036e8288186813b1a144c9869e800b40a4002407b835e3f3a035c3c12221003e1d68b10800b19ac007800501f201ac005834f021e01ec2d6945f0d42084c20989171232409442a809d0596036c5e78bc109fa152c75988ab0bca2f5206dc00f00f6036c087407b801e01ec002866b01f2058c112407b801e01ec082c565192901ee087800f00d60d3c335800501f2002ca2f86a1042610241e98413082a24640c5885504160824067815f00f60cc4089811f0b0202b4a0f8c5d020a09a41e0934b19020d0c3a0821a823f003c11b41138482507c606407b801e2f64087866b000a03e4a2f800f082a002c0898c1102061ba403d41138cd6003c035834f0d42246442a8244821f069c007c00f0d0a001407c840f042e3ecc456400f8646003c035811e801f0014007840f07ea1a1407c8fb8801f003c0b5410b83421ffa007c00502de19ac035882900d62da43358f9b001601ac0878b3b022619ac48c8c9d10aa1b5caaf80cf0662003c468821907422d1c58880ab04d2302467087d125f103b62b8824c800b01ac00280ed028a4a3c1a7866b0d42246442a81972616042c4f88bce8217002c0bd40ed80d61a64002800b028a19ac076810b14e22ee45e8824704a21b547cd80fd07f22ec448c8d93042621542c6818b283e082c1048bd3019e057c32087ff11d625fc0fd410b80d60d3c0859315151d051600281451fe64fdc54b414580d60c8c08fcb69262a298a085c9a7151503b658b8b4b262a2972069c669069903462af80d280af1e94350400581a2015c00280ed176219ac2678bd081db034402b80050a7e3042068c0570d0a001406880db179e4adc9df40db8d0a228464640d1800a2f640688057000a03b430a866b02061ba405684610b0213c427c867f264640c4038810b01b632447cd891910aa0c741a4958081b73254631856507bd0346068866b00ae1a1434f891910aa0014a9e40d1800a2f6402b800501da002c03dc66b0d0a1a7c48c8855063a057cac080cf066203440818c3f00f6327a068c5750aca31fa03dc66b0d0a1a7c48c8855063a057cac080cf0662141448b8fb30b4605140db811f192a19ac342869f1232215418e958101a2036c48e893111b2320c4fd8b8f08fa1cec3cb84c1098a1d7403d845f103e23220a2c6850359047e21382bc80af069c002c00500ae2edc2d78bea80af03b402b811f0cd6578cb1088b50aaa2154aaf80cf028a34d422741458cd6578c45a88552abe033c207956f2c4215d42aa93f702be1854a1f8cac821706dc59a8a01235e1d12002c11f01da168c0e4826d0cd6042c00283f50cd61a14005869902c2245c48c89231f66215445e8f951f2e557c9ab818b02be0cdc06783a119f2161c227814482c34efc7cd8bdc800b1a140058bbb0ade4efca3d891712323ecc42a80051f29042e33582f5081e1a1409381c927ee042c4cb95e32ade22cc45a816902c23ecc42a8f95042e557c50a842e84db047c02b80ed0392185417a826d27ee2faa136c66b081e1a142d1812727ee042caf196212ade22cc45a85550aea057c0b481611f6621547ca82172abe033c217943f1409088e05684610b02544c27884870dad047e08f816f80d605bc1788b2282df19ac3ed411f823e05ae191806b06bd047e07680570cd601ac0818b7100d618745b483451f35015e08f80ed0cd6015c0b541459c56051405591ea82d701ac0b5411f81da047c0b780ed0cd601ac11183f104da248c17888bd1ce62c4a136c06b0d3e1a8c3b0830504da247cab742f180d6248c45e82f1165d) (ReplayFast.packedGroup 6 0x1dbc0fa8817235e4f8432f897082f72344543417595fa4cc458041619f362be20a3c3250779047e3408057147e1a82089c0570016001455a8ac9154233cc52441038206298a082c70d260d015e4048161087e041402b88070226051c46f8405212e02f407b8fef0eee1de42f886cf01ae1f9c3ad817b2686047c0ba80e3283905ee21f8c9482c310fc089857b101210fc4038105028e425c64d81610be219a420281130d0a015c06b817b02ea038c80e941d0eb21a74120891712320b047d9885511ba43248fa85a518b505ee02b8699059a0dea0b0c809087e04140a38405100e110c3ad8749212e044c342816102eb10fc5ec416184660fdc60882d52839051e4048c3e828b05ec4d941438e520e6a08fc669265a586c1bf40e18746038208ecfa124e5041602b902902260414335811d203a471407c88090af6252c5ec411da052044c40381050bba1a04404857b023e19ec7ec831917b1041681480570d32237c0898807020a1d242f88a3f0b16035c6b588971b2603f44048c94820b044c4048bd9020a3252089c057041904365978b6d060e2d8a082c0fd03c9040e53b8a7325422a5a070c3f12a41015e8148056819b53c433140579012015c64f80cd01c230fc16a81a6819b201c02b8c9f2112043446f80cd227a1a146319177210d033640380e10e922f6408688df0d0a19f402b8c9f0d2632549508c111db2109c08187770ef2200464d897d0f92041406693db0fca320c1188581015a0472086c0e10cfa0cb44038057193e422434993a70852581489e83cd13a204148268183286e05946f088030bf6431a082c7690ec625f2070c807056e015c64f960511be17c464a882515c230443138bd8819b157c22d4057821a201c942880900ae30fc00b8809021a015c61f821317b217744039097283a19ac64a85650d02589c46f8ae10d3a17c448b87a902f9015e08689590d02015c89e861f1012041202bc32d021a201c34085dd2c4e237c4048c950aca19ac1fc811f0cf6015c5ec8ae10be203340db827118c606648fa8a2510c218543748855015a1604089820b01c2033c0a1411f8cd6326ca0e9596821b40a4086880901b21a0489e8893187e04160829622821b202408641118c2e16ca086cc110366237c64a8807104a4a842f8874917b103ce0b684572b9a49b2073c01715a21a6432394ff03062bf40b68dbe819300844b185dd002a032430a889329fe49c42c0866b15f23e6c48c88551f2e3f9493940c98042258c00a80c915cd034e08a939b019a034a064c5dd0042005434c866b275e24644918855117a49ccac2941f11a2033c0af80c9022a4e6c0668afd15b6034e1ee837d124206c4236826d05f2160432540c9802a2be400a822315890086814801505b60324010840f002a005c34280890262034c5648acd0cd215bc9df834128be245c55a80f91f6600348fa8ac681a700540988af3002a04c410b86690042005400b80c907e2103c342813128be1a8407c891712463ecc45e8f9526ae062c1d083ad13a2093ca3b95e3155503260108015002e04c407982411592034c5654021a052039c0108115084a00540448131021a2b7415e86811142032455b410d802a0224098810d0222261c11b4111821a044400a813115e5044600a866b026241dc0ba410d802a04542128089019303249cd402182620054010813101e6005457340f58ade065a079c66b002a022409887bd042e2b141f8819681cf00540988aa881930b0400689ba8043036405e8aa0802b40a40028015058226440108685028a02b433580c904e2109c1098f8f0d42517c48b8919124603e47d9885511ba22f495f82150eee1de40c580e701e630fc61981a11f2e47d41d0815f292a3152079d41f18ee234464d40e7880e0b04320867b12a608bc3f6875b0ed6266c18984550b2e2d6c62692ad18910326002824f002900868148005002a00845b48b530cd6084c12782ff1f361e945a34057849e109c20382c10fd61fa404780f50ed61e848a989ae802b015c34281450cd6001434c80e72b26005406484151f1e517c35080f9020e245c48c814718e63ecc42a80cf23ea49cc0d38c4c819300140a280e7002a564c02b866b0d3209046108c071836104c2ac939d28be246407c88550192051a073c0570cd603cc073884300ae03cc0738415034e1a14002810d0aa232ec1ca8617088e3332086c22301cd03ce0798241187e088c62640f380ae19ac079884300ae10540a28005044627947c7956f01d2057c0b68331199903ce02b8145015a19ac6108c11081e3e6c48b89191f6621540d08f95283e3e5c1d0818b03aa309a02bd029000a015c19680e7023e2da41118b5280af0a7c00282ff028a02b4335805716a632548e291552c0a5204154868301f20434088818b10d223bc64f85810276058464680f31935015e1828145015a19ac002960529020aa436e825f0aaa015a154d1c522aa052c08680e510d10a7e00282ff028a2cbc60891c522aa5814a40810d022221a44778c2905a603940b087de83ab057c67c401581d200520b0c6d7015a190423386cd2b42012c15483ca828b00140ea8021028a2d6421382c10cd6101c12782131322319422784131e8a517c0c58161226907560a2866b03aa30542678cac83ab051400281d52b2610748198c1516b231945cb94691fa5)) (q (ReplayFast.packedGroup 6 0x4daa0bbc3e123e505460028150828b0014655410d8cea208a079c14525e2447440585550b06161430a863f02d205dc0798cc519622c3466a40f38d1e03cc086842710024a0c57094c31949043608692a115c2306a0bbcc4d02c32b8462440f39976333465686710b2603ca036c06d238d05160a28005011605840bac005080e022c2a684070cee202c3f587e90eca4c940c4906100b905165df80050116048c0a2417188c250143ec85d0828b05140b4c005011649ac40588e8828b2c8c002808b028a058631f911c828b2fc45f58bef17c61a242c98655283d009e0028027100e10ca09bc68b1de504c60d7954c823f14a491b411983c204dc08c8a6509623daa08cc4bd1ec10276002809c822b347c77e812f1ae5044e0028cb282234f8c00b40f59c8238c46f88e4b14ea099472840f1800a009a076c0052992528460f40e7800a31f2071c41f04d204041a189fc81b300145d540d3800a2fca068c00516e503260028151153902f60028c56813b009c54e4089800a03f407d8c1e80df00146154069881a505ca494057800a009c40394648043001466b4017800a2a7200ac0051941003e38482b48017191c6df40058042001400780570016109ca4f801700d2005480e868105e601bc51f808902e2246442a94d918d9022602b866b150e102cabc4021801e001402b800b0582100c2138021285a53bc00b949f2052005407180890ede02a47f087f30dca05149fa408980ae002c00b8015203a01bc48b891910aa23745478c8d192a56e42d2932d1d82326a010c005001e015c0058427293e005c0349029002a40740718021088e2d4c34080570cd650740d6402180ae003c0058017205200540028427293e01a480e802100df19ac08f406988060eec5a7806f063e477c0d58b188043245c7d9817716a5003e04e800500d2003c01085651899008604480570042005400790290d322cec62681150cd61a0c35089191246215445e8f972abe10d40af80cf074227444928be101a653ac13b408993ca1594044409d817a015c00782fd013902f600280bd203a1a0433e8069001e2a0c0648b3b076e102c08c8c328193015c7f940bd80d2003c02b809d189a19ac8d18c48813b003c5414069a052003c61f4005801e015c002801501b202f40348b3a8113003c626406980ae01a4002801501b2003c0648240800b003c05e800501e22cec342800501e2015c0988069001e090404e808928ca0fcc5df4089800a01a400780f10482086453f4005801e00140348241017a0f5c0078005017a298a002c00f048201a4002809d0111001634280570016001455a860914910276335809c81930864626409d801e090403480e30d0a1034007805704321b5453f844704910226335800f017a0904089901d00d2047c0078241081a248c45e8057292101a6007902900ae21ba007c66b001e01a402b837480d3015c00790290cd64cdc42a832a801f0cb48148057001e0054573866b00d22be4882824513a22aa4064817480d3015c00780150cd6507c42a891902c1003e02b800f00d2001455e831914a901a600780690112027433586970ede101c8d78ff90f6203442bd901d0d020fc402b86990d4205a40cb89171232248c205902510aa22f421a83ad2b0a49cc0af80cf102e13ec27f822f01ce410c9e08b8881cf46bc8e286e101f24fd43b981f50a9e3082068c0570cd62a5c1118f9b14ee248c9f087f3117a25c40bd409d801e01a4044902900ae1a645738a8f000a19ac2bd80e3203a1dbc7fc8681192a1a8448c88552b0a49cc0af80cf102e14f4330850105f25444236851901a2320a044c069001e40a402b808902b21a0404e8005157a112c52a409da05202741f8808902b219ac33d8057023e24644918855117a23440738e73065a536463681191835039e02b90290112056408f8923117a234448b902507e21a0454a8a8701ea29dc54b90d3086a0eb4536409d81120564340866b00ae2a3c0768c8c80d3003c196902900ae19ac04e811100d2001455e8a551a16455407381bb13a101a633e901d00d21a041f8866b065a015c0b4857b081a102c350891910aa507c613811918ed04468148111013901a602b8a9900d25692088d02901120564335811f12322154ad2941f29b2330204ec05715ce326c002941f203a01a642a826e801f015c04e817d02220684203876f1ff246bc3d8901d0d0201a4335857b07e2015c0b486a12b5a102c8748923168e1fcc45e8c71001e10d2034d01d0d020fc402b8a6300d22a1c54b822314ee0b043f98c71048504460be866b205202240ac811f1232215451f805702223fcc820417d813a40a402b869915ce2a3c5a980050cd61a14203901d0af61b543508c11122e24647d9885523ea56149398c6302be033c0be95b8822340a404481590d020fc402b8a63152a103c334907e813b40a402b809d0222038c0d0c00515523fcc52a4111a05202740d3815900ae039c0028ff90f56044454c8ff316d9027602b8ae70342015c5a98c9b283a02720d3d029011205649e78a3f023e245c0d383f1279e015cad6954f279e015c8898b6316da2e8c5b441a7a79e40a40448159023e245c6468c9b1746325208cc2c129ae101c21491c512ea419c08c81a681a321a4068804f2735069e99e87ed0db62f5a044c05701120686071800482fb) (q (ReplayFast.packedGroup 6 0x4ec02542c38b2a16fc126cd1703f60e2a09dc3b914f2559a025d0470f3e19741e583d1049a2f5c1f4804b07a6345c2df81fa809719842fe85ff073d010e155808b0772101c21c879f0cba0d142c281130b061eec021834b06b20d5c3dc82eb05da0fa416182c5027627cc87c837d0e8e1ebc1e9848b27d6012a1bec3c706fa0ad400f81c10bfe258221cc65d068a022c1dc87d90d710d1604582ab0b060ee420386b30d4e1fac3b28141068a198a0a0ca130a06032c0a0434581160aac35983050772101c3f5858326ce10cc2c281130b6e1e7c0ba933d06ae091c21c863926ea0cac1a244398c920d3c2f792491cc110ce93c808a885f04fc22082e885574bc404540a1a64a413a04ac4ed0e8e0aac050809505d225dc62c93eb0b821922216c1832ad219147f544259236390a0eec9b903ba0744706441d89e210664b08112882f1cd439483308823006400981248147039482e80a28817202c3f44119823213e408944038ada044a1fec3fd1df90ffe75b8d2d050e3b521fec7851e090cfe83c833f08e90fde82d922f0a32417a155c2ab0e8d03be08980ef1ce90fce40380f105a50e9e38190b0868711f408941a58026001c0d289e886834ce4852421184220d0c1d38ae684230d045594085810a044a0fac1f507460842110c4f70442044a1f2d28d02250cc6279833102250f7e3d7811287bb26143f143d781ae221a1b1c7891c9505a69de83db0f4d048e3ad877d06c5044e08983d70226202c091842902264e9c3e0816915260f7433a8fef0e922c241f78bdb188203541ef8aeb060e05941d783d908160814632885718ce227c96187e487bf4a1c6328b6f22a90f760b48a93024610a40898ca50cee3f645848bdb07ea3104a6c885910aa223445a80e118ca4a1c57582bf07b64b3a0b4c16902450f5e1168c8282472d640918ca502260f5c5ed9129084e30544128cac87af048c6528ae11959048e089812316b22a4c65683d71906103c089880b0e9241cc5ed43d7845a044a1e9c48f0022004caa2438b803e0ad2098c5f50e7e04c210cc65f0d71059e0b3821102da08620b3c16502cd0dd623a95b108e504460a4811084633f2c38382310b9613fc23a436987f20fd4105436793a62a047e5408981120342193c0e1151a2fb20a3c151017903ae08b82c128a2101c3b78ff9064e051c9f0838b01d6314c3df422184420da41b383751a910ae615c92bb055d0f366fa81cb1b7506560c9819516810f0e20c9276877b3ccc3c08f34877319dc04543b781a63a9405e43b3883e2f0a18dc40b11a20c6c42688b287570eac48643ad8e36466a1d5c82b008e3efa1cbc471288a28721cac6ad228908ce38887130e2a3b8a106c3a9075e08ca0b3c16704190af62d482bc871f22d442a8021a83e00821c6c76913a90e2e8d787b113dd0dfe2c0843a86fb0ee495e437ba1e20dec7ab878b1ea90dee878837b0f0a3d4a1bdc78121e10de63aa853a86eb0da42518d5686db1144953436984420d9c25c84a11a950d9e25e84bb12d10d96370839684430884a8e84bf09523dba167c4a5059d0d8e74387811d310d8626b913886bf19648fe434186822e3a1aad123224211da1a7c3cf28ce0f421a6c42313790cc61988f59180a45ba1a4cdfd1a12072c6e14345a4364a321a1c3b30756318a1a0c3b307522e2219fc707139d0c8e39d832286633d6419884b10932352a198cd43094a3d72195c93323760172191cb9b16222e7c4128b80863b4ac42398fcb25d90c6632d88f286274834977430d8126027c09f813d290a2272183c3f513810c1634783e905820b14a94924685ff1a3c40742fd8d1a18e428942f38cee38fa178c6771c010a7eb1388e884d34554405911d274e17ec14f4169822609a40b482d9a5e2160c15a4269822607241349327053f4714214926b0d2219dc4bc92f110164474885858327fe1924a78874f089109a6214811324d61a4413442998a2e462478142698cee202c401911c841304e47cf820483ff0f6c16c41d7882a03ec0ff9492826317d467681d71b61040610d81e481c70b24279405785e20792013c2f103ca005414f83f505e604043e980c902b2005414f801705320344078840f0d12015c037802711663ecc9f3821501f2062c071410185e600541fa829f07420bf40648017053203441348101081e04c40c580270412529a17ec2f305f3005c0378ab101a10bcea40829f81920a7a178c015075e0b8605e82db82a20b4e0458016859f150c127404b8b56008c17689c300950b2e272803d08ed076e0ed8276857b12cc31588be803b13f433684570aae007215bc5950cee1a348268b3d0cc61d4481e897d12a601743968b24800b0014a384299800a0a62045c00501150ad600282e085530014466429f800a324a13bc005118509be0028aa684db001455d4265800a2cb212fc0051585093e002857c8493001465c4245800a331a121c0050c510906002862c846f00143174233800a30c2111c00518c108660028afa842f00145b04213800a2ce2108c005159d08360028c4e8417001461e41f5800a2b620f2c005160507860028be883ab001466541bb800a2bda0d9c00516cd06c60028c4a835b001466941ab87f64e120d3c3a90322103c07d821083431a3c35e895b0d75065e3e78b7883130fd48d090ee82fb109c923417b8dfe) (ReplayFast.packedGroup 6 0x39ac0da8e688627032c743430b85ca29b2184ce971cea0b2c74d4305860a087c1658e66860b39e40ee8e6a86071964906925d2bcd036606c81f7223904ce06b80fd0aba04cc41c883b1f6621540f1c1e328010bce34686bd221a134ca6842198cb60862178cf0d1e36073479740d985e20eec1df808b002e07ac06c8015017a4554068840f241e22cc7d994c903590bc616982f1078a4a748f583b701b10bc60a883ca849f125c1274241892e0902177c49708b90bae24b8458846f125c11b4113892e11fa03ec07d02250ba625a811285cb1cec08942cf896e044a165c4b30225020e0418112858b158c08942c38ac2044a160c57902250ade2588112855712bc089407980f2044a14ec4bb02250a0630c811284b712ac089424d8952044a10fc4a70225083625281128407128c08941f98942044a0fac49f0225077624e8112839b126c08941c58932044a0dfc4bf022506e625e8112836b12e4089419787fa3c020bfc639062505ee211836482eb202c15b412d825a0b3a0abd2f306d905560e483b080b301641d641538e5205ea0a0c6010f4504f637e82ca82770bc416d413185e60b6a092c693032d039658482da81bf0ea40dc40cb895a044a061c20d03e902563f595250fc902068a892e902b101ce3f7815280870204089403f807e010c82384c70e6a25940398149002d00fe0249047098e47e404a830b007e012a039c70b009201cc82384c70e6a028c81a404ba1ce012c1de40a38d7e0d5201fc735232e00fc91a852f0a3e025418183090616010c024870b0e6a037c2fe906d0cba032c051825b05ca0ca2051c32106b64baa04ac03f246a010c9a9829d0092411c39a870b205e028c04a80c30a3e46642fe80e50d2a464c331959f04b5039601f80c302423d049a9904706fe48d2061c70b26a6411c021803f246a028c04a84c709921cd48cb902f0e6a030c4a392b30a76183427f87cc818701cc06182810249025633a85310129028e8178735014606d48cb40a3809200fc91a8043208e131c9a9873500e6008c06180a32356465c06fc5ff0c0a4e62051c675012b0dfc00b403f8086012482384c70e6a259404a803f0b7a037c051800081bf00fc2de80950092411c2308043098e13249a9829d0e161cd44b291f901be0c2c184830306b6096c065817301ca0ad2065c073004636040658017008a198a072c1551b3607741bd40df8e6a01cc0248095007e16f481a90470086131c9a9829d12ca40bc0518023024a0c949b840a38186032c33180450296005a01fd353053a1cd44b290470992118401f4095a08e11842649353053a1cd44b285cd007d010e82384c70e6a2594021942e80db349469487851a59010e09380490e6a01cc38580430186008c04a943d00da45c4837903480db16742cf806d1035025609390d88097439c3c2878b1e71011639a80730d1a40d2021c73512ca411c26393e2803b1c8c8c58407267a1e7c3f44019875e2a0a006c08b07720aac2c28019001a44e434692a901160aac2c28019001a124436386d32272019c09f85830772101c35985f30c7218c43f48c590f7e536c7f580b8801b101c04582ab0b06161400c81130772010c30a86b30fd61fa43ad87ab001a02ac31c863f008a007439d8ba90b262e9200ec73b174a2e6c00e8b9e808b010c1558019001a02ac21b400d880e0ee4155808b00861acc3f486a7003204fc2c28583001a1724a9a80a2801b101c15583b90116010c35987e90032160c353800d0b6e1914217813f0fd61d9404a85850096044c4e9808b0556010c00686b3212e10cc1e489d0801b101c1dc808b0556160c00c813f00861a9c35987e90fd61d9404a80450b0a044c0ba8649001a04c406f80e50742365c19140df856a037c6e081cd1bf504c604582ab0b060ee420380430d661fac3b286a727d6006402283c92a1d037e06f842f07d20c543618e9a81cb160c3538585027e025435980df060a10ba006c08b0556160c1dc840700861acc3f587650d4e16140ba8019027e1fa404a813d0866044c160800d085e3fac108836681bf0d9c08940458772101c155808b00861acc3f587650fd21a9c2c18585003204fc09e8433022643e410f83e9084207b4174842f242644cc7f580450c6227441b34045808a501c4c140a3807210b405c404b807a0cfa022c06329fa41240df40198116006488e403f8406071415a4019807e006404582ab0b060ee420386b30d4e1fac3f487650282198c2e0909d218216840ab81f902620ad201fc01901160aac2c183b9080e1a3402186b30c7218c43f587e9056a1d949f58141072a04c443a818101ca00fc17483e916d5010e88e808a8033022c1dc84070816022c3478018807f0114051803e8033010c06f804b0f760d1404582ab0b0a160c1dc84070c8a3f742e9813b0eca1f6493486630a06002400c817e82770ee4045840710161faa06fc08b0556160c1dc84070ed61c243f582eb0d561912025c3b901160aac2c284070b060e5c1a2804b0d1a037c9928359049a106206fc1130e8612343d7404b8772022c155858300860d1432286630d72022c1558583080e1f6417782eb01be0d5c91885028087022c15585850b06197433080430b9640da021c0430556022c1a285850831010e02182ab01160ee420384390f3e0d1421985850b06411c16187bf2462))))) (q (q (q (ReplayFast.packedGroup 6 0x17f4941425f9a0607d473b42499016472a079ccff041a399a067c2c105862a5a054c74105821bec05480cf1022005a067c08b01521bec40840a98e820b04169874105860b0454b87410586100c12485550dfa1be465d8c95207e02a429c8c4d019e51d496080f315f1092637c86fb100e472c1f9422f8f7604c20dec1bd21fe051e36381470022413a060c10b018233fc1558d06818306e4060421b9bca0cf47b84217856e39b2060ce6d056e0302103c3f1062d07864cc8bbe83ab4a0c8dd8d17200506ee1ce8324836746ec94188048363430c01241ab86c2015a0c5ce2b29f200d469f417184b6340a0a3c6c908d6140a085c0c11a0503b691b88f7029501ce0398639035e0eec181820081d70c243588315050101ce7d6800480af0cd402b8e6d038a39ea02bc2ab0406399a002c2d3024e009c002801500ae0fcc21a88b510aa536410b4057802a00148e280f9299a0912002c08b004e005400b83f3035a04dc002801507ea022c00b80c9004e0fcc21a88b510aa015c03980d1238a03e41a5884101a7035406940738cfa03c42aa8569058206c4a0f81d50216118432093ef02e2572463387690fb201cc8364057800a022ca4082f8800b0fcc045801700ae0b6c00280ed0d2e471400a80f9028e0ad40dd80eb0ad209ec1364147802a03e4a66814728ea035412280eb01a503b604582db000a0054068801700ae4d644598fb3299203b40ac957b037503b69ac88b31f66532445a8855081e44b47738125037606c4124877727e605940ea81ab045e3fe40f0400580ae00148e280150116005c99380f907e6108c21a94cd116e21440f2808b002e45540c583f3028e51d410380cf01aa086c06982450ede2b9440b408982ca051a002c01507e60b6c1b48005086222cc45a8fb310aa022c00b80f104be3b9c3b98089280206ec0458017028e4a0432780ec8113022c00b885504ca084c1379281036602242b4865084bf022c00b915101a20c5c034825e86971a5c075433fa64e58144b1805701923fb20a2c0170b1a051472d424b91de3edc125433b9e2a3c7c0fa8d32866b39dc73481dd1d0d0cce3599190845b08b40f2422b8b0608ac0a442d78f3a1e0a029c33d00a5041e05d810685a317bca13427b81aa2102113cb072615088e1f0917a84170b041618a4e83a739242ef8e448187030c11183a50415066e19a827a830f0d0c7a14129859633fa083c74707c9032e3a382f0818f031c08340c19d0e0b3c7344087a84e403a014c35b030d007e178804721a9006e1a5958b0bba0d2c06584d106aa1c9c7118227209e489c003804d010e554c00d8d211a56338c67880350dee00a4674801f0b52053c12189031202407c42388151096117c8c680bf018246540cd850d06660cec939841310b500a6393874300361c9c82780072aa6348437b90471a2a489c67886c90df634bc2d3802903a634c409481c92a69074e2d383770e3e1e6c4d2893f12721eb2014cd2b211a33741688bee80371c9c82780072aa6411c91385dd09a20ba47878e091b3a3b2401481d3050e403c36486fb1e22006c6e981291aea08ec436802482531c9c82780130022041c2fe924f0a560ad41e38746820f1474281402980523c3c7048ec91e261bc414383770e3e04ac43c887d20ae243c11e89a50f8a0cb4788879922b9021e1a58727209e01348239227019613441aa8cfb05d20d6416b84c3010e13747048d9d1d92041c78940878986168c2ee82ed067e034c711802905a236647698e9d1c1e04a414381d3010e430c095433f9ade35c46bf8d630256074c19f887c86b30d2c1aa8cfb0e4e413c0038011208e489c711916905d200a42d185dd1e1e382476486f103a60d6414382431206415c11d90a7271e35d21acc5952b361bec807410786ee06b406880e7020e0ecc03740cb81961bf49b7834a86af22044844355a1220d2a065c355053a032c69043559a4a0ba4784434b83f2391412681cd1a42137466e834b1386149c93f93df1a62177c006858f1462331406b8a9a8697391412681f91c4634ac12681cd1a42137466e86fd223634b438c900f0e861d1c69887290506177c68a823b00be21ac43b90ab0906098a0fcc1f91a4a093478b41f983f20a746914345909e090219fc90504850bae11b901705d50ca6346905e864b124c1cd432382560ddc2ed424f91e2093a189c00708ed0a0673683131d21085e1248137042d066634582810b2606641a1844528550316a2580c50a750afe405874884d30664a538b0482e311840b882890ba213fc04d8624819b455407b93a7238a050406640dda5e2202c347800d145a161413480dd053f2c8c5b18ae116d10376347880b145a003433b86b9045a0c8c64a8beb1976103c06e829f26a2109c42a80e5116a03cc62682bf05690c8e191840f0d1e202c516800d0cee1ae4192832917c62edc338842701ca03cc5df895505690ca6006880b0d1e28b433b86b9064a0fd45708c1b084e039462480f3056a0ebc06f831718da422466240f38c7203ca14fc00d1842306c5708bb681bb1a3c978858504d2202c516800d0aaa0ca45918b6316d219c427e80dd0ebe170a134c80b053e09a2194c00d064a2fac85d8cba864b4a844128be2864708b40068bd925e2160c64a8ae119190c168548b7485e30c141784315862a0aac1658e84862b) (ReplayFast.packedGroup 6 0x348c68a805f0e42099a078c0010cea1c8c8b286a50ef5039e363847681a724a439e40d182aa188a064c1a10001030e1608403152902f627a83de813b249c39e4089a1f60002037c581029603a4a20402780ca3fa2010c1f91a4e083478c40179a4a3c840df81f92b163c8a00acec9050e3482000c00105a5002e0df8f1a8003000440680f08003005400081e5024e0b6c215836907e6009c21a88b510aa4e7c12281ad07e6049c2158027086a22d442a8017001605640d4802105c1002e16d80bd002e177412585690856049c01384290d2e01bc0058641299616340c3406f824e0fcc2158027071e10d2005c0170ad20fcc09382db085603c40138435117220fc459902508520da40058089013a030c0648ff901a604d407f806e81930b6c1f987dd247e0fb415d831a8187005c00580e6813b067c44240898bba092c343867d08521a5c0d2809d01121f643d887b727c21fcc0e7906d0e66120406480c30b3252ac3319511136613ec1a1898881870a2401186610b7609fa044c09d05b63fe4044409d82e605e44b940898bba092c9fd85d70b1a0d0c880821b1c45005e2158136800340a40938001041e005a000d029002a054481480c3013a002c000902902a2072404494388187072406183af0016084a000c001013b40a40a88127013a05148a883f301a2005441680bc800345540a2800b03924ce4a038001238905160a280d1024e4264093833e828b049c04e820f101a04de09380168227079c0cd4017804e0fcc00b801501a204dc0d64111849e044a045c59d2bcd01ee0df81b51a4901ce6948f23053a3cba002c073000a022c8f283e325c501ce8448073035e1a3431c86b100f60444673938b2526579c01c900102fd01ee84480730d6218e40d7820100f607ec1dd87471d664d340a2863903f61a34af383df0cc25674046417f8cc202320a2d1ad1dcd050e3a383c10036050a039d08900e618e40a28005877e00120a2c0730c722034045c08b0289050e0c581430e8501ce6e281af00e6339c088c3c101b101ce0d7904700e609740bf81fb03a20464393811083a3011c759831c80e71f548278073022344940884073835e4bbc89181fb00e64d320c5c7470036403a0a2c0270289060e20782b30429059e08b87470036109c807818b0ff9045e288801b0e8d040621480e480170014005869712d5032608b94488017520404580c90306059c99381010015062e391924c8173084472040a9849a087c0e68cfb1c9646f472140598e46014e3a3801b0e85013624886c72272019c01d8fd104b202e440592010c720864186401b815209bc37e87410556014c37f80a904de38ac00d86fd0df21bec3a086c7050601347a58f651f0a3ba401a922310d621dc0c58491224a35446d5916b2baa01620c5c01b015209bc37c804d1e961bec7c286ff1c560a0c37e8f65006a488c43588770e820aba026c05304de006c05486fb05021fbc0268efd1d9a3ca41418f171e56017c13d404d8502460417a80530fde1bfc054826f1c56006c37e86fb0e821b1c37382830922562c82792270316177402681d104c221e443e9057121e08f41688f4f1c223d4438f879b06ee1f1a0e8cedb1dda34647038eef03a20dcc928426184c2098c38f8f5106de3862140c6ff015209bc715801b0dfa1bec3a086c70dce0a0c1408491224a562c913818b0bba0a8c17c830300b2369c6d691791b110c0e76d8eed1a323bac70382e91dca24cc777871706e624f202cc0591aa63d348b582e91f0e24cc7c042f99dba3d9c02c8da8854721e482b823d054621e482b823d05a23d3c76d8d391e9a369c70882e90e9a0bdc3628f4712663d42168c3391d190a0637f80a91c56006c37e86fb05060b4443c905705010b4600d80a90dfa1d0414182af9dfa3c247668f17039a017c497915b1e422534705836b1e5617eca1342a39ed23cfa029c0a904de3cb4363874100361bfc16882af092202a41378e2b0dfa1be437d8283054621ac43b8f250efe3b3478b80531e4d0b46054826f0dfa1d04155c2a5208e097e12f8f0885470a0c140cf09006a3bf49118f2884df09bc15180170df20a02151c6f90df6092404542818df6092213dc94d06e21c7c3cd87c284df1bec37c8741024e09242c6426d86e2394a11dc1ed08a64862111c03508bd07d638f8322818f1c7c3cd832280a7492c17a9180803702a47238053055a1bfc3a0801b1c91014e3a080530d6609ea029c7410df61be402980c7230224cc730958a818f1344151826d044609ba029c05305061d0415682a305021acc35680c70d4e4604331805d08a20b42029c2f505061d0415682a305021acc06386ff1c461bf437d817d084e07d42828053078218e4a1340538d4e1ab436386cb0dce0aac8678a470cc617bc3eb864906d6168c2dc823b1a423c4476480531ba508ee01a823a85571a9c356833321260e241ea423b88be230446488771042098411e8ed7067a37320fac74105021acc0be8283055a0a8c35680c70d4e1bf436386cb0b12589c8678cfb0cc617bc3eb83c10c920ad42dc83cd03ea390a063c6ff0dfa1be436480c70676390c11d886b10ee0be41558d2a85f307d472242ab9a2a348c92582f50efe4604696423b9c464e4c6bb81f51a5608ec66e42818e8209ee045858c84df022c976858e84db1acc499817c84cb)) (q (ReplayFast.packedGroup 6 0x255a046c09f03a2146404686630bda123c2468013295d03d627188f681df01640c5805c804353a464a40178042005a005c00b031a063c43d400b8452207440a887f106a099c0c88108800b002c002408d833e0232069c6c301dd032e0a880ec8017032c126800a8197348c10f8d28814f172c3f2409d83a20272052d58b0831028e72a83631c9902760558166813716dc4a8408d83a24dfa02dc1ad043500de0d681a90566032201ace991d12080c73e402980120cf2002cf2f000a349a00fc453214900360948f0d1e5e0ba4694400584b639e2001c1f9033e3652000c1f9034a003400080a5000602c400284770d8e12447224005843208e42ca85890a320b82001c0030002007c0fc81a5001a00d401480b1000a581403a842516da31dc54c929b199900d605281f9006a19840148659034a02340f381f10162411c158835d01e900d60f380b103f206949524029816206940fc85952bf2079c94c401f8006000405881a505e1000e000801b01621d0c3938e67000202c400d87430e4e062c15181a50676079c15282ad000a3c647298dbb1c6e39641b885a918ed00060d281f90006000404980ea8007028c0d280670136032a000c0a301b206940e48001014e00e4001801f1bbe37746f089450596378a00fc5dd04f2395c15e8e5c8007069406c8001007207f405380050076028c2ee81c9000623fc3038945003e00a401a8037106e485443889051d2216a41214037866e0af4149909b10e2229c71d83351ca500d60148e6d1cd622941368e34805337046df82cb1b71007e00f8dc71b960b2c6e4401f9c4e38bc15e8e2c800700ec71480391b7607e40d2800d0146044c0538037000a000c4678e670dee38dc73c8d69050a16a490a8a6b10e6035c46382228007036405381a5003d00060fc81a5001a02dc26984eb000239ec0518e67039217740d281e71cf20af46ea4001814607e40d2800d016e13ac269811301b207240fe80352472016c00080031cb100060fc81a5001a02dc26980010c1e03640fe826b072209f4014405b80b63d743798f7a80b71bb43758f5e8007177471b809d1eba3dcc70a8f7b00b60dbc2d38241068a240c001901f05dd027638a828d01a6384c04e9148806b07e40d2800d016e13ac26980d90bba07240af80351d4e3af475f8ebb06ae380a01ac1f9034a003405b84d301b208cc72c81a505e6028c26981c902be00d2119c1a503f2003405b84d309d639ea01ac60f0bba1fbc14986ef0466034c7ad8f77061200d49e2877d1ef21f647ba43099a1a384a0afc1a509a6183c3e9826a822707e40d2800d033e08642ca8d8d1b2257e408980b6814707e40d2800d014608646c691f0814700f40af870b04f6028a0afc1f9034a00341ac8e2902be07e40d2800d06b2036472c415f827a07e40d2800d06b239ec0af813d03f206940068359007a03642ee81c90dde0a4c19c94a5271607f426f82410612241c69b892b06b61c5439e4339852607e40d2800d06b2079c757830909be47c400280651bea485c71b415f827a07e40d2800d06b200f40e48f7302be379c0f38eaf1c260c2426f91f1023e3f2c0328d831ef20ce476f415f83f20694006803d01b2057ca5284df04c10d6e7708dcf1d4e426c82c8240806300c49e240d381a609021abd14906ae09021acc03d00ce133405b43559da60a1c695434b918a48921a1c72700a50aa60828d9f1b4a0aa4671433f809a3fea0f1c3d711b623947d9885d03c50cf698286628677014c0c592b884c3024c1304339805e0dbc9e2433586e20ed2199c1a5043506ce0a881b2811707e42e5400181160002124c24900010cae81080008653472c00042f385e60002192d5b700010c8e1948000845708ac00042ff85fe000215fc2bf0001037606e8000808b0114000431da046000218dcf3d00010c661ba8000862f0eac000431587860002186c32b000105d60ba800085fb0bf400040a381460002184c35f00010c1618c800086074a440004299853200020d3c1a700010436086800082fb05f40004247848e000217cd12900010b868b6800085b72194000405d80ba000216cca3b00010b4e2a6800082d705ac00042d19dee000215dd24700010ace69d8000855f55dc00042ab9e060002151ca3100010a764bc80008513277c0004281a20e000213fc811000109eead9800084df44640004263a7060002130d2ef0001097696c8000849f22a400042458792000211cd2650001086e88e80008433448c0004215a2960002109d1090001084686d8000841f443400042018a2e00020fdd02d000107e6346800083cb1aa400041d18d4e00020d7c631000106b631f8000835318f400041a58c7200020d0c6370001067e33980008337190c0004187901600020bfc691000105e62bf800082e71af4000413f8d760002076c6b9000103ae35b8000815b1ad400040ab8d660002054c6af0001027e3568000812719dc000404d8cea0002006ce49000200349608e45015a02a2006c94500024b04056809f0156024c00686bd10c61adc40380ed01d50036000896d027e3f5482384910e02003402695151aca0bb4182412982523c2c1678d26825306fc094400d801a57020aac001056a1da43b18aec82a31a3c000414580021cbc33a898b06f2073a09bc2d9000104462a087190221049e11c92b081ff) (q (ReplayFast.packedGroup 6 0x86a018c18b0bc1009e0cd80dd034a44e401380ab0062015c0c58035831a069404c4031834a066c89c80dd004e02ac0fb81f3035a04f489b83a7011644e409e818d02b200d491781c91c4600c472987ef0246033c74540318bce36ec72c8e7b006239fa013c0270336086a013c03901ba009c043805d009a027c05181ad03a2034c8589427018202a48f840d3810e062c89c810a8183283c41e92d7067d028e02e804d0195027e0be8026813302840ac405d829a00e60c6808701ba05640b981ad0336063c07a80c300ba00e40c581c280bb0d840b9403982e6066c02b402781ba02640cf818d00ba03640438159013e05cc0fe80390146009c7ea85e10e564e2492187fb0eae1f5c413954301b5028e02e91550132013432b812100ea055ca8a8108813f01340cf819b013e03d4060409980ba021c0a880ed041e04fc9bc81ad01461ff42289173284e0262051c1ad1faa067204cd0b10336034a02ec05d010f0694000830308f63f5a02ec0b100ba0f040dd805d0162050c0ca817305e24d7c051405d832a06340ac809901620544076819f009a23dc02e8087073a0bc202ec05d235a17820cac0b1064a02c40d680ef032a067402e4195816203bc0d68195284e42c408541958162065407781d1035a11440cec10b230242c20cac0b106c206540778056832b06b407a818f809a00ba0c6c18d2555030602887470355014602883430181041e083807c831b0c541df82fd053106162c481d1202505c6026824e82cf085415541639c9236d472581db1c85057e722821f1c95053606e8588828f56d41f24003835e000a099d1e7029103ce049818701e61faa095c3dd193504a69cc8478823f2f3406a8a868217390c72581dd1c8904265978a77183604cc61040a18142394a018c3730061031e5c78b11173e2e6c53683f51c6501f603e80c680a3014412f410783360694094958b018103ce1f082ba81cf039c2ad8573152d039e54a8569197501f603e820d037239ea063ce7702e23a1a057ce8f1d36080c74140a98026001c23b84730d96146471040a1938a37c204ec5a122e10236729808b0bce396473b8e7b06e60b0c0dc8d01007a02d4032839b032a2b52045cdf51bf6080c6fb408588360702041c1af023205e40d7800c810300dc0f280a90342388203cd225203608fa027c649006f020c04081af01ba00dc0d681a901760f941858d0700f2013a041c1a90e8d020601b81ad0352037405d81af0e8e041c160810b00f302ac186404f842e042a01bc1a9006e02ac0d680dd0176013c15a80c31a061d1c021830b1d0d013e06e81ad0352013c03c830b0086020c5594079806e06a43a380ab00f20b047434079809e00dc06e81a90e8e02ac0d68e87058629a40428a4e809f03740d48747035a02ec683803703ca03740d480ab035a02ec185846d035e06a468180790406336c0278d0080f316d40cf866326da3ab201bc079006d01f668382031a0101e60e8852501ba06a42c4402983a216d42e2819f278e0ca4014936080a303cc15b81c51a01011e0688e40805f054409f400b850e388a004c009001634241068e888013002473e402585da35dc539400b801234240058e7d04b63a62005cd090012027473e824d1d25002600483431a120b3c74c400980163ccc73780092b16414c00395530646146410c40099cde257c0fc805106320024003904f105e1b1c23885cb062d002e39c800b1a8a009406e8d59036a35440178d5f0b9e33ac03e804d0a3201e48238e9d1a3a011c2ee81f907ee198c6ad85ff0bd233d203ec707206e11d4004800712be20bc045402f804a35640da8d51005e3a7430180790e624a0c028904f000e0c6203cc04d0a320992017c0251ab206d46a880dd0e721e6c017804d0a32411c68e80470bba07e41fb86631ab617fc0638cf4808f020468b85e319e900be39c905b1a26234c2d190471ab6058c675895f03f20142012c0250bf200bc4a18349021100be01281af245e344c37785f919ea17dc74e85ed03f2177439c917119be411c0178d1d1ab604ac43c9057047a0cb40638d5f229e0282012c4931a3a257c0468d51009e3394ada8933237633d474e8d5d06ee0bdc2a28c7303aa3082005c1b91cde0094005804712be023408985c71bd2072cada8e16808f00940dc85f9008e0234744404792860d22005ce6f037e0094021807900fa06e47bf800b03f2411c77a804703b201460de9070808f07e42ee81bf03723dfc042804d0a32198c2fe85ff1d3a38740fa81cb0f3637b42e78f8c8017124c77a87151a2e257c02791bb1c3a14a46d78f8b1b0a0bdc05f800a804b06e40df873900a23dfc0128493015e124c77a8d172506257c0278e1d1d3a14a46d7812b03623612012c1bf037201447bf81f907ee3b0c14a8025033e16543318519028e11d40048007105d009646990471dea047c6c281f90bba013428c86630bfa17fc74e8e1d06ee04ac43e887f224e20c48ba80251bda36bc02380e7224901460dc8109011a04a40af85dd035e17dc2fc922f1d3a385c71594f9208e014437782951dd20ddc095887910fa415c893823d22ea06741968de9029a06120afc109011a04a42498ee9009e56d449991bb1b56385c74e8f8305ee0ddc56281d515b5044e2478113091904a60d281ad04c6123c089c6c70625042615a81ad034a) (ReplayFast.packedGroup 6 0x1c4e5822d00fe01dc009828b1d96044476a404185060b9c382803b00460004914806704aa47bc970825706a20d1c02e874703f609fc09d8049079e512c963804100de046ca2b804480cf0a0c01b802305be019c8e88201069d019e3b382df05060b9c01d80230002141402e90c51e3635ec13d922f1e4604bc0888f350e560aac1a7405f801600ec00082830e720b94147893b00ba05e47668ed323de40543c2878f161e017c76a400b850600dc01d8d2b05ce002c13d922f23de405427082df12763aa4036953700bf1fdc3c6400b800200ec691800b00bb0cc40bc83e48017345402f850505061d1c00581791a5a3494a17811080170a0c8e890af1a563b4c37f800a802b05e402686a5207e000401d8331009203c40118283000e0f4419683cf0a0a0174711801500f20b340628423100a0d4c1c4945880bb1bfc1a6404982f200ec1418023000e0f441e7841f063e3f6c0008331009214e4a2082f506d614147118015244a230443b80ff050e38c2024c0230506001c1e7841f007605e400083310df200fa023c7871c9d001e02e804902f200ec000800700f6011c13a827300ce0a0c039407b82f200ec00085050506016c397827300e60a0c02d91e71d9e054c2708e23170e0a4477e8efb1df20d2c0964073866248f488a40678506054c8e78e9f1c460a44a998efc808f107c49d8cf704a60c3c37f87251355001e02e804902f200ec01180010a0a0a0c0338007127633dc37f87450da2011c18f817a808f33dc49d828301a2531c08a80139df601540424007807600040448023050601cc9b9935b0026001c03d8046810b3bec77e81111e0901ee0c0951e80e7019c02e803b000205e4282833100e6265402a81971afa0a5caab812f02223cd2039c5330095019e01d8001011205e41418ecf00b646040a881a11fd242bc0a28013013a0cc202ec03b19f5016e141893b248233da024c283004602e2022c3991b1500ee0c38283004600ec0c740418706450201dc0dd02f202ea011c001003601040bc8023004e1072011c01b008205e40008023004e0882011c001031a006c06e803b0e16012414191ef008211840228179004609840ac872502a212040bb85e1137e04a2022c04108c200ec141870b009a006c0bc80dd031a0004290802704420544130866302b245fc2d0815b0bc100fe0a894088077009c00080410076006c01f841d0dfa0a0c8bf801b083a1bf414193730e8a3b3c026821101ba0724758804502420aa2022c0dd0036063418890b9008a09840ac85e103d2071a022c311083e0c3c1f582c71fee32a2020c041007500fe01f803a80830a0c3a3403f850605e43a3403b8002009c00d822102f2001201cc34d079d000601c800100ba00ec26b82d1008a42a201dc001007606848188d0e807700e4000805d05a20114687403980ba1c9c141874509aa132c0bc86f9207e0b42011c04d039e1d9cad340018506000402e807300b600fcab0400185060174039800102f2019c3638485091248a401182e703f619842808041023200e401d80b31fa2025c180810d0642057458783830381010639a84d72ac1008e9148179009a084c81f954b2b920104075850104b2095c00d8023068e27e40ae8383010a0f3a033c28300ba05e40338073000201340e78705042640fc17180eb0036135c0d09035232e01ec818809b034642dc517409b8e0a084ca0a8179029101ee02e828302f201cc03381cf050605e438280670ef6012a033c04d00cd01ce0bc804d0e4e132c37f81cf00cf13fc35282e70639000606e805d02f20a0c0398067099a0004994407380e601740bc8119007e24ea039c05d09ae0684818893a80bb411c1a1828300e65584033803b00b901ce1a1810e809f006c0274033806601ca02ec0dd016d016e06e8358806b0ebc103403380f6349c0dc8f20804f016c02e80dd01ce00cc01a801b0136058c01c801b006600d404d81c9004e3bfa04dc05b09be391a02dc01b1c9200cc199913902bd00e60f58038806703740c6803306660562028c0dd01cd00ce019805b027900ce00d8e490066177426c80511e0e177c0c58f1280a300cc2ee84d9039a3912019c4eb1c8e139427580b10bba136406e80e700360c14aa586f922fe074c729400180360a0c08c84ef01b211ec01a800100a200cc6e88ddb051a40c46e6405188f6000414180d9003640c455f403380360a0c08c80d9006a0724013801b0506046406c803500a213bc0e4809b1e1a00cc2d482eb046e142428589031e6635ec80f82e705de1bdc711409b88f600040ed828d20623b22028cf211e123c8c77e81db1bad00d60f38038804f3be478082771ba1006e06e8035004e066c00d80a3003600d4013819b013e006c01a819b004e06b40d28051028e074404989c3278e146404d832880a3006c01a80930336009c0d6816f028d006e028819b00a61b4c0498747003606b40678095006a43040c2405183361d1c00d803503de009c0d680c100a1033e01a81ad033602ac0288747003607bc01380c1a45e0ae2028c19b00a102a60c380ee80a3009c02840a38156027eada807c81330ca419582d6810f0f8c1f3829c806b021c0cd83430316037401a40878336069404380ab061a021c013819b035a05ac1f240878336041c013c1ed004d01760a882da80af15a4a6a4039804e)))) (q (q (ReplayFast.packedGroup 6 0x77c0b28c4c80b301dc02c833315f101de1998aa880b3005c403908904e2004404487490116016403a8fb31166003400d8ae7157a4ed495089d105aa2b12006c017100e03bc0498025000605ac006405f87f6013404681ff00bd014e0048101177d00b6029925f00ed00160168004811b41cc002405780ae0012045d4d5000902261608004810b037408f408381ba031a040c1e3000901fea5f800480fb089c00240438086001203dc327000901e60a8823080ef0f5c002407384120012038c1d7000901be0d3800480d301a4002406d823a0012033d4c900090196750800480c75334002406181ba056202fd3350009017614d800480b70bec0024059a802001202accef0009014e9cf8004809b0354002404181fa001201fc0d7000900f609c8004806704d4002403181ba3e72015c94b000900a62b48004804b05440564019800a304400c80fb082a100200cc0052456304200bc1871ca9001681480dd151e03740028017152d001606e8025153208bc0c38093000a2a54020803714e60ad43af801902d100960128029002f005c015840705a500ae06e8005152a298c4128a76804b05442d18093000a061c066401781ba001454a8ae114e5002621482f8800b05440128004800f00240154005800e0014001c151009a0a040c380030a4e1464053400381ba005c00481750005005e00b802b814a003200bc0a901050016003800502d60a02002c017000a001c015833b0019005e002801709221b1c3688187140d005e0158005002e001c19d82f111aa00f423b918102be541a00bc005000e00ac09284910c1e005c0194005800e0014004801791aa39c4124400982a244e408581170852009c0044005800e005c0028113001900160038005002f562c00b402b800e00ac68b8031007e005e029841902a2013437e8819245a005a029c6d300a500fe003802b1a2e0014018c02b1a2e001c0188141007e062c085403f82a20134331851901d500c60158d170062042c46a80f28063037402c803f004e0d02015c0dd000e00ac018833300c602d401e80a9000e0bc2019c00703160bc2018c151000e00ac02680310316180402d82208063001c0188059000900c60a881870ff900ae0a8804d092a01c491385ff235a3b9c9fa802b0066198c28c800c80570374199912e804b0b44003c0dd0036295406e802b000e00940c38101057e4e9c0188a7300322a0c0c480df07b22a1c1978c670f560ca2018c0dd15310096003801582a206a40d7824b0152042c2368031024e0922003c0dd003600ac52a8a63152e1a2c00381a11536009400a82bf14e5009606e8a630056006c52a800703422a6c20781a91532186c3e088070e9205f402a400781ba00ac531840f003629542158025100e1d240778055084e05f407289330032001c11c81891531009606e8a9714c61a2c015801b14aa10ac15f8a73002a060c0ac8025030e4222015d0290055016e91680bc80ab0374081404f881a09a2025c19f1cc9012604980948043008457c401d8cb20072023c187036d0116049897a8083024c7ec403b8126582201cc09327b500de00d82ae8063006c8c7402d858a5352015c0dd151d00a606e8a96804b0374543819114c5008e06e8104803f037409040158326060a009c15108a100460fc81a10635002e47c822480130024085818b0555002606e810b003e00c40ac40078216006c3248007100e00a400d8007100e0322003c0dd000e02bc0f2801b0c92067c003813f0216056403e823b007a018405a80110012022c02782830b8e17142da8fbb024e002c0468e53054e179ca1980248017018405a806502b21fbc00582c30416064c5b4400b9cee38e46de8d931ad63a2c0a7802d017e0bdc60c4009803619240cf85b5018611d474786c903ca4962003c01b0c92042c06e81d10a4a1622000c03b0012000400981790442107437e800b00460a0c0a88ecf0e8a001c368803880270a0c3a38009000200ec002400b8012013417f4009800200ec004805d00120a0c01b803b0046002c0bc80ab04f6013c00982831d564452009c00b0a4e0972005c03b0012004c00a802b222a002c1c382aa8017002c0d08167002500ae009828325be47ba00ac03b00125582009c0090076558400580230506001c1e781a1002605640008385234a0282009c283001200ec0a581490a6603a48f782831a1e479c025400b801200ec000807c8013002414180370076008ca11874702f20684005800707a20f3c00981370056012400a80f10df245fc020876d084201140bc804d0296052409f852308220202022cec703ca011c75c4041a18201040bf822a808301343318a13029500fe0a8951a8057008c14187470016001c00983cf02f2508c01d8387082e0e048e7903f02662012009c01305061d1c0bc94230016008c00383cf001200ec211803f0df200ac763804901e2388c1aa878107fd00ae1c38e5280270a0c3a381a1001605640118007079e05e4a1180010f820544211880501e2012483580a080170a0c3a3817902e100260a980090eb61bfc14194230e8e1d14109872528820b74155802305060d3c0034009801600ec00085050506017c00980411e3a3b4c0048f3300aa05e4a1186ff215e3c9429c8f0f1e721c3c01581111e761bcc86540138076008c00085050506016c49d874702f2) (ReplayFast.packedGroup 5 0x4c1228beb0ee601c461087f3007200d457c8cbb04a225240138b9f046a01aa006c00907f2005c403800d0e9200ec016875b00ce02047d988b3048a0384636400d80820034002868900a200c4010840f00c900360208029001a2f64950808d00563044138866f008e326a006c009000a005c403840f006a023402b8abd00ea006c144800c8013005c40380090e9200040078b6916762c8c0149097080a2db4169866f004600aa007c017100e00243a480050d12003c5f58c4d212e101466682d30cde01f4610400f802e201c0048749000200140208029001e2f645df81e1081e101402d82d305b2021400f819902f23682007c017100e017c046875b081e0cac61f40098002002400b880706561d6c202909700a20004002813101ca1ecc16982d90812008c0058cbb191a2d8c6608c1b18da1a1c1fa801100aa01a43ba804f03321d9499e80750742020c16482472935002e011807f007e00645a940099676313461f8c490082018a000c093002e201c01b810100020ad40048c4d02c2014a000c001002e201c00a8289000500260008017100e03dc9d3804507de00240b2800b0112010c0398031002a000a005c1650002005c40380f7274e01141f78009020210a400285dd0496024c01b81a9004a0a242aa803100420c1c1028073075e0f6442c885700ea20fc44f8033193203e43d5821d0652012c048801d0e0602f2000c017100e024c01b800901ee4e9c02283ef00b21f04080800b15f20ad455e8ad115fa00a4026816d0cde01ec039806d15b601d407c87cb02aa4024000832900920e4c1c48ab30072003a005c017100e024c01b800901ee4e9c02283ef00b21f043958101000a00f45f58bbf17de507c47e866f0016214c5e687ab17461f2c194838d17c500f600b880701ee4e9c02283ef02020174014803c80bb01340028017100e313466683070cde002c1ed82a10f561d6c194403d809a005c40380f7274e01141f787c1020200142ee824b0d0e2b8401e8c511982059403d805d060e01cc63b8ba5081a01d402187cb18ce309c0bc93e10132038a01ec66f007a0f7202cc017100e4e9c3e08005192a2b9c64d8bd90d0e00a4095866f007b4ecc015402d802e201c3a4803b191a1d6c0164005a05200140304021992a32345708bd8800b086c00b88072322024c0028017100e00bc06581a102990046018829f04e2016c65d8beb192a31cc85d93bd18420e8c16984051899001600b88070e920044844808900b2010c0028b531646398c5a3952f117220fc026803c800b005c403801100860724844874904e200145f58c95004231cca97819100de22dc610885105aa)) (q (ReplayFast.packedGroup 2 0x24c00b880702f200ba007c017100e09bc63383290fa2108c00285dd01de06cc085809908da01e2006c009012600142ee8017100e003464a898d006a31cc57c8013048a108c137801b0ee62fac3e5802500e230843f98039001e0a2402381b302d6042a007c017100e00340048c95000a2634639826f0f96) (q (ReplayFast.packedGroup 1 0x21c00187490076101c0478b630eb6002a001c001001a2d4c00b8009012600142ee880716460a7c008800f168e037c554801b004a000c0b580068023) (ReplayFast.packedGroup 0 0x8148017100e00040068b690052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33282 : (runProg 6 (evenMask 217) (s33282,get4 s33282 0) p33282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h14 h16 h24 h56 h60 h80 h88 h103 h120 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have good : Claims4 f s33282 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R Z3260 u125 125) 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z616 u80 80),(R (R Z4544 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5525,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2231,(R (R Z7306 u16 16) u80 80),Z2231,Z2231⟩⟩,⟨⟨Z159,Z3506,Z159,Z159⟩,⟨Z988,Z4831,Z988,Z988⟩,⟨Z1789,Z5712,Z1789,Z1789⟩,⟨(R u45 Z2383 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z314,Z3725,Z314,Z314⟩,⟨(R Z1173 u24 24),(R (R Z5044 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1906 109),(R (R Z6784 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2553 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4091 u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1391,(R (R Z5337 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2069,(R (R Z6981 u24 24) u88 88),Z2069,Z2069⟩,⟨(R u56 Z2843 56),Z7799,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3328,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z773 u77 77) u80 80),(R Z4624 u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2251,(R (R Z7398 u16 16) u80 80),Z2251,Z2251⟩⟩,⟨⟨Z179,Z3572,Z179,Z179⟩,⟨Z1019,Z4924,Z1019,Z1019⟩,⟨Z1823,(R (R Z5744 u60 60) u124 124),Z1823,Z1823⟩,⟨(R Z2459 u16 16),(R (R Z7486 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R Z350 u103 103),Z3763,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1286 93),Z5217,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1957,(R (R Z6819 u24 24) u88 88),Z1957,Z1957⟩,⟨(R u49 Z2591 49),(R (R Z7660 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z541,(R Z4222 u103 103),Z541,Z541⟩,⟨Z1413,Z5397,Z1413,Z1413⟩,⟨Z2133,(R (R Z7110 u24 24) u88 88),Z2133,Z2133⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3397,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z920,Z4734,Z920,Z920⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5614 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2283,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z2283,Z2283⟩⟩,⟨⟨(R u1 Z206 1),Z3632,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1070 93),(R Z4971 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1839,(R (R Z5799 u60 60) u124 124),Z1839,Z1839⟩,⟨(R u49 Z2492 49),Z7546,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3854,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1329,(R Z5250 u103 103),Z1329,Z1329⟩,⟨Z1983,Z6841,Z1983,Z1983⟩,⟨Z2670,Z7691,Z2670,Z2670⟩⟩,⟨⟨Z561,Z4344,Z561,Z561⟩,⟨Z1447,Z5443,Z1447,Z1447⟩,⟨Z2174,(R (R Z7196 u16 16) u80 80),Z2174,Z2174⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z957,(R Z4776 u103 103),Z957,Z957⟩,⟨Z1749,Z5658,Z1749,Z1749⟩,⟨(R u109 Z2322 109),(R (R Z7441 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z277,Z3675,Z277,Z277⟩,⟨Z1131,Z5005,Z1131,Z1131⟩,⟨Z1858,(R (R Z6733 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2519 113),Z7599,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u14 Z465 14),Z4016,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1355,Z5280,Z1355,Z1355⟩,⟨(R u56 Z2036 56),(R (R Z6886 u16 16) u80 80),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z2759 u62 62),Z7741,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4460 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1484 93),Z5476,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2198,Z7241,Z2198,Z2198⟩,(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u56 Z3284 56),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4560 u103 103),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1553,Z5533,Z1553,Z1553⟩,⟨Z2236,(R (R Z7333 u24 24) u88 88),Z2236,Z2236⟩⟩,⟨⟨Z163,Z3528,Z163,Z163⟩,⟨Z993,Z4850,Z993,Z993⟩,⟨Z1801,Z5719,Z1801,Z1801⟩,⟨(R u45 Z2395 45),(R (R Z7463 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z321,Z3732,Z321,Z321⟩,⟨Z1191,Z5197,Z1191,Z1191⟩,⟨Z1936,(R (R Z6788 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u113 Z2557 113),(R (R Z7644 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4111 u60 60) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1396,(R (R Z5360 u60 60) u124 124),Z1396,Z1396⟩,⟨(R (R Z2079 u103 103) u120 120),Z7060,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u56 Z2851 56),Z7818,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3339,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4637 u60 60) u103 103) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5574 u60 60) u124 124),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R Z2265 u60 60),(R (R Z7402 u16 16) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨Z183,Z3589,Z183,Z183⟩,⟨Z1030,(R (R Z4934 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1827,(R Z5762 u103 103),Z1827,Z1827⟩,⟨Z2467,Z7494,Z2467,Z2467⟩⟩,⟨⟨Z354,Z3797,Z354,Z354⟩,⟨(R u93 Z1299 93),(R Z5227 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1963,(R (R Z6823 u24 24) u88 88),Z1963,Z1963⟩,⟨(R u113 Z2605 113),(R (R Z7664 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z545,(R (R Z4243 u60 60) u124 124),Z545,Z545⟩,⟨Z1419,(R (R Z5405 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2151,Z7129,Z2151,Z2151⟩,(R Z2942 u125 125)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3417,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z924,Z4738,Z924,Z924⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5622 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2292 u124 124),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3641,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),Z4982,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1846,(R Z5817 u103 103),Z1846,Z1846⟩,⟨(R u113 Z2507 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3861,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1336,Z5259,Z1336,Z1336⟩,⟨Z1998,Z6849,Z1998,Z1998⟩,⟨(R (R Z2680 u120 120) u124 124),Z7706,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z565,Z4378,Z565,Z565⟩,⟨Z1456,Z5448,Z1456,Z1456⟩,⟨Z2178,Z7208,Z2178,Z2178⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3467,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z967,(R Z4791 u103 103),Z967,Z967⟩,⟨Z1754,Z5674,Z1754,Z1754⟩,⟨(R u45 Z2331 45),(R (R Z7445 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z289,Z3683,Z289,Z289⟩,⟨(R Z1142 u88 88),(R Z5013 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1862,(R (R Z6752 u24 24) u88 88),Z1862,Z1862⟩,⟨(R u49 Z2523 49),Z7607,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4038 u60 60) u124 124),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1359,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1359,Z1359⟩,⟨(R u56 Z2040 56),(R (R Z6937 u16 16) u80 80),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u126 Z2777 126),Z7745,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z594,Z4492,Z594,Z594⟩,⟨(R u93 Z1490 93),(R Z5483 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2211,Z7267,Z2211,Z2211⟩,(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z3306 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z745 u13 13) u16 16),(R (R Z4579 u60 60) u124 124),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2240,Z7345,Z2240,Z2240⟩⟩,⟨⟨Z167,Z3534,Z167,Z167⟩,⟨Z1003,(R Z4860 u103 103),Z1003,Z1003⟩,⟨(R Z1814 u103 103),(R Z5726 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u109 Z2412 109),(R (R Z7468 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z331,Z3739,Z331,Z331⟩,⟨(R Z1197 u88 88),(R (R Z5205 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1946,Z6799,Z1946,Z1946⟩,⟨(R u49 Z2576 49),(R (R Z7649 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z518,Z4198,Z518,Z518⟩,⟨Z1404,Z5375,Z1404,Z1404⟩,⟨Z2083,(R (R Z7073 u16 16) u80 80),Z2083,Z2083⟩,(R u56 (R Z2862 u24 24) 56)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4664 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1629 u16 16),Z5593,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2269,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z2269,Z2269⟩⟩,⟨⟨Z187,Z3613,Z187,Z187⟩,⟨(R Z1037 u88 88),Z4947,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1831,(R (R Z5776 u60 60) u124 124),Z1831,Z1831⟩,⟨Z2475,(R (R Z7505 u24 24) u88 88),Z2475,Z2475⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3829,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1310,Z5235,Z1310,Z1310⟩,⟨Z1968,(R (R Z6827 u24 24) u88 88),Z1968,Z1968⟩,⟨(R u113 Z2615 113),(R (R Z7671 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z550,Z4317,Z550,Z550⟩,⟨Z1427,Z5420,Z1427,Z1427⟩,⟨Z2158,(R (R Z7173 u16 16) u80 80),Z2158,Z2158⟩,(R u126 Z2978 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3434,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z929,Z4744,Z929,Z929⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5635 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2299 45),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u14 Z255 14),Z3649,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1114,(R (R Z4988 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1850,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1850,Z1850⟩,⟨(R u113 Z2511 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1344,Z5263,Z1344,Z1344⟩,⟨Z2002,Z6858,Z2002,Z2002⟩,⟨(R u113 Z2713 113),Z7710,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z573,(R (R Z4410 u60 60) u124 124),Z573,Z573⟩,⟨(R Z1465 u124 124),(R Z5456 u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2183,(R (R Z7227 u24 24) u88 88),Z2183,Z2183⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3493,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z971,Z4802,Z971,Z971⟩,⟨Z1759,(R Z5682 u103 103),Z1759,Z1759⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7450 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z296,Z3689,Z296,Z296⟩,⟨Z1146,Z5024,Z1146,Z1146⟩,⟨Z1866,(R (R Z6767 u24 24) u88 88),Z1866,Z1866⟩,⟨(R u49 Z2529 49),Z7611,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z488,Z4056,Z488,Z488⟩,⟨Z1369,(R (R Z5300 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2045,(R (R Z6959 u24 24) u88 88),Z2045,Z2045⟩,⟨(R Z2783 u120 120),Z7773,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z605,Z4518,Z605,Z605⟩,⟨(R u29 Z1501 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2219,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z2219,Z2219⟩,(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3321,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z767,Z4596,Z767,Z767⟩,⟨(R u93 Z1581 93),Z5554,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2244,Z7375,Z2244,Z2244⟩⟩,⟨⟨Z175,Z3542,Z175,Z175⟩,⟨(R Z1011 u24 24),(R (R Z4886 u60 60) u124 124),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1819,Z5733,Z1819,Z1819⟩,⟨Z2435,(R (R Z7474 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z343,Z3759,Z343,Z343⟩,⟨Z1254,Z5213,Z1254,Z1254⟩,⟨Z1951,Z6810,Z1951,Z1951⟩,⟨(R u49 Z2587 49),(R (R Z7653 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z531,Z4216,Z531,Z531⟩,⟨Z1409,Z5385,Z1409,Z1409⟩,⟨(R u109 Z2116 109),(R (R Z7083 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2893⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3392,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z905,(R (R Z4697 u60 60) u124 124),Z905,Z905⟩,⟨(R (R Z1653 u80 80) u88 88),Z5601,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2275,(R (R Z7415 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z191,Z3617,Z191,Z191⟩,⟨(R Z1041 u88 88),Z4960,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1835,(R Z5791 u103 103),Z1835,Z1835⟩,⟨(R Z2484 u80 80),(R (R Z7511 u24 24) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3843,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1322,Z5242,Z1322,Z1322⟩,⟨Z1973,Z6831,Z1973,Z1973⟩,⟨Z2628,(R (R Z7678 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z556,Z4326,Z556,Z556⟩,⟨Z1441,Z5432,Z1441,Z1441⟩,⟨Z2166,(R (R Z7192 u16 16) u80 80),Z2166,Z2166⟩,(R u126 Z2990 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3455,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z933,Z4769,Z933,Z933⟩,⟨Z1734,Z5654,Z1734,Z1734⟩,⟨(R u109 Z2314 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z263,Z3656,Z263,Z263⟩,⟨(R Z1119 u24 24),Z4997,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1854,(R (R Z5854 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2515 113),(R (R Z7577 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3992,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,(R (R Z5274 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2032,Z6864,Z2032,Z2032⟩,⟨(R Z2731 u125 125),Z7733,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z580,Z4436,Z580,Z580⟩,⟨(R u29 Z1473 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2187,(R (R Z7231 u24 24) u88 88),Z2187,Z2187⟩,(R u126 Z3195 126)⟩⟩,⟨⟨⟨Z150,Z3500,Z150,Z150⟩,⟨Z983,Z4826,Z983,Z983⟩,⟨Z1763,Z5693,Z1763,Z1763⟩,⟨(R u109 Z2360 109),(R (R Z7454 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z300,Z3715,Z300,Z300⟩,⟨(R Z1169 u24 24),(R (R (R Z5033 u60 60) u103 103) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1870,(R (R Z6780 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u113 Z2549 113),(R (R Z7633 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z500,Z4076,Z500,Z500⟩,⟨Z1381,Z5322,Z1381,Z1381⟩,⟨(R u56 Z2049 56),(R (R Z6974 u24 24) u88 88),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u127 Z2831 127),Z7779,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4536,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5516,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2224,(R (R Z7300 u16 16) u80 80),Z2224,Z2224⟩,(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R Z3261 u125 125) 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z617 u80 80),Z4556,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1531 93),Z5526,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2232,Z7311,Z2232,Z2232⟩⟩,⟨⟨Z160,Z3510,Z160,Z160⟩,⟨Z989,(R (R Z4835 u60 60) u124 124),Z989,Z989⟩,⟨Z1791,(R (R Z5714 u60 60) u124 124),Z1791,Z1791⟩,⟨(R u45 Z2384 45),(R (R Z7460 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z315,Z3726,Z315,Z315⟩,⟨Z1186,(R (R Z5048 u60 60) u124 124),Z1186,Z1186⟩,⟨(R Z1920 u103 103),(R (R Z6785 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2554 113),(R (R Z7638 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4092 u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1392,(R (R Z5349 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2071,Z7002,Z2071,Z2071⟩,⟨(R u56 Z2845 56),Z7808,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3333,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z774 u77 77) u80 80),(R Z4627 u103 103),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5566,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2253,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z2253,Z2253⟩⟩,⟨⟨Z180,Z3575,Z180,Z180⟩,⟨Z1024,Z4926,Z1024,Z1024⟩,⟨Z1824,(R Z5753 u103 103),Z1824,Z1824⟩,⟨(R Z2460 u16 16),(R (R Z7488 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R Z351 u103 103),Z3764,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1960,(R (R Z6820 u24 24) u88 88),Z1960,Z1960⟩,⟨(R u113 Z2602 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z542,(R Z4224 u103 103),Z542,Z542⟩,⟨Z1414,Z5398,Z1414,Z1414⟩,⟨Z2136,(R (R Z7113 u24 24) u88 88),Z2136,Z2136⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3399,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z921,Z4735,Z921,Z921⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5617 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2286,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z2286,Z2286⟩⟩,⟨⟨(R u65 Z221 65),Z3633,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),Z4974,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1840,Z5802,Z1840,Z1840⟩,⟨(R u49 Z2497 49),Z7547,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3855,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1330,Z5252,Z1330,Z1330⟩,⟨Z1984,Z6842,Z1984,Z1984⟩,⟨(R (R Z2675 u120 120) u124 124),Z7697,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z562,(R (R Z4358 u60 60) u124 124),Z562,Z562⟩,⟨Z1450,Z5445,Z1450,Z1450⟩,⟨Z2175,(R (R Z7197 u16 16) u80 80),Z2175,Z2175⟩,(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z959,(R (R Z4781 u60 60) u124 124),Z959,Z959⟩,⟨Z1750,(R (R Z5660 u60 60) u124 124),Z1750,Z1750⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7442 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨Z283,Z3677,Z283,Z283⟩,⟨Z1138,Z5006,Z1138,Z1138⟩,⟨Z1859,(R (R Z6736 u24 24) u88 88),Z1859,Z1859⟩,⟨(R u113 Z2520 113),Z7601,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4019 u103 103),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1356,(R (R Z5282 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2037,(R (R Z6920 u24 24) u88 88),Z2037,Z2037⟩,⟨(R u126 Z2768 126),Z7742,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z588 u16 16),Z4469,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2199,Z7242,Z2199,Z2199⟩,(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R u126 Z3293 126) 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4563,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1554 29),(R Z5534 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2237,(R (R Z7335 u24 24) u88 88),Z2237,Z2237⟩⟩,⟨⟨Z164,Z3530,Z164,Z164⟩,⟨Z997,(R Z4851 u103 103),Z997,Z997⟩,⟨Z1811,Z5720,Z1811,Z1811⟩,⟨(R u45 Z2397 45),(R (R Z7464 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z323,Z3733,Z323,Z323⟩,⟨Z1193,Z5201,Z1193,Z1193⟩,⟨Z1937,(R (R Z6791 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u113 Z2558 113),(R (R Z7645 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z512,(R (R Z4112 u60 60) u124 124),Z512,Z512⟩,⟨Z1400,Z5366,Z1400,Z1400⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u56 Z2852 56),Z7823,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,(R (R Z5578 u60 60) u124 124),Z1606,Z1606⟩,⟨(R Z2266 u60 60),(R (R Z7403 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z184,Z3591,Z184,Z184⟩,⟨Z1031,Z4937,Z1031,Z1031⟩,⟨Z1828,(R Z5763 u103 103),Z1828,Z1828⟩,⟨Z2469,Z7496,Z2469,Z2469⟩⟩,⟨⟨Z357,Z3799,Z357,Z357⟩,⟨Z1304,Z5229,Z1304,Z1304⟩,⟨Z1965,(R (R Z6824 u24 24) u88 88),Z1965,Z1965⟩,⟨(R u113 Z2612 113),(R (R Z7665 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z546,(R (R Z4244 u60 60) u124 124),Z546,Z546⟩,⟨Z1421,(R (R Z5409 u60 60) u124 124),Z1421,Z1421⟩,⟨Z2152,Z7147,Z2152,Z2152⟩,Z2946⟩⟩,⟨⟨⟨Z87,Z3422,Z87,Z87⟩,⟨Z926,Z4739,Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5627 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2293 u124 124),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3642,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1091,(R Z4983 u103 103),Z1091,Z1091⟩,⟨Z1847,(R Z5818 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2508 113),(R (R Z7569 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3866,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1337,(R Z5260 u103 103),Z1337,Z1337⟩,⟨Z1999,Z6850,Z1999,Z1999⟩,⟨Z2681,Z7707,Z2681,Z2681⟩⟩,⟨⟨Z567,(R Z4392 u103 103),Z567,Z567⟩,⟨(R Z1461 u124 124),Z5449,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2179,Z7209,Z2179,Z2179⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z968,Z4792,Z968,Z968⟩,⟨Z1755,Z5675,Z1755,Z1755⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7446 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z292,Z3684,Z292,Z292⟩,⟨(R Z1143 u88 88),(R (R Z5018 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1863,Z6759,Z1863,Z1863⟩,⟨(R u49 Z2524 49),Z7608,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u14 Z477 14),(R (R Z4039 u60 60) u124 124),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1360,Z5293,Z1360,Z1360⟩,⟨Z2041,(R (R Z6938 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u126 Z2778 126),Z7748,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z599,Z4496,Z599,Z599⟩,⟨(R u93 Z1493 93),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2212,Z7271,Z2212,Z2212⟩,(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z746 u13 13) u16 16),(R (R Z4580 u60 60) u124 124),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),Z5546,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2241,Z7363,Z2241,Z2241⟩⟩,⟨⟨Z172,Z3536,Z172,Z172⟩,⟨Z1004,(R (R Z4865 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1815,(R Z5727 u103 103),Z1815,Z1815⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7469 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z332,Z3741,Z332,Z332⟩,⟨(R Z1198 u88 88),Z5208,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1947,Z6801,Z1947,Z1947⟩,⟨(R u49 Z2578 49),(R (R Z7650 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z519,Z4202,Z519,Z519⟩,⟨Z1406,Z5376,Z1406,Z1406⟩,⟨(R u45 Z2084 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3382,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4682 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z5595 u60 60) u124 124),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2270,(R (R Z7412 u16 16) u80 80),Z2270,Z2270⟩⟩,⟨⟨Z188,Z3614,Z188,Z188⟩,⟨(R Z1038 u88 88),(R (R Z4949 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1832,(R (R Z5780 u60 60) u124 124),Z1832,Z1832⟩,⟨Z2478,(R (R Z7506 u24 24) u88 88),Z2478,Z2478⟩⟩,⟨⟨(R Z375 u16 16),Z3830,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1315,Z5236,Z1315,Z1315⟩,⟨Z1969,(R (R Z6828 u24 24) u88 88),Z1969,Z1969⟩,⟨(R u113 Z2616 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z551,Z4318,Z551,Z551⟩,⟨Z1430,Z5424,Z1430,Z1430⟩,⟨Z2159,(R (R Z7176 u24 24) u88 88),Z2159,Z2159⟩,(R u126 Z2979 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3451,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z930,Z4745,Z930,Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5638,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2303 45),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u14 Z258 14),Z3651,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1116 u24 24),Z4991,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1851,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1851,Z1851⟩,⟨(R u113 Z2512 113),(R (R Z7573 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3982,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,(R (R Z5265 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2003,Z6859,Z2003,Z2003⟩,⟨(R u113 Z2714 113),Z7718,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z574,(R (R Z4412 u60 60) u124 124),Z574,Z574⟩,⟨(R u29 Z1468 29),Z5457,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2184,(R (R Z7228 u24 24) u88 88),Z2184,Z2184⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z979,(R (R Z4810 u60 60) u124 124),Z979,Z979⟩,⟨Z1760,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1760,Z1760⟩,⟨(R u109 Z2356 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3691,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1147 u88 88),(R (R Z5026 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1867,Z6770,Z1867,Z1867⟩,⟨(R u49 Z2530 49),Z7612,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z489,Z4062,Z489,Z489⟩,⟨Z1370,(R (R Z5304 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u56 Z2046 56),(R (R Z6971 u24 24) u88 88),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2787,Z7776,Z2787,Z2787⟩⟩,⟨⟨Z606,Z4520,Z606,Z606⟩,⟨(R u29 Z1502 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2220,(R (R Z7296 u16 16) u80 80),Z2220,Z2220⟩,(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3323,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z768,(R (R Z4611 u60 60) u124 124),Z768,Z768⟩,⟨(R u93 Z1582 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2246,Z7376,Z2246,Z2246⟩⟩,⟨⟨Z176,Z3543,Z176,Z176⟩,⟨(R Z1015 u24 24),(R (R Z4891 u60 60) u124 124),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1820,(R (R Z5735 u60 60) u124 124),Z1820,Z1820⟩,⟨Z2456,(R (R Z7478 u16 16) u80 80),Z2456,Z2456⟩⟩,⟨⟨Z347,Z3760,Z347,Z347⟩,⟨(R u29 Z1255 29),(R Z5214 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1953,Z6811,Z1953,Z1953⟩,⟨(R u49 Z2588 49),(R (R Z7654 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z534,Z4218,Z534,Z534⟩,⟨Z1410,(R (R Z5387 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u109 Z2121 109),(R (R Z7107 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3393,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z906,(R (R Z4698 u60 60) u124 124),Z906,Z906⟩,⟨(R Z1654 u88 88),Z5602,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2277,(R (R Z7416 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z192,Z3618,Z192,Z192⟩,⟨Z1042,Z4961,Z1042,Z1042⟩,⟨Z1836,(R (R (R Z5793 u60 60) u103 103) u124 124),Z1836,Z1836⟩,⟨(R Z2485 u80 80),Z7513,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z383,Z3847,Z383,Z383⟩,⟨Z1324,(R (R Z5244 u60 60) u124 124),Z1324,Z1324⟩,⟨Z1974,Z6833,Z1974,Z1974⟩,⟨(R u56 Z2647 56),(R (R Z7679 u24 24) u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z557,Z4328,Z557,Z557⟩,⟨Z1442,Z5434,Z1442,Z1442⟩,⟨Z2170,(R (R Z7193 u16 16) u80 80),Z2170,Z2170⟩,(R u126 Z2991 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3456,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z934,Z4772,Z934,Z934⟩,⟨Z1735,(R Z5655 u103 103),Z1735,Z1735⟩,⟨(R u109 Z2315 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u14 Z264 14),Z3671,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1121 u24 24),(R (R Z4999 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1855,(R (R Z6716 u16 16) u80 80),Z1855,Z1855⟩,⟨(R u113 Z2516 113),Z7580,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4002,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1350,(R Z5277 u103 103),Z1350,Z1350⟩,⟨(R u56 Z2033 56),Z6869,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2734,Z7734,Z2734,Z2734⟩⟩,⟨⟨Z581,Z4449,Z581,Z581⟩,⟨(R u29 Z1474 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2188,(R (R Z7232 u24 24) u88 88),Z2188,Z2188⟩,(R u126 Z3196 126)⟩⟩,⟨⟨⟨Z151,Z3501,Z151,Z151⟩,⟨Z984,Z4827,Z984,Z984⟩,⟨Z1765,(R (R Z5695 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7455 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z308,Z3716,Z308,Z308⟩,⟨(R Z1170 u24 24),Z5037,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1871,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1871,Z1871⟩,⟨(R u113 Z2550 113),(R (R Z7634 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z501,Z4078,Z501,Z501⟩,⟨Z1382,(R (R Z5324 u60 60) u124 124),Z1382,Z1382⟩,⟨(R u56 Z2050 56),(R (R Z6976 u24 24) u88 88),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7784,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4541 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5518 u60 60) u124 124),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2225,(R (R Z7301 u16 16) u80 80),Z2225,Z2225⟩,(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R Z3263 u125 125) 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4557 u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5527,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2233,Z7323,Z2233,Z2233⟩⟩,⟨⟨Z161,Z3512,Z161,Z161⟩,⟨Z991,Z4838,Z991,Z991⟩,⟨Z1799,(R Z5717 u103 103),Z1799,Z1799⟩,⟨(R u45 Z2386 45),(R (R Z7461 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z318,Z3729,Z318,Z318⟩,⟨Z1187,Z5194,Z1187,Z1187⟩,⟨Z1924,(R (R Z6786 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u113 Z2555 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z509,Z4100,Z509,Z509⟩,⟨Z1394,Z5352,Z1394,Z1394⟩,⟨Z2074,Z7017,Z2074,Z2074⟩,⟨(R u56 Z2846 56),Z7809,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3335,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z776 u77 77),(R Z4628 u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1593 93),Z5567,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2255,(R (R Z7400 u16 16) u80 80),Z2255,Z2255⟩⟩,⟨⟨Z181,Z3582,Z181,Z181⟩,⟨Z1025,(R Z4929 u103 103),Z1025,Z1025⟩,⟨Z1825,(R (R Z5758 u60 60) u124 124),Z1825,Z1825⟩,⟨(R Z2461 u16 16),(R (R Z7489 u24 24) u88 88),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R Z352 u103 103),Z3774,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1292 93),Z5223,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1961,(R (R Z6821 u24 24) u88 88),Z1961,Z1961⟩,⟨(R u113 Z2603 113),(R (R Z7662 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z543,Z4234,Z543,Z543⟩,⟨Z1416,(R (R Z5400 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2145,(R (R Z7116 u24 24) u88 88),Z2145,Z2145⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3412,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z922,Z4736,Z922,Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5618,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2289 u124 124),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3635,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1077 93),(R (R Z4976 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1843,(R (R Z5804 u60 60) u124 124),Z1843,Z1843⟩,⟨(R u49 Z2505 49),Z7552,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3856,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1333,Z5253,Z1333,Z1333⟩,⟨Z1987,Z6843,Z1987,Z1987⟩,⟨(R (R Z2676 u120 120) u124 124),Z7699,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z563,(R (R Z4360 u60 60) u124 124),Z563,Z563⟩,⟨Z1451,(R Z5446 u103 103),Z1451,Z1451⟩,⟨Z2176,(R (R Z7199 u16 16) u80 80),Z2176,Z2176⟩,(R Z3023 u60 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z960,Z4787,Z960,Z960⟩,⟨Z1751,(R (R Z5669 u60 60) u124 124),Z1751,Z1751⟩,⟨Z2329,(R (R Z7443 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z285,Z3679,Z285,Z285⟩,⟨Z1139,Z5007,Z1139,Z1139⟩,⟨Z1860,Z6743,Z1860,Z1860⟩,⟨(R u113 Z2521 113),Z7605,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u14 Z471 14),Z4024,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1357,(R Z5286 u103 103),Z1357,Z1357⟩,⟨(R u56 Z2038 56),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z2769 126),Z7743,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4470,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5481 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2204,Z7257,Z2204,Z2204⟩,(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R u126 Z3294 126) 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u14 (R Z696 u13 13) 14),Z4564,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1555 29),Z5535,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2238,(R (R Z7336 u24 24) u88 88),Z2238,Z2238⟩⟩,⟨⟨Z165,Z3531,Z165,Z165⟩,⟨Z998,Z4852,Z998,Z998⟩,⟨(R Z1812 u103 103),(R (R Z5722 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 Z2409 109),(R (R Z7465 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z328,Z3735,Z328,Z328⟩,⟨(R Z1195 u88 88),Z5202,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1941,(R (R Z6792 u16 16) u80 80),Z1941,Z1941⟩,⟨Z2574,(R (R Z7646 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨Z513,Z4194,Z513,Z513⟩,⟨Z1401,Z5368,Z1401,Z1401⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7071 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u56 Z2854 56),Z7824,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5589,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2267 u60 60),(R (R Z7404 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z185,Z3594,Z185,Z185⟩,⟨Z1035,Z4941,Z1035,Z1035⟩,⟨Z1829,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1829,Z1829⟩,⟨Z2472,(R (R Z7501 u24 24) u88 88),Z2472,Z2472⟩⟩,⟨⟨Z360,Z3813,Z360,Z360⟩,⟨Z1307,Z5230,Z1307,Z1307⟩,⟨Z1966,(R (R Z6825 u24 24) u88 88),Z1966,Z1966⟩,⟨(R u113 Z2613 113),(R (R Z7666 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z547,Z4293,Z547,Z547⟩,⟨Z1424,Z5418,Z1424,Z1424⟩,⟨Z2156,Z7148,Z2156,Z2156⟩,(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨⟨Z88,Z3427,Z88,Z88⟩,⟨Z927,Z4742,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2294 u124 124),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R Z244 u77 77),Z3644,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1095,Z4985,Z1095,Z1095⟩,⟨Z1848,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2509 113),(R (R Z7570 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z406,Z3868,Z406,Z406⟩,⟨Z1341,Z5261,Z1341,Z1341⟩,⟨Z2000,Z6856,Z2000,Z2000⟩,⟨(R u49 Z2682 49),Z7708,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z568,Z4402,Z568,Z568⟩,⟨(R Z1462 u124 124),(R (R Z5451 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2180,(R (R Z7215 u24 24) u88 88),Z2180,Z2180⟩,Z3041⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z969,(R (R Z4796 u60 60) u124 124),Z969,Z969⟩,⟨Z1756,(R (R Z5677 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u45 Z2334 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3686,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1144 u88 88),(R Z5021 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1864,(R (R Z6764 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u49 Z2525 49),Z7609,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4040 u60 60) u124 124),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1362,(R (R Z5295 u60 60) u124 124),Z1362,Z1362⟩,⟨(R u56 Z2042 56),(R (R Z6941 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2779,Z7769,Z2779,Z2779⟩⟩,⟨⟨Z600,(R (R Z4503 u60 60) u124 124),Z600,Z600⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5489,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2217,Z7273,Z2217,Z2217⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z747 u13 13) u16 16),(R Z4589 u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2242,Z7364,Z2242,Z2242⟩⟩,⟨⟨Z173,Z3538,Z173,Z173⟩,⟨Z1005,(R (R Z4873 u60 60) u124 124),Z1005,Z1005⟩,⟨(R Z1817 u103 103),(R (R (R Z5729 u60 60) u103 103) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u109 Z2421 109),(R (R Z7470 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z334,Z3756,Z334,Z334⟩,⟨(R Z1199 u88 88),Z5209,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1948,(R (R Z6806 u24 24) u88 88),Z1948,Z1948⟩,⟨(R u49 Z2579 49),(R (R Z7651 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z522,Z4206,Z522,Z522⟩,⟨Z1407,Z5377,Z1407,Z1407⟩,⟨(R u109 Z2110 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3384,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,(R (R Z4683 u60 60) u124 124),Z883,Z883⟩,⟨(R (R Z1631 u16 16) u24 24),Z5599,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2272,(R (R Z7413 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨Z189,Z3615,Z189,Z189⟩,⟨Z1039,Z4953,Z1039,Z1039⟩,⟨Z1833,(R Z5789 u103 103),Z1833,Z1833⟩,⟨Z2482,(R (R Z7507 u24 24) u88 88),Z2482,Z2482⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3831,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1316,Z5238,Z1316,Z1316⟩,⟨Z1971,Z6829,Z1971,Z1971⟩,⟨(R u113 Z2617 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z554,Z4320,Z554,Z554⟩,⟨(R Z1437 u60 60),Z5426,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2164,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z2164,Z2164⟩,Z2982⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3452,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z931,(R (R Z4748 u60 60) u124 124),Z931,Z931⟩,⟨Z1712,(R (R Z5640 u60 60) u124 124),Z1712,Z1712⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R (R (R Z7433 u16 16) u24 24) u80 80) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨(R u14 Z261 14),Z3652,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1117 u24 24),(R Z4994 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1852,(R (R Z5840 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u113 Z2513 113),(R (R Z7574 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3983,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,Z5268,Z1347,Z1347⟩,⟨Z2030,Z6862,Z2030,Z2030⟩,⟨(R u113 Z2719 113),Z7719,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z575,Z4426,Z575,Z575⟩,⟨(R u29 Z1469 29),Z5458,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2185,(R (R Z7229 u24 24) u88 88),Z2185,Z2185⟩,Z3045⟩⟩,⟨⟨⟨Z141,Z3496,Z141,Z141⟩,⟨Z980,Z4815,Z980,Z980⟩,⟨Z1761,Z5688,Z1761,Z1761⟩,⟨(R u109 Z2357 109),(R (R Z7452 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3708,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1148,(R Z5030 u103 103),Z1148,Z1148⟩,⟨Z1868,Z6774,Z1868,Z1868⟩,⟨(R u49 Z2531 49),Z7613,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z495,Z4064,Z495,Z495⟩,⟨Z1374,Z5313,Z1374,Z1374⟩,⟨(R u56 Z2047 56),(R (R Z6972 u24 24) u88 88),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2797 56),Z7777,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z607,Z4529,Z607,Z607⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5509,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2222,(R (R Z7298 u16 16) u80 80),Z2222,Z2222⟩,(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3325,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z771 u77 77) u80 80),(R (R Z4612 u60 60) u124 124),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5559 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2247,Z7378,Z2247,Z2247⟩⟩,⟨⟨Z177,Z3564,Z177,Z177⟩,⟨Z1017,(R (R Z4895 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1821,Z5738,Z1821,Z1821⟩,⟨(R Z2457 u16 16),(R (R Z7481 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z348 u103 103),Z3761,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1261 29),Z5215,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1954,Z6813,Z1954,Z1954⟩,⟨(R u49 Z2589 49),(R (R Z7655 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z536,Z4219,Z536,Z536⟩,⟨Z1411,(R Z5392 u103 103),Z1411,Z1411⟩,⟨(R u109 Z2122 109),(R (R Z7108 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3394,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,(R (R Z4699 u60 60) u124 124),Z907,Z907⟩,⟨(R Z1655 u80 80),Z5603,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2279,(R (R Z7417 u16 16) u80 80),Z2279,Z2279⟩⟩,⟨⟨Z193,Z3619,Z193,Z193⟩,⟨(R u29 Z1044 29),(R (R Z4963 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,Z5796,Z1837,Z1837⟩,⟨(R Z2486 u80 80),Z7532,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z386,Z3850,Z386,Z386⟩,⟨Z1327,Z5247,Z1327,Z1327⟩,⟨Z1975,Z6839,Z1975,Z1975⟩,⟨(R Z2652 u60 60),Z7688,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z559,Z4331,Z559,Z559⟩,⟨Z1444,Z5438,Z1444,Z1444⟩,⟨Z2171,(R (R Z7194 u16 16) u80 80),Z2171,Z2171⟩,Z2992⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z936,Z4773,Z936,Z936⟩,⟨Z1736,Z5656,Z1736,Z1736⟩,⟨(R u109 Z2318 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u14 Z267 14),Z3672,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1127,Z5003,Z1127,Z1127⟩,⟨Z1856,(R (R Z6719 u24 24) u88 88),Z1856,Z1856⟩,⟨(R u113 Z2517 113),Z7589,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4006,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1353,Z5278,Z1353,Z1353⟩,⟨Z2034,Z6874,Z2034,Z2034⟩,⟨(R u56 Z2747 56),Z7735,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z585,Z4450,Z585,Z585⟩,⟨(R u29 Z1477 29),(R Z5473 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2189,Z7238,Z2189,Z2189⟩,(R u126 Z3197 126)⟩⟩,⟨⟨⟨Z156,Z3503,Z156,Z156⟩,⟨Z985,Z4829,Z985,Z985⟩,⟨Z1770,(R (R Z5699 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7456 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z309,Z3718,Z309,Z309⟩,⟨(R Z1171 u24 24),(R (R Z5039 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 Z1873 45),(R (R Z6782 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2551 113),(R (R Z7635 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z505,Z4080,Z505,Z505⟩,⟨Z1383,Z5333,Z1383,Z1383⟩,⟨Z2052,(R (R Z6978 u24 24) u88 88),Z2052,Z2052⟩,⟨(R u56 Z2841 56),Z7797,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4542 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1527 93),Z5521,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2229,(R (R Z7302 u16 16) u80 80),Z2229,Z2229⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3264,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4559 u103 103),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5529 u60 60) u124 124),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2235,Z7324,Z2235,Z2235⟩⟩,⟨⟨Z162,Z3527,Z162,Z162⟩,⟨Z992,(R (R Z4846 u60 60) u124 124),Z992,Z992⟩,⟨Z1800,Z5718,Z1800,Z1800⟩,⟨(R u45 Z2393 45),(R (R Z7462 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z320,Z3730,Z320,Z320⟩,⟨Z1190,Z5196,Z1190,Z1190⟩,⟨Z1931,(R (R Z6787 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u113 Z2556 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4102,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1395,Z5358,Z1395,Z1395⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7056 u24 24) u88 88),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2848 56),Z7813,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3337,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4631 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5569 u60 60) u124 124),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2260,(R (R Z7401 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z182,Z3585,Z182,Z182⟩,⟨Z1029,Z4932,Z1029,Z1029⟩,⟨Z1826,(R Z5761 u103 103),Z1826,Z1826⟩,⟨Z2466,Z7492,Z2466,Z2466⟩⟩,⟨⟨Z353,Z3793,Z353,Z353⟩,⟨(R u93 Z1293 93),Z5224,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1962,(R (R Z6822 u24 24) u88 88),Z1962,Z1962⟩,⟨(R u113 Z2604 113),(R (R Z7663 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z544,(R (R Z4242 u60 60) u124 124),Z544,Z544⟩,⟨Z1418,Z5403,Z1418,Z1418⟩,⟨Z2150,Z7120,Z2150,Z2150⟩,(R u113 Z2939 113)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z923,Z4737,Z923,Z923⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5620,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2291 u124 124),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),Z4979,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,(R (R Z5808 u60 60) u124 124),Z1845,Z1845⟩,⟨(R u113 Z2506 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3857,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1335,(R (R Z5255 u60 60) u124 124),Z1335,Z1335⟩,⟨Z1996,Z6848,Z1996,Z1996⟩,⟨(R (R Z2679 u120 120) u124 124),Z7705,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z564,Z4374,Z564,Z564⟩,⟨Z1453,Z5447,Z1453,Z1453⟩,⟨Z2177,Z7205,Z2177,Z2177⟩,(R Z3025 u63 63)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z962,Z4789,Z962,Z962⟩,⟨Z1753,Z5673,Z1753,Z1753⟩,⟨(R u45 Z2330 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z286,Z3680,Z286,Z286⟩,⟨Z1140,(R (R Z5009 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1861,(R (R Z6749 u16 16) u80 80),Z1861,Z1861⟩,⟨Z2522,Z7606,Z2522,Z2522⟩⟩,⟨⟨(R u14 Z472 14),Z4030,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1358,(R Z5287 u103 103),Z1358,Z1358⟩,⟨Z2039,(R (R Z6935 u16 16) u80 80),Z2039,Z2039⟩,⟨Z2770,Z7744,Z2770,Z2770⟩⟩,⟨⟨Z593,Z4472,Z593,Z593⟩,⟨(R u93 Z1489 93),(R Z5482 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2209,Z7258,Z2209,Z2209⟩,(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3300 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z724,Z4567,Z724,Z724⟩,⟨(R u29 Z1556 29),Z5537,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2239,(R (R Z7338 u24 24) u88 88),Z2239,Z2239⟩⟩,⟨⟨Z166,Z3533,Z166,Z166⟩,⟨Z999,(R (R Z4856 u60 60) u124 124),Z999,Z999⟩,⟨(R Z1813 u103 103),(R Z5725 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7467 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z329,Z3738,Z329,Z329⟩,⟨(R Z1196 u88 88),Z5203,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1945,(R (R Z6794 u24 24) u88 88),Z1945,Z1945⟩,⟨Z2575,(R (R Z7647 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z515,Z4196,Z515,Z515⟩,⟨Z1402,(R (R Z5370 u60 60) u124 124),Z1402,Z1402⟩,⟨(R Z2082 u120 120),(R (R Z7072 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u56 Z2857 56)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3355,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4663 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1628 u24 24),Z5591,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2268 u60 60),(R (R Z7405 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z186,Z3595,Z186,Z186⟩,⟨(R Z1036 u88 88),Z4943,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1830,(R (R Z5771 u60 60) u124 124),Z1830,Z1830⟩,⟨Z2473,(R (R Z7503 u24 24) u88 88),Z2473,Z2473⟩⟩,⟨⟨Z366,Z3823,Z366,Z366⟩,⟨Z1309,(R (R Z5232 u60 60) u124 124),Z1309,Z1309⟩,⟨Z1967,(R (R Z6826 u24 24) u88 88),Z1967,Z1967⟩,⟨(R u113 Z2614 113),(R (R Z7667 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z548,(R (R Z4302 u60 60) u124 124),Z548,Z548⟩,⟨Z1425,Z5419,Z1425,Z1425⟩,⟨Z2157,Z7153,Z2157,Z2157⟩,(R Z2971 u62 62)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3430,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z928,(R Z4743 u103 103),Z928,Z928⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5633,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2297 45),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z247,Z3647,Z247,Z247⟩,⟨Z1101,Z4986,Z1101,Z1101⟩,⟨Z1849,(R Z5823 u103 103),Z1849,Z1849⟩,⟨(R u113 Z2510 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1342,Z5262,Z1342,Z1342⟩,⟨Z2001,Z6857,Z2001,Z2001⟩,⟨(R u113 Z2708 113),Z7709,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z569,Z4404,Z569,Z569⟩,⟨(R Z1464 u124 124),Z5455,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2182,Z7218,Z2182,Z2182⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z970,Z4801,Z970,Z970⟩,⟨Z1758,(R Z5681 u103 103),Z1758,Z1758⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7448 u16 16) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3688,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1145 u88 88),Z5023,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1865,Z6766,Z1865,Z1865⟩,⟨(R u49 Z2526 49),Z7610,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z483,Z4054,Z483,Z483⟩,⟨Z1368,Z5298,Z1368,Z1368⟩,⟨(R u56 Z2044 56),(R (R Z6947 u24 24) u88 88),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z2780 126),Z7770,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z601,(R (R Z4504 u60 60) u124 124),Z601,Z601⟩,⟨Z1500,(R (R Z5491 u60 60) u124 124),Z1500,Z1500⟩,⟨Z2218,Z7277,Z2218,Z2218⟩,(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R Z4592 u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1580 93),Z5552,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2243,Z7372,Z2243,Z2243⟩⟩,⟨⟨Z174,Z3540,Z174,Z174⟩,⟨Z1009,(R (R (R Z4880 u60 60) u103 103) u124 124),Z1009,Z1009⟩,⟨Z1818,Z5732,Z1818,Z1818⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7473 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z340,Z3758,Z340,Z340⟩,⟨Z1200,Z5211,Z1200,Z1200⟩,⟨Z1950,Z6809,Z1950,Z1950⟩,⟨(R u49 Z2586 49),(R (R Z7652 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z525,Z4210,Z525,Z525⟩,⟨Z1408,(R (R Z5379 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u109 Z2115 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u56 (R Z2866 u24 24) 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3385,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z894,(R (R Z4684 u60 60) u124 124),Z894,Z894⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z5600 u103 103),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2273,(R (R Z7414 u16 16) u80 80),Z2273,Z2273⟩⟩,⟨⟨Z190,Z3616,Z190,Z190⟩,⟨(R Z1040 u88 88),Z4955,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1834,(R Z5790 u103 103),Z1834,Z1834⟩,⟨(R Z2483 u80 80),(R (R Z7508 u24 24) u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3842,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1321,(R Z5239 u103 103),Z1321,Z1321⟩,⟨Z1972,Z6830,Z1972,Z1972⟩,⟨Z2626,(R (R Z7677 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z555,Z4322,Z555,Z555⟩,⟨Z1440,(R (R Z5428 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2165,(R (R Z7191 u16 16) u80 80),Z2165,Z2165⟩,(R u126 Z2989 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3454,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z932,Z4768,Z932,Z932⟩,⟨Z1723,(R (R Z5644 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u109 Z2313 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u14 Z262 14),Z3653,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1118 u24 24),Z4995,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1853,(R (R Z5844 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2514 113),(R (R Z7575 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3991,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1348,(R Z5269 u103 103),Z1348,Z1348⟩,⟨Z2031,Z6863,Z2031,Z2031⟩,⟨(R u113 Z2720 113),Z7723,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z579,Z4428,Z579,Z579⟩,⟨(R u29 Z1470 29),Z5459,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2186,(R (R Z7230 u24 24) u88 88),Z2186,Z2186⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨Z149,Z3498,Z149,Z149⟩,⟨Z982,(R (R Z4823 u60 60) u124 124),Z982,Z982⟩,⟨Z1762,(R (R Z5690 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7453 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z299 u78 78),Z3710,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1167,(R Z5031 u103 103),Z1167,Z1167⟩,⟨Z1869,(R (R Z6779 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u49 Z2532 49),Z7618,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z499,Z4068,Z499,Z499⟩,⟨Z1380,Z5317,Z1380,Z1380⟩,⟨Z2048,(R (R Z6973 u24 24) u88 88),Z2048,Z2048⟩,⟨(R u127 Z2828 127),Z7778,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z611,Z4534,Z611,Z611⟩,⟨(R u29 Z1505 29),Z5512,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2223,(R (R Z7299 u16 16) u80 80),Z2223,Z2223⟩,(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3327,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z772 u77 77) u80 80),(R Z4621 u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),(R Z5561 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2249,Z7382,Z2249,Z2249⟩⟩,⟨⟨Z178,Z3566,Z178,Z178⟩,⟨Z1018,Z4923,Z1018,Z1018⟩,⟨Z1822,(R (R Z5740 u60 60) u124 124),Z1822,Z1822⟩,⟨(R Z2458 u16 16),(R (R Z7485 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R Z349 u103 103),Z3762,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1281 93),Z5216,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1956,(R (R Z6818 u24 24) u88 88),Z1956,Z1956⟩,⟨(R u49 Z2590 49),(R (R Z7659 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z539,Z4220,Z539,Z539⟩,⟨Z1412,(R (R (R Z5394 u60 60) u103 103) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2128 109),(R (R Z7109 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,(R (R Z4700 u60 60) u124 124),Z908,Z908⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5605 u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2281,(R (R Z7419 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨(R u1 Z195 1),Z3620,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1050 29),Z4968,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1838,Z5797,Z1838,Z1838⟩,⟨(R Z2487 u80 80),Z7533,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z392,Z3852,Z392,Z392⟩,⟨Z1328,Z5249,Z1328,Z1328⟩,⟨Z1976,Z6840,Z1976,Z1976⟩,⟨Z2664,Z7689,Z2664,Z2664⟩⟩,⟨⟨Z560,(R Z4340 u103 103),Z560,Z560⟩,⟨Z1445,(R (R Z5440 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2172,(R (R Z7195 u16 16) u80 80),Z2172,Z2172⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z941,Z4775,Z941,Z941⟩,⟨Z1737,Z5657,Z1737,Z1737⟩,⟨(R u109 Z2319 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z276,Z3674,Z276,Z276⟩,⟨Z1128,(R Z5004 u103 103),Z1128,Z1128⟩,⟨Z1857,Z6726,Z1857,Z1857⟩,⟨(R u113 Z2518 113),Z7598,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z459,Z4015,Z459,Z459⟩,⟨Z1354,Z5279,Z1354,Z1354⟩,⟨Z2035,Z6875,Z2035,Z2035⟩,⟨(R u56 Z2750 56),Z7738,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4458 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5474,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2197,Z7239,Z2197,Z2197⟩,(R u126 Z3198 126)⟩⟩,⟨⟨⟨Z158,Z3505,Z158,Z158⟩,⟨Z986,(R Z4830 u103 103),Z986,Z986⟩,⟨Z1788,(R Z5709 u103 103),Z1788,Z1788⟩,⟨Z2382,(R (R Z7458 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z310,Z3719,Z310,Z310⟩,⟨(R Z1172 u24 24),Z5042,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1905 109),(R (R Z6783 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2552 113),(R (R Z7636 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4088,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1389,Z5335,Z1389,Z1389⟩,⟨Z2067,(R (R Z6980 u24 24) u88 88),Z2067,Z2067⟩,⟨(R u56 Z2842 56),Z7798,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z615,(R (R Z4543 u60 60) u124 124),Z615,Z615⟩,⟨(R u93 Z1528 93),(R Z5524 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2230,(R (R Z7305 u16 16) u80 80),Z2230,Z2230⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33282 ok33282)
