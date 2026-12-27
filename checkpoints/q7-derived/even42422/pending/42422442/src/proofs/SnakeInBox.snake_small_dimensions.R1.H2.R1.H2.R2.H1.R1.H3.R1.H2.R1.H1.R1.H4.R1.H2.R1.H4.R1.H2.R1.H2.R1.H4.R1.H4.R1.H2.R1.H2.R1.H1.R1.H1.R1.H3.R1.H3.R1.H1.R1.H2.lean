import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s36142 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304157569216) (lf 135253084520516) (lf 57349)) (node (lf 1026915284316102788) (lf 138548666662936) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 16980091053) (lf 117659958689846) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 6051171642093026263048) (lf 14832738461) (lf 14832738461))) (node (node (lf 4899282953) (lf 3375405) (lf 8707908129171172032550) (lf 4899282953)) (node (lf 1417261) (lf 9298113862040845713436) (lf 1417261) (lf 1417261)) (node (lf 126458200121478) (lf 138552827412566) (lf 126458200121478) (lf 126458200121478)) (node (lf 7986815079) (lf 8707800026287440527368) (lf 7986815079) (lf 7986815079))) (node (node (lf 1204243) (lf 3260771) (lf 1153052362060709992) (lf 1204243)) (node (lf 16308936883) (lf 9297933724652820332584) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629901) (lf 1130493676355878932) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639725) (lf 127552879132686) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7896026202252887867526) (lf 86871619387416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 116559775957036) (lf 35737953558553) (lf 35737953558553)) (node (lf 14967038103) (lf 828753601303609382) (lf 14967038103) (lf 14967038103)) (node (lf 16577880243) (lf 91269531746326) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 134155988795496) (lf 1409392645)) (node (lf 127005875298439) (lf 7527028272577902870556) (lf 127005875298439) (lf 127005875298439)) (node (lf 12819292335) (lf 131954281152576) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818524) (lf 8707538817509052563464) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 11476770955) (lf 3440955) (lf 9002947957855609290808) (lf 11476770955)) (node (lf 11611185293) (lf 94568603549726) (lf 11611185293) (lf 11611185293)) (node (lf 110514274869385) (lf 1130493675550572552) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 81373255860236) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108257235091) (lf 3285391) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740197) (lf 8855256902879259574312) (lf 101716973740197) (lf 101716973740197)) (node (lf 7584096337) (lf 1130512368188047382) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007367613317292) (lf 7231952417295469838350) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268893321) (lf 6715389545532692463640) (lf 10268893321) (lf 10268893321)) (node (lf 106115288703129) (lf 105564793733166) (lf 106115288703129) (lf 106115288703129)) (node (lf 123159665344712) (lf 1044936279022436408) (lf 123159665344712) (lf 123159665344712)) (node (lf 139104664461525) (lf 9076536757075279380502) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 7231862348606289805445) (lf 3211543) (lf 7231952429390097743908) (lf 7231862348606289805445)) (node (lf 57728185999369) (lf 95667980976156) (lf 57728185999369) (lf 57728185999369)) (node (lf 1153027620231151800) (lf 8855401035659521736776) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942187) (lf 6125057697579801018376) (lf 942187) (lf 942187))) (node (node (lf 112710479093893) (lf 3162439) (lf 9076734940747651481668) (lf 112710479093893)) (node (lf 11745452175) (lf 7379562407478526738462) (lf 11745452175) (lf 11745452175)) (node (lf 8560226109437932765320) (lf 140754333794312) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 7231862344203410636812) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7822230220957885309074) (lf 3342711) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002839869819446395028) (lf 9298077839840896450600) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 13288824902) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 1153049057485979662) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10478164998020038606868) (lf 9297969744653746339864) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548443) (lf 7379562419573154644020) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 1130531063107223622) (lf 1810635) (lf 1810635)) (node (lf 135805189939383) (lf 91270471270436) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 1153051257985663012) (lf 10134610055)) (node (lf 12416524425) (lf 105563585773596) (lf 12416524425) (lf 12416524425)) (node (lf 954875284611965060) (lf 131955623329876) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315693605) (lf 8781478916191355863048) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911367) (lf 3359063) (lf 1153051260267364422) (lf 96217938911367)) (node (lf 12953428137) (lf 138549069316126) (lf 12953428137) (lf 12953428137)) (node (lf 100344237589254090412032012) (lf 1130484879860072462) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 6051198666989325418510) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615582834835) (lf 3506559) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 98967589650476) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804037) (lf 2097403) (lf 14832804037) (lf 14832804037)) (node (lf 16175177961) (lf 135249863294996) (lf 16175177961) (lf 16175177961))) (node (node (lf 999886538786652302) (lf 7822338305145354944536) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575901) (lf 9298113875234985246772) (lf 4362575901) (lf 4362575901)) (node (lf 8389402717) (lf 1130538761970434152) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719037) (lf 130853024677926) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1106053) (lf 1157563658807279808) (lf 129755660517446) (lf 1106053)) (node (lf 30239724216359) (lf 7379409283991684235292) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592303) (lf 9298122883533751631926) (lf 4362592303) (lf 4362592303)) (node (lf 794719) (lf 1152999579059339272) (lf 794719) (lf 794719))) (node (node (lf 110512261111943) (lf 3408175) (lf 8560172056890246201400) (lf 110512261111943)) (node (lf 59926403915789) (lf 9298239962830412316700) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 138554572243056) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 1153035862943596552) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (node (lf 1089971177462849682) (lf 6715425583125804515368) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8707854109071898132620) (lf 1130517865612050452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091597) (lf 135249460641806) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13745439023113) (lf 6346436649659320827928) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638497305) (lf 116559775957036) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116066455) (lf 936839992360697894) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415221) (lf 127553416003606) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 4630683653) (lf 3211529) (lf 17181802604) (lf 4630683653)) (node (lf 1035927981128999046) (lf 9297915703657241051164) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1581121) (lf 116561118134336) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 90169080578056) (lf 15101321425) (lf 15101321425))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 8781695115361749106744) (lf 7453250302387237781643)) (node (lf 15906218125) (lf 95668115193886) (lf 15906218125) (lf 15906218125)) (node (lf 15638012103) (lf 1130504670667014152) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 90169349013516) (lf 1908841) (lf 1908841))) (node (node (lf 86321931657349) (lf 3482023) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322573477) (lf 7527136365566029725736) (lf 134702322573477) (lf 134702322573477)) (node (lf 132506252353741) (lf 1130534358420930582) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449960495) (lf 8781478919489890746382) (lf 7449960495) (lf 7449960495))) (node (node (lf 12416393365) (lf 7822194189957278826520) (lf 12416393365) (lf 12416393365)) (node (lf 864792845495992472) (lf 131953073193006) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123159665246360) (lf 1130537659237564472) (lf 123159665246360) (lf 123159665246360)) (node (lf 1135041812513980628) (lf 7674674279463350894614) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2617319431) (lf 3473689) (lf 9002839860469435924516) (lf 2617319431)) (node (lf 92919941079177) (lf 98966515908636) (lf 92919941079177) (lf 92919941079177)) (node (lf 46734412128261) (lf 116561923440716) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990885) (lf 1153011673687425032) (lf 1990885) (lf 1990885))) (node (node (lf 918820095354028164) (lf 3293511) (lf 1153051260133146692) (lf 918820095354028164)) (node (lf 16040452263) (lf 105563719991326) (lf 16040452263) (lf 16040452263)) (node (lf 13758980235) (lf 10403020812) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110461608) (lf 7305739392490930634764) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 9298113868637915480104) (lf 31339772698647) (lf 31339772698647)) (node (lf 1089988771796639890) (lf 15570526312) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1657386792662171728) (lf 1153056754067488782) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 990878240020267148) (lf 100065759117336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564827) (lf 105565196386356) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 1130538759688732742) (lf 1827019) (lf 1827019)) (node (lf 1112522164304265398) (lf 114360215797796) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355901063) (lf 3227941) (lf 8707691956389057855526) (lf 13355901063)) (node (lf 8560118005452542083208) (lf 109961632350236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1630279) (lf 1753174) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 7305793433487435923464) (lf 15906709733) (lf 15906709733))) (node (node (lf 95668115988618) (lf 3391835) (lf 1153056757825585222) (lf 95668115988618)) (node (lf 105564794618024) (lf 123155906297886) (lf 105564794618024) (lf 105564794618024)) (node (lf 114912724082885) (lf 1130504671069667342) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478765) (lf 6051207674188580175886) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 100615582834823) (lf 6346382606463792283672) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968320663) (lf 7527091331768779194412) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443416725) (lf 1130504672546062372) (lf 16443416725) (lf 16443416725)) (node (lf 17248952553) (lf 8560027921910960783380) (lf 17248952553) (lf 17248952553))) (node (node (lf 1351717) (lf 9298077831044803428376) (lf 1351717) (lf 1351717)) (node (lf 8389107765) (lf 138550545711156) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 1130537662727225452) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345000124) (lf 108863999754296) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 17181491270) (lf 1204359)) (node (lf 10847144912192706764806) (lf 86871887822876) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4228309023) (lf 109964048269376) (lf 4228309023) (lf 4228309023)) (node (lf 778271) (lf 8559955857719852957704) (lf 778271) (lf 778271))) (node (node (lf 900803497552822404) (lf 3391797) (lf 8560181064089500958776) (lf 900803497552822404)) (node (lf 11068532865973856059404) (lf 7379454321087469649950) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874309) (lf 1130480481410842632) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 8781713103371979554824) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 3342697) (lf 1220629) (lf 1220629)) (node (lf 33538930286629) (lf 98967321215016) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750395977) (lf 1130537656821645332) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590573) (lf 7231862345302922264590) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330428896601853558792) (lf 7379454317788934766616) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11511056563710483300376) (lf 123156845821996) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14430150809) (lf 1130533259983028262) (lf 14430150809) (lf 14430150809)) (node (lf 68727329169461) (lf 135249997512726) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11074084997) (lf 3375377) (lf 17181868148) (lf 11074084997)) (node (lf 22542605918217) (lf 94568469331996) (lf 22542605918217) (lf 22542605918217)) (node (lf 175926223028284) (lf 9298239982621621616704) (lf 175926223028284) (lf 175926223028284)) (node (lf 17248821469) (lf 108860778528776) (lf 17248821469) (lf 17248821469))) (node (node (lf 5167620109) (lf 3522881) (lf 1153056756886061112) (lf 5167620109)) (node (lf 1433647) (lf 98966650126366) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 1130517864806744072) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960349040712) (lf 114358605185036) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108257235077) (lf 3195253) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973625493) (lf 109962437656616) (lf 101716973625493) (lf 101716973625493)) (node (lf 131956429430988) (lf 11007123492) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192058031) (lf 1153029266276384782) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253979) (lf 9297933715856727310360) (lf 253979) (lf 253979)) (node (lf 516157) (lf 117659421818926) (lf 516157) (lf 516157)) (node (lf 761931) (lf 1130517868833275972) (lf 761931) (lf 761931)) (node (lf 9298262528114529304756) (lf 7674728322658879438870) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4764852231) (lf 3440925) (lf 8781532974780047196196) (lf 4764852231)) (node (lf 101716168335497) (lf 100066027552796) (lf 101716168335497) (lf 101716168335497)) (node (lf 11953940565910847266820) (lf 116561923440716) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 133056612319460) (lf 8560036922513145774088) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 1171471) (lf 3391821) (lf 8707800060372300988486) (lf 1171471)) (node (lf 131403384938639) (lf 112160789856286) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 1130512367516958732) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992018976014504) (lf 1153022669072302092) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 47832447000599) (lf 3473789) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633159703) (lf 131952670539816) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200348022960848916) (lf 15973179502) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192107217) (lf 1153003977911222292) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302559) (lf 7822284261949826400280) (lf 1302559) (lf 1302559)) (node (lf 2056371) (lf 9298059832039456702516) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 1130534362313244752) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 134151425392676) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1677795335) (lf 3162407) (lf 7674737338654227218470) (lf 1677795335)) (node (lf 7181033515) (lf 112160655638556) (lf 7181033515) (lf 7181033515)) (node (lf 1468229559387742214) (lf 2064508) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16443613413) (lf 9002893888271801679880) (lf 16443613413) (lf 16443613413))) (node (node (lf 5435940877) (lf 3440993) (lf 1153049061915164752) (lf 5435940877)) (node (lf 131954281660584) (lf 138549069316126) (lf 131954281660584) (lf 131954281660584)) (node (lf 112713566560397) (lf 1130517865209397262) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 8781325797102559870990) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782145171) (lf 7526974227183351070744) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 105564659515436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003799) (lf 1044925283906158628) (lf 65426781003799) (lf 65426781003799)) (node (lf 1990771) (lf 7674737328758622568468) (lf 1990771) (lf 1990771))) (node (node (lf 10773348927599370608644) (lf 138548666662936) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12953559221) (lf 7822284278442500816950) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 140754334629998) (lf 15101305045) (lf 15101305045)) (node (lf 210014640652382) (lf 134152767569976) (lf 210014640652382) (lf 210014640652382))))) (node (node (node (node (lf 872488965) (lf 3318163) (lf 134154378182736) (lf 872488965)) (node (lf 127005875314855) (lf 6641584557038233780252) (lf 127005875314855) (lf 127005875314855)) (node (lf 516127) (lf 8855355995265201438784) (lf 516127) (lf 516127)) (node (lf 123160269340830) (lf 6124994647185017716744) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 900812294652502148) (lf 3211577) (lf 1153030368606601272) (lf 900812294652502148)) (node (lf 15906218155) (lf 6420241643651337650206) (lf 15906218155) (lf 15906218155)) (node (lf 12101532530700077006856) (lf 1130485978969063432) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638257831) (lf 1153055654153191432) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801187861) (lf 3309933) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 7084369471799921393704) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965261) (lf 16845553686) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368016167084) (lf 9002749776382260445198) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1261038683667202056) (lf 8855193843688383250456) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 106115288719529) (lf 98967723868206) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101239497) (lf 140754334040102) (lf 15101239497) (lf 15101239497)) (node (lf 13724936101521842143284) (lf 7231862349700968775702) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 13221601413) (lf 3490065) (lf 7305658340891777351716) (lf 13221601413)) (node (lf 57727112241161) (lf 7379481341585722294300) (lf 57727112241161) (lf 57727112241161)) (node (lf 17248559295) (lf 112163608428616) (lf 17248559295) (lf 17248559295)) (node (lf 843877) (lf 130851011411976) (lf 843877) (lf 843877))) (node (node (lf 95118293049483) (lf 3227973) (lf 1153030369411907652) (lf 95118293049483)) (node (lf 11142328842320922066958) (lf 7379517371482252951582) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15638077641) (lf 1130534357481406472) (lf 15638077641) (lf 15638077641)) (node (lf 13282160193960348811304) (lf 134149814779916) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 117110136348821) (lf 3162487) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322458773) (lf 112161460944936) (lf 134702322458773) (lf 134702322458773)) (node (lf 7718215763) (lf 12349300792) (lf 7718215763) (lf 7718215763)) (node (lf 131957436268718) (lf 8707800029585975410702) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1269899) (lf 95667712540696) (lf 1269899) (lf 1269899)) (node (lf 11584834534455200006170) (lf 7084369478396991160372) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 680011) (lf 1130537660042870852) (lf 680011) (lf 680011)) (node (lf 7986896951) (lf 1153035863883120662) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 9597689991) (lf 3359007) (lf 8560181053094384680996) (lf 9597689991)) (node (lf 15637749925) (lf 7527136358968959959068) (lf 15637749925) (lf 15637749925)) (node (lf 112713432342661) (lf 123158993305676) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 7305739390291907379208) (lf 7047258181) (lf 7047258181))) (node (node (lf 3154370575) (lf 3277139) (lf 1153035867104346182) (lf 3154370575)) (node (lf 16174669997) (lf 9298077834343338311710) (lf 16174669997) (lf 16174669997)) (node (lf 59929625501773) (lf 1130533258238197772) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906726091) (lf 8707908114877520871436) (lf 15906726091) (lf 15906726091))) (node (node (lf 84023517546408279848181778) (lf 3383707) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 105015777091751) (lf 95669054717996) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916741) (lf 16509747227) (lf 14295916741) (lf 14295916741)) (node (lf 17248952559) (lf 114359142055956) (lf 17248952559) (lf 17248952559))) (node (node (lf 10551960982613777399822) (lf 8855337958876459368472) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227824150015983770) (lf 131953475846196) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9224371956932425629850) (lf 140754334384208) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1711436585662906428) (lf 107763280150566) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 4899020805) (lf 3309863) (lf 8781587019075087368230) (lf 4899020805)) (node (lf 15772000427) (lf 1277980) (lf 15772000427) (lf 15772000427)) (node (lf 126458200129735) (lf 131955623329876) (lf 126458200129735) (lf 126458200129735)) (node (lf 16443547813) (lf 8707754990291166740488) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225023080049508360) (lf 3539297) (lf 1153052360450097232) (lf 1225023080049508360)) (node (lf 7717953587) (lf 94569274638376) (lf 7717953587) (lf 7717953587)) (node (lf 114912724033677) (lf 1130538755930636302) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824881924623630630988) (lf 101164599672846) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 118209782145159) (lf 85772107743256) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558581) (lf 9298059827641410191404) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134471) (lf 1130537657895387172) (lf 14430134471) (lf 14430134471)) (node (lf 16577896691) (lf 1153035863748902932) (lf 16577896691) (lf 16577896691))) (node (node (lf 99517413499013) (lf 8855401009271242670104) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058221) (lf 109963377180726) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 6789032397843495747592) (lf 14832804045) (lf 14832804045)) (node (lf 141304224686273) (lf 114362363281476) (lf 141304224686273) (lf 141304224686273)))))) (node (node (node (node (node (lf 155653) (lf 141304157438144) (lf 17181474884) (lf 155653)) (node (lf 1026919682362613892) (lf 6198817663272125448220) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 16980091037) (lf 131953610063926) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 6789041405042750504968) (lf 16980353181) (lf 16980353181))) (node (node (lf 40134926082057) (lf 3391789) (lf 1153049059096592422) (lf 40134926082057)) (node (lf 59926403964965) (lf 8855401011470265925660) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 131956428636256) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 8781587002582412951560) (lf 7047274567) (lf 7047274567))) (node (node (lf 1543675923) (lf 3309923) (lf 9076897090125446414440) (lf 1543675923)) (node (lf 12282388627) (lf 95668786282536) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132676) (lf 1130494775867523092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 129751902421006) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7896026205551489900678) (lf 7895918115857467949080) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772715033) (lf 131952938975276) (lf 31339772715033) (lf 31339772715033)) (node (lf 16577650887) (lf 1130504672680280102) (lf 16577650887) (lf 16577650887)) (node (lf 9224480056519836713138) (lf 101165136543766) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 135255500439656) (lf 2483134469)) (node (lf 819750800968704134) (lf 92369446043676) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12819292319) (lf 1572928) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 9002686722688942260232) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13624254603) (lf 3522875) (lf 9076734934150581715000) (lf 13624254603)) (node (lf 15906218149) (lf 8855211861385427648542) (lf 15906218149) (lf 15906218149)) (node (lf 14027399367) (lf 747682759421771784) (lf 14027399367) (lf 14027399367)) (node (lf 16577781927) (lf 82472767504396) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339626131) (lf 3375473) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 100066832859176) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716473473078755400) (lf 1130517865746268182) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1957999) (lf 7305739393590442262542) (lf 1957999) (lf 1957999))) (node (node (lf 12416393367) (lf 7084324427007554584600) (lf 12416393367) (lf 12416393367)) (node (lf 101716973658265) (lf 109962840309806) (lf 101716973658265) (lf 101716973658265)) (node (lf 1008923978503880856) (lf 1130531062167699512) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 139104664461493) (lf 7305658333195195957270) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1105927) (lf 3277079) (lf 7305739405685070168100) (lf 1105927)) (node (lf 10920724715757726105608) (lf 9297942725255005323292) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1613893) (lf 123158724870216) (lf 1613893) (lf 1613893)) (node (lf 1594336947366314084) (lf 6789140484234552836104) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 112711552835717) (lf 3211591) (lf 1153035866970128452) (lf 112711552835717)) (node (lf 16040452267) (lf 7527136360068471586846) (lf 16040452267) (lf 16040452267)) (node (lf 1663051) (lf 698136016963354636) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 7305649320498383061004) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7822230218758660702340) (lf 3449251) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 131952670539816) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 16845946950) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946257) (lf 1153052356020912142) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10478164998020038606860) (lf 7084369463003828371480) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056381) (lf 105565196386356) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 1130533262130511942) (lf 2056413) (lf 2056413)) (node (lf 135805928259798) (lf 101166076067876) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 11208351879) (lf 3522847) (lf 7305739406784581795878) (lf 11208351879)) (node (lf 15637881001) (lf 9298023790048298139676) (lf 15637881001) (lf 15637881001)) (node (lf 1026932878649892996) (lf 1736788) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7852564549) (lf 9002839845076273135624) (lf 7852564549) (lf 7852564549))) (node (node (lf 783713206178758790) (lf 3424599) (lf 1153052359779008582) (lf 783713206178758790)) (node (lf 16174653609) (lf 116558836432926) (lf 16174653609) (lf 16174653609)) (node (lf 100344827885064449117683724) (lf 10403037198) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 8559955861018387841038) (lf 1941613) (lf 1941613))) (node (node (lf 87421443301511) (lf 3539327) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968418983) (lf 98967589650476) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832803989) (lf 747687708499165220) (lf 14832803989) (lf 14832803989)) (node (lf 17248952557) (lf 17181081620) (lf 17248952557) (lf 17248952557))) (node (node (lf 999903581552459926) (lf 7896125281440327368728) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389140541) (lf 8855401024664405458996) (lf 8389140541) (lf 8389140541)) (node (lf 6510321693) (lf 140753058881640) (lf 6510321693) (lf 6510321693)) (node (lf 141304224653533) (lf 135251071254566) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 130855172161606) (lf 1138821)) (node (lf 10846928735012546469894) (lf 7526983236581629083676) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 4362592287) (lf 123157516910646) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 81372987424776) (lf 6510338079) (lf 6510338079))) (node (node (lf 110512261111941) (lf 3457327) (lf 8707746009480191049784) (lf 110512261111941)) (node (lf 11068316684945203691532) (lf 138548935098396) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729796874311) (lf 137997836312584) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 8707908112678497615880) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 3228009) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 7084360464600666636328) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 1130531059751780372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 17181032462) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 31337759301653) (lf 6641584554839210524696) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953443865) (lf 9298113870836938735660) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798001593970114710) (lf 1130517866820010022) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 64329148440629) (lf 129752439291926) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 4630814725) (lf 3293449) (lf 135255903092846) (lf 4630814725)) (node (lf 1035927981531652230) (lf 6420241642551826022428) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1441187619047702584) (lf 9298113881832055013440) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821471) (lf 91268592222216) (lf 17248821471) (lf 17248821471))) (node (node (lf 1155085) (lf 3440961) (lf 9003056044246666379320) (lf 1155085)) (node (lf 103915460010125) (lf 95668115193886) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512009) (lf 1130511267736879112) (lf 13490512009) (lf 13490512009)) (node (lf 62129454227529) (lf 101164465455116) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 99516339658901) (lf 3539313) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322573461) (lf 7822284270745919422504) (lf 134702322573461) (lf 134702322573461)) (node (lf 132506252353737) (lf 1130537656955863062) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449927727) (lf 9076626824669780443150) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416393353) (lf 7895981166252251250712) (lf 12416393353) (lf 12416393353)) (node (lf 833265998702641304) (lf 1425454) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123159531028632) (lf 1130538758749208632) (lf 123159531028632) (lf 123159531028632)) (node (lf 1135041812513980596) (lf 8707691947592964833302) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4764803079) (lf 3490073) (lf 9076626836764408348708) (lf 4764803079)) (node (lf 12416524455) (lf 9297969746852769595420) (lf 12416524455) (lf 12416524455)) (node (lf 11953940565911115726917) (lf 131955086458956) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1925351) (lf 6789149491433807593480) (lf 1925351) (lf 1925351))) (node (node (lf 918828891447050372) (lf 3342663) (lf 1153052359644790852) (lf 918828891447050372)) (node (lf 12819226767) (lf 9298023791147809767454) (lf 12819226767) (lf 12819226767)) (node (lf 128656552321162) (lf 1130494775330652172) (lf 128656552321162) (lf 128656552321162)) (node (lf 8855486620552901755048) (lf 7674674273965792755724) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 17044108140563) (lf 3391869) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424767508519) (lf 117659019165736) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 16846225512) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138960) (lf 82473304375316) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 990895282651873428) (lf 9297978751853001097240) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056383) (lf 109963242962996) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 140754334302278) (lf 2056415) (lf 2056415)) (node (lf 135805122822326) (lf 127554355527716) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 13356032135) (lf 3260709) (lf 9002839861568947552294) (lf 13356032135)) (node (lf 1400875) (lf 9298059818845317169180) (lf 1400875) (lf 1400875)) (node (lf 1468229559387750471) (lf 1835104) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16443580645) (lf 7674728314962298044424) (lf 16443580645) (lf 16443580645))) (node (node (lf 95668115988614) (lf 3318163) (lf 8707908152260916215888) (lf 95668115988614)) (node (lf 1080969475363537064) (lf 9298167906335885885470) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 130306155323595) (lf 1130511268139532302) (lf 130306155323595) (lf 130306155323595)) (node (lf 59930564993069) (lf 6789077437138304417806) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 118209782161559) (lf 6641530511643681980440) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 100067101294636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 1130511269615927332) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175145169) (lf 7674674278363839266836) (lf 16175145169) (lf 16175145169))) (node (node (lf 29140078370853) (lf 117657945423896) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094009373) (lf 7379562420672666271798) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 140754334613612) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513899808129212) (lf 114361557975096) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1204363) (lf 3260675) (lf 127557308317776) (lf 1204363)) (node (lf 10847144912193109417990) (lf 9297870667660967264284) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 516151) (lf 109964048269376) (lf 516151) (lf 516151)) (node (lf 15101321431) (lf 8707529810309797806088) (lf 15101321431) (lf 15101321431))) (node (node (lf 900812293645844612) (lf 3424565) (lf 8707755016679445807160) (lf 900812293645844612)) (node (lf 11068532865973856010252) (lf 92369580261406) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535120437257) (lf 698136016694919176) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 9003074032256896827400) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004497941) (lf 3195245) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 7822230227550390878248) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 1130538756333289492) (lf 5436448841) (lf 5436448841)) (node (lf 130307497500845) (lf 7305649321597894688782) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1261021641035644936) (lf 92369177608216) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115288719541) (lf 9298167914032467279916) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101255881) (lf 1130534359494672422) (lf 15101255881) (lf 15101255881)) (node (lf 13724936101522781798452) (lf 17181098006) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 13221568645) (lf 3408145) (lf 17181884534) (lf 13221568645)) (node (lf 57727112241189) (lf 7822194192156302082076) (lf 57727112241189) (lf 57727112241189)) (node (lf 175926223028280) (lf 138551351017536) (lf 175926223028280) (lf 175926223028280)) (node (lf 141302345474257) (lf 114358336749576) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 5167751181) (lf 3547567) (lf 8560181070686570725444) (lf 5167751181)) (node (lf 61026049810471) (lf 98966650126366) (lf 61026049810471) (lf 61026049810471)) (node (lf 15638012101) (lf 1044920334828765192) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960349040680) (lf 127552744914956) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 117110136316053) (lf 3277173) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025317) (lf 8855337967672552390696) (lf 134702591025317) (lf 134702591025317)) (node (lf 131956429430984) (lf 16845668388) (lf 131956429430984) (lf 131956429430984)) (node (lf 131957436268774) (lf 8781541969884674048014) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1286299) (lf 6641611576436974796824) (lf 1286299) (lf 1286299)) (node (lf 499755) (lf 123156980039726) (lf 499755) (lf 499755)) (node (lf 761883) (lf 1130531062973005892) (lf 761883) (lf 761883)) (node (lf 1135041811574325428) (lf 7674737329858134196246) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2617434119) (lf 3473693) (lf 9002893903664964468772) (lf 2617434119)) (node (lf 128104447402121) (lf 7822239228152575868956) (lf 128104447402121) (lf 128104447402121)) (node (lf 11953940565911115702276) (lf 9298113888429124780108) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1876069) (lf 8707610875103090622472) (lf 1876069) (lf 1876069))) (node (node (lf 2080497675) (lf 3440973) (lf 8781587036667273412678) (lf 2080497675)) (node (lf 8781505959233624260750) (lf 7822338308443889827870) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551710733) (lf 936833944040112140) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 8560181039900245147660) (lf 7449976939) (lf 7449976939))) (node (node (lf 30238650327059) (lf 3506557) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 9298239969427482083368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879316) (lf 16846274670) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16175194349) (lf 90169885884436) (lf 16175194349) (lf 16175194349))) (node (node (lf 10551816850382935736334) (lf 8855301930079440338968) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1400987) (lf 112162266251316) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 1130537660848177232) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 135250937036836) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2751537159) (lf 3211559) (lf 9076689888258703278118) (lf 2751537159)) (node (lf 10994736874783114616842) (lf 9298077833243826683932) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 127008023060679) (lf 117661971955796) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 1153029265873731592) (lf 15906676933) (lf 15906676933))) (node (node (lf 5435940873) (lf 3473761) (lf 8781713142954398154832) (lf 5435940873)) (node (lf 131954281644200) (lf 6420241649148895789096) (lf 131954281644200) (lf 131954281644200)) (node (lf 130305886871693) (lf 1130531059349127182) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792429645) (lf 9076473702282449567758) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 100615985488007) (lf 85772107743256) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 9298023798844391161900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 1130531060825522212) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 8560181044298291658772) (lf 7986913395) (lf 7986913395))) (node (node (lf 99517413531813) (lf 8855392002071987912728) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559213) (lf 105565330604086) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 1130538762775740532) (lf 15101305037) (lf 15101305037)) (node (lf 210014640521278) (lf 135252279214136) (lf 210014640521278) (lf 210014640521278))))) (node (node (node (node (lf 1409359877) (lf 3350935) (lf 135253889826896) (lf 1409359877)) (node (lf 100617059360903) (lf 6715371533333206204444) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575607) (lf 112163071557696) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 6789077433839769534472) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3277113) (lf 8560226100085774745656) (lf 1006739467)) (node (lf 95119232770189) (lf 6641602572536254922782) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614661) (lf 10402988040) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 1153056753664835592) (lf 16577847527) (lf 16577847527))) (node (node (lf 83418980840614172431630340) (lf 3162479) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93089501971846011145191444) (lf 7379517376979811090472) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62128917192777) (lf 1130494776001740822) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 9076536752677232869390) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84122774184073) (lf 92369177608216) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 98967723868206) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101239449) (lf 1130511270958104632) (lf 15101239449) (lf 15101239449)) (node (lf 139104664576213) (lf 7305649325995941199894) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 11074183301) (lf 3522833) (lf 8560036937906308562980) (lf 11074183301)) (node (lf 31338833158153) (lf 7527055294175667142684) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953559225) (lf 131954818023496) (lf 12953559225) (lf 12953559225)) (node (lf 876645) (lf 134149546344456) (lf 876645) (lf 876645))) (node (node (lf 112710479093899) (lf 3260741) (lf 8707800059272789360708) (lf 112710479093899)) (node (lf 11142328850567594852366) (lf 8855256897381701435422) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027399305) (lf 1130537656016338952) (lf 14027399305) (lf 14027399305)) (node (lf 13282160193960214593576) (lf 135249326424076) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 117110136283269) (lf 3211639) (lf 117110136283269) (lf 117110136283269)) (node (lf 6936804533563976614036) (lf 7822338313941447966760) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7718232147) (lf 16845832248) (lf 7718232147) (lf 7718232147)) (node (lf 131957436235950) (lf 8781587005880947834894) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1286173) (lf 6715425574329711493144) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 7896026217641687826484) (lf 1564861) (lf 1564861)) (node (lf 12765570287955020955674) (lf 1130538759554515012) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 7986798679) (lf 8707908120375079010326) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 10134560903) (lf 3408159) (lf 1153030367264423972) (lf 10134560903)) (node (lf 101716168319113) (lf 105563585773596) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111747289221) (lf 9298167931624653324364) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 7674674271766769500168) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603750411) (lf 3391829) (lf 8707908146763358076998) (lf 25840603750411)) (node (lf 12953444521) (lf 117658348077086) (lf 12953444521) (lf 12953444521)) (node (lf 59928820162573) (lf 1130537656284774412) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 9076842996352382992396) (lf 15906726059) (lf 15906726059))) (node (node (lf 84023517546404981246148614) (lf 3408255) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 95669054717996) (lf 105015777091735) (lf 105015777091735)) (node (lf 16443416787) (lf 16510050422) (lf 16443416787) (lf 16443416787)) (node (lf 16175194321) (lf 127553281785876) (lf 16175194321) (lf 16175194321))) (node (node (lf 86441664369572064459407374) (lf 109961363914776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 1474612) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1130533264412213352) (lf 1810525) (lf 1810525)) (node (lf 1711436585126035516) (lf 108862791794726) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 40134925950981) (lf 3326247) (lf 9002947947960004640806) (lf 40134925950981)) (node (lf 11745452171) (lf 138548935098396) (lf 11745452171) (lf 11745452171)) (node (lf 117661167575174) (lf 138552693194836) (lf 117661167575174) (lf 117661167575174)) (node (lf 15369543845) (lf 9002902895471056437256) (lf 15369543845) (lf 15369543845))) (node (node (lf 149538950201356) (lf 3162467) (lf 1153055658985029712) (lf 149538950201356)) (node (lf 11289920813158069854226) (lf 7822194198753371848744) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 130306960629957) (lf 1130485979774369812) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016382146554406048989228) (lf 107761669537806) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6715326495144419672198) (lf 9297861658262689251352) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813353) (lf 112161729380396) (lf 31339772813353) (lf 31339772813353)) (node (lf 16577650899) (lf 1130538757407031332) (lf 16577650899) (lf 16577650899)) (node (lf 16443662547) (lf 8707908119275567382548) (lf 16443662547) (lf 16443662547))) (node (node (lf 125905692565637) (lf 9298122867041077215256) (lf 125905692565637) (lf 125905692565637)) (node (lf 12685058205) (lf 112162400469046) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 8707493781512778776584) (lf 16980353237) (lf 16980353237)) (node (lf 141304224555201) (lf 127556503011396) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 155655) (lf 1157563658807279808) (lf 114362497499206) (lf 155655)) (node (lf 1026919682631049348) (lf 6715326497336932417564) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1564735) (lf 1490998) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 8559928836122088685576) (lf 1826911) (lf 1826911))) (node (node (lf 79791760605869319544422404) (lf 3440941) (lf 7305793459875714990136) (lf 79791760605869319544422404)) (node (lf 59926403964941) (lf 117658213859356) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120453701) (lf 9298240000213807661152) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 9002947931467330224136) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3342691) (lf 1153056760107286632) (lf 10134659219)) (node (lf 16308953267) (lf 95668786282536) (lf 16308953267) (lf 16308953267)) (node (lf 8117504253868195217548) (lf 1130504671472320532) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091621) (lf 130851414065166) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7896026205551422750854) (lf 86871619387416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953542185) (lf 1409068) (lf 35737953542185) (lf 35737953542185)) (node (lf 14430036119) (lf 1130511269750145062) (lf 14430036119) (lf 14430036119)) (node (lf 2007157) (lf 108861718052886) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 17181769832) (lf 4630618117)) (node (lf 1035927981531660455) (lf 7822176177757792567324) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12819226783) (lf 138551351017536) (lf 12819226783) (lf 12819226783)) (node (lf 193520556818512) (lf 9076473698983914684424) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 11476787339) (lf 3350935) (lf 1153035866164822072) (lf 11476787339)) (node (lf 12684992653) (lf 94568603549726) (lf 12684992653) (lf 12684992653)) (node (lf 128107132035271) (lf 1130494775062216712) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 6789077436038792790028) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108525670547) (lf 3408241) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025331) (lf 9297978760649094119464) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709085556937) (lf 1130531059885998102) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211051) (lf 7674674275065304383502) (lf 7584211051) (lf 7584211051))) (node (node (lf 101715094446217) (lf 7527046284777389129752) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288604825) (lf 112161863598126) (lf 106115288604825) (lf 106115288604825)) (node (lf 123159665344664) (lf 1130533261190987832) (lf 123159665344664) (lf 123159665344664)) (node (lf 139104664330421) (lf 7674593214670058078230) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1006706695) (lf 3408153) (lf 8560118002699601379364) (lf 1006706695)) (node (lf 11342766245) (lf 7379508363183486566428) (lf 11342766245) (lf 11342766245)) (node (lf 46734412161093) (lf 131954818023496) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 8560027915313891016712) (lf 1892581) (lf 1892581))) (node (node (lf 112711552966797) (lf 3227975) (lf 8707908145663846449220) (lf 112711552966797)) (node (lf 12819226791) (lf 7822284265248361283614) (lf 12819226791) (lf 12819226791)) (node (lf 1486246156249423882) (lf 1130481581190922252) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 128108474212521) (lf 1153011673955860492) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7822230220957683957892) (lf 3187075) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 1376296) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 13959913552) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 9076897040647423164430) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 121506572181645) (lf 7527091320773662916632) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564851) (lf 8265006135112823734324) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 1130534361642156102) (lf 1810587) (lf 1810587)) (node (lf 135805928259766) (lf 107763145932836) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 13355835527) (lf 3178789) (lf 7674674288259443916838) (lf 13355835527)) (node (lf 15637749897) (lf 7527172387765978988572) (lf 15637749897) (lf 15637749897)) (node (lf 1026937276696404100) (lf 138552693194836) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7852564517) (lf 9076626821371245559816) (lf 7852564517) (lf 7852564517))) (node (node (lf 86871016292486) (lf 3490135) (lf 9076897071433748742214) (lf 86871016292486)) (node (lf 16174817453) (lf 9298113863140357341214) (lf 16174817453) (lf 16174817453)) (node (lf 100344827939109294114947084) (lf 16845488142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930667) (lf 8781316789903305113614) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 100615985504407) (lf 5829873772398985314328) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642742935) (lf 7084369473998944649260) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443416773) (lf 1130494776941264932) (lf 16443416773) (lf 16443416773)) (node (lf 16175177937) (lf 6789140490831622602772) (lf 16175177937) (lf 16175177937))) (node (node (lf 999903581552459918) (lf 8855355973274968883224) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074925) (lf 131953475846196) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 140754334580840) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345131228) (lf 17181229094) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 134153707094086) (lf 1204357)) (node (lf 10847144912193109426215) (lf 86871887822876) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 532543) (lf 131953610063926) (lf 532543) (lf 532543)) (node (lf 778327) (lf 7305577260705321746440) (lf 778327) (lf 778327))) (node (node (lf 110512261243017) (lf 3277107) (lf 1153029269094957112) (lf 110512261243017)) (node (lf 11068532865973856059428) (lf 6420223629252828135454) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535120453641) (lf 138004682096667) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 9003056017858387312648) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161207443) (lf 3260777) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579237) (lf 7379508369780556333096) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 1130533258775068692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057627309) (lf 6125057700878335901710) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 31337759301641) (lf 6715371531134182948888) (lf 31337759301641) (lf 31337759301641)) (node (lf 11511025036863824265240) (lf 117659287601196) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101255893) (lf 1044926383417786406) (lf 15101255893) (lf 15101255893)) (node (lf 68727329300565) (lf 130851950936086) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 9463472261) (lf 3326217) (lf 17181818990) (lf 9463472261)) (node (lf 1384489) (lf 6715389547731715719196) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702584) (lf 117660629778496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345490641) (lf 101164197019656) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1946263557) (lf 3473729) (lf 1153049060304551992) (lf 1946263557)) (node (lf 130303739076749) (lf 7379508364282998194206) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 1130512367248523272) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731139051561) (lf 107761535320076) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117108525703317) (lf 3539315) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447589) (lf 8265006128515753967656) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734856) (lf 1130538756467507222) (lf 123159329734856) (lf 123159329734856)) (node (lf 13503521126143666995246) (lf 1153022669206519822) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 828746454143238280) (lf 8855211858086892765208) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495894168) (lf 138550143057966) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778333) (lf 140754334187576) (lf 778333) (lf 778333)) (node (lf 1135041812513849524) (lf 9076626829067826954262) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1543626759) (lf 3375389) (lf 7305793448880598712356) (lf 1543626759)) (node (lf 11342766217) (lf 7084369465202851627036) (lf 11342766217) (lf 11342766217)) (node (lf 11953868503918762827780) (lf 1671244) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1990887) (lf 7305658325498614562824) (lf 1990887) (lf 1990887))) (node (node (lf 918828892453707914) (lf 3457353) (lf 1153055658179723332) (lf 918828892453707914)) (node (lf 16040583343) (lf 7527172388865490616350) (lf 16040583343) (lf 16040583343)) (node (lf 1679437) (lf 1130504670935449612) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 8707691942095406694412) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 30238650343447) (lf 3416479) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508503) (lf 123156577386536) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 15838961772) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792527921232) (lf 7674521155976508391444) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 990895282651873420) (lf 7527136356769936703512) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466539) (lf 8855337974269622157364) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 1130531063778312272) (lf 1826971) (lf 1826971)) (node (lf 1112522164304265398) (lf 129753378816036) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 1153022670817132582) (lf 7305658333200028598407)) (node (lf 3154485291) (lf 112160655638556) (lf 3154485291) (lf 3154485291)) (node (lf 1468229558448218118) (lf 1966192) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15638241477) (lf 8560172030501967134728) (lf 15638241477) (lf 15638241477))) (node (node (lf 783713206178758790) (lf 3375457) (lf 9003056057440805912656) (lf 783713206178758790)) (node (lf 131953073684648) (lf 131951999451166) (lf 131953073684648) (lf 131953073684648)) (node (lf 114912724082829) (lf 1130512367651176462) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930637) (lf 7674521152677973508110) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 100615985488019) (lf 6715317487938654404632) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 9297978762848117375020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 891802896575283236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248952529) (lf 8707691946493453205524) (lf 17248952529) (lf 17248952529))) (node (node (lf 10773348923201055662084) (lf 131951596797976) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8389107757) (lf 7527136373262611120182) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 1130537662861443182) (lf 6241755165) (lf 6241755165)) (node (lf 9335178535360133824700) (lf 127555697705016) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 80273610948740) (lf 3285391) (lf 129756331606096) (lf 80273610948740)) (node (lf 100617059377319) (lf 6346436651858344083484) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228243487) (lf 112163071557696) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 1153002877594271752) (lf 15101321375) (lf 15101321375))) (node (node (lf 7379454317793297612932) (lf 3424567) (lf 8781541992974418231352) (lf 7379454317793297612932)) (node (lf 11611234469) (lf 92369580261406) (lf 11611234469) (lf 11611234469)) (node (lf 57729259970569) (lf 1130481580922486792) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 1153051256106614792) (lf 16577798375) (lf 16577798375))) (node (node (lf 46731190542357) (lf 3244397) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864357) (lf 8264952085320225423400) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 140754333892628) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127393965) (lf 8560027918612425900046) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1261038683667218452) (lf 7822176175558769311768) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 101717107974313) (lf 131952938975276) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101255833) (lf 1130537658029604902) (lf 15101255833) (lf 15101255833)) (node (lf 13724936101522781667380) (lf 6125057705276382412822) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 10000375941) (lf 3440913) (lf 6789149506826970382372) (lf 10000375941)) (node (lf 31338833174537) (lf 94568469331996) (lf 31338833174537) (lf 31338833174537)) (node (lf 175926223011896) (lf 112163608428616) (lf 175926223011896) (lf 175926223011896)) (node (lf 17248821457) (lf 127552476479496) (lf 17248821457) (lf 17248821457))) (node (node (lf 24740957888517) (lf 3178821) (lf 8707755023276515573828) (lf 24740957888517)) (node (lf 34637770711055) (lf 9297969747952281223198) (lf 34637770711055) (lf 34637770711055)) (node (lf 13490495625) (lf 1130531058946473992) (lf 13490495625) (lf 13490495625)) (node (lf 108807456308923179341512744) (lf 129751768203276) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 99516339626117) (lf 3309941) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025301) (lf 109962437656616) (lf 134702591025301) (lf 134702591025301)) (node (lf 1080987069898653896) (lf 11141341222) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1080995317913796782) (lf 1153030365788028942) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1302683) (lf 6715398552731947221016) (lf 1302683) (lf 1302683)) (node (lf 516139) (lf 9298167915131978907694) (lf 516139) (lf 516139)) (node (lf 778323) (lf 1130533261996294212) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 8560226081394077073430) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764917767) (lf 3490077) (lf 9076680879959936892964) (lf 4764917767)) (node (lf 12416524453) (lf 100066027552796) (lf 12416524453) (lf 12416524453)) (node (lf 117111747322053) (lf 117661435084876) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 1153012773199069192) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154239499) (lf 3457357) (lf 9002947965552190685254) (lf 3154239499)) (node (lf 11745468585) (lf 8855355976573503766558) (lf 11745468585) (lf 11745468585)) (node (lf 59928820162629) (lf 1130517865075179532) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 8707754992490189996044) (lf 7449960491) (lf 7449960491))) (node (node (lf 47830836371475) (lf 3539325) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107957927) (lf 138549740404776) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726246480931749908) (lf 16375832692) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192074449) (lf 101165002326036) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960965571011592206) (lf 105563317338136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056363) (lf 112162266251316) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 1130538760359821392) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 17181212708) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4899020807) (lf 3227943) (lf 8560226090190170095654) (lf 4899020807)) (node (lf 11745468587) (lf 116558702215196) (lf 11745468587) (lf 11745468587)) (node (lf 127007083520135) (lf 123159530176596) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676901) (lf 7674737322161552801800) (lf 15906676901) (lf 15906676901))) (node (node (lf 5435924489) (lf 3490145) (lf 9003074071839315427408) (lf 5435924489)) (node (lf 1466419) (lf 7379472340983537303592) (lf 1466419) (lf 1466419)) (node (lf 121510062301381) (lf 1130533258372415502) (lf 121510062301381) (lf 121510062301381)) (node (lf 59930162339885) (lf 90169483231246) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 118208171532423) (lf 7822122132363240767512) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 109962706092076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12617996332616565440534) (lf 1130533259848810532) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986896947) (lf 8560226080294565445652) (lf 7986896947) (lf 7986896947))) (node (node (lf 125905692598437) (lf 116558433779736) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559197) (lf 9298023804341949300790) (lf 12953559197) (lf 12953559197)) (node (lf 16980386013) (lf 140754334679156) (lf 16980386013) (lf 16980386013)) (node (lf 210014103650366) (lf 17181376568) (lf 210014103650366) (lf 210014103650366))))) (node (node (node (node (lf 2483101701) (lf 3416479) (lf 17181573200) (lf 2483101701)) (node (lf 127005875364007) (lf 7084306414808068325404) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575599) (lf 9298077853035035983936) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348688) (lf 7305586267904576503816) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 5033287691) (lf 3359035) (lf 8707800052675719594040) (lf 5033287691)) (node (lf 130303739125901) (lf 6715389548831227346974) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490512069) (lf 16845438984) (lf 13490512069) (lf 13490512069)) (node (lf 16040911047) (lf 78074720927756) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321931657363) (lf 3211631) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 7527091329569755938856) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223433) (lf 1130504671606538262) (lf 6510223433) (lf 6510223433)) (node (lf 9298240007368015970476) (lf 1153011674090078222) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10268893333) (lf 9297915701458217795608) (lf 10268893333) (lf 10268893333)) (node (lf 101717107875993) (lf 100067235512366) (lf 101717107875993) (lf 101717107875993)) (node (lf 14295834777) (lf 1130512370469748792) (lf 14295834777) (lf 14295834777)) (node (lf 139104664576181) (lf 8560027923010472411158) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 8707610890496253411364) (lf 13221666949)) (node (lf 57728185999397) (lf 95667980976156) (lf 57728185999397) (lf 57728185999397)) (node (lf 17248559293) (lf 1638472) (lf 17248559293) (lf 17248559293)) (node (lf 942181) (lf 135249057988616) (lf 942181) (lf 942181))) (node (node (lf 112711552835723) (lf 3293509) (lf 8781587035567761784900) (lf 112711552835723)) (node (lf 11142328850567594819598) (lf 100066161770526) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107132035209) (lf 1130538755527983112) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404873) (lf 17181016076) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6641530511650192507012) (lf 3252619) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759972) (lf 8855355982071061905448) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12470512451469814947858) (lf 13154607172) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 131407344877742) (lf 8707908115977032499214) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10478020865789331144716) (lf 7084360455804573614104) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548467) (lf 8855256909476329340980) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 140754334285892) (lf 1827037) (lf 1827037)) (node (lf 7986667575) (lf 1153049058022850582) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 8707908128071660404772) (lf 11208302727)) (node (lf 128105521160357) (lf 7822284264148849655836) (lf 128105521160357) (lf 128105521160357)) (node (lf 125907840311429) (lf 131955086458956) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852630117) (lf 8560117987306438590472) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961448981879698046982) (lf 3424597) (lf 9003056051943247773766) (lf 9961448981879698046982)) (node (lf 16174669993) (lf 131951999451166) (lf 16174669993) (lf 16174669993)) (node (lf 59929625468997) (lf 1130538755796418572) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943819) (lf 1153049057351761932) (lf 16040943819) (lf 16040943819))) (node (node (lf 84023517546408279848181766) (lf 3441023) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107859607) (lf 9297942734051098345516) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916693) (lf 16846340214) (lf 14295916693) (lf 14295916693)) (node (lf 141303419347177) (lf 129752305074196) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 105014031999119) (lf 9298059816646293913624) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575925) (lf 138550545711156) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 1130534363923857512) (lf 6510321749) (lf 6510321749)) (node (lf 14020088509751603462204) (lf 114360350015526) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2751668233) (lf 3457321) (lf 9076734924254977064998) (lf 2751668233)) (node (lf 15772016811) (lf 8855392004271011168284) (lf 15772016811) (lf 15772016811)) (node (lf 126457260597382) (lf 123159664394326) (lf 126457260597382) (lf 126457260597382)) (node (lf 1892455) (lf 9076689871766028861448) (lf 1892455) (lf 1892455))) (node (node (lf 149538950201352) (lf 3195235) (lf 1153056758496673872) (lf 149538950201352)) (node (lf 12282405043) (lf 8855211866882985787432) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 10403086356) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873101) (lf 108861181181966) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7895918115861830975622) (lf 6346391613663047041048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772813337) (lf 8265060173910305767468) (lf 31339772813337) (lf 31339772813337)) (node (lf 14430134423) (lf 140748495478820) (lf 14430134423) (lf 14430134423)) (node (lf 16443662515) (lf 1153049057888632852) (lf 16443662515) (lf 16443662515))) (node (node (lf 810742502202318980) (lf 131951596797976) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 16980091061) (lf 112162400469046) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 1152998479547695112) (lf 14832803997) (lf 14832803997)) (node (lf 141303419248833) (lf 129755526299716) (lf 141303419248833) (lf 141303419248833)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 141303352131776) (lf 127556637229126) (lf 1161938600137375748)) (node (lf 1368103) (lf 7084261378811794538524) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 116560447045686) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 8707502788712033533960) (lf 6510338135) (lf 6510338135))) (node (node (lf 92919001325703) (lf 3457325) (lf 7674728341350577111096) (lf 92919001325703)) (node (lf 59927477723173) (lf 131951865233436) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259987013) (lf 138553498501216) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986864231) (lf 9076734907762302648328) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013707411) (lf 3178857) (lf 1153056760509939822) (lf 12013707411)) (node (lf 16308920467) (lf 9297942731852075089960) (lf 16308920467) (lf 16308920467)) (node (lf 8707800064226900869260) (lf 1130512368053829652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823949) (lf 134149948997646) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1253401) (lf 9297870665461944008728) (lf 1253401) (lf 1253401)) (node (lf 35737953542169) (lf 138550008840236) (lf 35737953542169) (lf 35737953542169)) (node (lf 16577650839) (lf 1130512369261789222) (lf 16577650839) (lf 16577650839)) (node (lf 68727329415253) (lf 114359276273686) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 2483200005) (lf 3178761) (lf 135255768875116) (lf 2483200005)) (node (lf 1035923583082487942) (lf 92369446043676) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 864796144030826654) (lf 7896161332227578953792) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 193520556802128) (lf 1153003977105915912) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 13624270987) (lf 3375425) (lf 8707908139066776682552) (lf 13624270987)) (node (lf 15906349229) (lf 6715398556030482104350) (lf 15906349229) (lf 15906349229)) (node (lf 114912455614601) (lf 828747552714588168) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 8559964867118130970636) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136283283) (lf 3457393) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 7379562412976084877352) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178579145) (lf 1130533258909286422) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584210991) (lf 8560117990604973473806) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268876937) (lf 94568200896536) (lf 10268876937) (lf 10268876937)) (node (lf 7084382990303170461848) (lf 117659421818926) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 117661972889752) (lf 1130534360702631992) (lf 117661972889752) (lf 117661972889752)) (node (lf 134705544077493) (lf 8560036930209727168534) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1543577607) (lf 3424537) (lf 8707691955289546227748) (lf 1543577607)) (node (lf 101716168335525) (lf 98966515908636) (lf 101716168335525) (lf 101716168335525)) (node (lf 55531042086981) (lf 138551887888456) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925349) (lf 8707601867903835865096) (lf 1925349) (lf 1925349))) (node (node (lf 774704907278172292) (lf 3260743) (lf 1153049061109858372) (lf 774704907278172292)) (node (lf 11745419407) (lf 8855301933377975222302) (lf 11745419407) (lf 11745419407)) (node (lf 15772262603) (lf 1130484879725854732) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 7231952416195958210572) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7822230220957885309060) (lf 3219847) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1499191) (lf 116559507521576) (lf 1499191) (lf 1499191)) (node (lf 16309182611) (lf 16846028880) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695761) (lf 1153055654555844622) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 846763051944411276) (lf 100065759117336) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564843) (lf 8855301945472603127860) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 1130537660177088582) (lf 1827027) (lf 1827027)) (node (lf 135805928128694) (lf 108862657576996) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 8560118003799113007142) (lf 11208417415)) (node (lf 128105521160329) (lf 7822320292945868685340) (lf 128105521160329) (lf 128105521160329)) (node (lf 1026937276964839556) (lf 131955757547606) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6778560549) (lf 1153022668803866632) (lf 6778560549) (lf 6778560549))) (node (node (lf 95667109314694) (lf 3359067) (lf 1153055658313941062) (lf 95667109314694)) (node (lf 16174817449) (lf 117658348077086) (lf 16174817449) (lf 16174817449)) (node (lf 100344827939109294114897932) (lf 1130494775464869902) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478797) (lf 82472901722126) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118208171548823) (lf 6198808653873847435288) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505322663) (lf 7379517379178834346028) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295802005) (lf 828752501791981604) (lf 14295802005) (lf 14295802005)) (node (lf 141303419314385) (lf 7305649324896429572116) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 8191210140077751713934) (lf 112160387203096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 9298239976024551850036) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 1130534364192292972) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345131196) (lf 107764488110136) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 135253218738246) (lf 1138823)) (node (lf 10847144907794660253702) (lf 7822131141761518780444) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4228309039) (lf 138550679928886) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 7674512142180183867400) (lf 6376054815) (lf 6376054815))) (node (node (lf 756688309476966532) (lf 3375413) (lf 7674737348549831868472) (lf 756688309476966532)) (node (lf 11068532857727317475340) (lf 7084306415907579953182) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259986953) (lf 698134917183275016) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 1153049057083326472) (lf 7986798631) (lf 7986798631))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 7527082322370501181480) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 1130534358286712852) (lf 1712209) (lf 1712209)) (node (lf 139104127590605) (lf 6789140487533087719438) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 31337759285257) (lf 7084306412609045069848) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511056563710617518104) (lf 8855446056262632734764) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14430150857) (lf 1130531060959739942) (lf 14430150857) (lf 14430150857)) (node (lf 68727329300533) (lf 134150485868566) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 135256305746036) (lf 10000343173)) (node (lf 31338833174565) (lf 7084324429206577840156) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187619047702584) (lf 131954281152576) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305041) (lf 107761266884616) (lf 15101305041) (lf 15101305041))) (node (node (lf 3020136461) (lf 3506497) (lf 8781713129760258621496) (lf 3020136461)) (node (lf 8707709974640019669132) (lf 7527082316872943042590) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399365) (lf 936833943771676680) (lf 14027399365) (lf 14027399365)) (node (lf 62129453998121) (lf 108861046964236) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 99516071190661) (lf 3178869) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447573) (lf 105564391079976) (lf 103916265447573) (lf 103916265447573)) (node (lf 131955422757064) (lf 140754333909014) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192090799) (lf 8707745986390446866446) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 237595) (lf 94568200896536) (lf 237595) (lf 237595)) (node (lf 864792845361676440) (lf 116559910174766) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 761939) (lf 1130512371275055172) (lf 761939) (lf 761939)) (node (lf 1103514964915290292) (lf 1153022669743390742) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2617368583) (lf 3391773) (lf 8560172045895129923620) (lf 2617368583)) (node (lf 15637749927) (lf 7527091322972686172188) (lf 15637749927) (lf 15637749927)) (node (lf 11953940561512800755716) (lf 138552156323916) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1990891) (lf 7674593206973476683784) (lf 1990891) (lf 1990891))) (node (node (lf 918828892453707908) (lf 3244363) (lf 1153056757691367492) (lf 918828892453707908)) (node (lf 16040452239) (lf 109961766567966) (lf 16040452239) (lf 16040452239)) (node (lf 59928551710789) (lf 1130511268005314572) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080992019110232232) (lf 9076626823570268815372) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 47830836387863) (lf 3441021) (lf 47830836387863) (lf 47830836387863)) (node (lf 65425170161703) (lf 9298167911833444024360) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544308438262509879364) (lf 16846258284) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192107241) (lf 8707538824106122330132) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8117414155484147122316) (lf 105563317338136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466523) (lf 109963242962996) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 1130533262801600592) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 130852890460196) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1122313) (lf 3326245) (lf 7674728331454972461094) (lf 1122313)) (node (lf 3020251147) (lf 7822338307344378200092) (lf 3020251147) (lf 3020251147)) (node (lf 12027736550504451858438) (lf 138554572243056) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638241445) (lf 8707745983091911983112) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739465) (lf 3408225) (lf 9076843033735778336848) (lf 1006739465)) (node (lf 131954281660588) (lf 9298239963929923944478) (lf 131954281660588) (lf 131954281660588)) (node (lf 130305886871749) (lf 936833944174329870) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 8559964868217642598414) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118208171532435) (lf 7084252369413516525592) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 7527136367765052981292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1130512369127571492) (lf 1761367) (lf 1761367)) (node (lf 9445818464107210014928) (lf 1153022669609173012) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10773348927599102173188) (lf 1245208) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8389107741) (lf 105565330604086) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 1130538762373087342) (lf 8389369885) (lf 8389369885)) (node (lf 7986864191) (lf 130854232637496) (lf 7986864191) (lf 7986864191))))) (node (node (node (node (lf 1089541) (lf 3293443) (lf 130855843250256) (lf 1089541)) (node (lf 127005338443943) (lf 6420223628153316507676) (lf 127005338443943) (lf 127005338443943)) (node (lf 516143) (lf 7822338327135587500096) (lf 516143) (lf 516143)) (node (lf 14967038111) (lf 82472499068936) (lf 14967038111) (lf 14967038111))) (node (node (lf 900812294652502150) (lf 3178809) (lf 9076689898154307928120) (lf 900812294652502150)) (node (lf 11611234445) (lf 9297915704756752678942) (lf 11611234445) (lf 11611234445)) (node (lf 57729796874249) (lf 1130484879457419272) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 1153052355618258952) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801155093) (lf 3260781) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864341) (lf 98967321215016) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223437) (lf 10403102742) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007368016167116) (lf 8781388847497343172622) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1261038683667218440) (lf 8264898033328603856920) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 101717107974297) (lf 138550008840236) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430052505) (lf 1130538757541249062) (lf 14430052505) (lf 14430052505)) (node (lf 13724904574675183108148) (lf 6789140491931134230550) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11074117765) (lf 3457297) (lf 7231871364596804927524) (lf 11074117765)) (node (lf 57728185999399) (lf 9297933718055750565916) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575609) (lf 8855355999663247949896) (lf 12953575609) (lf 12953575609)) (node (lf 1153045214564942032) (lf 129751499767816) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42334217805837) (lf 3195205) (lf 9002902928456405270596) (lf 42334217805837)) (node (lf 61026049777679) (lf 7084369466302363254814) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 1130533257969762312) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282128667113555558440) (lf 130851279847436) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108525670533) (lf 3342709) (lf 117108525670533) (lf 117108525670533)) (node (lf 103915996881045) (lf 9298059825442386935848) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 16845684774) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317913796782) (lf 8560226076996030562318) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269907) (lf 95667712540696) (lf 1269907) (lf 1269907)) (node (lf 417835) (lf 138550143057966) (lf 417835) (lf 417835)) (node (lf 778315) (lf 1130534361507938372) (lf 778315) (lf 778315)) (node (lf 7986896983) (lf 8707800033984021921814) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 4765048839) (lf 3522845) (lf 1153029267752779812) (lf 4765048839)) (node (lf 11342749833) (lf 9297978754052024352796) (lf 11342749833) (lf 11342749833)) (node (lf 125907840344261) (lf 8855446073854818779212) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 7231952413996934955016) (lf 7852597349) (lf 7852597349))) (node (node (lf 2080497671) (lf 3244369) (lf 9076734941847163109446) (lf 2080497671)) (node (lf 12953444525) (lf 112160789856286) (lf 12953444525) (lf 12953444525)) (node (lf 44535388872717) (lf 1130531059214909452) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 9002947933666353479692) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447049751) (lf 3359103) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957911) (lf 7527055302971760164908) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308438262509764628) (lf 16846323828) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16175194345) (lf 108861583835156) (lf 16175194345) (lf 16175194345))) (node (node (lf 10551960982613777399830) (lf 9298023787849274884120) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056347) (lf 123157382692916) (lf 2056347) (lf 2056347)) (node (lf 1663131) (lf 140751448268880) (lf 1663131) (lf 1663131)) (node (lf 1711436585663037500) (lf 101166210285606) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1677795333) (lf 3260711) (lf 8707800042780114944038) (lf 1677795333)) (node (lf 11611234443) (lf 131951865233436) (lf 11611234443) (lf 11611234443)) (node (lf 127008023044231) (lf 9298167936022699835476) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547845) (lf 8560181037701221892104) (lf 16443547845) (lf 16443547845))) (node (node (lf 149534520999944) (lf 3514795) (lf 9076870055333542608976) (lf 149534520999944)) (node (lf 3691421747) (lf 7527046293573482151976) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 1130537656418992142) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 91268994875406) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782210711) (lf 7895909108658213191704) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 109962706092076) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 1130534359360454692) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13651122103080490516530) (lf 8707800032884510294036) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 99517145063557) (lf 9298113859841822457880) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980123837) (lf 109963377180726) (lf 16980123837) (lf 16980123837)) (node (lf 15101304989) (lf 76974940848136) (lf 15101304989) (lf 15101304989)) (node (lf 141304224686305) (lf 108864805060676) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 4630585349) (lf 3449251) (lf 129757942218856) (lf 4630585349)) (node (lf 127005338427527) (lf 7379454319987958022172) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575583) (lf 116561118134336) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 7674521149379438624776) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9597722763) (lf 3391803) (lf 8781587028970692018232) (lf 9597722763)) (node (lf 12684992677) (lf 7084324430306089467934) (lf 12684992677) (lf 12684992677)) (node (lf 128106595147973) (lf 738675560167014408) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 6789041407241773760524) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190675) (lf 3244399) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025196665124454420) (lf 100066832859176) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7583965257) (lf 1130511268676403222) (lf 7583965257) (lf 7583965257)) (node (lf 9298226494919463764140) (lf 6789149494732342476814) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715094462601) (lf 6641602569237720039448) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703145) (lf 100067235512366) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101141145) (lf 1130517868027969592) (lf 15101141145) (lf 15101141145)) (node (lf 134706483601589) (lf 8781388851895389683734) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13221798021) (lf 3162391) (lf 1153012775078117412) (lf 13221798021)) (node (lf 57727112224777) (lf 8855220867485170778140) (lf 57727112224777) (lf 57727112224777)) (node (lf 17248559289) (lf 138551887888456) (lf 17248559289) (lf 17248559289)) (node (lf 942183) (lf 17180983304) (lf 942183) (lf 942183))) (node (node (lf 95118293049477) (lf 3342661) (lf 9002947964452679057476) (lf 95118293049477)) (node (lf 11745452199) (lf 9297978755151535980574) (lf 11745452199) (lf 11745452199)) (node (lf 15638012041) (lf 140747891343368) (lf 15638012041) (lf 15638012041)) (node (lf 132506789404841) (lf 6125057699778824273932) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7822122132367603810436) (lf 3277175) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424759956) (lf 112161460944936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 16845930564) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 8781695092272004923406) (lf 1974385) (lf 1974385))) (node (node (lf 10478164980977407000588) (lf 98966247473176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548459) (lf 100067638165556) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 1130517868967493702) (lf 1810643) (lf 1810643)) (node (lf 13798700558169410289718) (lf 1153052356557783062) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13355786375) (lf 3473695) (lf 1153049058962374692) (lf 13355786375)) (node (lf 128104447385737) (lf 8855301932278463594524) (lf 128104447385737) (lf 128104447385737)) (node (lf 1026937276964864197) (lf 138552156323916) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7315693637) (lf 8707691939896383438856) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911371) (lf 3539285) (lf 1153049061244076102) (lf 96217938911371)) (node (lf 16174817455) (lf 1294366) (lf 16174817455) (lf 16174817455)) (node (lf 59928551661581) (lf 140754333827084) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 81373390077966) (lf 15772246187) (lf 15772246187))) (node (node (lf 87421443301523) (lf 3473791) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669479) (lf 7379508371979579588652) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 2097307) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057856721) (lf 134150351650836) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 855771350710796430) (lf 112160387203096) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575917) (lf 116560312827956) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 1130537662458789992) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719085) (lf 127554489745446) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4899151881) (lf 3309867) (lf 1153035864956862502) (lf 4899151881)) (node (lf 1053937981860438154) (lf 116558702215196) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1035945575462789254) (lf 131955757547606) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449944167) (lf 1153030365385375752) (lf 7449944167) (lf 7449944167))) (node (node (lf 149538950184968) (lf 3228003) (lf 8781713156148537688168) (lf 149538950184968)) (node (lf 12148170899) (lf 94569274638376) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 16845537300) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 114358739402766) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7896026205551489900690) (lf 7526983234382605828120) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558569) (lf 112161729380396) (lf 35737953558569) (lf 35737953558569)) (node (lf 14967038151) (lf 140754334023716) (lf 14967038151) (lf 14967038151)) (node (lf 16577880275) (lf 90170020102166) (lf 16577880275) (lf 16577880275))) (node (node (lf 1026919682631073957) (lf 9298239960631389061144) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12684992669) (lf 116560447045686) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 78074452492296) (lf 16980353229) (lf 16980353229)) (node (lf 141304157569248) (lf 134153572876356) (lf 141304157569248) (lf 141304157569248)))))))
set_option maxRecDepth 524288 in
private def p36142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48164a288c0a40717142eb8504a403016c04847d787d21f5a8ffc6930d8d47ee3e891faa3fb1964248844ea3f71dec2ec51f98626196c01381ee912f0e344388945112d47de3d287e8819f041409f40cd819a002c06751f58a2e03ea8a3c423228d16c62d88620a3b717e422a8504a3af06c4208814d03ad473620491da8f371e843cd8650a2ff0fb437b87daa013188c2d8c43109cf23d447b88ae83c706d40f144e389c616c427347eb8aee207c42e425b8bfe1faa0a3c7cf0fd21fac3bc86710ca105060a0800d028d026601886790666096c10140978132002404b4fe180b6025a7edc03d08c13bee00980110c2e0392408c829101f001c408880e8dbb1b742654ef7814613b406540eb80d203aa44dc623108f1fd440ad12b11d90e3e47881459286211a075c589234d01d6336845e80e7011c024804b008a01d4038807301ea3bec0a290051dfa3e147ed8043058e205433e838f01d6088a437c65b03d903ae075816513250e3e02191e9200e0004122824b1f8e3fa432d838e902b010c8f49007000247d4113822b1fd209141b48fc7201e196c340838f8d6e24244868811102a219c44d81ed071e0a04144842920121d941774145808e01240228043028a345c7738f81058e1a9407584812346185c21181e2828b03d40248045008605148eb8eff1fba47dc4378ef7059e3f82437c2c9058e3c120a2c0f500e601d40558049008a010c00091d71dfe3f746a282c70d4a47a48d1822720260d74122867f1fd63f2432d886f0d6e3fe4484881110ce07bc0f6830b06260c541448f5920324054082803d0ad6051433b91cd22fe1eca8fbd1a30d4a03ac0bb8480a3eb092c1ae8228a3e7128c23e51f1854647be33a8200a3db15a42d251eb8d3208a28f4c699049e089a8e0c3692381479e33586c8a3cb0c141ec51e38bf214228f0c69708fd477e17e836ca3bb00f40a151db87c610c244cd1c3113147664a28906a39f444453891af816628d2805c92111353bee0238049008a010c1a3900b1df63b9c7c082c72345402e1a380f500e601d4024804b008a010c00090051dfa3f6c163822b04461914325867d0d3e1a64122900b200e3f1c32d886f0d6e46bc484881110ce07b41408289239e40228ebc04323753bee77d8049008603d48dd8fdc9df70d1c07a80450086468c77d82c71dfd3bee021834723461a94024804523ae3bec24d847ca3af0d1c02186a50452468c0398075008a0b24163824f048a3c14780886f1de9475601f8014a3a713dc3b28530a3a314fc2ec51cf89ee1d9438d51cd8ce613ec23351cb89ee47263b2852e926b472435b491b928a246a40cc819126947268e18908a38f19ec01f8462a38b23ac45e51c3928e219a8e0c7790f9146fe18583a8a37b0de44c551bb8b0a128c23d51b9894a46de34b847ca36b041c1ec518580760ce40a1486f8cfe196400091850d6e02cc48881ed1037206c43740a9837202a28d9c2c5057e0f628d5d18308a1218e05380e4904b218c311882511f121668d588589fb31b5c3994efb9df60b1c7ec51b18d4a11f28d7cff723463f6288fc5f7223d46b61ff81caa357256447651a9826e049400a41cb8bfa072a8d3c6a1090123964728622a34b1a94240518f8366463a8d1c6a5045546862f985250a09467e29f856ca30b19fc8c2474d8cb2197c3a6518d8366463241ec9211079245649e8914a33b1de43d4519b8be614128ccc5f507fa465e3e787ea916f251c45b51958d4a08a28c9c915127a22e2470c95911c1464642788ee9107253444148e5a26a23ba471c8f711c9207e40f88e2a30f06cc8c3518f8c0246361fa81cca31722f4475886ca31317fc28551218c024482893c643224e22d28c3c60322fd46160008659089e1adc8c1c8b7128e24228c0c1b5037203928bfc4030399255e4918748911f255c4ac888ea2fb1a5436346d18c8a1f12367c6cf0c8a1b428bdc64d0c9e1cca8bcc6450c8e1cca42ac85512a5249e34d87c49247255c4ac892290432084493515787d6455a8bbd12b129145d61ba9173879a0b4a8b8c0c1039945be4388945116945b626485d8a2d71f3c20087150fd945a61198fd2a2cf01840725165904220dc07d51639152213e4a6884ea2c3453c2164839915e03ec411c82310712de61f183df16f1457e07081e4a2bb04340f14891929a22428adc5370aed456606181f9055d455e2f786ef0fb5455617e915384ea0fe41ec5151835e17bc0e0514fa26a22a28a6c3fb025610d28a5c1cd03920fec0a151498bde1f628a3c1b502ca078a8a2c66b0d8d450e33b8464a283219439dc94510e11ce639c864b0e7503a6074800f01d544fe4b188fb885a22c641288b0901b203447d8642a27b1fd44af888b9252222a89dc41d100144e60828014a26f06d40f25135929a252a899c1b1081610c40ec9131914e44be4ac8858a25b2584430c8f710c144ae4ac8956a253190c4839127928a23ea892c4312247255c4ac88a6a24306cc062911f87fe073288ec60b15bd446e204911987c206bc21880af115e070c42ac82310a9445e0d780af0386445607d9113909e25344195111815e02c45bf41cb836604b40e544358366072a219c435076210ca887c1af0bc60f840e0510d8362182c20581d6a213131c2814627a21231b2312c6270b5a1892885c381080e10ca884c5151899) (ReplayFast.packedGroup 6 0x15c95c52458cc24912917c057245d096e3e7825aa3f308f48fc51bb80d246ea88fc1b3223d043e0db810e8f071f443c141c78366071a0e4c1b30391073e0d981ce8dc31f4c37047e98f9e1fa23f3c7cf0fcd1f963e787e483c306d40f041e7836a079a0efc1b503bd1fb63e787eca2930fbc8a4491d8d42247296dc06325b5468e03591a2a2d717fc8b5536189f2118a9afc3cd078e0db29aec15f00294d6e1268092a6b31a149988210a6af017412682c7044d4d56255847ca6a71d0435853518ade11ea9a7c013018d4d3602f934b8d3a11f28ecc68126624a2a1b9c4ab0b060dca438c68310e2476492952d58ce64b529a4c3af268f0bc48a982f2a637016c04751558842455243dc8a510f5230611b931a90e321c4460821108de0d1c2b78180a68b1324284534386aa0f629a0c24d011d4cfe3b182aea67b0984047533b8d361f0a99cd21d0d694cde01984b525054cd602d8181001a023a44dc609113549ce11b9272a66708dc91a9331a43a1ada997c08f0016039a949d2930d694cb6114822706aa46ca390c6010e4149ae350926a8a9f153c995c8ef11b7253446d532984d22cd298bc24b262d4c9e8b1842aa64b47ec2ec810d0a914c8e163923ea34b01ac8d25321a53e1f0a98fc2b7041d4c7632b86b6a6371a1497242998db60a6298cd2f7056e4aca1b4c2b1247d08ae0338369045518ee31d86b4a62f0d748ca53018146176293dc1a52601251e034927a8abb15742ec491d80d2162423f48fd8e5a190c48e894711f949c60299270a62b0994987531380be11f2977c23500921a3c97753118d0e1b4c3df894b12754c3e3ab86caa4db06ac936530d831e0c5c9844913928e244a985c6630a9a1e5a984c235260f0d2c44b9234905f2514417491f927a247a937c04b0312040c9375305802603b2937c3510ae649bc95c5303834e4c060178094a5ff15942d352b78cda4ada97ed2350ee624de43d8797114a24da95bc567256d22764ac889d07714bee32586c8a5f31de43e152f78d1211b297ac34925714bce0d3802f01214bc634b84ad08f94bbe91a877312831efc4a0887aa5db00bc04752eb8bfa0722974c6470e6d4b9e0168092907f251441f52e58692084296ac03925a90c9619282c107b14b8e197832307b14b8636986faa24f1b4c89352df8ade1f1a96ec10302b549ee34b84a924f54b6e16391e8a5b30ac407352d786a24a2495c92a3a546232296ac4ff08c54b4e27e84f10bb10a66160829925a3029413f43678efa0f621b1c36306ce0f624a0c8a51281252e4a388fd0c8522f63ef894b0f51206640c88bc9273251449c52cf8d2e127c966c66d0d994b2e02492358d1e48d2964c6d70e354b1e00f8450a58b1d3c3498736a5871a64334824f0ec21b22960c7570d9d4afe427885aa57b09f41ec52bb8d1e0d4410852b7807a4ada95cc69104214ade2598464a56b1a4449387c70c9e15bc39a846f05624ace46492a3041d4ac60d592af84c2025a956c90f0d6d2446488887aa4e70d2418b889724e54aae00486770aca1192954c567027d0a96152829707b14a9e45b88c2a54b15a419a8142a54723ac43c529591924a5435852a18b92140a94fc64f0e694a7615484ff01954a6e32a86b6a533193c39e45818b0215f42ec5297a5261ada94ac8eb121d4a4e9028906a5231c64947c64f0f5146c603591b0a51b19dc2b292128007011c0ad800301094a2e1a892729223229448886b2a5131a342b9846ea50f494c025890f250b0214415c8eb10554a0e0d0805b01290dce350805f08fd0dc61b883c506e54a06016915ca4ff19ac366527d869608dc108921d0d7149ee2c2847ea4f30034004817aa4ef00240be5275846a083c9118084a4e71a140298210a4e3040c0c58349042249be0ad887710872484421526d84ce12fc04b434580ca11f21a0c345077a0d028cac06b232949ae2c18478830700b4047800f019505fe0c1801102fd49a61c2925ca4cf499c9348fcb04763fb2934c23f04823f0a933ce351c5a08f471452659c1638ec18c8e28a4c700dc0fe52618816182c2d8525f87120dec1c289c2a4bb26fc1c58bc88f671e4453f47ad8f6619243d64721802602ec8a5471d8e42191c38e525b897618da92cc5f50a561fdc31b52578a4a17cc28652558bd602cc8bf86f705222544443c929110d494e34186b6a4a319ec102524f813e031a926c7790f5507961e083bb0c2a0792925c42106d54926082817ca48f426c84f8741213944f689e82baa48b008c14481eca48704140a1524182720cfa91fc09f01cd48ee04f80e2a2bb027c06547cb8f9e200a3e3c7c70c9a1f2a451c1b522ba1762092c125247508ae351822a912b0ee445988a286a70d4c4ae8943112948f633b84670bfa15ac21a523b8bfa10d20e6c1b3039924c64a38930a473027c072523784ee005291ac34b042148ce1588736a46303d480c522f8d2211b2916c05708dd24ce4908932a4570bf41ec522986860eba7f0c1a11fc1489e01e813ea44b1a7c32852238e76209a910c10d0afa152290fc3c10bb1219e43389471051487639d8906a437004400980e4a433125c2458caca42f36a41898d10a42b253c46ec94311b9484e25a921180661192907c6510fa21dfc2ec520d89661b1a905c6930d9148268c581f092971664404481d92962074903c8ef0c41)) (q (ReplayFast.packedGroup 6 0x15762b1855c81ab035477a50558cb23e6c97a50538d46470214ec29d0db63e7a828c62110fe23ba827c2fd067541363518226a0971efc46b890ca08309f43285039821e00527e7c9090d613e7694a846c90eb4a9c97b40d59f3a01447e480d510ea017424184bf096a3f2c7e286831ece1964236822d240a241c93a86b10e8a3f3a81bc56b08cd3f3632587169f3f028413f4f9d90ea12ac7e34f9ba3061ac27ccd17924151d3e34986690e9e1b2275fc4d523f9035675f80d49dc31d5c9054ebf897e21d2460c2a903051ae633486c881ab3bd49c680d510ea3f2425a8fc109063b847e3922f240a241c46093691f963f147b486591f9a1ac4154873f0d720bca460d22f119621ec7708f9b1f963f0c0278ebf11823e627cdc05b034218ec9b44f65887e0bca75fc659046e1adc4848907116e3d9497a805b034218ec75f4c0195b605346004f978bea1f927cac84f221d3da632a87470d613d96027873b240a23049178f9a9e230d5c0c04f0d80a6230235cc43f1fa918ee016808e81ab09947e580d504c208b443a84830c763c34787805306924d6432b86591e324a34788463b81aa21d47e084b50c76098482086590d0a022411684830d6e4764483904b240a48bc8d390428c770134116848311820d2443c88c9245e12ac9b5904c81ab3bd4130822d10ea120c7e480d51f3a3e547cb804f0d0a1ae47cd922f263218ec902834726e2241c25a8f99265a1cfc90646b984c2022424184a1234e1ae206ac26110ea0224046808b045a120c9b6938d271e3d9482c903b209e01449178ee12632230c465834710f606041078101020a3da401480d49ecb08b47b29039206e01447b3c68308da196494b4f65845a3f247708f672086410491786592632230c9028347116e241c0c0932d002604143a38f65208e00a41548f9e9ecf013c1168f6703020d1c9c982109ecf013c1168101020a4e4c10792351ecd3e7e22784cd01953d9e15b804f045a3d9c9179205120e1adc32b865920a641547cf90509ecf08b48268f670cb200a435b890901ab0354407539390f21cec4648907245e41349c8c6590d6d4e3e25a8874a71b12ac43a5387868e4d62761c5f30a053b06266844a9d7f3b0c75f8ec1245e1964902890724a54dae32c9358918f0d1c0c04875918e025c1268874a61b049c08752f5804a4c327cfc77926753dfe33184509e270544237491f8ace119243ac8c7012e4dd4789936b04c208b47bf8fc71f824e1c7e1463b9f3a3e547cf804f056e1d1410788750e76247c483863b0e594b061dd83749e27231c78980969e3719b42314f1384ca4bd2774c5c90c6d3b86342869120b12f5e34a86cc918f4b049ba936b17ae4db4016935b1dd23c340c38f13034e06ac787938d1e2a099478783491dc2040c7898055245e231c421815b0ae63c6c34a927f06823c6418b8bcaa5834dd45eb936d005a4dac9c781ab04a63f1c0288f7f04ca3f0c7e08349245e1a44465887b04260adc9608fcea71f00b49c7935b80ba4d6a9c7c1ab1f8e3dfc7e18fcb1f824e361a4823726314e2e1fa8434a713107c0ef538786924c629c2c0a301914e0e17f810e97af3f245eb93751f8a12147e34f53974e055c5ce425384a601740494bd7834e4db40168fc903564a341a092f50cda11942cd8f531f863f4418b851d17ad4bd67e4937525e94e0630081c8a6ff4a9c237537d8b9e141235dc24d00ba49d235ccf9d1f2e3e647d08f950cb2013c4a246398d7618e435c537b8c2a07829bcc9070d614dde2b59142a6eb017c23d5373899202a26b6cd6d1ade17628bac42122e94dc61a4834b1f414dbe26b844ea6db4da47e4536b9f9249f401693699dea03c47545367a3064cb28d5d32d0cb200a48d5533da25e075a999c68308d94cb632c86b4a6431a7423f5319a45e4c5695192b8a4fb016c93e530d89ae47f2959d2b3245d4c263398462a5eb3f2c2458fc6a5df1da436742eb8eb20baa8ffd17923fd4b5e8bd933aa56b108c952c615226d4a1e2fb81c8a4fb06840485275859249a634f8226800f20f400352558d4a11fa906c69b256947de2f18620917b19c445e517184964cb28afc68524f9452e0249274a22f123c94349598366452a4a6c3eb222d2516342933292871a6c990493f8d124c6249ec049261124b61f69254925300b499e492180b24cf2482c1a92549240e349931492030d2c97748ff80924c3247bc05725ad23d602b92f491d710a493448e98f9e47da473c66d241907060d781c083a706c40e941d98362076246cc60122e1070e0d781c2837b06bc0de41bf835e06fa0edc1b103b5075e0d881d683ab06c40ea48b3884a457a42bc8b310ad20ee459883a914b23dc47a484b91ee212a416c8a51059205e4758816919323ac46448d592522352466c929119921f6494887c906f24a441b48939286224a43fc94d10fd204e4a6881291a3253446845bb92b216ea29ec9210a790bee49082fa91af248449f44c5927a1312467c93d11ad202e4a2880a8eef24b43bb4643920a190a450c9030c85227e4808642911b23fc32145bb91ce16ea43fc8e90b7514f646c853c898b233c26243b991420ee2409c89f07710bee44682fa84e721fc13940079026001a405c80b000d205e40b8006a5231f7c3389290a6cb193c38c52eb83664baa9b1c69d08f14bde02892f6a573) (q (ReplayFast.packedGroup 6 0x52a81c64b0e3d54060db83c9079e06d40be818503460db2a7fc7410d6553e6a7c9244a9fb128c9a554fb89be125422754f990da20ac03954f78c160ecaa7ac56f068e4b76023818925b953ce2c1836ea9e3102c21754ef829e0752474c5fb07fa23a29ccc6a500d64e62a76c33303fd53ae05b81c2a9d31bf43838650842f085c35354e78bfa029c04f85d907860732a72c5e3285d538e8c38035293d05d60b781750029538630481af0bc621faa6fc58b0a7e16aaa6ec3392951536e3ce87a30ca152ce03e80fe8deb1bd437594b2a9b3108c30b817703c5535e32686450f5d53562f192c8a9a7108c0b281dea9a3185c0b381e0a99f185c0b381e2a99b108c0b981dea997178c96494c9a3221882a63c5e3259253168c88622a987216431254c18c4a03eca5fc83b11f152f604080fea977073c9bb8506a97319dc9bb8465296f03040e743b383b20a4e42c8620851f0a4c1d9828ea5930fac05781c28ea31d4496454b5890a124c72c54b3a2521ad2a58c4030fd152be29b855283b710640ed54778c0651daa4fc603293d52b61ef9478a957391c82e8239207952a633c8204a943180ca5054a7825a4baaa43c3fb290d45fe2ef88e522fd529610a8370a94717dc8a654a18256527e2018434a93b448c3f9549b84960b4aa42c5f529095266136892ca92f15140875495883a0bb2a49c3f70ff647d2a48c3f7232d523e1f883a1088152360318222a8d3247492a836c929f51a44a7548b8e4e522620c86110fe9224e0978014863b224c18e54878256071aa23c111288d4ff633893fd0e3552163fd9196a90717ac3ed477f8efe15220edd12d03b552060338222910b0f9417b837b03d60c6c4428292a8ff19d40ff547d87ea1102a3dc6790cea1fb2a3cc26d052151de2019196a8eb17ac8bf54738e0a3bdca1854718806072a442c893110951be0888550a8db184c31b546b8ce24b22a34c8dd0aa5519e10d924aa8cb10343f9543b87d21e443ec48e391c615da492c9570e9216dca1d8924a8831004a205463870a10b2a30c7270fe9517e17e833ea8bb1724284545b8ce61192a2cd1610fb1515e3da814906e151568a787daa8a717d43f454518bee447c21a80350172047400a54418bea5102a27c69f044951362fb843491bf1504087485790ae237aa20c7f72881512e8c386030552465aa24c1f30679511e3c2833ea88b04cc19f54438e4e255aa20c70b232d50fe452861ca87b0cd43d6495792ae1fd2a1dc8d109c950e630a9146a86f10643f99435a25a0762a19c6a108f150c68fd87ae98ff1ef463f542f82260702a16c64b0d8d50ae09c8434a8531bdc54454278bee4e2aa12c7bd0fe5508e34c822491c7238c4b0542189961762a0fc95111aa1392a0ec5690f59506e01d81fca83305243da836ea31b17dc8c654178bee0732a0ac06908f547d620d839b08813e8e05980d903b247d4726c83710bd3876210934305a538667d18e1d00ae015470c4e1d9f4639340298e1c9f47011c024804b1f45504e0cd9248a82319bca07c031040122669e5831511314c66082819d006a4c6289cc06122714c16348820ea30b15a48c2488980c24c140c2407380e6021215dc6850092143410882f7081e204c44482baa81b01949a547558eaa1b2a7bfc54d1efd502e33d84af26c10b4603182d0a81319bc77054079056501648794038d0a1adaa00c30b03dd4ffe2b78478a7fb193c3d753fb84c64efa440c89d11020a4294fc64d253d13f601c84fd08c54fe601b8200a7ef10e41ec53f5a54e48ba9efc67b27bd097601d825ca7e7185c89b477d8efa0c229ccc67b007e4e629f8c03b0cf20ce410153ef8072118248fc49d123d4fb632b93eb8036063c88b53e98cf600fc23353e7803e02129f2c64f0c8e1eba9f1c585093a49529f0c2550666080a9efc03f08c94f7627484f527b715fc2bc85d8907b20f40f752ad90564ab29ecc2b70a194f5e0c48084a7ab159c7ed52938cfe1d1494953d38cda12c49b05377807a4dda9b0c03926c1097612e866f27a30cc410153cb862a4f2a9e7c069236d4f36333844e894b1a5c25253cb8cca07ba9b7c66726dd4f263b586cea78f131c37053c585fa0dba44cc899071920f641e811aa7871a2c10753c186e20d2458d53bf89721b3a252c4a506894ef634b84a90d994eee9dc91710c8a080c1008321052a46cc1ec835904454ee614f832d03f94ede3528226a76b0a541ec42ab865a0aaa9d9c05d01294a4e949846ca763113c8c186b4a75f016404f920aa75b00a418981eea75712fc018825f25054b9602992e4a75319e4101539f8056121c9cf81eea74f4dc448453a585fa10841b753a38c8a11f29d0c66f04014e7e8e1890924a54e7645f881b03dd4e6e18991f911320e42155c2ab03f94e6611482270406455410053978cf6080a9cac67b04014e4e1508200833f016c0cf808ea71f00c40fe538da3f2196c49a534180ba4d029b8d1c303dd4db602f92f0a6d71334297483d907a21aa9b4c033096e024a98cc56902854b66095929787f6180421a52818056196c35a8909116e470c22781ed099a0a0494052698cb61ada906c1a5011d14363428239041d141e28385c10a19231e39d920b2572004c463520b8d22015c39d92d9041d0b461689268a3b300540b680e2a3834d9c97a51a78d064166483920508d9) (ReplayFast.packedGroup 6 0xf629c9c037272556361fd942aab17055c30781d6ab13173c28154838dda520aac3c5ef2591455e8ab85ef10aa4b22ac2c38b0865560e1e682aeab031e1c4a5557f855e09d4178557d87f610d2a5dc0b329651cbe39787310ca1510e30094ba9f4710547d153bb882e510a123c2472775487e2ff921eaa63122ca984cef8ec633baa8dc6852a35539e0d994e6a9f3008ca7c529389164a4a9cfc667273d470624891c09ecf121c7b3472180161c82a5cc6772971518620b9460a2b7181c8ad53538cfe4d4aa85c6572a1554d63329534aa57012ca9554ef8c1e53baa1bc611286d512e200944aa85f0f9ca174073803201caa24c3f928914f6602493d8a6df008c9b74f1182163c4294ec039253949ce0c59272aaf70faca75556d8c2255b2a12c413284955261f79548a647018c99155178cf2545a9e6c02b27994c1602b9304a9db19e4a76543b8bce50ea7bfc0291efd504e02d9412a85717f4a1550538b0e414a48fc03d123d0aae01b82aaa77309549dc53e380d24f8a944c055251155e620f92a48faf45843eb48d983662362459c1b5116552c61fa81ca855b19d4156477d86561df281bc677206d4e5601f9394a90b0fdca4254118c0652c212fc25f282149560359254a4a300fc928521f8f9e13dc274921f232d55de20f94ceaaeb177c28a8622a9d717b4a755573839a538c0655571886a073404f91a8aadf04dc0e7556d88321fcaa23c3ef0bde213c89a81c1288e4522ab5c5e7022a0fbc0e05569842a492aa12c60d2849559e1ef842a8deb1bc437a54b988be1804a5c55658c2244bc89581d7069a1fcaaa2c5ed2a89558e3048620a8a30ffca2855618b86073aaafc60723ed1fae3f581d6aabb0dfc219555b83b2393407e555987f6072aaabc09b0042001aaaac60f029e075aaa9c6150ffa18daaa8c6212a9f20543f9554d91c61fcaaa5c16508460daaaa4c5ef0385551e38a825aaa8b02c40e155438062095c8f842ad806e0ab410244fb89de13ec2ec5117803a196c88b477d820e1df2286c0490a1940de01e9036a6a719549a955418056199c228553f829e054455e4d8d836e06e46c6553d8d3a1ccaa9dc6350ffd54e666480ef19c554d618c81eeaa2319cca88553180ae4a4aa8cc00908f9545e12a94ecaa0f4aac23e53ad84aa0cfa99cd339041d4c2e1a49358a317199c8c552b380ae4aca8c5c02b231524fe02b893ea4671a4402b873b2466083a97dc02b0cce07b28c5c44f231607b2942d203031e4a1443652b38d224aca901c667275946fe432883f02b536868a0886e9b1b00dc00a4d89830e46fa6c0c659089d35c624d95069a73126c69c4d6391ca1f6a69cc4f7238d34c601b953499df1f7c669c43f100132ce69882311a69329e01f91f0993f03b46a64c8f92661e5a2e2c5c51ae236822e2cca72a7232ca076ccd3045a175c2e28d3919de327c33a91f1054600dc01f85051b1a328c0768c8e994736046598ca3046e329a647cd39193e08b48f8803719a6323a64fccef19a608b464f8d89194e54e46b18cb29b1308b46698cef193e36246b18da09b1308b46698cef193e35c46b1c6690ec2545264fcd63193e328c1178ca699df34e4669822d19de4bec33487610d921a6490182a9193654646c452038cd21d3c3b086c90d321b3c25983d303660f240dc81b51b1a0bb490182d3018e002491c4cef845a175c1e085c50cea47c4151803729da00fc2828f650fd233bc38e4f658ec63d9297dd53d193536267e482311b1136363b092fb2a61046e01e811a9acf20649854d3999a6326c3b2822d036e17142e981b51ace19d48f882a30076002401f81ff05e634e4a768393074215b469e8d5519fa05ec2a68d17031227d269cc22d277e34e41208d489b033634a9d4d67845a54f49fd84b92a2e358e6b3823b046a358a6b3cd810462359aa9ecd31047e35226d0cda1047e359a6b8c2411ae154ee6d082391b01363612082351b1954e611e8241193d35c6659823b1ae1545e3b086992a2d54de0cd808eaa6b19d4156820099a754dc66992c31a69334e6698d39045a08bca9a553799a608b469c8d49047a54d2669c1ab19a554d6a9a8d309ea70adc7a98aa8aa6b00c48f85533897e1b3aa98c7610cd21c6a669ccd3045a025c004802d199212ec8c095371a89334e116808f045a2484a98805d2a660f4c1e495350ec21d3c16982ed0552334aa9bc0f119c554d66988d3504663522a99c22d23e154c6116952f8976025a9f0c67927c120f6332831910791b2e337876b04b21b2a433c86723f1543e33b950eaa5b45040f6552b891211b2a94c2650d9d4fee3b593faaa4f15943d75525805a0322076c2c701d9548e3458745092208cc8e0552186ba088aa8fc59f0b2a11e2a8ec61103b1546e32a82390d6903b60dc81b500c603b2677ccef0eca546c64d80592301546e6a2951981ea33229dbc5ef07de1f6a954d131085d33be3b28cd39a8a338c0788cc8998701ac9db4caf915210aa649c8871159323e6498c8f01de03c46574c8f991e03cc6694c939926330c07a8cee823706dc0d992a8800f001c08d55178cd21b2a962c6d72589545634c86c8aa1f12bca87542d8cd250b438d54dd80765372a89c6930e65544625784f72a1f159422f550d809611baa83c6732a0d542e34086b6aa1319cc257950789ee118aa82c1b70372)))) (q (q (ReplayFast.packedGroup 6 0x19420bbc42302ed51e6a3c95f129d55c0e898958aae0308548ba56ff87de5bfaaa5c3032ad10d4e20987bd06a65092113d4d302ca089caa5535f8cde080a15ec2bf26bd0ae615e83b50571578629395e09e2b08ec78a56ff909e44d48a8831722915bf618c9148adf70f9c2f481190381520eb3288552905562e208958aadf319143d5410b82160c22b7bc84f03814e5e01f9396adeb19ac3d55675801a00440474c7dad36201a605d6751fd91e661fe968308811e5660587bd18f918f63cc863d0f295bce7658e5b01de3c92b78c3df05194eb69d68342ac675ba4b1980caaddf1a7c39956ed87fa5a8c3f656eb87fa536c19f803b06795ba6007800901955b9e308841903ad5b961fe87a50bf61fb2ab2c4192ac95b8e016935aaa3b1064a8e56e18bf2142c2e7856cadbf534c163954aadb30fecb6c56ddad8e00c419d56db89064f32b6cc12b2d5a521ab6bc2dd07595b5632686c8ac4f10bc8989626ada708dc72a4c578dee315ab68c27b01764dcab67c40708555b36337866b06815b2e35187c8ad9344fc3fa5435a91210643089434ad8f0cecb558200ad8b19d438c52bd8fa64af2b61c6690d925b06325871882e705cc0b68014ad7f12e429955b78fa256da8e8c5f923a15af600580909c5738d471582331c515aee00480e6ad73002c0475683ad065042b5bc63b005a003c0635613ac265acaafbc60107f657dab5ac84f25915ace1ef8430a4831e9492056b190ba05140ca55c9ab1a0fec0d9860125b2236439095c92af95abe3c28111295d5ab6b5593f9067550663088419225e44aca0c56ab867619e419f56a9907603fab53c7b50b155a960348180ab1f0bf4ac7565f8c1e597ab51c33d0cea5762b50c0ab231d064642e814503215a7eae383d89c9b393407b569d805e04fab4dc5ff0e121fb2b4cd5f105215a5e206843082f701840bd569580b2023ab49d14f22915a461f887f908815a3e26a93ccad1b107c89b41778c2e05dc0f356478d421f12408c81101094b460579646844f089c1b74e51a5a20f62720ce4b1c8208f4728568b90a6221c147568981ea380ab43c84d082e44bc9ae5641ac8238b47eb82391fd95a160a48194ad070cd4a4f56818a6a40723f5c60f0fd5249628c84170e4e2492b3fd11301fd59de2f49676acfb180ca4f83350fd959ee301918705521fb2485c915121559e62f483e12cef04540e0567584663f5aa33c16928cd59ce08a94aeace3107c2205539aa72326ab37c69f0e6959b61e28440acd7003c11156078f6a0524b035669816206fab33c5c9017202a2b32c3ef2a89598e0748ee6acc30fbc8a8565f8a6e1faab02c4190c225814a44565d8b8655f2b2dc4871ce9596617e836aacaf078c0309136acab0fe409a80bf038d594e047863b005e071a4a4c94922565092b28c5c703c5593e0168090ac4703646ff5561ac463952702c3f92b520a8419895609c033804701823d1c0959366d68de504823302113c6a300c6089ab24c0592c92023ab25c6950f89592600580e2a63749e498d5647aa92444c07b56458c1e1064a1281572c0944b620a912cac87590c11d82351f81590e715822f1c515906b208237046a38d2b20cfdf048238aab1fc7ff088158f619383d8a65f0164997563b847a3f02b1cc06300ce3b9ab1bc05b030158d60339274ac6700340c0563180ba4132b17c05d0451564624186b6a25b1c9c9ae912d29112556ac88954ac5b0bd41a1562b8c1a5182b14c42522a556662fe9598ac4f18448eb5379901a4de2b12c0090445588e72482331d1d58860c0961f85fe041419d561d87c61f62b0dc7cb1ac158664538432837b4c9c0de56178bae1b82b0ac1330681560e1fc95830675584e64994acac23458caa2560f8072031aac9d59301f544560589114a2670364899560d878e0aba12dc70904b5582e1f09544ac13068c0f15607aada581689681d6a83355b4a0c81d6ac0716fc2e7850aac03357c6b09154ab6b137c843545d8b7a51722edc5db22994d7630895b49047208c07e416382c64d72affc0590125573e06295cea2cb459442f55fd891e426aafdc41503b157e60db82ff22a5576e07095daabef04d4a5b55f581b21054aca55f3a95a57c64438852abdf57a4a4355eda47600248ae55eb8ee6359aaf4d137013e56aaaf3c7a9067d464e8c986faabcb048c09a8014a2c7458c21855e3a26210c2af0c4550a0d49061fd9240abbf44c40ec55dd82ea078a974c64525d1576e06f80149147078c45181809acf359c7bf55d9867a0cfc01d82009097212c4574b7d8dde2df2aebc50b095e1422aeac2ff0029574e8a983010ca157461f685ef2b0e21543ed55cf8c02073aae6c84f2b0d572e6988342a85718041fd942b11b210d445987212b93048c00a4823904622baae3c4c7099209faae2c4352b7a0732ae1d04107b1570601b93a0ab7f00dc92755bd806a032aaddc1cd086a00d48ae55b9a2c610caadbc30107b156d606c81d8ab67055c0e955b18c9219143e455afab060d0aad6c91510d156ae0f1913700c2039aad4c3f906424ed2ad3c03908cd56960098180ab4714c480e55a180ba088aacfc4550a055676801918b1fa9566e19083d8ab3304e40e7559786420abaab8c5fd2ae109e613c93c6ab2b183c0ec559381a244da496c3e328ea24b44aa83b52b2322c4218558f8846) (ReplayFast.packedGroup 6 0x5ffe45788a523ed5ff608a96612ff74644aaf57f98c2a107c0f152098cce4822bf2c4bb25cd3b062d0852d0a963b0244bc89725712466bf28918afef016404857f584b25fc2bf9c2a127295fc615095c0a45b1a44916562f868e58babf7c68910193f5e7e18fd7046238b20f8c02b03e15276206860d293a5e62bf6d43f28c95fae3058623102a55b2bf4d67107e60bb261bc51d0a2e30dabf3d7bb25cd40f681e8e471cbe08bc729503dafce08ec11a903cafcf411c1189068afcb471422957e38c12553a904d20908a55f861f897b508812c063788b00abbb107caee47d787ba1bbc3eb57df829a104483357dd8ff61fa2bedc5f7039d56be1fc81f32b5d565e1fc83cd2b2d4afeb3092bf03ad5f66a1792bf2aa95c3617b970ca88b0bf41cb944490430f8c37794552d651d263a4882111e55f5e1fb87f904b55f5634b8478a78f1bfc9e347a18e1e1e843f6494fa8761e444a74f0f87ce0702700ce011e1d5f4e20b9550acf724ec3df5669880259eaad9c5ed2cd1445e11f91168e4306cc390554b882256caa9ac39d2a95539601395348a8f0f9ca724307860e151abe8c01d1f910aee11c82ba90e3015c43848c780c2231a8ecc06123b1358e2f08d62a8d301a4a34565d83660cc4b2e9044908f18244238620af7b1614bde57cf867a4ddc19d57cd87da1f62be5c013027d5f261f581c2af8f0eec1b74ab7a84a2adabcec66d2f395f1633b8466af87159419f574981b25d2242ac85528e95f062059554af7f019c92455fb81b257eabdec06908fd5eee0078009018d5ee63528650ab4f13fcad35777aeee15b2a1fd43f12c1553eaa78622af6f0f1489b57b5878a0eec19e57b38c12103480457b18026003406557af89be3ac2bd6c109027d5eae30187ecaf53130422b8650af4f103444d57a5814a0f62535c5e10bc629aa532c5170a3a299217fc00d05fe049cb63559987f65662986c5412619563e0da958eaf471c2cb7257a1a7be0a84283579fabca10d2bcec03908c95e6ea658a06af330f8cb4b57978cea1c7abcad3df0a0d5e4e7f59013048238cabc8d1c708be3f6c33b8340aae7180c8c3809f2ae54a3e338928f0e3d5e3e335866f06795e363368464acfb0ff4b3e578b8bc217746154c2d8f7a30b2bc4c3e107be28d2bc3c40d12a95e162f185df0bba29babc1c5e30bba2892bc0c3fd29b61fb2aa8c6092aa15dfe1a58b22aefb56dc3d4577b827e5b1abbcc6010a055dde8e38340aa072a7cabd8a06a61b0bfc986540f8cea503a149c6452a050756305829303a95dd620584309817302c7e14a818bc2178c2ee8a80ab6b56d484e577398362dc4abd8a60aee30f841f18a8aaedf40dc19e576d8ce6117aad3c6732b4d5dae1e283bb06855da617f8342ae972b24ba58a94aecf0f841ef83e3146d5d9677c8feb01e23aaaacdd59b2ec63ac40778e32aec703c40798df6aec3017c0188092ab373bfc74e80f51bfd419e305829303ad4116196959aa0772d94a658a4c9c87181c3104e41a07640d47218233047e390281ad03b048208dc7204e439c8608e481a503ba0764114117823b1c81411683382311cb940ee822903b046a3912bafc58703c55d761e683bf06855d6e3268548aeb301840319658aeaf17842ef8ad8983b17842ef8c1caeab0fec0d99753abaa0f62ba8c64d0c8a1ea24aac3e312aa5872ba7d13528e95d36305840b10b3188c42c81d8ae970dfc55e5749882a53da629c5e10bbe177462943b38c16102c1d955e7867e1de4b5595e6ae8f22943124c398a3a145c61c4823904610caad2c00f2b495a2e05b86f12d1655eaa3cc0b70de251e2a35d41128d651daba2c3f506ee1102ba1d39528fe498c2835741829e5ac4aaa573f82d2086c1b8573da4c6506c0e341478c06051ab9dc6790f553b468528ed101ea399a942c01f25095ce62fe81ccae6f01840be417b8cea0812071c0e302f55cd605f8129038d5ae602c96b901c95aee00596baae67002c00480e49e4f00c404740e3802600440714f15845e3f22700ce0104823c52787cf0f1e4e08fc7004f1f9e3e3c3c1198f26ae6308b417957298c0204a4b94554b82c2552ab97d13f28495cb60ab8352abbb185caee55cf87fe573aab7c5fd07fe02fcab7567f816259fcaa2572b81b2556a9aec41726b95256a4a8440832306440eb572981820722b93c2a905dd5c961ee8430ae470f8c3ed41ed8cca07b2b90c5430bb1483e350920eae3f216cb83c26d07ca204a3eec3e90fb94a663269298ac0f002c0098142aad31ce43534c57a93e538c0a14b9381a25c1a5c7c421042a106430895692c0e0db2187c41b07321102146c88310260c3c1464b7d96fa316c5c986f119092df65c786ed16f92e3e62b8b8eaa8f1004aa3571d870e56e4a17571b8b3a14cab7ec40107b14546b7e9150ac4f17e428596270a115c6633b87aeae2f19d438b5715a57e57d2b64c0130022039ab13c4550a65520e1f79482ac231064b134783881a5b222a3c5470f050c7ea6787c682bb1e1418f415987c25842002c15d000a0562b89d6fb10aa50eab88c387264e50bab87c90b0df523eeb7f88faae1b05441a9570586060dba41cd12f22565474a4480d12e090ee641c8432863b0c741dc570b9fd6406418a8fc8ae1314c4758570782921ed43919174ae0b1c8c16955f1819a03a474e54eb8d2e)) (q (ReplayFast.packedGroup 6 0x34ac493838d1b49369e3428049120e243c39d920510564ae423781511c3124de12b8ca904b2368c48080490fa617541eb85cb0b8619ec9078d9d234e24da67dd205266524dec0b869b1b4e172c2e187d30baa0f5c33d920f1b3a00fc12b8ca904b2368c480822d0fa21f3c67d8da9126e07ccb9d4cfb8d0a195ca9886b51b3e1d04a848da4926f49441e187cf07a253742b295e6920312542478d9b1b3a1a84c0b48f784ae000c6548d830092347412c8da3045a0f0c1e8928b10f21cec415890711ee24042418495091e366c6ce982524a25f0c9ef4901aa1636a4a6e8d0500364f5a47bc2590006368c6c1822d1a3a4a2c39d89070d0a095c65482e30546369447b848f1b3a24dca7f8da691ef19546c18d1d25161cec48387b50d0a592c35a8937071b1d046d341f580321954a7d400589be113a001c25904ae08b43e987d100061ed447b838d1b1e3494024834b0d1e4b2c0c6887710f2210c4158cfb1b66007c0428483302624f41859271120207d40028650920352a41028ddf0c8a4ffc4805271801200ec685935124e133ee11682591b1e4b2c43c882b10ee210c0c6834b0f6a605c0029251061624f246bc5650f51001612c822d05c60a8416a8cd700e6120c0778cf32ad203a403281d108f615bc002438d80060f441e5836b11ae0e346958cfb1a3636441a68741181933ee1c6868111ee08b4965873b120e53fc6958d4e871b1a0447b822d0e7e0b8c1c686390d66120c24b8495091e19544868cfb1b621db46de4cfba7be4944185893d031a33ea486cd8b1b0a361c69c8d90871b241c486890f0e76402c41592cb1a36011c1a6818d071a386418592511b09235e00188f707a20f2c1b5822d27ce0b8c46b8d930eb2366246bd3e728161a0402492cb22be1cec2418497092a123c48386b30ca6235c185893d031a34a43ad8d2291af1f4c3e888d724a2194434e8db6a7cf502c695953d0caa349c9f38d90aa7b1a0435989070e7654f4965981f1b2554f6a9e8049128954f668d834d1819502e340873f1a56502c6c88d1b1b261954c0f86b7120e4814944953cb03f123ca9ec9371b0d502e39f8d2b0d02012491a873b120e4f9c6948d272536123c49b8d209a571f4c3e78d2aa7cf012491a873b120e21e44158681031a24f418593e7128a0214039929b0ca6005c10282a3054233629f3c18d127a0c2c024923510f220ac70c8483091e235c49b8db727be60942b28d0f24e637b249bc7d32a79235e3da85cb0ba2162c6d793df0a96159c2b288d691ef096412b822d196a329464c8685126e4f9c6968cb90d3a32b447b857330594f9e116928b0e76241c029868504ae457c35984830cb2195c6558cbb25bf15949ef4d2d8fa61f3c39f8741196e34ae15196c4926f08b4945873b120e1a1412b87d30fa2605c65586590d661cfc3288675196e1d043998cb8800709641e883cb06d6095c11687d1000624dcb238cbc926f1f4449b96471b2d24de0248d2b0cfa1a846f08d2d1e1a063443c873b1056241c70c8dbb305e120c9ef85670aca24da70cc49527cd34ae02487d30fa2605c32886531c324b7c695930b1a594b7e3e892de9c331f4470c92df9a56378270cc7d1092a36ec695c5830f99000e12c83d107960dac12b822d0fa234acc0b80033052609cc0987cd302a15bc70c848f092a36ba70cc257305a32b2001ce190fa2000c3e28cbc8007502c00192dea8171f443e28d2c80070d240c6800311ea3c346e040038fa221dc43c88431056000c042856f003e1f346dd52df8fa2607a695c2571c3209641e883cb06d608b433e8d2b1b1e329468d8d871b2e123c34d8d932816209c90292df08dd502e0c6848f00e60214665801f00360a846c28d0329ba365432b92932816362a695c67d04ae386412c822d1a561a6c6f08cbd1a5a37242478f0d031a21e439d882b120e60be0398085263a337400d8df3054253746894d2b84ae386412c83d107960dac11686a7305e0d2464c8d251a561f1a67dc18f0ace33ea695cd21091e191433e87d10f9e15bc23788c3119222dc487931d1a561ea42b2854b1a3e1964963582f8cfa096412b822d042221dc43c8843105623243e3856f305e37046908cad24e20634683800309061254c158daeb05f095c116846f090660b42478d25302649c49ef85671a1560b62418257045a32d464c848724e232ac64b982b8ace4f7aa7fc65529fd60a665e8dc9091236eac13cca51b0e12246c2564b9b0634746ce88f71b5530263e8964a977715a43d449379a2649cc6f948d7b02a235c68d8d871a0636541a68573062e2eea46bc34b11ae34ac67d8d210cae0c5c3b989372571235e786887711ae30242b98dc724e6341a604c34b0f9e49c46048bbb0f7e1e2468858258cf6247ac11c58528296086c10848b092236bac10cdbf090e36c2c0fc7c51b2d607635085890f99606e6ce80571b05606632287c2b02f1f4c3e8867b0ca1605634186851b0d604e6e08db3091232d2c08c6590cae36e2beec3f72fb9603e02e82510125092602e80310492024ac06c62f27b5358e28a86ed1ac5602e32c848724a5071e1fa81c6b013121426a865f08da000422758078e861b4c14486faa6fb17e49be856c85d710fc17558058662498a99cc68526713f06715823f04723f0244dc7271135600e205860b201160061f686ef1ac5) (q (ReplayFast.packedGroup 6 0x172c2e185d507ae483c65e8cb10cfa196400183cb07a246ec23d8c9906ea15bc1a88d2d234e08dc654890119761dcc3df893b12961b4c3e68cb6a34f2c843b68cc0a2bf000cbb050599a4a124424a848300060f2c1e88679008632c46e9803100be025494193030356348c68490591b3e49cc6c540438cf219d43228659068a4e8c021806900d6017c64c8ca5196e32ec64a8685253632e436982b70c862ef465e46438ee60d44321887b90f6084a692c0031a56349465a84832ec134ae33780729a4b124c24180031b9a457c5de8de1237634948d391951b1e0d4494d927100ca11ec221800307aa17541e585c325fa34ac29785330a16165401b82a1249e59741d552fd8eda379294dc7d30d3a1d6c399527199e6363c1ea83cb1bba0b4c8fec2b71739469e5de83cb07a246c41ba515f890646ec6d1800307960f4469290591b1e0dac1a4823500062c8a82cd19529e649526f3c047031a38626d3c01f1d7d344e3e987d12f71343e48995810df1000e122800299c34f7c2b397c2998f1f445f3c6a30f85000e12a8002977b1f445de4be38fa2591a5e3c4871efd2ef635089d98b061f0a49ec659092a4b1a49bc6550cae37a46e98d391b8d24063e887cf1201249e8c1940292030cccb9d47b18fa21f0c3e2856f068e0e32001c00304b2352a0edc61103b50e3698a922c83eb161c3e140738fa61f44a7540039a76000c12b822d00e607d46528cab0d0a19643d88cad071a00040278c951202500c35984831a5a503465c49018d0a242445b858500d2095c240869d197234b448091bb1961240612b822d238247f464888ff899a23de01b82a122b90e3612b87b1195a1a1411687d1071a241c39d9235042232f41a3981c871b095c3d88cad00d21964342822d0b0a0e3465e89450d66120c696932119710e363e8838c8f6308b4c0584870b13015c8d341f580e608b40fa804b1ece34fa0fac0731a76000c11681f51b0a36bc024858925961cec48387b1092e46ec6d847cd8eca34aa3d8c68522be4a6c39f8d2b1b6916266d787d11b7621c42c486a1123a194c3e68483270d07d669d8003045a196424a81f50f6223dc45b89090d6e500cc0a80eb1b2d23de11680031a7607d43d884950cb223fc415890f280623da47fc22d000634ec0fa87b1092a240447f89271b2a3dfc6814927892a19643e8804926b238641a3818f303a341a480c659092a08b40018d3b03ea1ec408288f700924d6470c8347030e350c2c296a491ef1f446c388f71b2d1ec624a865907960f443da868106da1adc4848907116e1cec9658d871b2a01a47bf8d030b0a07de082819d030107d624a8659003e08b43e987d10f9e19e448086810d6e2424483890f116e1cec41592c7089e4b2c2a584cd0f6207dc0f983390e3e340c6c8818f03ea0214665804522ba339a480c679092a19643e985d50fa20f5c2e585c30f9e2404328920f0cfa1adc484890f116e20ac96388ff0a960ce43d84901892a19643e887cf1b0e500c48488b7258e152c3d448ff9b2e344c024818f1c3121c63e985d507ae172c2e18dbb241e36ba149c6590caa36f46da87631a5501ce14988ff091e012c33d822d0fa21f3c039887111ae3652438d8170cfa416498e407391fe0a4cc0b867b1a76000c3e887cf12021a6c2c388d7302e19f411683c307a221c49d6925105c60a8c1508927127a24dc0c3818f00e603d46634937891e012c0428937104d24f600c801b198d249e6f693ed1a1d01ce247893f124e4c74483890f118e20ac6708cc5031e01ca493cdd31a2237a4257818f0e822762438c48f302e19f433d803f020a06742b3846727be12bc4938dd11ba624fc32b8cf100c221c2493c48f126e241c98e8ded0e8a03d4a8d8cdb09fe37a2480c29311fe123c23498170cfa1aa469d822d0d4e24044938df3263a241c49bd205245d249e33d87d10f9e235a480c48f009625148af86550cae1cfc69587391bd20b5492894dd061634340c7893c91ff0a4c33d82571a76000c3e887cf194a235c02b981704ae08b41e183d11976195c47f93df0a96159c64b93ad062e494417182e112024bf465e49018f9e1ed434d8587197234b45f38bc7293a2f8a47fc057090612bc4a28cb1197a54c434d8cb88527605c33d82571a761f4c2ea83d70b960f2c2e183d105263294656920f0d3a0db465e8cb9069634b412b83c307a2609424e8c9727be159465d93ad062e49441718bbc8527605c3e788ff1202370c1518d2b05261d9427f8dbf01ea3342480c8ff1a76172c33d85c30fa617541eb920f07860f44c12849d27be15949d6925105463644493902691ff000c47f8069120123fe32a822d1a7623fcc0b867d0006361c02489111b9224dc483873b04220d1c2c387c6926f605c33e86551222372434d94ff1b89244648892ca91ff605c39f8d2b126e361c6e180490caa1d046e2869b1b92251424193df0ace159468388ff1b8d24dec0b867b0fa617541eb85cb0b86483c34e89371bde1d048134937b02e1a7449b8de71b261954024894509064f7cc1285651a1e23fc6f6493788861d043a2890d1b9e126c9ef98250aca249e68688ff1bd124062c2849d08f523de2c4838d8d421f0a001c257045a1f441e583d106d609640018ca91b06368c68e868511ee36ac48089371b360e346d396471b390e363e8932d0e7e) (ReplayFast.packedGroup 6 0x4de47cd8bc6a6f334bc65553219a5e325a68dd8110d064a5268ac6ad0d561f4468f92fd26421a0c9bc87c30f8a15bc2c3835f1a2a36146818d1b1efe01549bf53799a3e1a8c6cc86ab0d5a347c97e93211a2b240468f80570d564ccc68a88c2a6a321cc68ac8b71a294c866d98d0b262b3dfc45a9205262a1a8c9178d8ea62b1f443e187c50ade0d7c9168d8ea5fb1ab435580030fa234e419881a92836194c322867507561f0c1af856f2a5e4bf46d98cb51bb6363c00f922d118622dc150844f09be335a97eccc11b3208e43d852cbacea050a945c6ab0d6149c67cd8f7ea4331ee44a551fd8d5a352a0cfc19f0eda35828d3c4bb0491067e68f819ea0971f3c3ff4f9d99ea36d402886591f393d4e3e996ee9b5b12ec9584d258cb219546924c41806212ec941419f98821ab46f28df11b7a1f346f59179033d34be25d8d238356025a0cfc6590d56000c691939319be137c6c088b5116e4814484928924a634bc7a9819f2c6a36620cfc237047236b40cf8cc09ea71f4c3e88031244a33046f6c2391b31348e0018017004a0804622c2a119bd31066918d1f18821d043e68dea98831ab462086451a46347c35580031bda24046228b51097659326f6c68d0d5a1aac0019811188a2d4435884bb1212593445b8d391a2b37d46de8bc71a2934e601d93d09a4f1dcc4064d238d5a349a620c93b0d5a19d46208d230e82349e68f8de49a47347c6f54d0d834e025a620c6ad0cf219d4329868d0d560f0c2e18c411bb636d46f486b11212241c45b9205178e4a2497b8d0d1a4e33d401d819d020a018400a809f19b20094228854b039a033a620c6d30d5a19e4329868d0d56310468f87cf188a32242c78c791bca37d43c393789a3f1f3ca9d4c418cf2194c35686ab0f9e3104a9d8de498831b4c34686b1120e481440687730f6e3104a8684bb197524ee3e987d10ca11ab625c86ac920708d496546ad8ed6348c29746ab8d5a120c49d91c70d56240c68f80031a5b1dac9df4d1f9a3e12342448db09a3f32c42428caa8d571ab4241893b238e1aac4818cad1b5e124c6df8d1f1b9524ee4818483000634b49ca86cf054224ea696cd231205347e31a8d1e8eab1a4c3aa4d239a42000c2ea85c30f9a5fc42854d1f8f9e347a690c0030baa170c2828d310a05347e3b387fe9277000c2ea85c312764e54282875f0a1524ee2ea85c30e1a1dac28449039a961aac3568d43091e327244bd2191962123c6df46ad8d56120c001803112761ab49af88971b82025c02e805b1a4237b46c3489780061ab49cb803126be24ec02d805d112e121c6a5489789060f2c1e88db31b0a347c9588d391b351ab61e5893b00b2172c02d81e700ba1aac241800307aa0f442e888971a5a37bc356866f17ae240c1ba858b05a6412c2428cf11b16348c7a98dd0a0970f541e582d30b96079c6c28ceb1a3e3d4c6db4def991e471a356d8210d5934b644b86ab1a5a19bc33d98211b8134b6355893b00b233b444b8dbf0062000c10082a101e2334244bc4830006025c35588971bde34b46e04def9276016c3558d2100ba361c0018ded87960f4469c81ab1b3934e61bb823706920dac58f48979276061c185805b00ba34e42438def06ee412c44b83c307a237b468f504b87860f446c28ded834e37b244bc349046e225a6f7c3c307a206ac0d38d9b1bdb4a3419f4d399a9634b62418003279124ee01884830006024a48bcdc10d5b36cc2428dcc8d57120c00186ad2ec21aaa356c93b1a56120c00186ad1b66471c9ef8ca7191e376c48b865d0aca377a647c0030baa170c65397f30a11245e3568d2b127636cc33d8483302e1a746ee8d391bb61b4c00185cb0b861f4c2ea83d7241e37849ef854b0cfa4e5c18585651bbe1dcc486c797101a24ba356c93b0906125c35688710d5e090411c890d23623612486c46900061f4c2ea83d70b96170c01f93950cf64e5cc0b91c727be0a04689920f06161a74266854b121a360c6cb8d9327c24b846ca89170ee6323a694c06b29f921c623480030fa617541eb85cb0b8621c49ca867b272e605c8e393df0502344c907830b0cfa1a74266854b1a5a412c6e88def0aca37b43b98797125e1cec94591bb1a51412ec0b867d00061f3c82586b329fe1cfc6538dcf2a7637aa825d1c7099a000c9ca82811212241c489873b2096457e36987410df5412e001904b20b3329c6e7504b8b96170c3e985d507ae19ec9078d39204e4a2c8dd8d269a5b24346c986d30e825c3ca7f4871800636c44388db920b236148ca806b24aa0d1c9a5856f0b0636dc6dd867f1a5a1dcc82550598d0a012494d8db71a5a241c39d8211068e46ec5f18d1f06a236ea696d4ff1a4921c623480030fa617541eb85cb0796170c1e886791202344c907887106da366cbbf8d848d5b24ec23484830caa1ab46d88d258f9a36d2356d3df0aca24da355c93b1a56120c0018cb519564e548e38d250d5a19543558cb70e1a2d42692c93b195619ecc0b869d1972172c2e187d30baa0f5c9078cbd09064f7c2a598170cfa000c9cb830b0aca32ec3b98797125e20343698ca7196d24ee3e983d50baa1f441eb85cb0796170c1e88d25092a4164689920f0ca21a7449d806900ca017c64c837505a632546528cbd19720d448fe493b9a4a125482c8d13090612448af8ca50fa21f4c328869d1972))))) (q (q (q (ReplayFast.packedGroup 6 0x170c33c8d13241e194433e869d1ba21d044808dd51b1619641e583d11b3e0db411b834b12222c6c2558cb08a77067c6df8d2b1b9a3484355853b19aa1c7c31e8dce8e5b090411b8cb10d76362a38fc7d30f9e5e5a31ecdb10f9e137c62f8db10cb2001445b890926a6374426f8dd916fe1bbc3ac8c5c8a77067c6df8d2b1b9a36c469086ab000634c401b92631b9e080418586791ba614ec1988d090a9a3dfc38f88bb126618f437686ef16fd14ee0cf8dbf1a5637340018037040219e46e986451a62373c6d886591a421aac3e7853b16aa1f4439689d91ba91cb6a8587730d02241c373c72d15ee1b9c406472d8dd2203238fc6591efe359c45b863f1f9d14ee00180370402498c1e183d11b3e5aac1208cb118862f1a235d19300090a4e1508cd4833f0a4c0cf8d4685271f4c23582930d261d5c399429388d60a4c38f84d509ae14ec39f819f1a421aac00182d11bb633649c988f70cf233d468d8daa8a77067c69080030a7633648bc93928e3f11ac149819f1a421c7c396853b1236376a662c2cf0e71246e7a98d8f0cbe1aac0019179245e4e4c4618cd7116e0012396c19f0e3e3484625846b0e3e3d4c0cf8d210a7634bc3e787471b2237ac11b8cd31b491c7e23587590e3e1cfc23582931a5e067c69086ab0fa61cb46f2891b198a23dc6658239046e32446f08ccc998b000c1ea83cb19ce331411b82a119d2498cb2e80cc92371964341873da52a36aa38fc73f08d61d646f282930d561c7a396c2c90d3e1cf238fc68320a911ae6a9819f0526348438f846b1a1614ec6ed87451896067c690829308d21c7c23586ab1a1614ec6ed87451876130400185c309ae336401b82a1178e07f48a680cc8a771f4c3e7971688d7067c69082d10e7e067c690829308d21c7c35580030f9e1dbc29d8645272611ac6ed8cd909ae4bd461a88b90982233c01885230402186c37dc2e5100511ae149819f1a4211a435580030cbe135461a84c1006211ac10088c30502244c970453b8e7e1a24149819f1a4211a435580030fa61f443e78d9b0cbe13543698c35189e130432886791b6e11ac4618913116e1bec227844b050200a46878d1119b65ba40d38f2688d71b4c32f8689301211b423588b500aa183448d880d0e5a1edc29d84172a9936de36984d50cbe1a2400288b51172481448d880d119e11ac39687b70a46105c2f095509b370a4c0cf8d2108d21aac6ed8d9b19b2135c97a8c35116a13049028dab245e33d49ab8d909b371cfc344819f1a421aac01b82a122ba3e7238fc7d30fa219bc328866f0d56000c3e987d10f9e1a6438f87171a16364491788c3116e4e4c66c802509ae1134227854b0cc61ea46f44d0b89aa1d0c625471f8d561af461e4293833e34843e987cf052636cc337871f1b6a1c5c3ae8dbc8e3f0a4c6d9819f1b621f4c38f873f0e86544c6db471f852636cc337819f1b62348435580030fa61f4468584db0e3d342e6258d0b18691c7e9c98cce8527067c6d88d210d561a0c1498ceb1b56232448782d11ed236d2168c7d30f9e1c7a149cd2f0006172c1498d9b048208dc6558d8500b20b1c79395a1228e03a2149c6830d5234bc0cf84690d56000c6f08cab0982012c11c93331b0a232416882c7121e36dc5d1872705261ac26f0c031035624826efc73d1b6d36ae02893328e3f19d4151871e9b53481439d92b90f7a48b26d1c6930ca1360e0258daa9a3b3afc8c18d1c9a5f000c5a24d25966a16645a64d1d8d061d1c9964d0b8d7a1942621c12b019900160128004978f0a840c146ad9a42000c59f450b9a6e08dc69d419fa3fa142c355819f097634543568cc10d064c7448392051b0636f2356cd15033e12ec5e386ad2c99310648392051b051fc63e7876d0ffd067e8fe819f0a1e1aac3e78d610c6a310c62386830bc2182430e88ed11de44ac89a87f30fe20ec420b87db0e821b4c9a9890712361cb2285cbc7033e1ab435580030fa20f2c3e783d11a3a36cc6d18ddf1bc219e49f88d0b0f5200a42a587cd1bb6197c22888b5240a142c6928d8f046a48b465a856f1881349633c87d10fa636a2285cd1d0d5a377c33c87cd1bb6000c6d985d50b864e4c66b850b09be2cfa68ecd251a3a242448388b71a5e355a6c1c6832a5534be902819f0d5619e46978d831b7536b6025801b1b57063c0424d83a40a1f4c3e886510d4648bc6c24d2f80064fc433c86830d561f443e787a90a96114449e8001005211bc64b856f09763b042cd952e9a3b1a0c5e386ab1a5e1adc00193f10cf21a0c5e3819f0d561f443e78dad1b56366c68280290f52152c22888b5240a360c8298cc71a3a15bc02a846e9b071a0c23486ab00060f2c1e8981b1b0611bc11c856f195231063e38c4106d536b612082371a6e19e43e987d1234e32f46d4c6a30ca134be3558da90d6e090411b8cbb234e36525e3c19f0d5a1aac0018901178e377c6f9868330224c846ca8dad120e34bc35a873f1a3e37d2697c2391a5e32ea6d6d3211b2a015c341873b240a11bc2b787c7068e4ae411c8dad19752f1e0cf8bc71ab934563b68d1e978f1ab43558d15178e49c497e8d0aa4e34c546d94bc7a6421cfc48086ab0d0660445e38d8525fa49c468152fd8eda4bf2990c7d10d460d7c3e24bc78e7e1db448098110d061aac00192fd1a3648b42b787c7068e4d4495c82392642) (ReplayFast.packedGroup 6 0x67c0018043272e0ccc6e98469302e0f5c3518dd50cae1dcc185890912621e5c2a5844a85a3010c1eb87d30fa219ec9128d151be21aac0018043272e0ccc01f9509095e34548e384cd08d24e5414082d088d3010cc0b83d70d32352a1ebc46b0006010c9cb83330a76352c31e84af1a2a0f5c6918cc087af000c0219397066611ac29d8d4b0c7a3454257819f302e110c1eb86a708d224dc6f6887087af000c0219397066611ac29d8d4b0c7a34546538deb0006010c9cb833308d614ec6a5863d1a2a3664024853b1a9619543918003008612bc9ef939707ae0f2c9ca8e050d561f3c11c8b37143e17bc69293590826211a31ec0030086067c9cb830b0d56374c6c58def191e375432b8773096a12749f48cb11b7e152c11c87971b5224ba29dc04309664fec6f7446b8086605c34a8d4b0006010c65398170d36097468a8df1008612bc8e38003272e0ccc9ca82810d561334168cdf51bd6195c29d425d8006010c0cf93950f9e37bc64793e90b3209743ff8dd8833f010c287819f096a37ba0fdc3ef22c24eda0cfc19f0086000cbf98ca7196e03d466c419f8086143c6f7819f096a32720cfc50f0086605c00187cf033e12cc0fd869f05a25fcc64793e90b321ffc31e846b1bda379231ec7471bc911ae59e84db19bd0b46021819f0a1e0b442cc844b991e4fa2168c04300064e5412ec2e52c3507ee021819f09661b8c2878003272a1f3cbf98c8f27d2166412e81fb0df61dba12ec7470e8637720fdc7cf0ffe337c26d8c4a833f143c6f780438006010c2878d21033e1f3412e81fb19861a9403582c7236212042cb82d101e633aa168c4d5167201f44ef41fb83f61f34695819f0086143c69080f301ea33cc47b8cd683f709740cf80430a1e348435580030fa61d1c32a81fb1b0a08e4a8d871f120e0ac439d82d109b6333c9c988f70c8a33ac9ec8dde85a3010c28786ac83f7010c12e87470f9a067c3558da7116e2424a8d8f690d022ef46cb419f83f6067c6958cad04be0a046d7866f0086143c69086ab00061f4c16893931b86334432f84d5000a22e448a844b0e7e1d0c31e444b8fa61f449708da31b8907ee0cf8d4303f60976021850f1a420b446a741fb83f6000c255976083f707ec021850f1a421aac00187d30fa232d465c8cab0caa1d1c34e84d50ca219e465d846b192209747b48909120e22dc49889391efe112c64b8d0f0c821cb465282a124c60c2c1988793195208dc373472d8d3a46540358347090215bc2c187bf1979097612e8cb488d71d1c32a92f5116e2424358825d8d0a3294035927483f707ec0218cab09aa143c6908c4c83f707ec12e803100060804150803100060804140865500861aac2358ccf09b614ee9a9890b22bd11ae018800304020a0433f865500861aac26a915f122624247b4425d8062010c3a186d30d56000c6d9865f09aa07ec1009393050211ac66b41fb80be19149aa4043833e07ec021825d0a7637043968cb48a77000c3378d2b195a12f43aa87331b89097602181fb0a76067c3558003117636bc6e0865f0cde244412e89011a0e371c7bf88b51236372c3b386c8923719f434986951b8a37243698d269223067c00183cb07a2367448886950d3237246c3836d046a5dfa488c66f127522ee02188ba91ff1f3c3b68cd2917734ac6a5473580b654da021c04303f61cd40cf8dc50eb6347c6e54735808607ec94d8d528e3f08e40249338808707ec38f87cd0e6a19fc29d87410caa1aac00187cf008622ec45b84a31a76090459b8b330eda21c400f80051b021bdc6228af4917719fc3a086550d563f3a021c53b0caa1aac7e78cab0a7619543558003116e0014648804327251c7e3e687350cfe14ec3a086550d56000c45d8909120e22dc39d89010e3e23fc6558cbb000a3dfc6488911192d23fe48088b70a761954355800311fe4f646c28d95000a3dfc6658d0312230a84c0248ff8a761c8c45b88ff120219fc32a86ab1236249c11c80490a1a08441a38910924f3614673800500ca48fc66548ff8caa1aac1ea83cb05620b4c2868d85000a007c66588ff1b01246e32a8d9512360ac4286491b9b7233dc0028065247e336a488c2b10cfe1b4c5f188b70caa24443b9894a922336ec67c800500ca48fc66e48bb8a76195494547cd833e350a39ac19f0e5a12ec399c0310e461aac00183d507960924aff8d8719da0b4c15b8ba28e5b000c149471f8d4a01ac8f940438946010a31ed5131b8914ee3e68d4e8527129cbb041fb9a4207ec1688dce83f714ec6d8819f1b7e34ac6e686590d5624440fd8d9f033e36fc6958dcd0a7636c432c86ab0fa61a7439682930e7e1cd415082c919aa362c4938004852714ec0cf8dbf1a5637340fd8d9f0e5a36c432c86ab052618e20fdc19f1b7e34ac6e6863d1ba636c4355800303f6362c8ca806b06be375438f92751ba11c7e34087730cb21b4c894935283f7067c6df863d1ba614ec6d8871f03f622ec39949119ba20a4c9a948bb9a56373432c86ab000622ec149c909116e001414948bba80608e4658805f24191cce38f8d2b1b9a1a1432c86ab1a123dfc45b89090d624d4c39f91791ba11c7e6958dcd0d0a196435580030fa617543e883d70b96170c9078d390ca23754684869d0ee63dfc8938dd08c7b067c6df8d2b1b9a36c435580030fa617543e883d70b96)) (q (ReplayFast.packedGroup 6 0x48b46b78369803a07bc6c48084841b1a143e7820d0d6909c6599873d09b200041a78d371be60da4599873d1a6e1a148e1827112950da639e8b3300020d3c3dc82b284e3358439e875909b22ccc000834f1a6e1a1400186b7120e1cec286872904e237446bb8c8d003a07bc43780f307ca0aea1a7c003047208fc6b242b380022ccc26c8d610e7a1d6400187cf056635dc6c9843f0d0a0124108873b1002241c39f853a8567000459984d91ac2000c3e7867f069e012410882b30e763f24483843f0e8a546c40087631ae90d3e39e8d36856719fc108873b120e1f3c29d820d8e7e334a000cbbd166613646b0873d0eb20ddc0018cb1194a32e46508c8b087e1a143a2865b046614eca988909120e32b445b91c30e762cfc64a87d30156027c1b4800100a607bc4378c9907ca0a0448e8cbd069e0834159842d05620bbc3b18cb72d1e476401c8caa885b2fac3f78729085a252c453877511390d3e1f2834f05ee486436a86d311010da60018ca104661a1429d890923861f4c032865b06d24ce23e9c00319421f4c2ea85c30f9e3244011924510de32dc14087631bbe1c625decb3309b21cf400182611a6e34cc1198b30967f0adc027933896673b046a544d99d82352c39e8ec11ac210fc26c8d8b1b0e125c2488bbd194a361446b8d6c89b3358421f87590006172c1e587cf0d0a13647e48dd10cb608cc400873f0ec61acc6e78909120e470c39d924519aa4ac444b8cb127b2012400e850d19e208440f782b100ca48ec1a3830b2c120ea226ccec109b22ef49588dc089b3358421f8491092e122c26c8dbb197a372446b8c1089b3358421f87cf10021d8c248849706ee000c2ea85c3186a1e1446b85031b6a32ac6b5826104662cbc5aa8b3f081a136459948d78fa21f3c33b88d6986b3584760873d087e1f3c40087630eb22de46b68c35197535b61e583d104c206ac60883ad1e22245a61ac7730d0a000c65c8ca1196e08cc369912929fd304600183c307a2098402f81ab24f648a23acc43f0eb237725bcc0030cb6195c6bc473d8e7a1cfc7898d608e7b3b046a58d611d8246c4125843f1b9a0ddc0018c11186a1a0c5bc9323166235b46508c950cb61cf26b6c003047e34ca61ac0030baa172c2e185d1195a35b411f8b3098235b8c5bccd6100060f542ea83c30b861f3c61f8c3b18221d8c99f8b79081a14245ba842d186a5d3c4544dcd9b9a46c448bd821122d37368d88dc10066603a6e0c8971b9a32d42468dc09e2710fc6ee4d879b1e361c2458d8a9e234cdc1ba4ec19d823582633cba70e4e319a760c26325dd39a634a87c283eb1f441e583d106da0dac34a81f49777000c3e883c30f9e0f443358bbb2de938161a58bbe9beb00bc02d819b012137ce484940284a700bc1294df1834a025a6f7c40b07c2178c8b181c29bdb0e1c66f41bf822a06fa6f5d1cd22624d726f4c521201137861e683bf0675377e38e86730a0937763e78800851f07ac1474dd99f0638b40c48f549bab396472e848b1cb51a8e4cd8b17070e2cba33cc6a30cf1374e00692769b8f0e5c9d24dc587ba518a6e1c42302ca0e5c9e248d391ba234a6dfc40d0c1236e62f08ce09b6f23a4bd188069b67178cab184e70e6536c629086249b5f3e544774da987ba0e1c2174da587c649826d1c6090a3650fca30473387c21cca6cfc23b250936762e185cb0c6d366eb0496709b331064a6195549a57106c6954d978726477a6cac60928c1364620b889a9b073f8c81582b71e11359e304892e9a5f0facb3b4d2b87264f12693c4192aa93496ab08231047e420a50cca191fa9348678883d89a3f5ad44774d1b8c124eea689c8e50895344630494ca9a1720743ed49138916125c734471792261c5a684c42303c52eee5dd833a9a0f135c26a8eb49a0704547504cf788165aca67ad41119e715a4a4f4ced881210c2675cff92f5e40523a4c7490c4921ee43d88ca99d30faca3c4ce788160f842184ce187c616c266fd7c1226253c266ec14f1f25336e2f183e13005336617e96c6986f148461b4cd7904a5f02668c4e7085d333e2f1894c999b1c24a3b4ccb87261102647c4152e55312e89795fa988b17ec621c7f90e1652425e3c7f911d12e8e20181ce96370fc458d4b3d86a2425a19fc3fd067d2cde2448e3496670f8ca2c4b1b85fa0e4c19f4b1385fa0e4c20d836a95eb0d0c0d4833c943f08fc9cf4a199c7e08c47f249d9ac863f5a49bc8ef226a50ea499c517201124be28b8622924f1824a32491ba30254e2489d1210e31244620f93f2921716f421a49018d164b921c8c07f072122ee43589330f2521c6015920890ab45049e5482f892a596a3e6c8552af51e5e21281e28eab0fc417e8393288d037641780dc8e671034217472d89b63ff238dc54d08a51bee25e93c88dcf4bd42488f9a8d5b0d649a146ab8c8a192c38d46a3822e044c51246799626286408a898a8c83017493d446b808e11aa31ec73b240a3c4c108453b8cb61ad2235c01d031a08ec042401b803608d448192231b0511a63d2944488970fb437785e10fb50c7ea1c831e87af19c43ef924c800b197c00242d1952a1abc576425d890a4fd4b47419f8bea5f72021c2411689000e0018043272e0f0c1e8819f04ba12bc670419f833e010c001867b0d561f4c3e883d7244a11a41688dd108964d4c82c444b85a2) (q (ReplayFast.packedGroup 6 0xddc81a5117880645ac38a80c52b9e4fc4abf5115825a573a889c5211685425e5978cf715fd41662f08b5499a3334431050558f9e5bf2829c7411971413689082eea0730bdcb96500ba2d23f8a66dc3e10816182c66d843101e2577a6a8c609298934d62f1911899c734d467182b71aa13f5e1f395449f9f1524a104fc3a22a582a7e0c55924413e7621083749f2b18349dd4f6985a60bba7a9cff9105e404a44dc52111353d360d183ac9e271d941574d69872a35a2652c23319493c4630591d69d831784b0e442fad2610ba715c3e1264e59e2702d12b1be718243fa4ba38c062e8a6efc5e12f99374630595fa9b9f15649694dcd8a4e567a6e4c62123225f226e0c7f50e86188a6ddc4912761364e1e184349b173f047158fdf04623f2a1a9c14906a5362642791352dfe45447e14d87881a50ec8a78da8995f204c6574d8587ce5c426bdc8a70b5a4cf26bcc807232d339667284329aef03bc71f4d6f9072229a6b6c14f1dcd35ae1dd836a9ad308548ef4d658a422e0a6a9c52113d9353e4f6851513bd351e6a38e1f1f52063c7a64d479a8e383c0c68f6a9a8f062c0c48e5a9a77148456e40c9801e00240644d21883e1854b2b97f92af206d43e783f7290a1fec22082991a4134de95481d69a6713842dc85509a3b1094952427d84fa4f1a68ac51d0c49342e0a790669a0b109464a4d0187ea17dca0b8cd3086933c689b96572ae133be303891699cb139c3104cd5ac6e003493e4cd3aff22f2cabc4cb987c651542184cad8806180c09b94b6903b18242ee881d28753046a578c112aa932ae995855290970664425842e916718544594ca987ba17bcb884c958c2a4a9489c81e299235ac40eb4c8d87fa1fa2645c40d2aa130d60a7965e9823237442e435d86ba5682604c01d04620124a96821092731a543c086508f7f4f2c3b9886512721efa5f1c6830cb2121c3584bd18cb2012411c94071c312f2e04f803522712f0689b83bb03992ef602c92f297774e54a07850696f30d049ca96e096bf56e49644b338bea18542018435282e538c95281e3013e44e2586c0270d6a46ac484811726e11f4e0c487d293b7019423d4945a0363c240798e3c923b03dc88981c2922f177431048d7acc2555caa4489788b20304282478b8cc64bec0f7878b0de91a7e34f82c90d5a0892435c0392b4e119c33b87ec8db31b6405184ca8f97124cb4747b98d0a012432d823b003a1ee410887cb010a0df49d394028f97196c95647b98d0a196c11d93308f630aa48ae473d88fa192c265469ba38e132427484f127be4e5c39e9337261a1a6c8ea473da7be471c26484e909e24e5c39e9823261a4754032959a8e7b401475780f51c611a6e02f8059200a3abc0788efc8a1706742c2849d07ab159c2d34391848a4e62149c25705250dce0d184af2a1e4bfc27a84e90b010da6a2d850908c10c4e2b391dc80030c4c1b483910002358400183c307960f4468a8d371a6634ec4358d47092e124464e8d3f251a0dcc19e873d06da38146ae431386d20e4435480011ac2000c18983d504d2142c3e787ff05ce1f2a285c50b000618d46a38d371a6634ec672865b009e25146ae83731a8654c43d8869b1aa50c4e000839106d2142c354800306264ca23d5c5e10c12342a189c05900de0344000839106d2142c00183c30b861f3c1e892f306761eac69b8d331a7610d467f868523f20c4c8e18bd1148a2f0448485ef263a5e1a3d5c00307a20f0c19d85c30f9e34cc69d843519fe0c4c5e88b0d148a0b849688b5e87ab00041c887b906d30f5400083cb07a2245c000891d112e35841c887ab00060f441e1833b06d22f2a3d5c00307a20f0c19d91b10d521f443e78d150f56235c4ed491d912e3584000839123621aa400187d107861f3c1e8894f123a0cf49bb8d150ad21ea44edc67124ce000c6a18d33193a34fc6a38d4f003a34724a7c05d049a4c0a48ec0010722225c48e87cf283a46c4354800324ce350c6998d3f0e7a4e7a48ed1b10ace24748ee81051a3234ec64e818d13b5247600181871a8634cc88b8c9c912f0f546b08001072246c448e8d15112d24761e583d1122f01741268fe10fdd0f566b0800107aa0e42435cd430916351a1ead1b10d520f542ea83d10ba20b241638d1510d6017412696e32606253c054891d122d21ae44b86a900061f3c64e8d431aa634cc933804b0cb64a4c5988d470c6a21aa4a7c00307860f4402e824d26060cec5e58d3b1a660c4c67f491da66e00cc81c48ff8bce253a440c03308c121ae16d82dd10091fbe826836f04451f4e00e804701091ee62858b348eeb0de4b67475985aa024a1c8cd611a961da4a9483908e7b34ec18a8d568dab57fc06a43919a96358400083910006328465483c307a24bbc5dd824f067a32ec65281f5062a30247028cbc8723352c6b0876900024bbc1168ddd177610a46ab84d900060f441e18bbb067a34ec00e8315279621ac5e7900b072113660018d3280e719b4039442d870258421b4c00306d235a46bc83171a010da690b831506323412159c6690eba1c62138cabb0dde2afa000cd6111fe0002106c2c72a4100066b080031666000432d865516f233bc6ba40018002358439e84d916660d3c1598d3700920d1c0018271041a2424483890f23864814415843f085a0da46bd442d8092000c5f187c70ade) (ReplayFast.packedGroup 6 0x4f7c7f18565205e49cc106d8231f21077624e80211fe60aec8118f61004e08f40ee8e3d00664a34817927d1f2249cc0c58fe311321a94126962e83bb07740108ff30576408c1068fe309361ee2106c49d236107760108ff30576408c7b08d5b0d061a1433f900f1fc640ac24e839127c6495435d82c91fa63e442b78e3d234647e4023818902060d1c8df40218576408c010803f8d0649ec80740219ab600847f1824b041a38f40ee8fd3007e19ec123939300c64a5475d41dd80423f8c125820d1c7a0aec811865b047e077475d869b24ea40ac1b9853b093a12bc807901b00964a4a1b9c2bb2046092c1068e3d047e3d841b984971082406c8e184f929ca543c817453b80423f8c125820d1c7a1a6c93a902b0576408c11f81dd1d764b5481386d30e82196c7b080270a7624248e1894b29ca07bc3b8902f061619dca93469b8576408c11f8f6100c601ac0338f09201e3e4424780f30fa6406c41484af23864aac38f420d806612d40d593b283bb00847f1824b1ec20774817928d1c7a1a6c8af87d301de3e44784963904191a6e15d90231ec20dcc24b88412036470c34d41dd80423f8c12582bb20463d84a728865107e07741b9928b1c790dce241824b091e403c98b919524aa53d47c841dd9ec253948e18909057649a481140218576408c7b080211fa608cc0ee8e3d009224d4005800900723aec1b9902f29ca219439d820f01de0ac40738f0886e724d401c8ebb00423f4c15d9023046621a40ee8e3d1ec2356c6ae915f01ea1f4c80d83731f21457e2b282bb2046196c7b08027105220ac8e1890f10de491435a8281204e1cfc9489032926b00847e9886903ba38f48af8ebb126a40bc33b856508ca4a6e25791ca926b0aec81182330cb624d47b0515f80423f4c15d9023046621a40ee8e3d0cb63d848af902f126b24d4a72515f8576408c33b856508ce13e480d8d71850e4782434c0211fa6126c39bce3d04c24a2a24dc4830576408c11982070092123c24b900f2036126c0058009007253f475d869b10ca1cec10782b101ce360a34dcf6129ca49148179511204d126e6ad8d5d1ae2409c24d828105123aec9b084f90c8a4fbcb748ef70ac24f6c23f449b9ae2409c15d902304663d8401382071ab63574437886510d21cec48a820f05621a6c8158d8322be126c266864508c51a6e3ad869d0e6e11e4323857f2419008615d90231ab6357433d825527263aec010848327be15849458e3d091e403c34d93db13b64a560778f08a517120c691528580be406c245900e80430aec811802104724a12010c03f0cf609541008d5b0406449c9c98ebb27c240bc15d90231ec20084942ce3d03bb12d495840218cae012401086b726b2241c48783470e7620ac107808501de0ac40c381891e123e440ee80e2a4f71a1433f8fe3205601ac125927499f736b467d8826a4ef08f49c65271a3623f8a926c0e703ba5e9291dd3db13b5126e24d8344a41746c480742bb89660aec71e8265096147860798f0889fb01bc4a242bb85763c2403780ef1d764f4c4a242bb8576018c7f191e11fa6096425984b1a5de40ca15dc4fd1fa60aec71e97f51d7612c48e5c0f5203512c612c876b09621b3a27ec4fd25b63f8a27ed1cb201e129427e901aa3970aec71e82310cda356c6ae84fd20361dac9e984b11d76472c813924510ca1cec98282b10a66039c314800b2419472e25891caa3c30aec71e8231003a19b400480611f2212cc95b92ab08ca3d84817854b0312040c41e4efba45e403a5ded23f1d7513f6143902309660a1c81182bb1c7a08c43368d5b1aba03d475d8039013e13f42328463002a13c42a085d91df64784807920b10ca4adc2b28f610e3f539481742bb80b209949b44287a4e23aec01c809f253a409c3a382871c7a016415d848301260984946927d177a49347f942bb80b200e411986850cb61ad4484890723861cec9d7900f0942024c04882611fe647e4972923a850f49c475d809f253a409c3a382330cb603446ac801d092e546c38f8909120e0ac48e1873b10de07bc1438283057654c48078065247d49c693880f51c7949c602c84b50066024c1308ff3251a49f4979924da05e3e449398f60a4773d840cd8f90a453159c21a5225848238f25f1c6bb205619fc7f9823d1fa6550c8138741096a12ac25d9001201e406c5f18909120e22dc9029808a44703d46cf92199d762f2c7b05217801211ea907c4032f5548362318465241313d427485590bb1168e2ec93db0c52168a8fec00d001206028f9c03127654766349866f04b24c3a8eac4db0cc24914ad698069af7102cb598d7b104146aebfd8546a34f0f842d844e789ce5aca8c9c24127d5458e02991629b9b17e46e648978c02225a6f6c3dd1bd90e460018390837f17a40df5183836a58a238dc0290e35379e1208de6a2bf19548af482f892220ba8c0c37d2e193e8e33f94fe9b2f182c7d14735805e1cd2320c41b1b2d094e25f825288d30ff4234425184a2190237dc2650df536ae2458daa8f4317fc3d041f18cce07c236cc4f30db109e63818278894f129c9a64d75800635d2650c003194135ce0018d729aff000c6bf428d87ca0a32451d657114545a696c942aa2c708dc9855161ab4a58ca8a8c4092c25453e1fd979ea2530a8cbd05127800656a2123c003048d41160019044a06b)))) (q (q (ReplayFast.packedGroup 6 0xc4643a902a861b082c71e93ab1f2212fc14380cf1fc63fcc1b8834917f10ad61058e3d097e06a46864287850e06a610581a8850f120c25842838042400401580cf1fc608bc1058e3d00be1a5c4a3930324fe3e447b0902f0316040c2a6883c84a3082c9368e3c84170084800820b1fe60a0c24982508507082c7f980cf1fc6008480082831fa608c413193fb203603d475d828720560ad49de900f2566097415890270ec20aee15482ec856b033c7f1868b046200848008667003e19a43359027205e1f2c26a87430da622d445c88bf101a245440d86f90f1207ba143c20b1fe6033c7f182831fa64fec80d82630462008480086930e9e1d5c77090270d9e191c3e584a9116a48cc807428384163fccbfa93fb23963aea128d3fb2035082e0678fe300920084800801f046a0944105887910562324042818d1f22251c77d425185063f4c010900109061224249900f20361a5c365420b819e3f8c11a80490042400400f820b116a22fc902882d010a061c0c682b51f22251c807922d0ade231a105c251201e082c4a38f9084170a0c7e980cf1fc608d4024802120020d24972820b0d160ac481592c5204e0014bfa8eba84a30a0c7e980cf1fc608d402480212002007c6ad8d5d11ea4c1495c8f9105620d1c14388cb105a09440428f61030e00ec0829185205e198c963854b02860c9c19b80e3056b0a0c7e980cf1fc608d4024806f128a0dcc25c91d881c7018492680e2850f033c9178fe28507033c7f1823500920084800801f0cce0a1c6cf8f61057620a441388b72386481497d81ef27960c34188832f20360a0c2528efa850740bc3358281004240049e684cd2a82481439d80cf1fc6199c6ac8f0906e61d44813800505061bac75d96e92372403c3489305245a203415a8537112a1dda1b9cfe32056360c9e1432f804240049e684cd01ea1f2c75d9027006a1ec48f042bb819e3f8c024802120020a1c6cf8f61046a007c037846b1f220aec80d922312890aee01090010cce1dac25c82bb03de4f2c185902f228a15a4a6b42bb90da47149b593cc850f033c7f182350042400400f84830912124c807901b0d2e251c3b58f91228a06341a48899205d033e12780ce84a312246d640cf9a5a09440678ebb25b63c2437d80f12035033e02e828725b6033a143c4bd25cd033e784805d2036033c978900e819f033c7b08699050e12fc93f902e850f008480084851efe22d490292f704a71aec81540cf84a634b4067425384a638f2067c2bb25b63c22010c021019e0a1a0d4c2651c79033e06781a9096a38f215dc0f3203506a601081a9050f4adc8114251a5b625120d4c2511fc601bc14381a900c62512143c4af019d0946067806f04a23f4c257828684a3094415d802084a3033c24180211fe61ee47e9929b1d760a8492894dd205e195c8b18f91179613f427c93e92b1a03320d4c021007a356c0d48241047e3fcc1238fd28353033c0d4902b059212bc80d80f31e1203d45de41a98352403c02580cf0042159c257901b252603d432a8ebb2b4e409a0d4c49d019d066e1169274819f008401e9377205e195c12881a9019e066c71e832f1fa600749e591c312120dcca2d90271f4640ac1c89253201e01ac9a54391891e125c8078d2920350dce2b38020865f60ac010419b819e253c01040cf80424ddc81781a90cae3f8c2b393df1fa60cbc8b187b91f2238f40cd80ce865f00842b393df1fa63f8c0d4825126ee40bc1978e3d091e007480793cb0a1621947c8873b1e190cbe7f180210ace06a40d380cf1f223c3443991c3065d033e01e810500b6033c00a432f8042069c2b393df1fa600f4a2d90271fb609449228ebb012213e494241a980423fcc0d48fd3057709540ee41a99fe60aec0d4824b1fc5033e01e8fdb0e42033a0d4cff30576098471e80490d0a0dcc1288021007a356c6ae81a90ace3f6ca2d9027050e0cbc27c84e909ea04240828ebb0b463e4492294f9201e18f44324373857600846ad8d5d04c238f42478497201e406c0d48567065e3f6c08484e909ea168a15dc2bb1c7a0dcc7f18391091e482a1c8c25116690dce01081a906e60aec71e8021007a356c6ae85671fb611943228391091e125c807901b27ba11fa1c8c021007a159ca2d90271fb60aec71e80490d0a09446ad8d5d13220a1c19784f909d213d40848ebb0b46491480788650c7a04147c84287a0360a1c4a24373857638f4010801106e6403c0328945065f00f42b383131fb604fc19784f909ea07321b9c01100921a1400e825100424ddc8178657091e26446b8901b06e63c240308f910c7a2194a00831286e724fc815875b01de3aec27c852e857737c40104251804208b41b98ff303ba3f4c11f82331c7a09447f141dd8cf634e2010c2bb204600847f9849b03ba0dce1168241047a08dc71e8fd31fc600cc94691f30cf64f7c100820300ba0a7c3ac94452b4107760ee900f09360dcc7c8839100423fcc15d90231ec214ec817919324e638f47f1803326b514ee24d81dd201e00847f982bb20463d8494685651c7a4f7c2478dad10ce3f4a24dc1dd201e00847f982bb20463d8424184b51c7a09040258cfa86e70dcc1c8c2bb2046196c32b8fd325be40ba1b9c0211fe60aec8118f6103ba403c8c98e3d006649f20eec0211fe60aec8118f611ab612740ee8fd30722) (q (ReplayFast.packedGroup 6 0x408c6f38f91003e001480d80f31e12021407a818f243100fe04a819b004201540d284c12036400471e801f000a408c01f81a91212243c45b882b1b02369c97a84cd204e3aec28c825d128906a604a8021007e400400293912045069602a8e3d034a403c02580050042400404a8f6720450696251819a8133242c0f14063808e12042c28f9080ab00140109001012a408c32c8055204e026480d874709aa018c35a8dbb2382241c00b802900563aec39d8f611fa60a8412b938f0e6a0cc47c88ff31e1a069c9a08fe280c7025481186850cfe094c7f1405583360154aa18fd300c640ac35d8fe3035202548118753033612ac8078dab198a3c22031c0212002550c7e980050336025481186590cfe018c35a8907240a026480d91c11d764a0478492f70956403a04cc4bb0335018e04a902303361d1402ac4bb20350016002902700c6015471e406380c63f8c11680952046356c6ae8241047e3fcc1438fd280ab001481380631fc6066c116809520460084800805d01323f4c11e8ff3095612ec0d5900f203624a475d936f01e222d47849205058e4ccc1ae80551f210266002820a80c702548118239046638f4aa18fd2800b08b40cd8021200202548118659000a3f8c11c8233046e38f47e98ff3006202640d584ab09762484817900f20363c2426a8dab01e2230c75d88b70542498c38d83311ec100160cd8021200202548118659034a001401f8fd3047e38f402e86bb035624a425d902b1d76406c3a086e6800b066c0d2822d0042400404a90230cb2356c0319275205619fc3a08247006e3aec7cd8004834b02548118ff317c64892031c22d012a408c01090011ab63574007800900c601740358f091c7a403c1208ff32772069415082951d761a7c1888004834b4ee40fe82010642191432391b3044a09fc356419b8042400404a90230cb2356c6ae81a51c7a007c128822d048208e411f8ff31fc63f4c01f8287204e066c3588909116e360400284cd1d7600dc15096e9048d066e6ae8d5b045a025481182411fe608e47f1823f1fa60a1c8138741206640ac0cd82c9289e0024175835506b24ee49da42878cea0a8c8f881ff00160024196832122e246cc325827f0d5a088a128c327050e403c12880212002069471e801f012a408c484890f116e20ac6c084cd056a3aec186901b1d7e03cc8138f09281a40ac33f874504bb008480080952046196412e88f70f6238647e98035161a3d82186c2b5061a3aea15ac0952046008480081a51c7a007c48488b71b02133400292f5204e472480d4287804240040d28e3d012a408cc058909116e24f42a582b484a3069471e8095204600848008251065e403c620980a84a30a1c80d80212002069471e801f012a408c32c8829104e20ac45b873b121e3afca0186b70c72409c7f1867f0e7e40ac36b82512cdd0cbe143901b1fe6008480081a51c7a0254811865901e6379c7848f91281a40ac33f87450dce3aec0d28e3d012a408c01090010b0a49547f18bcb17a2063c7b04287812a408c0109001034a38f400f8327121222dc6c084cd1882403c8e1830d1d76001407790271e121d9414386ab06890c9e0109001012a408c32c92530d6e0be4807430d834a38f40109001012a408c59a801f121222dc6c084cd0a5e13343b2876d05c6409c5bb80cd0dee51dc62342f9812a408c3429270856b1a0c0258907121e4814415950d1c3215bc0c385a6850f0254811802120020a041518fd3047e4bea141c2a50195097602480471fc64c5c7c84251812a408c15882c90a1a3f8a01fc095007e408a0d2c095204606947f18251201e09247e9824d0d0601749818f6104ba49dc7f9425d834a3f8c1268d2284a3069493841c58606525a0d2c0952046069411b92b11fe506960d28fd3038a082eaa19026838b06947e981c5201e095cbb041c58042400404a90230d0a19640e285890d6907160d28fd300620254811802120021d1c80d82570526025c8078093038a22dc0028ebb05425ba4bdd92d903f9071602b88c32665069604a902304660694484820a834b0694807805f004240040158095204608cc6ad8d5d116e470c6c0886f099a0a0412889070e76097414190270e3a1aac23f828720364bd475d802d01960334051949f038a4f6a143c207094e0d14784804f06e50a0e04a90230466008480086590056470c0f7886f116e55046c0868500de0a0a12ec095204608cc01090010056470c437865903de22dcaa08d810d0a01bc12e902705073afc37a84df0f1614e417c96a90eed097639f8095204608cc3428021200219643a987652056406ca918b3f1d764a047844251812a408c105c02120021964a0141a98042400404a9023046619644649404834b00848008095204608cc0d288c9121e602a0d2c0952046015c99940cf8342335204ac20b1c7a06a41288f610506069404b80cf1fc602547e9820b1c7a09447b08283034a0a1c0d48021200212f4256901b201e48bc461825d116e409c9e6936f099a230475d4283812a3f4c0678fe31fe608bc1058e3d04a23d840178287035212fc94193c11f2109460678fe3012a3f4c14381a9041638f4010900104a23fcc117920310ca481425f82831df5025614381a9041638f401090010cde00c49b6900f097e0ad47b0830d0356026404a86cd205e01643498f7f1e12) (ReplayFast.packedGroup 6 0x1640f043c7878e595c91b4d5b8c2e109489b81e302de576a6acc0e703c12ef628b8c1482cf448430d81670e7e14845de4ad38bba177c5694167a242059c5648aed15ae145c2ef8d6711f222c46ac82d9155535668e697b315e20f74a508ab282cf0ffc0e59121299e10140b3895318c617746118d5917b652846384d598c120f7480449538a2e31320b3c61b0faa200c2f094cf080a254ca6881670c2e0ffc0e58d590e964534a4385bf0172005403296a72aa1356663187d50f5a40c43c88bda9a6b145c5684d2d95c61e445594d298f2227d2692c37b13351d66ab787589a471b643889430904b182c4128dd09a430c147344d1d8c9e192c3e14d0d802200240a14d0783123dba67dc4eb0a6133ae01792ca871f0e3c0cc4cdba9520ab49074cd585fa08747ce41bd870e044c0de45558aaa483a662c21b22e932be2128b3298870f7c2d84c4186060a925fcc0bf00292f8e2068d3497a30f842f197b2977b14c4403901c974f1c4438086508f030d8c3c096ca922b197448a4b8fadfe1cca27ad665232213d25bbc42504ea0ffc4a980990e5a576c0b19667226d02660af811d01312cfe1f381c2966b19249b24b0d8a52517256dc3bb2bd115563c28554932319fc2cf852e92a70ffcb9a4915922a4b821d2c3a505d9253e3b8918e928b145c3768d1a927f45dca1d48a1902e228247bc8f715b524d612096d292630a5414f83d89253025c72049238ee623f2379c6d30d0e1dcc37988fc92431f448f246b58bee1ad248ac91511192106420846490cf0ffc433490ba69e05f2149c29319d51f762f387910fb9241e08a92be91ef03645d348eba2ca5472472c0971cd5234e9f78fdb250d232e31a90028faf0fec433442b8e1a0314af0428d87c6102421588a910421bbc13687d70b660a32464d5db2da1231e2048d849183463c46c8125017605cc39648b9971a1f3462a489bab6e1f0a44ac3e91ac5223e34388fc90f7336c6f7487985fa511a113c2fd044d21d6b68801490df34acbdf864090d7223cab64869884a34740f1815f2bb5219e2fb9417086a00d4253c423094e027c95248578c06310a420c00d0a9120feba38952907b10348929460905b185420f83f70ff6366c69048298be614a4aa9482785fa0e545c7480b85aa445a3f3c8ed2ae91e663fd8798835306a4bcc47d38bfe14223e5c0f31c7d1ee6200954708be5db433b87e68f6319dc22f478b815604445d1474f883e185c3a789108eef185c0ba81e6834b5acc0d288a68eaf1d94364475388061d5ca5c875317451dc605d80c100291d963358669241d1d6630b853f0bfa06cc0f09137178205d41e59300864f09b41934757807a4ddca2d920e8ea7569c90747518c2e244420f9187293e1d3e5e581e28e9715140b7812327051cde2bf858503c51cb621295db03bd06960d28721842a0bca38fd1a925d5119e201860310d62e8c01e903708ce19cc907432f883e0cbc9c544e189c2234c2a8471b8a5218da37ac4a52a1e1f92375c7a522d51b9e01c91428daf00042ec46cb88f211ec322800908c51ade7ed93ef2fb51ad61ff911f017210d405f8d048d370d1c34d46b18f0a483a356d21708c11a7e2fb83ff223e2f2c21a469b8f8e1ef4002468590ae59da33fc6150bee18da33dc7fb07ee107cbfc84410346164c69046598dc6483a32ac3e329e1066603e8389033118fe1f8922a857b0af4169463d9752036456e463986a2302214dc29b2089168e31294bf29651626b7287a52b95153617e945f06860e549fc453b881a09b41ef8cae8a7342b474782352105142e47586a2867f0bf419f44fd88fe13de8c88fd689eb17ac6b344dfa87623fc4a985b5114a245a25ec74b12465222258c4b106fa0e045e444b1937e0de44ea42eb8bea1fb2149c29305d512b632b9192894f18540b981e2894b13dcbb6435d80560d7224dd11d0c4511fe2ef8d6688d7100cab9439187be5eca1b9c27b015104f600a813d028602e4b9c436787fe07321b2c3c522e506a645788a5114e44ac20686090bc237040d4436180ae21ec9174319863257aa1aed5410cce4e721acc05325750d561b387e8865f16f40f1432d87ba5eca193c41722790c46a558311210208c47454311847e08cc729430d87fa1eba17cd1d72262442a175cd071d590ad605b95f32af50a4e6758d070e590a1e6929561207e08e482f425d8ed2362a129c41711350696895912f0c2206940eb42518a426002123c5e111ca50ea106c8012059082e91085d88353178465c41a5a8ae55b20cdcf0b1aee3af204ac5ff0fd9018e0fc95d480ab0d941b083d8807f135c24293cd254e4a22010c103009a202a002c0212002025481180050906121c2488495201e406c71e803f23620a4c805403f812a408c0109001000a125471e84912036121c807803f05263f4a01fc03f1fe600142418021200202548118487201e0be424a8e3d00be46c47f192f31ec247e4432873b25ca083201fc095204600848008005092a1cda002c021200202548118659000a015471e801f034a406c01f8ff300c620a441588b7238624c44878d811b4e4bd426690271d7640cc15487630e3a1f543ef902f27964c747e9863f0f260c2c1564063812a008402a819b034a130480d8e3d01e63c2403281a900923f8c3528062835302540108055034a38f401f8ff32002))) (q (ReplayFast.packedGroup 6 0x3a47ef848305ca13341408e3f03360a8427c8fd52006462c11f93bf20491fc62388483024a0b948b2801b0d7613341f9861b083e244489e901d0fe2110240bcd071f5d1fc620f8617036a0fcc14095e91ac2078ca6c948d01c60eacacb912723a62864ace47e381b23bfa238c12505ca30ec30d853308e11f4e22c84c08e8303645d547138a62189c80e47019fb62eaa35dc12505ca189c30d853108e3006c80e434b8d2211c2194c41b124108ae06b80d3102d006e09282d7003505e63f187012841006e0bc8597003505e609282e50696006c8b281250c3610fc21c8b3102f203a430b965729b2088c35d41798a621fc421f83f306521ffc35d8cc302f212ec2ff8715097212bc9338295054246242e485d706c61c4a0bcc71500ce05e411591e901861164b0191890b921d02194c531087e1ffc38a916b0bfe1aec11295a10b1e12e4a6b926706520a847f185d72bad1d062eb84bb1fe51aee25d84b92c810e36a6b86c88697006c2419165024a186c35d80e90c2e107cabb932f2b5657a40f194d9014e523421f82e50696406c4ec862705461f4c3ff434b8ade444c7f58fdd0b0a161c802800506960e3235dd165024a2cc43a086ba9e2b16f495047418a4204941728c6c8d773bfc488843f05ca3fac31e8f150d76457c80b46bb8d761d0278ad59b1c660a848074b31a2ca2d123a0d02f28121b467ee8f151fd5158e32486d08ac32eac4128ade849305dcb128776811f1474598401b80024594092861b087e0b9421c86cf0a6630ec7f5824901d25aec30b95772cae078ca6c808f291a38cc7ee90330b5616142c385610ac640140028f5300363d62124c61b024a0b9429991650d9e30ec809843f12223bfc31e874104921ce480b8727160909268098feb205e08f41248fc88e830b9477f863d2b360aa480a87410e72405a8b2c2e10249458e31e915f8e4e2eaa8acd30926ee1fb28a2c5e10bc62a2a0e2c51717a505c60b881c4973736445cd513d8a4231b2836c0d9175940ae009800d2d921dda7efc2e501d23c2c815901c9817302c49ac935046e58ea49acfcb045e3f7a29cc539126a399c11c906ca0eb3f2489e823d045e41d289ed09b0466419218ccff91eb23f2418c9018a22f06347055037ad7640ce20f8617036a078caee80a70b0140be8098feb046e3f72815c5210c793f363228fcca04744bc47691f6a0373fac71982351fb9403e11d8fc8a01706dc8da49e98bc2177c4f4500181b226020b7c53f02dd02a600a813d01513fceb2092671986000c14a80550b153f8e00183f3052a4fda7edc0d915bd3f4e1f483e714c5187e7eb8a5a871f045c1c7861e9f47102c9548dd09bdf37bc8124f9d8c36568a7cdc5151b2104960928c229f23245c8c8956a9eff14846104f6f87f245627b0c61b100d16fe2df958882f305e40b889de9e1b5aec0494f0990e23f52092c125081a0f84784843097a314845e84f098c125ffa68dc5211a353bee2ff97809dc3318cb898c70824b049453c4ebf8bc63aee2ee8a749c7b21ec53c4d2d9a5a2bc270cc5e10bc6298a296c52d203937c62f185dd14b937be24390109bcf147461e4dc18c125fb261dc51d0a4230ea6ddc5e30bbe29c2623d713188d2b3628b8acc9b5b00cc9844c378c3630dcb404b379b5a36ec2438b369b77401c24a8e309b5b3fdc7fd848f1c5d277e4ef80bd002936ae31386229b4f0ffc00a813d0252073a6cfd1c70cda39026cdc3ff0869216630588589b071c046bbd3e5241d12c66bb84b117e535de2588d769acf189c6b34d7793920e1c5df4d71870230125e4cbc918661e446144c198a42145c60c4d679012568a389c58b29be173caeb437585fa0dd2381c7130e0619424efc9df002935662068da8926b24d429c4d29896612e42834c53800658f226fc11709bd2fe631294bf01fd277e91b937290172e9c907477580261514a10465585b2202a1b3c3dd0ee904f605c8bf8824b186cb0d8125224204f461186552b1a17f489081b306ce23b48978dd113de2eacbef91551809195620c912106ce23e445886548eb30c0c82a465597b636a44f741678bbe306a09ec12522420ffc30d81cb02ce52844018c2318a6186c2b7836711da23bc47c912b226a22c4a448597027a14b461f851d2039059e1ff81cb2242059c2fec5dd0bbe31420b3c167024a308c20c91210c360d9c47688f9225e22c46e8944b0862201c16c83dd17310d9e23f8c4c82cf0494611912112a615bc0b38c7082df0ffc2df854506ce10d405f814282cf182cbd3862311da23bc47c9135116204f6895956d1d825c8c32a87730cba5594988412595be059c0b794d90c2e44841ff81b30a7e17f4ac681252ade1d6467894e7086a04f489c83cb00ca17642c584cb0c9e192c3e2416f9846185c0b3912113be05bcb2a8d2918e2461c05580b902ea07840688953298134a64a983e30bc25eca0b7d4d90c2e34a40b78be89a530ea430d87d510063fd44df8381177d277e61194d902ce186c18583a91a523564a718d5b13bd358ea08920f0e16201a6acc30b0752200c7fa838706f2272a694c30b0faa200c3d68ff520620e1c694416fa93e461ca718c571a1a02e46ad816e93bf0c2c30b912113be527c8c38c571a1a02e40b7c16f1ab1277e62983dd081a18246b189df070e33426b1c3dd0a2e5eca6aec09124fa) (q (ReplayFast.packedGroup 6 0x1f348bf8a4289eb177c304862111da44aca1284f5298e1d545b643b185ca0ec428a8c6c87630b5c6cb82e50c12177c30e88ed225650941d88c0d1b222e7a1d8c2e50762177c4a28a871b2228f24a2c6090bbe1874477884f016256cc27e81bf022225145cd8be4928b0e4c19f87a51b5d0ec628b82d705ca18242ef861d076229041298c89128a2a1a1d8c8ef109e23b489586092a8a13d41d887f519121c9c5db4d97824a31a26a8c2d71555342e3d2945e985b30b45f94c81a9c6490ca4f490d8832342a45cc7bb12191d562ef88b92abe23bc427957b1b2e5dcc3aa8b96917322e46404d1f882a342a687c8a72d65314e3b98d0f2cf528ae1f085e30c16102c3108cd118a6419a4f8c521298d04960928c4c8ea3347c3124449934a531c4b841258a2e3f7c2ef83911fbe0494224801b139e35440598751145627c27efc01b024a26ba6a8c5df1aa2269a092c51722e2177c092839100363f7a092cfe30c4e46fc09284490ea2308a092cfe30036186c066812501665c22092c01b024a11242128a3508fe23cc41b86170162564a5aec0b316ba3ad28dfcfe30c3645ce3ff95a29fc7145c7f18449024a45cc3a885df00362dc4304862311e620dca5d82dd165d45ce00d91730c1245fc16f8c32a2e70b7c5b84fe3803604942ef82df1fc545c6a6c84489fc73544bb94449889227ba7cecd4f0c453a8628b917e95370504750492f881a5aca224c449125e3f8c56f492f925e2b7a4ffc21504d124be224861b0a2e24bc4038f9c925f11244ff851711da049430d8a9b125e336e476912f0c16475c6024a9b8c361ffc28b8f9c93ff145c224801b0c36033429891591d6124be895956d0f6a5224391912f2a3a0344b73814907ea0b6c8ba821d043606cc3e7965322e214c47f5818d1c65112649784490366006c09288ef11e623e489a88371162336c8e489ff0c06100c8c395c50142186cb0d8a9b22e62b2254dc5171f362a6ca5d82dd237e2a3a54dca9b153d336e28b91c90892177c66d91d29f3710849154cdb803611ac30d961b11da44bc30591d722560494b7394892ada052439187b51f36336c8e54f9b80363e6c5f74cdba25655b43da94890e4644bcb738149230e100c30195c5014211ac0d997011c3a060c9d2876919b6499c5a251d38c364724401961b11da44bc30591d72256112409296e72a3a5224ab6814901a21c8c3da8c05239706ccb809175205e0fec17e91b288931124497d11d0bbe24ba224c01b024a23bc427844905be540cb058a10889304948e588ef109e23e445888ed225e443422482dd08660e2c51351cba39223bc427801b2ee5472616f8124a38351bc5d151bf88660e1c5594a9b9ab22a6a8dccc2509be307a2a6c7cf0366100c21082fd07b209ec95e8603043a086cbc094db1dfe5794382854ca2c72fa4a3a8b62a05f0ebc7fa86a38d460e2492e502b952a07ac5524fe38c1655d46364d97a85e55ec5b14cf1a93e1f3c1fa81b3083618fc8058c5696bb1bc4a144aa3aaf602dcb4c4aa19b2e2e1241fc521107e112a2b0c917232234ba092cc4d0a2e0492124d11d0c4104962b08125049202cc5db8a2b8bbe458a124c12500362d6a092c1250ac2092400d85df0c12364431188ef226a209455186171fc6177c31188f3106e02cc817424984922eaa3e6ca2b09ea2d72124c7cd003615845508617024a5a34b5d841f20560fd40d9801b19e257a4a6c95ab2b76071c05285c302860f6419b832b25c65f843b482e70eda09246618b449543177c4128aa129322b823e6c01b0ac21f32551caef28ea2a8a4ffc9ff15e146d625c926693ff51d455249ad935a51d44ff51af8dda1bc45b64127824e04ec00a502f81f60344b4645618a2e15824d3c9732af6269a2b0c1250bbe40bc3a88560a05f006c092902f0bbe182431188f3106e23bc427801b22b22e1496480ff12e60b9c03e8a22a34702c40598a2aa2b302c48d7502f8bbe182431188ef22b2213c817515991de213c2ef8d9114ee55ec5c1502f947a55ec5ac4dafa05e2eba629c18b1b5d190e01e9158815348dc054458987fa1622029c0530c850cde19b8c5299b700dc66d4d2586fa34921b0c69106c1142e214850a8c7f106c31f469b8ade1a6a7e9c3dd1fa5464e00d8c68a317016431d4d69884235a26c4c3ef1b11343e32e8d0e885f0f842174d37881634da321c68f0c8519e60c38678a31308f444c4cd78c1e335a8c2c23d2735051e2018146a2d306cc8b44c438bba310a8bbc5e107c63342092c1251899443e2f183e119a1049628b812491431bb4b91444987c2443c0c594f0888f112422388a0a2e7442c55e516597ea51d45b25163a2fe51d437b85b7283d449e2ef85dd13c140be6c88c788f9b2e1463887cd14f1403e1c08b6a824b3134611900f0bbe0e440928b5aa01f177c0928c230c12188c47c88b1170a3fce20496b29fc736445c14fdf96fe11fc47c88b1135e442c5b54fb98e4e30827d7c5df2fc53e6e1c88b849dff57945d14205840a00ec01b8ba29a0f1e942b64249a91a0922661c43f205d2cc620d8cca8fe3177c7cd424982ee59ac12447658eca1b1a31cc68f0c71006e09282d7003511c67448fb903123de200dc47101d20494172801b0d771ce47859163205911c6238812522ca55dc997891088e311c42cb8471024a459400d86bb0fe2) (ReplayFast.packedGroup 6 0x17842ee958d1855270e4e189ee96f31d3c09249c387e228f453c95c90e9e270c63488e31809270e20f83932eb2533248acd95150d1d3e300938b0e9e073244fc5d52d3d1cae89a884f07de5524b3087db015604443718b788e5350944e141bba3da24cc80481bb2fae308a0ddc4cd082e1cfc2f188472fa61ca439591f7232606ea29ec89f111a14f42629050837718242f1862111de44d442781bb299647641f787d90ee624528fbc5e3082e211c39587292fa61edc304873f299631c448ac6090bc618844779135108e0fbc3d589150fb1402620b85e32012211a5d8c51d298d2e7e5d8869b173d47ceabd89aaa39717fc3d296e50a7e13ec8cf511b82da4c32541cd95181a509454150098e4e31b213bc27726e52ea62908ba892672eac5ed89332326472c804911aa3cf148453b5009a9421024804511b9266472c20484290c36479c8f991ed0c06446a8f9c01b0c365e8c2d251ed947a27ba8f3d009232545ce2ff911b8e2a35e2804c60722e229e2499d1cb126652848f384092f12254c6dd911b201216448b951e7a39624cca5083fd2f1233b445788a522361e942ce969b187618928a8c02d249d24ce8e5893322a22e147f988af114a558c2ee8c62a2a35b94acc86e3015645445c24933a3ce04946348607081224ca8f3c4290c3631f488dcebf223629e263ec3fd0f4a31f44744933947a26bc4f383df0bbe24ca8aed6bb22b947962b99010a3c3213c8ec8b852b0e29e28eccb9729aa2a2a621cb97188631ea8ebc51713cd474e50088e3181d472e6df8c70a383470453c51c98c3616a28e0d1c12326181c1f085e3081216c28e0c5e32237446c5c251bf8f7a5f8a8dec8a519dd469e2f183e11bd1460ebb38a810b6145ce3038c68a2e3178c8d3513f8c0e101c1f185e107023342830c40b0bde2082823d061087e411a834c3bd2581414e1de810ea06f003400481849fc73f8c81b82370482394a81bd081046a3a2a800c263075d3f8e8538e5f047241a27efc06902f935ae082922691bf0ef46b541218606048446f4eff87260bf4bc786c92a2a1a543204ed78f8e1e540024daf80220024bbd4d7987fa35e26c8c27d043a536a6a8c70f1df5324e1368ff319265bc2685c3811a150816201860328f60812382c7050f5d342e206972e99af1f7cb514ccba9ae479a449c2fd2db1047e08f8892986f180c8a6947128ee4ff4a084bd9aaf21f3c16f85f5206d12f639384bc936f40044db496d92ca055c4b64ba58f7a27224f5c30f05d927762fa87fb0c6d271e3d68ed683f307e400a49258a3224924ddc9c70f7a27aa4cec9dd010226724c6c98d06fe46f24c6c98d070a26ea5cdc37f139109ee1df827b2b892e661bc82f70a752db689f946496d30bf41a14aa387d62a8a492d3bb0b5a24925aec9691d791fb61bc896c8e231004388866b0fd92c461d78f9b0759290e34d89c88eb309d4210875893a325bc4e881191379142e28589d492d302cc0588968947f1c9c4db48d78206235a471c60908261ef447185af2aa117ee2fd87a52dd9238ea12815111c528f60f88c4c94530b7c5d2494587e2332a3e6c0af16d11c2e2988d44817f002c00480bf1dfd16261c9904e82730bf409c959924820e542c444f58c3616921d8d0650472426a1c8c27b1f3507ce17e839503e60cecb57944883e304941d881f1055b186c27a41f183e20ab423f88ef109e582c2ef8517072228c2156c1f108fe23bc427960b024a31a42ef85171b821ef452a81f108fe23bc427960b11f222c40928c690bbe145c66b83b105fa1c2c15687cf1422460c52042ad8852186c0928dc10f6a5e9c20682ad100a30dc6b0901d1abe12e4ac29155204a1f348298a3e855b10a439f82ac8e1711fc477884f2c1623e445885df04a64734ac289450e160b8c513494595120b8c51447cd948635a451442fb85f6227a385c5df2ac623bc214861b100e2a1c47487cd18f10ec60f885df0a2e11fc1c888f9116235645b083b103e211fc47c88b11ab21c2c16a843307162c42385c47f11f222c46ac8b9908fe23e44588d590bbe094c5ec44d1815613448e043b183e211fc47c88b11ab2177c28b8391128a2d8c385847f11f222c46ac88ef109e582c52483b1241d251639f81f10a2e0494214894483e307c461149458c360ab640182ac917f490cb8281429037402c0a144f5ab1a16921d8c1250c3628f2156d01d0b52169425184af097612e4241854b2022400c71f90250d0601f49b3893c83e3049430d83b1128a180c28b847f11e623c441b814516ba13d49c59187022214c42d485a523da159c241854b2b1a483c80c8ff9055a3f24aa0802b117e206c0f88281297611ac9e59685271107c697d819903e113d65ae8b6d024a31a42ef890d08fe13d455588f3106e145c55294bb05b62a525b6cb5d0bbe0494634890d09ea0494634890d1aa12d7609289450c361fe4a088a3da3da527a471c7bd11c525164a2851718e218248bf8b84928b145c30d82e522e513d61298aec876313d428b8d97076229e42ef86090c4223b48959425298e2dac2ef86090c42531c47787cd109e56cc08884fd07ee2d8c5c483931a151f3646d884f0bbe14dc08a81bf29c21d56268855089eb145c6cb86090762033409284f50eaa1c743e6917f14611f365ae8a368eab0ec416f8755146a526454547558c12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4c391874918fe2c82237c127066715bc27a432586160b7c0e141278616070c24c82df1b2e31a48c98499024e0fc45bc913d0c4a4784477412789320fc418581c30f9e17fc48881270fd20c661f88425036a0c942204127836a185c18581c30932244406f80e1024e186c18c85aa824f1f3c09391ca86330c2c0e18617084a078c8c9849907e22de418581c30f3e24442c785af0906038406f80d1099a05d42c2858705b6005c22c8005063212fc8c986251ff238cc80288ef00961a34427846f0cbe230c45b844f279a194c3318fc92a2a4064199901a8633120c26096b70e6a3c9c89e85070fbe0c623d1cefb0e1e19423cfc4992326186c299858f0a1e0fc45bc874b8c4a23bc42789ef18c629e46978b848cbf5e0c513865f0df326645c089888cbf197c08a8b468cbf289c0e083eb15fd12664f78c690e96186c18581c3024a12643d1961b0e7e356c00b8617084a078c00d81b51006161480887db0a9647442fc813b08b6163c8cf90030f0a1e9c3cf872f205a182432f85e10c4223bc89a91492f9a3b04517465f899a197c81484eb203a121461f465f8cbe1b4c48c86f88fb718246388a791f22318a3d1c30b0386185c212913703c6356c09283fd2d360c2c0e187a30f3a1cbc13e94db0c3631f438491e70eda161c2c285ab08b21af428393230d4d1d2e18581c318d2186c0928d5b002e1334212874b1012185c0f1861b2ebe00142c290110d1a1ddc89e901c8eef14cc25c84af090612ec81290031c7e3604953950c8e97185c18581c3084a186c092849903c606d43e785ff1af2186c403801b0b0233ec80e85af8c1229d224cc4250e9657dcaed96d10eed070e24c81c30fc62eac0dd87eb0fb625cc4c287f111da16ba4b9c39308365a42471d75125f234aa3edc9850fe223b4677955f11c625e409c87da91c744b44f948cd935a27923f8d12f2be91fae0dd87e309322614b2289c88b5f16bc72147db9aa6181c31185af8bc2280228dc3f1166112663f181c3175606ec1f8856f15be10540a78d1f0b5e1fac3da849908360bf41c98c911a5619046e9806702fa06dc19d800312620914b63449995be347c2f08a3d09325f5c8e944998932563420a955510c2258468f85e30ade2a0a24cc4152aaa21844b08d1f0bba58ac63c41f391c62af20e1c9ef03861f8c5d581bb0932146c20481f31a3e55542f0912f114e3fccac290590fb656341718a368fb70b8c5c541f38932146c204860703e6563490c8e4311f222c4ac287db1b720b8c54b41f38932146c2048a3d0c0e45fc72188ef11f2213c46d88b12b0a1f6c89081f31b722b920f9c3f92cf2284c501913f03e628123edc499240a146e5648d1f23ee386224cca3d07fa5a6c3d2849922422b7c75f8d1e893328f41fe969b0f4a1264204851b1a3e55542ee912f114e3fcc5c4451b947a0ff4b4d87a50932481445788a519de2b8a24ccac91a3e094e2ee8c2883871f8c5d581bb05de094c0e189cf0932261420486071b4a45c44bd4499939e563424c8da514011266204860722fe33844c341c383863d4424c8d1f1456178453d44998c0e486472188f9116210248e691711425070e51e8f511c32347c7218acb140e2b1c47788f32ffa0fbc4279135119a2b140e081c30fb61f6408880ab0dc61e14ad796e1151e110c22a8ac10a36020c357849884a72eac3f182ef2466094c4e784090c0e45c44b9425393da563489082530fe22782129c5dd04a548ce177861b22e628f24e9c9d3134609444eb4b8b882a555489788ed114e347c67785e12f163fcc5c55225ac8a2712550c61b100e2a82911ca9f158a34bc5034c9182221054303856f1a3e053c2d78c910fd60ddc3da93c52f7e477a3f1c7e318d12a8647484f48fc71f8c5d581bb00362a8456f47e38fc62eac9118c4d25b229e4811c60b204637423f1d223244a2eac0dd87e3175648cc09297d70c1657ec89788ed2e92178468a858f187d48ce5d581252fae48be63297488fc7186c074922f0b1e30ec29987e2a45f5d242ee912d18c148b63938adca45728f44f151918bbe48aa46bc3ef0c1653dc83386212322235a915c5171049489e28e8824946f26c45158a36a44b308c9118bab2326182c9018b84a44706ec56f52198bc2178c5094a0f8bc6177450752178bba2b8a4fcca3d13f1260e51e8982a2ff17842ee8ae4985714548bf456196e6275c615856114c5482e2f185dd14f931962f085dd18c9481620496b31549480e1ef913291af013446b81c0a3f35f5c51e4c538dd2314a3f7c7ef16253c261508f08a3cf0ff412d5165895638fa6d2c5e11b4906ee0dd8baaa2c71934b7c43278e4e0c9a8aed13522c62f527a8d121147906ee0dd8bda902f205c0c7818d1ea14536b5d97f69c2b389c733818b1c293dbe3718f6e999f0e8c8a64c1d91de33ba5decb651a5e2fc25c0c521199d20fe516883f181929d66b294cb23cd24ce53a94cb1701089e9d089d8837706ec4998bbd184655dc63485e304a61a6c636841f07420b9c1138c04977b30745de514d8f4a5b941519614983b29e420f914d0b7a57ba5deca61025655f42de914729424b6460e8609082e457400d8bbd185a553a8aec12b2afa16f48a394a125b2521c3048c1d177a4574a688c690c3a23b4477912b226a50948b28bec93871ef452a41bb837624cc4e18c22a3ef) (ReplayFast.packedGroup 6 0x1586210821b06e909f62d4860b064a186c13e8c7d09332dcca658a6284fb16a420c860b064a010c18581c30ac237c4384862120ce211caa888ef02921c8c3da884f04fa126466a8efa8b5316a419280631b7e2b222d4c0630b52563490b860900c60c9431088f911622b244978aa48b530c94031861b0b5231f457845a98c12283c31088ef109e488c508967915c50bee343913522921dcc89a83ef276e452444e865d0da60bea192c3250085157651e8125244a48aa27ad13119ed070652681c116c912665de8a4c8087018c0218499147a27a42ae860709ea23bc47c9135116216a42fd89d3119a33dc4d888a1134917ee0218499147a27a4031855d09ea23bc89a88ed225e16a4ac585fb05fa0c2c0e18421072650622fdc9c5134251d44e545a992fe261ca3a897c8abb28f4092898313c627e44d589fb0c1630aa27ac6071f39126602181251542010c092830b0386186c16d849905fa0e4c2fd85a48933365c51e8a4286bb28f438986090c4228f447688ef2256213c1ae8361174a55b21b0c125245647cc4bb435d92fe2594abd897c85ff1f048ef424587d65a64be442279abe090411c823f1fea3f947ea82c50d1904ee32286471aa1010e11380430a96018c18581c3056204ec8e4848308aa400c1228421128a0bcc116821506ba3f947ea825704b2126212ad21b2e6d0916634817f148654fc7c9421f82fe3374521413b8b1e11ba021c61b0ffe089cb72824507e21e843d2830b03860b6c20e904b00c610fc17f85fb079a0f3c17e804318d205fc52185a904aa0cdc09d80630616070c16d861b0c322d142ae84c9002a087c4ec84bf1815095637c83412726503c9be84b909460952021c61b0616070c12282db0b1e14cc61d80970d9e3fac80980431c65089e113861b100e0d8427a4227844e13d22ffc2c7043621d2113c22706c313342b7861b227a11bc80e84a3097212bc25d9011204a400c71f8683003e1dda113c30b03860b6c031861b0ffe10fc2ff822701a20b1c167973304fa5a543ed89d922261894477884f0cbe5a84a6042278c361ffc2ff843f0616070c16d806305621d2c0d995f72da2463c8a780ab043e1f2c113421f883a0fc416482bf043e1e8a113c22700de4c6c04b805f09062fe46a991130f3e3e0c7c08f8507060d82113c7a72226089cb2047a78c3618943d388ed225e2a4c58f8f1113251f6e8f882010c8a5e023e5c5ff05b60bf4b7687cb059236423e5c2fd083a0dac2c386408e9744f43a547a7a0365afcb2047a3ab6e09f43d1479f9a7605342908c0c8e9334a436747138bc6177c4b846f9a72a159c1a046d1adee23ba346c2bf208916be0ef81e3249e51722d5d45d00723c52237c61b0a6630ec80e444d902e3852224c06723d50c66033822884ab376412a82ad8316445a12acf8f1f123e1470b84ad1e95049e48b86210bc6299a031c063024e181c2b781b50616070c12a91c909ea3584ac682ad147a290c8aa91d7019a2d7422442ad855a0d1c88d82dd08aa400c29382d9099a56342a58483084a0ac418c82c7059e576c7f2902d002e1a2c22688b50e76084c02b804922ca404218cd01d226e3c2c2e491db2d6e1f2a156c52705b256342b784250f8e00145d282df05ba0eb47fa82ad01be0c647c9930d0316576c09d8f62863347f489c93351ec6063c71f42ada26e077c2e491fd2b4a031c8ed425580c6049c303856f0616070c12a8a3d05b21db48eb84f52b1a033422489691d61097e4d389e684ab018c18581c30c3611bc16f824598fa200a05fc69b14ad018e30d80bf0e26097c237854b099a0c2c0e1824505820b1c16780e101be02fc093856f084a06d4158861b0b52120c22a82ad1ac2400c8168fe50d160954140915310e2018c7ea425586160bcc116835d1faa56fc12b8255066e3af471f8ff51ec600940c7914a855b11bc093856f0c3616a422a85f90616070c12282c101c2037c05f8425036a0fc46b08441063216ac97196510ad909161228a3d017e186c6a795a2848b091412fc1270ade0ab2122c0bf024e15bc18581c30562097c11691c909ea120c2a5845520060d747ea824504b2095c7f28499a04a38fc49e916f0a19097e18581c3084a097c0ef41c187d6178c0e0432f8a1e476c61d425f84be0bf405f830b038610940da8d6122aa4d1c1f883932929097e093856f2b4a47f4237854b099a02fc185933523921154801819b018e0a0478440bf8616070c30d80bf05b6201a05fc61b2096049c2b7830b038610942d780df01c20b0412f83fb2bca5d54ac791fd065e202405f82f284bf16bc18581c3058e126430d8531147a353c0688807087e0b5c3468cc30da2097c80d45af8932049c2b7830b0386186c40387ff07e210fc16b93890a6213d4ac685fb05fe033417e96372b35126630d88070c36412c093856f0616070c21281b507e216bc24c80df01c20b04ba981e30b8e16f43ff84f50276116c683468d8df2259a2d7c61b2096049c2b7830b038610940da849901be038416085ab87e25d4c31f91fc89330c2c0e182db087e4e2418581c305ae11bc30d849905fa17ec3ff44998616070c16b83f108de0bfcac681270ade0604b1b97bb2b36049c2b7830b03860b5c1f8846f05fe0604033958d2f7647f4b1b84250c36143cb4685c90ffe1f1cb1385fb000a1b8c8f783cd13b2)) (q (ReplayFast.packedGroup 6 0x23bc0569447146902b6540841129ee034c83381530c1618844779135109e06c415882f505be28d45ca83ef2a924edc3728813015a08ac1394241883a010c1d083f10c162a0431088ef226a23b412094cb2f9a1e1452a82fd16360cf4001811e84832dac17e941884772dc411ad4cb14c1089e113958d02d6102c3058da51885089e71e8031025f28445f18aa4811f010c04783a11846010c11394a11c7a010c09782270b22528404783a106ee00c45078240844f04bc021859102d6010c04783a106ee089a0b5c03115bd04be0478031025e010ca5083a118d20e5c1bb816b11d23d94b72416b8c0e05ac11a8df10c4223b4897958b17e508d6303840b046a10cc88788af237a294a0b5ca0f0c4223e44588433047504be021808f07420e5c1bb803118d22d14097958d228a09040b58c22848328445648b5f154908eebcd8a9e846b562c8979618844f3194611860b19c907560ab8d3682d710ccb818c04825f31a46328607025e188447688f9225e22c4ac5833517e504be8bf862111f222c419a8ac8824f29e443d8c22823f0bf4a33835d023d03ae8ce95d8811f00c4021808f01d6049ca50816b025e186c12985970d9e14cc61d9792825f18240978325122d05ae2c881332dca1e940d68341206e47ba093c08f0c36049c1f8841d2c7d049e04782f281d7023c021861b08420bf4a3380eb0f9e0ff4234835d023e0cfc82796c72d5a4e545d181ad029205ac2d082f31dfe110466b8c690c12049c32087b525f21a84260850f0c4a23b4470915b2c8204be51294cb15f5049e1fe87cf05fa087416491b3057e585cb7540eb8842023c30d82f307e258fa047c03100860b7c0758235294204bc0a4808f11d2479c71f8ff5019a5e14ba58ebd01de0752047c04300620b7c07582352942094c2cb8591011e1da417f83b3223a049a097c04300620b7c0758235294206b4099812f0476479c71f8ff52f0a5d2c305862111de213c11382848477010c0d6803105be03ac11a94a107fa094c2cb808f0ed2499c17f833907665a6c195408f811e097a11ac0430c36200c71f8ff52e9608ec0d68149072208d41208fe5089240921c8d0590832419a11dc60b008604cc097812b1502188447c88b1212e089e120823b204a4e847ea40eb8c360b7cb0d82b10086061c21082fd28ce089c1fe846906ba047c0d6833f209e5aacb63816b0f3a4e5400b85a1090603ac6af8e3f1fea46ccae18fe50cfa452a075c7690eda130407591a523bd0d760dc8390844f010c44982fd084200c430d88031c7e3fd411381330b2216741bf81ad0c1251a4801814920221224535862111da44bc1ae823504823f94812821d2d9a1b32113c61b10063fd471f8043112618241f68b2f046a089c11d8fe5204a3f5416395c11e1603bc75e43ed881a460a1d9c8f911620eccaae8c1287672ae45b38cf717d50cd619a843286ff159437c435d952244345934335ae960dfc6d28c0e864b0c94477432b98721892192c84f050b2bfca6a8a2680631094021828505fa05946e1839728ce492c10e94cf228e534c2e380df023e06b4087872d00624be41a042ffa4ce59049ca9195166d0a162128043299e094a13ec5dd19de14dc2a7425f8c4a23e445888ef109e2bfca6a8a1b143a285420996b284a704ec634421f81621f3209dc69b1809010e031830b0386010c30d813b043e0b5cb0d915505b2353c38541f3800a3e1c2b990048277010c00d830b0386186c09d961b043e45546af82d90086186c0f9421f8086018c521919283e7202437585a48277010c18582d70385018e021830b03860b6451e804307f20c2c0e1827500c6186c09d87ff05ae07cc8c9801b2c36087c6af8f9a83e7186c18581c300c6010c51e813b0ffe0b5c1fc82752326586c6af8f9b03e504ee16b9172827323a43b196e4808704ec3048043147a04e44f4862111de213cac68a3d04bd04e61298043027209f2129c13b00c6010cac6835c8087010c09d8a3d0616070c15880630e7e094c19289d504fa449c2068985050a153417dc8472aa253dc5c99066850b04942ae85df1376554213ec13b0c1228f4389862111de213c12f409d83621884476912f0832211caa8951d2dce1b4c34387b70ae22234828809d098904ee09d89ee84a7094c4c286090c4223bc20c9135108e55443438a01135e0fb43d587d90dd2197449142538bc217744fb413b8b5204ec6d2813b0b520c94021830b0386094c1fd958d252e09f42ee840b18f62e24b4d83df06560cd42168c0708425064687427d864a0c2c0e185a90276094c94b840b0c165f7c3108c8b0766419c47c87b501a2052445896d12bca158467b8b6a84a728ac30d82531d7e31f454542539456182c31088f91162102cb598a34827716a4305813b0bc21884477913511da44bcbef81b1064a1334021873f0616070c20c890d108e5544b73951d0f6a1a1c0a4814b01a2094cac692972da257942b08b6517e20fb46ef8c530f55094e89a884f0616298413e8b70827716a4192813b2b1a094cbef85fa82770c9409d85e314c104ee2d497df121a04ea13ec2fb2a920a149db413b8b520c94021830b038609f40d983fb2b1a4a5c2fd85dd2f162fc461387cf2d3604ec2a6842105fa1e7419a82ff2b8517ee94b81232bee106418581c320ce53dcaa8814901a21ed4b68801517de) (q (ReplayFast.packedGroup 6 0x16d4270425391a2236c699424999de31220bdc17b1845090e1ce89fe82f705ec5c2420797b650ec631417b83be001c0bd8591040d08ee16e8b44840f077c67b860b03b322bc452891718c505ee67b88af114a31a40ec817b0c49076667b88af114a33bc453912f2b16182c20581d901a244340a488ad10fa44ac1ef9133124e37cc6d8862517be2ebc63c8c070f6a1c8c07982dd22ea2d1c10381eb070a090a11ac93719dd08ae2068cd084331e44a1d92150aad058604c8af08243058409041cf8a2e073a0efc09915bd07562f185df1415072e1bc81d4838302645084153940e5bec56240ad85a22b3a04cc0990456026405694b128e2186c0a9880312a61674296416385ee0de41a94153813202b40e594a701560eecb94859d0176058c0ef80d11bce5302056c153015a254a0a9c1c102a602b40038b6309fa2dfa0e7c4f70c45070651a81538c0e531c53c40ad8132054c056851d0b3a2dd2056c1c10bc6054c05686070132001c31188ed11de44ac4279135039e08641f38f0f167e04440559425046a4edc3ec86e316d61e141cd96e124a2362211ad7d7172d086605681cf05be06ea0e7c1c10bc6054c0038b6307ce5ecc5b841c182a628d20bdc51d0b3a30f20a9c60702a504c6ba388ae815b026430d80ad026251c4a588d66826302b4066861b0a62189c53c91111d6102b604c80ad2962057c17740ad815a107c2b78099036a001c30d813b02ca451ca69839b0b92172c09882ed03765aec927962702f6070414c83f70e1e1bfc8fa83d9124219443ef821906e224e4134808d0a6630ecb8541c187361ffc59a81cf077a0dbc5f3836a82630e6c16d96df02620ef4a4a4131a28e171c0b2812129a617e439681c10262116c11a83d70ad902b604c861b100e02b211ac45b2e363c520e7c3a50881026663182350132073c11d81ba839f073c11a846b29a231a4a6989530c12177430e88ed22560716a128c04813308d404c81c50477254c304824718e1071630485dd000e071430e915d11dd02660e7949f29c6067404c4235846a073c0af81bb103a31c211ac1cf047631a4abb8c23039e08ec63494cf080a057c0dd86090bba08d211dd49f0222057c11d8c232fae44f429b86090bba187447788db0aa61e1490786e31756346c636423b82be06ec30485dd081a08d61ee85b082bf5ca404c815f1192058a04cc4250e5a078c08e80990b8e414a113c7912061073e0e786091265073e53c81cf044e5bec42788ef19de31a4abb8c22844f182400394cb16c1073e53c85dd039e5bec42788ef2ac5073e20685dd000e44645b141c187360b1c1b84133a84a448c1b34127800e292206dc5211a2502d682086e0809b078c2d585ae806308d45194007824e02d4003830b00621f8c0dd804d1422181ca65404d8616001c02640b5aab2010a003c043024e556400391450475001e0038043024e556411396e50dc61e941fe8031175610540d881330bc6298451a826d1fe60f7c64988a7113a07a4b1640078616010c0939559044e11a40188bab082a152c3f18607030e53dc310906701b623b447788f902ae44bc42788b1039e3fcc52681c12f9202d400341cf8086049caac8469039e28b2120d7892265089e1858043024e2f1ca58803117561f8cba485e32bea21844b08914824f0c2c021803103761f8c3038127044e090450892d9154a2bc47508ad68483010c113823b0bb62a0211dc0312e922eaa113c30b006206ec1138127008652845084227824e010ca508ebb061600c43f18127008652841138bab0c0e188447c88b104763fcc52d423b824e010ca508a30846b480c6f842278062049c02194a11d7e0c2c3f18bab082a089c20d82fd00860e843038621283223b2113cebf20ce055c52a421f8bae227a093c30b00621f8c3038127039f00c48118baa824f532c185804d806206ec552400783b2075c0268103000d023e27a81d68063023c16e8043011e08d4018861b05b62024056c59d08dd00c601880ad046a010c10f812b07f6023c1d181cf157a00c40568127046a2a9420384e722fe0922093c0ad0062049a056c2270159073e17e95e71ad104be3b881ce815b010c10f823b046a02b412085db025d0906305978b0c4223bc89a8c33089630ba11dc235015a2dc46d28b96846b010ca50821f970a00c410f8ade824f049c564421f843e089e16e808e843f29e443d821f024e298210fc1c7024e30ba0e3c60b13e104be1ef9260824f0b6c04740ad85b602b2047c043015a5284047860b024e0b7c5c28a79227a531a093c127011f023c0378031154a284409780af29aa2b2442982df106e34ec07f416b8c4a1884290920a815b02b4ac680ad044e023c01881c702d6182c10f8b87299629ea10fc60b008604cc1f883a12dba0bf42f0862111da44bc10f94cb0b220b7c634958b107d087e30585e10c4223bc476912f008604cc1f883a12dba0bf410f958b04571644634421fa26a213c51695492292087c3c2872a838f38640e3860b093208d4305862111de44d4427854b0616010c0c38a2f11ae59948a4841116de1e1481d83970e55071e54f8d11140d02b604780ad0456010c095806f25b2071c16f80ab0c4e2fe2115c227184502b60b5860b15021884477884f23b205ac3058227047602b40a9d4cb14f102b6120804307420fc43058a810c42) (ReplayFast.packedGroup 6 0xc40dd817718ca152c3104177853a04941238609006206ec18581b50f9e100cb4d878527ca0d9c634919308de245c3108b85183e16cc5cc838717fe14ec211817705ea3942237c03103760494204c8f91162356461143678812318a14ec1250c1200c40dd846f053a296c1b38a76853b00c40dd8609024a155c48b855d048e06d431086250b6617842908f7f18de35643e7840301b622a45c1829d1732108c601455d98c20d9c60f455791da23e489588b11b2a3564610454b91f222c46ac91b888df105c2f185471b0a21347dc8e04824b27bc237801f05ca04948048a788a3b1a6c3e3800513860e8c603451192f65bec4fb446f824a47046114249982e13f452e412588de04944f7803105a231a40dd830b003e52c412488ed11de44ac89a8d95040e31b442b8c70824b0494237c4f713dd04964f7812518d200c40dd8511049223e445885571845092623f824885a355dc1684409822e14721d1c4092df509065058a050a2e46fa018cadf175600c42ae8c708387182c90340b787d2182c47688ef225644d43fa87f30f561f643dd87b70da61e3c47e40318062153c0e1824107463114beb801f016d0e8e520887b174109061d1801f0386153c12097d7016d09060e183a30c16090461143a3838600c4305854f188a5e8c611913310f60f7452441c39756153c018846f2322070c19297d713cd070e2a7803108de070c4f78c2307462f6a237d1910c16007c2a594b12f4611bc5ea856d87ba44ca018cbab006248ba2aec5e12e9100c62a7855d0ada1644beb8bab0c16374489788ed2e92245c2f180308b23464c5d58dd1225e23b46778c628adb15742a78709241e1e142b68bab2fae182c6e8912f114e23b448b8b851fe6307a2b6d1932b9e044428e8c628abb10645d580d90bfa53da2a7c54f15bd155e1ee8cec8a9f2eac2a6d12d18d9152e88a801e8a630f746f441f987f20e5c1ae811f05fa413ca3381f88a5b284c8d38aee8a3b17746778537195514468d6801e89ef448400f44f594f22eac2f188c689cf229489e8624839f049463486071b7629840e78c1a88ab27545308c29003e5bec8c98409909e3072197c61f18290a766b28c3b08aa143c5d484092e0e0bd41ec821f065e0a74bbc44e1ae0e0bd410f44c58f0a1964271449b92de3f5c4e64125824a006c00f4499803e268ca65896e88df306c8c88ac888d30b6c1d5444b8c0e36aa224c2d7003d10465d680d915c1077e0ef8364880b270c54243ef90a205140cc43ed80b605f21ebcf37047a3c921dbc2db144d0eceac58c04874b148428b8ad487470f741c38fa2863b498ca0d81c884db0bdc13681eb06f60c721d0c3bd2f8d0e46089811714b90e3e1c3840922ed0dbe5308387045502de12389e712f202dc4d7436787ba20f21aac6db1aed0d4e617889518650cfe1f388ef11f623e219ccac9171e2bc210cc5e70431047e1cb811e866b0fc477f432b8ade30b20efccc703bd0c960c391f885ff17a4b3942d187ea2de2145c00312610a16123871284ef0fd43a741b7836e1d62031c18700c5070e18581c284bf02f413b41f1899a07c2123c187147905e63e78178846b17741c74223a06624420efc3cd0f01071e0db877482f712bc37a41618fa20d52093c4af2419036e7b09546803f2e1400f859d187a077c06d860b1761036e0bd801f296229e204cc06723d1007e5c28c63024e165c06d801f02f602640038c6902c208d42ee8ab32e92094a0b0c5dd15e25d2412f40db824e001c06d860b02c209445f28235038d058600f8c7081b7026457681610bba049c2cb8c690c0e036a0b0c01f02c108269168aa8803f05ec04c83f7003e1fe4beb8247230e0b9c16f91f508d65ba411182090e823c2a139c1eb160508260038205156640ac54a8aab04122af2123c17b003e5f5c3fc81c1819a473c75e401f803e31b20aec6b10aa5007e0ae852102f607048c380ab0bba02640038127093623cc41b80fb01ae034c07f88ef11b623b41028bdb293e0444037912f090617740c382472dce071c29b81550aa2007c408424783d63f247ea843f236905762908007013205ec0e08bdb0bba182430e83e5230e02aca4f811111da23bc89588831122518455582db152a40ac147828b0dc60edc0ae920e838f165c63441c198da077c30589f114f1049e61e817b024e17740e081c70c16489c129824684bf0b7c5db425385be2eaa123c51d0bba1874477913502f60fd40038253048e2edc64482db2e7a1b3c5aa81eb0d5e3f2a129cbe908962f920e3c0070382147404c8af11566447412341c182f6049c0e091870bba489c134851d0bba182c30e80ab11e620dca5e8b44838305ec093949f0222461c055825301320704beb8ad68383049ca4f8007040a177404c8ab302f6026413982db0d9e0b4454a902b0102069c7224127800e071c17f81c70bba14743a881c10c16049c123825e838f17740bd80990656071cbeb828529961d443058acc850b5f5c50482df0649071e00380990bba071c1f28a690ea234ec2ee811905090cae28e85dd0ea229e2192ca3914ca20920e3ca45179a071c55642ff979e311c53442858c161b44310427395da2aac6d18ace84d30b6c5d540b78c16177c05b8dc884bf182c5408a8b18f65324b7d4209841240fa115c6090455094e2ef8511088a094c477861d0b6e)))) (q (q (ReplayFast.packedGroup 6 0x2a44b740db8062007c09282d7003e00c416c80db0c12054c0b3c40d22e1054e03181ce824b00c400f82d7003e00c4097801f02a6018c0188dbb024a0b64543415380c6296423f88ef109e0cba097c2d901b5034e03180d3150200c4304862111de23e442788b1025e151c78796fb02a61444b7f95870e6626a416b89d082a7018c0698a810c121884477884f025e5bec1f38031003e04ac0a9840d04560cfc1c282d51691054e03180d31502182431088ef109e04bc2a38454825f018c53f80d300c6207454540d380c61824069812f02ee464c0a9816707ba05c40b5822a82e30e1c3f641678c12034c097919300c605ac03180d3025e05dc30481532326059c0b889330c12018c069812f02ee05040a986090c4223c40a281170332018c0188f6305b610fc50d8d251ea905c60318a2f07ca0dba097c56f00c61472069c60900c604bc8c9815301a602a40b5c5dd1265054e8c981770bc61884477884f0a8e5beca6589a881a704bc0bb860901a6018c0a985dd1be225d4beb816b11e205140e14153825e182431088f1028a054c0b881c380c629fc0318031022e06641db417182ee059a0a9c6090c4223c40a288ef109e05dc031803118d225bca6c839102a6066420c82fb042a2872054c40d07ba02a2097c12f0665059e03189788297018c530412f8062034c224801f05b2036c00f40d380c65e14304862111f222c4069840d2e49034e03197850c121884477884f01a6091c031817723260d82069c0d323da04ae224803081a7018c12483a314b502a630485b080c7034c054806317b5034e05480d3070e1824206917718e202a4123812f025602a4069860903b23562097c0d30152356427388ae8257100c679969a81a7308c01882df02560fa405484df0bc2308c30486210f5623bc89a87d90f1e1e240978c6905a22b7c304862111da44ac897818703e206c4a8e96e7291255b4069814b0d0e1b4c29e412f825e00c40548c2302560b5c3049181181a09445b5412f825600c40548c2305ae137c30485e10c4223b41fa80a9048e00c40b3890d18d204bc63141678152091c018817104a231e40b38aec82e305c45c4412b98da04ac61180a903860b4456f852119b618920e1c0a9184631a48c085210c4a23c40a282470c0200c49c5811103320b6c591412b8062070c05482471846059c290862511da0fd411a812f15e200c4054824718460fd4290862511da04bc0b3812a82e3059c552412fa25644bc300951d2dce5224ab680d102921c8c3da96d1198a46a40b8812e846b00c40e180a9048e308c0b3852118d2366457880310152308c290824702ce31a46cc812b82562a5431288f1028a02a42d1878b0331070e6118609015200c40e18c61022e245c47882db028a06645a141c3984602a401882db0a42318c30482351689059e1fa88c082ab1034b5989ae815302a44f7412b85b600c205bc2d70ca902a605484f7016e00c400f8b7702ee059cbab812b02aa145c6df8ad882ab1034bf187bd1b7e2afa095c155016e00c400f8b7702ce09d41ff812b1b7e2ad2095c1b30255059e018801f16ee055413e81670bbe2b4cbd18aae82cf007c0b380b7081a00c45bb8d35038509f60b38155016e10342148031003e2ddc30d83a50386177c5698db7155d070e018801f16ee05dcbf187bd1579059e0aa87cf0062007c5bb81b322aa2ac20aac01f00620b6405b8031003e2ddc1d2832d0bbe2b42095c12b072e413c0018f9a82631a6c55e40d795862adc40a847e816f007c0188b7705ae2b22054c4f70062007c05b82d9015217842ef8c5f0152007c01882d5168a10642ef94a10c4e04c46e28bd2816f00c400f82d702ce02a600f803105b205dc0e188db11a259140d88607015210a405b8c0d0a4206a409297eb2f4e5d3431187bb0f6e1c9406b80d311da44bcb7381550ae216ec6078177003e186c6b18bfd177e1e9413e8c06816f02a405b8627053a00c40bb86071b82188c3da88ed225e5b9c6d281491b8e2f7205bc0a9053a10640bb86070a62106401882b1089602dc644429d8062007c13a842107fe06cc49082d50c0652840db90550c4e5e9cba6872301a20d9410d821d1b4e04f45d3880b00164ea415740a982ee591400f801b006202a460685212fd60b5c616427d888e1344262827c815305dc20c86070062007c16b8c190c465f8c47687b5225e5b9c0a48dc7178600c400f841905ae306442c80d104ea10840bb86070c4623b441c821b03625f8c89796e70ae216ec26180a906a6306a054c603036e369c00580a883770b5c0184177a326007a018c03117550496304840d0a6100c60bb8125006206ec13bc60914f246aca659193170905de14e803102ee049412381bb0c0209dc9c58c6902220c941b38e430bc231c21b3c8f1028a06641738b44853b0a742738960853b36546364177824a00c40dd817709ea308a0bbc125006206ec0bb860918460e3c638417782ee0a740928247082e182401881bb036a1f3c2018709195a5a6c1b38c692326185c29f858f23a2131c264879b02ea308c1ee8d590b62229c45785b3225622943f98d150c4a1ed45ba850f0b162e64a21856908ee2fdc0b8877086cf0494123829d08061c240bb84170c1200c40dd91810812345431085b3184630f46028d590856373421188a909c22e120bbc1250c12) (ReplayFast.packedGroup 6 0x179c04240d7800e2d3205fc40d0349007e01894a3003e2f6a042c9490fb1007e04280db003e00c4a1c80d7025a02fa06dc01f0062340404280d7025a307a042c01f0062021429b80db01ad03e69bd81e3077656ea06dc11111fd035e2fb8615250e2b6c21a40bf8266301a042c01f006250e405f808501a704cc6074085803e340418580d3010902fe018801f1a020c2c05f8c2501a717dc30a81b328e2461ca7187f7288219fca08947328ed02fe00f80311a0230cc042d04d003e3404177949f023a461ca3885f70f9e15bc30a830b0366360c05c84cb0bb215243bd96688087120c042401f95be010c00f8deb1755010e61194b1017e2b8c00f8c23296202fc1fa804306161f543d680e90f220b9c172973d0e0240ac78c40bf984652c4631801f184652c418587d50f5a1e4407487411e0d02a6003879480872eac2a680a915da52c400f860d00862b8a054c54d1591010e49f9460803f2eac63880a90bee010c00f830b03661fdca389187282251dc36c86710f5e47ec302856d15bd010e05f8043176d02fe00f804307ba183441e8c8880872eac00f80a9008651c42148ae315da14dcb15895b11b60bbca388ae3293e044420194170156448456b89250bca1b8c0ae40a9800e007c574804387ba183c899401f9846010c0548bb71846010c054801f15c20fd43fe91f5082e06c483682e5181e0bdcaa5971f170d02a61fa830b0ade5f5c8c3949f29c61fe417388570156044408e947723ea07f4b7486e3030a02a405f8aa7151a221454c40bf8ade1f1c5ac8b9d02ae1ef41398fa08153527c1fa87f923ea461cbeb88572dd204742b7818515be0fd43fc91f50ade1f1c30197d710ae56ec06c8c0502ae1ef47794043984602a405f8bb7184602a405f8af10152308c02180bf2242183406c8c89064e2e5a05fd493027502a602180071766001c8908ae9000e183406c8c83064e2e4204ec72718dd010e611804318e21feca258c368087001c61194b10c1a010c62d8c8515d62ed463b85e50e4e14640d8841901b214dca4484bd12ae256c4af8b7d10fe20dc44582e109a603e415c8239169d010e00394b11766001c574800718b2001c0d8949f0222461c055860d013a14dc2f28c83291624944ad86e311b6010c43f409d800e31d2031c7f71999010e26785548063001c635401f800e321a00dc37b2071001e018801f000e0b6404e8dbf013a103400f804302ee018c1f080d300c602745e8801f000e010c0188275003602a421280bf1819034e892942480c7027400f804302ee018c069942512c2258c45288b119de11fcaae8a8b003e001c021803105ae018c30d917314de333c51040d3803e001c021803104ea006c0548425017e018c528409d803e001c021817700620b5c04e85e101a6104c3de8f7f2fc5034e00f8007008600c416b8275003602a421280bf17dd027600f8007008600c413a801b0152109405f817705ae034c2f180d7186202745fa40d781a6178c00f8007008600c413a801b0152109405f81770c0e0b5c30d91731832188c476912b284a2fba069c01f000e010c0188275003602a421280bf02ee0b5c031861b14c6293452f917308261ef42908faf14b102fe1fc958f02ca0e5c6e18cc72cb102a600f800700620b6400f804302ee02fc09880a9003e001c021803105ae02fc0bb9645181a06a45f940a9803e001c01882d90152007c003804300620b5c031861b02ee181c05f80d301ae45cc55f8acb082614b206bc01f008602fc2f181770c0e035c20691a7074a30343de8dc081af007c0218177000e00c416b80d681a7007c02181772c8a02fc60680a917a2007c02181772c8a001c01882d717e602fe018801f000e09d402182d707f2186c05f88051abe35847cd40a981a6007c054800681a7007c0218177000e00c416b80630c36034c5098a07017e45cc20681d50481034e00f8007008600c416b80630c3605dcb2280d322e62014b008a5681a7018c00f804302ee59140698a4f181a177c28a89c32fd5034e00f804302ee181c00380630062108417e8397017e506454487e714e502fe3e781b703f1007e00f8bda81530b64018409d88261ef429097e2803f02a404e801f0c1202fc2f1862111de213c2a3812f0c12178c31088ef109e151c476912b00c6034cb7f8db309321ca48c940d393ae272c1bc8db2817f02a404e80db003f00c400f82d702ee02fcaaf88ed2256509447780d32dfe36cc5f940d382ee02fcaaf88ed2256509460740bf82ee181c03180d302ee018c05f40d38bc21884476912b284a295204ec09d01a604842f180310c121884477884f0a8e0b5ca6589ae8243034c06dc06304ee25e2069c12b013b182404e80db02ce178c304862111de213c2a389d4813b036c304816701b6034c05484fd0bc605dcaaf88ef109e3c3c0888b3f015623e445891350062007c13a81210c12018c7e984210c3604943d591490dc6073c3c2878f2dc2027422d83392bb6277c0b281e704361724a2e82d30eb6589a092c0a91865036e0548063029636fc54540a98c12036c05481250bc61884477884f0a8e1824097d4cb037626ba054c0db0c12018c05481250bc6188447788f9109e22c42a38155093104960318a788153036c3048063006204bc123828501521884477884f05b213f424d8bd113c902a60318247050a)) (q (ReplayFast.packedGroup 6 0x57c294876d0352399a054c2dd05be033c1d682fb0f8e0384294876d015242c2070c2df05ba033c2418097097a038423d82fb075a057e1a987691cce094485240cf897a0b1c16e82df05b20384241842502be00c40318615299e17cc294831f0b3611ec63481e30c6e58240ce80cf0fee1da416893950072390424d83410f0a0014260869b164913062028c2d0bde5e1a24dcb17076e1eb41c743539baa0d4c24d908e897b1094192d2a500610bee17d83251736275217dc2fb13350ff607980f11bf10e5e1cb94b51cae1234842425b87fa1fdc12d4083810630f225bc31b1d8e135476542d189820b4461e4445888a30f224dc497091a42420fcd5f903f10d761ae9606855b37b41564499a36645d223fc5e922310e2617886b505e50ab62c68c6883fb11e4326864b08f6003c0088fce8363376415681fc834b0e0c5dc419983320e2c1c481b0833306641c381a487474f7cbe7429d8c2a06d42fa87cf2ff220b4a428bd90ff618dc1d184eb053911be2c6846088ab0bf420d87ee88970fc42c444498bda236c08a85370eaa21fa223c5f7250e10d4b27805903c910c65f28c890f2231e217cc61105f110be2068e2a878f108cac781e302da0f1a215d53f1749099e13386ce882f30348d78bfc882731fc60643b7876e2d52204c11316c50fbe7c281891ead0fa63d98a8a87cf1924c0c43e5a2c64be21e8c93b2b850ede5a38791162d0ec61d883b716022d021dbc6ef0dda2bda1d8cc5d15fa1bdc5a943a58d164c7a089c113022e29fa147cbe502260a3a1d1c62f0b010e5e843908f0912396a1c8c22d125106a6040807f03510e3e75c923124c90e167de8e8f03123df21bdd24706f642bc3a390a886f7491c1bd8745214d0dee3a1924686f312ac9ba42fb85f62cba1b7c3f916d10d9e1a182fd07590d962b38d6a86c30ec472d4353891a57f219fc98d24be26f219cc4b30d9d0cce1dd960c865f17d438842d185a23d4c4178912865b3e2c71b81891eb90cae7c481891eb50ca61948fd10cc63f12194c6670cca3ffa193c4bf25dd0c961c5838317e50c6e845909d09ae3b320b3c167238d0c16182838b07062fb2182cb2907022c7217dc38b07022c8a17bc67705d50bd65a5869b16450b467a982d10926121473b42d19cda123485942b9a8b611848a18094855f1704774405580aa520214ec61513ba19ec29741bd87c206f2147cbe5022e29f2142c40d16d909f629f8545028509de2fa8c8c84e7328c31f41fb8816578caca41bb87c61034306838b1c5607ec3c1842f03765272138c11307de5982128c48d09264264967908c8493184c3fe85f30e35091e16b8b8481334d7c04c89d884871464b3f4241a34602bc51d42359c6e3ad40778f028457193c7cf8328844f1914b6042079f6a426c0c58f74840b08147a78fab031e3882102c2051eda062472f4205831a062c70941fd9bb2385c0c78f4a83e3053c0a88aba83cf33f464d81891a2d07661e8800306750756198831c839f340401841cb896e48420e1c60f029e241a0ddc6d30ee6197445c4007800e3b5a0dbc00718b106c60038bc48353001c4cb41a5800e2c520ccc007165905de003852280d301a402d84c082e318d4260416b81be05ca0b3c59927d1059671f816383123d8a0b0c17322cd057604f952482ab185495294e71929054e3de83831f59052e0a58a15016628820a5c0af01622bda09dc5f72af904ce16a8b44825f102c21888a9226a04b61038c70825709c454e41298146032a092c4f927dd048600d811d8b2a31a206dc01b01a731a405fc5950061006e00d94a30061006e00d8bda810b179c41040638c2a21a200dc0632962007c01882db01a6340405f801b284e044406d918d01560b7c08e8b85010a31e460386ef110902161f487910bce50ec0428951181a221c377828e81b70fa459180db168d047616b801e80372bc45aa801b181d034e03194b1003e00c405f942702220b6c2fb82d7063a034c631853711fd034e1fa91f50736007c16b9427023a04a408882db083a52c416f8d010ade2bc45aa8b9703d6034c090894f0bfe519cb9f83cd060a1f0c99d869505a6016481a4121972e0b7c644918d07ea17dc0d98c5f04f61c74ae285190de20ca46ba80a31f92152431685d881a70b6c5aa82d7172e07ac1f2839b01a6253ca33973f05ea1ed4435831a81a72e5c6448c5f0e3a1bc482340bfa84e0474094841d0ff6067c482947c80c700c400f8063184604ac0968615084a078c0b18c0480c702fc6118031003e10840318c710b365e644549135040d018e2fb81b3080651c4a2080630fee09ec0b094110e0a51da05fc031003e02fc06987d51002308c092812d07d20482092c15f1321034e05f8031024a034c00f8caf025604b60998abc82570f74090c60f0241049605f8031003e0cac6198bf3195e51c43069425159230a44ae81570a6e207c2bb41218396301205fc0310b3602fc3ea88010f5a089c63140bf806250e456f8c23006204b461183dd003e108401880bf282e0efc390812a817f308c00f8125172e048405f4125824a00c2096c3dd003e108413a9451043604ae2058d6f0861049610282f3003e15bca9a839d024a1dc404394672e7e34841214125803e54d420187cf084217dc2b781b304f6571461b89210146152431585d882430e7417940db8f22) (q (ReplayFast.packedGroup 6 0xb9417e85290be6087c28482fd0e0e4be4aec411d938226cc4b5811d133d055e1368241003e5f5c634819103d200c441482e505be05fcb31815712da272c4da811d134109b600f8c690482053c018882905be598c00f819103d200c429488290ffa0b9416f82e704a60abc074919b266e566a129cdd32f76242a0c8c24103d2007c01888290ffa27bca13811109a60924634814f032253bc773885d02fe051420d97450329064600f8031049231a412080d90321090600f8523006107de0bf8dd3249233620f4c01f006220a456f81e9006107ae9ca8ec31a62466a0f4c595024210120c1c01f006214a417382df05ca20a418597430492060c5a281eb1709060e07481819f92035471480f31de904762f797152591007e0188241083e0b9400f811d22b2033417387fd0c2a5fe414e965704da103caa985f10306105429381e904a6164c2cf81811d721eb4947851b052647f4be241818f0a0edc1f8851b030207dcbb442538a0201fc4f7948f04a5149e172801f023a03348ac840f0a4e1404758452785ce0b9400f811d019a1ff41209159081e3674bfc95790b26167c7549395052647bca3f829923fa0fc4ac74415a2b237da0c1c241003e0b9408e80cd22b209b40c18df6881f14ac00f82e5023a03348ac82e70a4e10544f7426daff20b9cabc82df03424cba129c3b7138d090612082e5003e047416f82e722b22c0c5118a9315f217b4b4397c88483094c08e824084a700c40c182e5003e04748ac80cd05be0b9c20a89ef0a4e37dcb3a96491d3a166406c8ae32d3a340c506418380fa02042cf89ee823b00c40e782531fb604844f782e5231a5ba4bd882df039e57b4173811d00fa01fc549859318d205f46b6411d8306463200fc01f13de28a417282df05ce06dc59c8b7b00fa04740668a6d07d602bc2968ad12af24cbc6fb411d9672073c8c680e915a20364298401f836e0b9c59c8a290ffa007c172811d2872166c14e841f291e29b45bd8bfb1892313c5e981af07d6103c3c8826c823b0b7c0748ad105ca28a400f80cd01b229b45bd80af1d39007e00f811c8a63061c03e8183830637fa296c0d901ee247441885ad1895090629689ef05ca0b7c12080cd00620b9c293859313de2c0c03e8df7265e59d4abc8e9d07da23dc751814f155114b620a80308a4f061c04b807f1bed1046693885b109e064417282df05ce149c03e841105be064452044119a4e2d6c42f883710b6213c0e880af2b0e104407b4527960e285cac38af281330264933419185be0b9c3fe801b13de053ca1381110c2210645cf841b28fa0ddc0c8807d1609148e4148ade882b105417282df05ce167c29188292fae2bc454a8aa514221c0404092d08a470b948e780cd0ffa3af2290c5011899105620281d105ca0b7c1248520880b0b7c0e885230ffa1d0407482e50a4214a42cd840505ce146c1cd97430f5a3be477a8f07062a2f6a202c74118d21f1c5cf8005082a1014aca885b18e257345c2452383a2510416f97d70a43473c3a095f083f310840fc451fafaa404228ec9d92846499a28bc3f323e914562c683b68a2741541794483aafe0bca228c48308a1113e241844e88db120c2364177890605da288c6af1879125624a8c3c8103020461e407b80f630f203cc079187914062898c3c892f147c61e4493892630f2248c4911879123e2478c3c891b123461e448b891630f2244c4891879121e2438c3c890b121461e4455892e30f20a9c15102a5077e1e781de82ab0e4c22a4137826e055213dc27504f5136e25984da89fb061c35143a5809e0e921b2c19d06c90c9e1328326803f0ac400f44f78f3200c212dc25b006107661e181d8839719b40e5427784ee00c227ac187205d05e638a817889e724ecae944e787160e1c1c08b08867f263419f898e89c317dc943802f12b1137e71a901301e63c020c2d61f0676413cbdb8184861b465c18687e483b7076ca4444db93de166c03a44d595260364581407f80fe30f2120c24122b22d5a269c2df01d101ae352806b0c2612021fed6f307fa5a2474f44d18856386a1cbcc3d0d460ebc04b8396899f016cb1b92b502f90f1e1d783c70759131617d91550d45130ea6b847c89830454614449ba2be31b2212c6a50d320b421a9c209029e319a133c4bf04cd0bde26d95b484a34c2417b8462835317d4018415f987a37bc801410d8ce6484a054c07d01ad0136183810d009a13cc280870d015230f421280310b3e44dc0f188a301c22f2c6c9410d809a13cc28080a9187a06d430b810d0d7a11cc0d4410d8e0e057ca74404d85be094408680310c2a013421281e305b20382026c0310c2a094402691a5021a02a461e859924b222cc8b487ad090212ac25483a90962191416e93931c820c7e1db8ff0860f1854018410d815230f4031c59f0061013612882dd015230f4212804d00c600c430a85f3254a166492c87c703c6037caed918b1796043416c80c6821b10940f1810d015230f429381b522d210d43d683c3060e228c96984c705a21af4360865080c701341288063000d013612880a9187a149c21280c1018601348fe859f000d09460548c3d042f164c01841a9815230f40d485270fa6356a0d4c02d1ab5057e49d972081c356948fe80c6819f1cc435f82168153033c05484250e6d033e16e82df019e0eb417d8483012e) (ReplayFast.packedGroup 6 0x3dc41a81450a4e065a06bc3a71c5a02a627381a4800f073c07c89ef033202a41d380d700fa38b48c5863b00b6078430b8006815327bc0e7819901f2097418e80a91c590c768c594cd0c7509760e783ae81f300c494394170776447c07c8105026e18542fb8bc101a201840a48111063a010c8c389ef039e0bcc2698df71c5238bc17480df059e0b1c38f8e39032621144249135106e03f428784d70cfe09748ea8b3b161e1f745a044d380fe134c1d784fd01ea3aaa2abc5f707960f0c64a84348a6716cc2e04527839e13f207cc5f70c2a03e209bd1dd0abe04da08bc5070ec60bca021c04300b61cd431d9286808718549bd81e300b20eecb2940298052242448788b7238620ac22881ef022e010a280c0910b1a47f21d2c5f326890886951846c84231b3c01586c6813b125c2808c5c812b18d43ff880707ee0252015c24f0055014e2dd8ff8809f15fc741402b8cde16d40278fc904c619b4334866b0d861b14322822d00a6427485d90f520ee00ac9e588650e76027498983451e7245e4108409d8b6a013c33480530cda1b1413285c080a71b0c8bc805280f3421c847826500f1014e33785b5009e3f24131866d0cd61b143228653045a027498983452faa4f3c2a6856f00a608841088f251e7624047764221a0ca41ec83c8fa524d641f4343834d0f7d08461d28e83213e240c93590f680a721cc8e181ef04224284832909f1e4a3ea436982b700a649ac8514211862a406204ec66f0b6a098c336866b0d8a08b404e887323860994110409d84c616d433686c5045a099429382110139149e2ca8e4e842314cc73a90d30092240c3458211081e4b941a385271f6514ce02b88f5257248d41a3840f2b62161c70f84891f61149e2c395b088a7149c86142219f92153420293cb013b421c84780798912396a027c04f00f2093c7f240798d8a01e2027c6c5009e01e636186350a65013e32286c5009e0d1436191ff0a6619a43358f970a5e1334131866f0cda194c116807904421bec2ab8e671d2e39cc7248e7f0da600ac9e5886510da1cecbf791c5013a4c12110c2651d3101e603780790aae0884866848921cd088602486530442423482b90b92796219439d92352572433c1a385628443012424490e32132416c34586d327962194436873b101a4714107809d88a61e1c04e404f8d8a1b0c8ff85330cd6098c337866d045a1bec000804f1c123cb47988f1d1e8e012403f8489062a3cd498385da809f19bc336866b0bba01e403f80ef206219bc336804f211a415c86582212795013e027866f0c8e12247fa85df27960c5444c8865260e0d1c39d8563074a441a2efcd7d20b63b14bea8241301917767338e971d3239cc72483a5005621522edd26b1e910baeabc81e505d620020f4c68f0ee607a21a5c057069517062e090ba8b2b41bc24490708aff165485e45358afe11e204ac0950a69171e31986d68b8343442448e808b7738cc24490048b6b1b0c2da8c6c8b6f38bc2468ff68b6b1b1424b45b38b6612142468e6e8b6742d42498e788b6318d429545af98e229e456f8b8520c2308a1b3c367075d168e2d18e67214a123422a9099259e42b22d6ce2f092238d22d5ce11091638322d4cf591eb6115470545a58b52169424984911cb916a68438e5b092a426a2d2ce5708aa42222d1ce67211a124c85245a19fda098471a459d89263fea2cbc4451ff11656244849321a51646be0912f114e10ccb59838b15fd163e1ee8cde8b135f041f1912f114e5dd21d9c3b318d115de87c8e9722021234bea90e28ae350cc9b1941522e915b62b68485091a39ca2b6ce7f092642e2202c40521aa3a1424490be8ad7108492a94692495157671f9003091240422abce9521c21224864455586f214aa2a6cfc92fa200ac7354405880a42dc2468e70880b124c202454b8f8e00146c584b68a7b185416897910a7a58222a3ceaf1d6212346fb44b785be2d2a18dc48f1c650bde18d82f7096d0b961728e328a7f2f8408a8a4a8a7b059c22f93d50cee5daa260c4c114c114ae295853d1ff61214803453d8922122c7fb453b9fd23f9c2438fec8a6317dc018452dac0e5712295d0051ff2121c80945279d12122486c452384ea10848aa881a8823025c208451f8a5600c2276c2d90e5a356c8b044d38a560ebc27e8fea809b027c02680e6882b1114717404d809a03921becfe91fd6123471641a5867e069458c837d1615069692f81a488231b3c136401b803631a2207d0c121ae1224743424181460902172d013092a3fe2136c26d05c9101673d84851d090b9e77e848f1e010b967178e35090e38c216fc7bd164509b61368ffb0912401a136c48f092a3fda124ceaf091e3aca120c4ed099508868a083a4843f184c8e841f781d2039c03097f883d30d641a88940832300242324183a03a400c24884850a3e4092075c3e701d5055e7f78e39031a3e320aace8d21da123486e411da20a43f43a29106803f007c01885290be61ff40aa86370482047406c8031003e5f5c309841118d1055608e81e9003e00c441482df136d047600f80310492007cbeb8c69032209040f48183006214a441482e505be0b9c13681570836047417e83f10726087c0aa81f703d6094c6d7844b067a15ac8cd415583220b9416f82e702aa5eec16f82e702aa2c4c1108d2b07260fc420d8031003e))))) (q (q (q (ReplayFast.packedGroup 6 0xb8406d89ef284e00d400f80430176073c0d98c690b3203ac02687ad028633ac69681071c4632ec152841b2a7d0136026801f0062036c03682e1231a0a842cc80eb18d2022414b89ef284e00d42fb8043039e146ca9f87c7023a077c21b823726825a5425f84bb046606020efd42703664b8ca3e411d8b96496c64c404d803e00c406d806d05c24634150859901d6022414b912113de509c01a85f707ea073c0d98439087e18d4315811d009a0a6208ecc690f8e0472026c86f009a2c4c44d9341084903ae8909427231a00d40e7869f020a133c0bf92431fbe0cd402681710a350226018918d00da0b5c0218593015631a40a98baa80db00c406d89ef231a02aca1380430176085c634806d0112053c0a9826901d6077c2cc8cea83bf00d470b8599248503ae1fa81cf2b1a21bc17e839301d5075696b81de811306cc0e783f50176010c018918d284e17dc06d821700da02242cc81d5072610fc3d68ceb1a5a3a620eac41b003e5254315829910de0bf4075408988360b6c187839904561664315829910de0bf41f387c30f52192c19e8f9f066d01b610b8c6900624634055804300da09a4044815381b23934afa4089842e036c0e78c6913de54fc0e78031042e01b413482db01b605fc8c6801f0086385c044923f0e7208247ed8ef080db085c06d81cf02fe31a401889ef284e463401a801f008606cc176841d0b321f1c036843f2a7e054c0ea42379c36389416f822587062af20eac0051c2e3e0c16f9341097e33ac19b893482a70afc7c080051c2e3e0c16f84bf046e3e2208eca9502a62af2036c21700621f1c00f82ed083a036c0e7817f18d227bca13918d006a17dc1fa81b328fa07541d58323044a5ba42928d9d25c646cc16082c3030201b4133823303e210ac08e42339f021f1c7c48233096e0012036c59902fe01b413e84a9050d08961d5841d00860fd40e781b32ca6572413d92e3193210ac65e412380ca218a021c031008604844f7404380fe164c021807f00fa061c8c69427006a073c0d982250246166413ec43f086e367413e921b01d2050c16092e284fb10fc00f87c718d2001416f82db0d75048e03f85250a3e089402180bb18d201f409182db05ae0ec438e87c705be409a091c1870a4a048c0e78c69231a509c0d980e9086e147c01a859902861f1c1cf832305da135416f8cf90549048ea13918d02465ec417083aa844b010c0c381cf017631a403f807d231a509c01a85990f8e0c1411287ad028609f429297b124360b5c17083b705be13547a243058c5209f2112d427024601fc0218187039e05fc2cc801f017631a403783f5044a1524324864f0e2e0c1431a917b0882055c20e849a860b1f1c0c3817f00fa01bc002841305be10ac16d8f871f164a7c3a18156844b509c091804300fe061c0e7817f231a00d42fb806f07ea06cc13e8635094611041e5841d0bb203a405182411dee005432582e1044a01b213ec043030e073c0bf87c718d201f400282df08560b6c7c380f32cc5010e03f807d030e4634a1380350bee02ec1fa81cf0366106c2cc859318d209f4220862b05320bf4091886f07ce1dfc8ce833d00060cdc15093930bb2010c16d95c6853300d40a188bf24860424083836b198e0d8c2ec91b3054a1b7c7cf427d830e0e641c987ad076e490c54a814f1f1d045e309918d284e00d42fb81b30bb2010c13e40bb814e007c0188121230e0c5c18280bb0532045c20e81cf0a9d045ea4f860307ea1fa43be85690f9e06cc27b947d07b211a408b4299a93e180c1fa87e90ad2007c0188121230e51dc33887cf0366146c67887af263227ac1e682c305321de424c4317814e007c8c383050c061f3c1fa81b308d65714a3580a1062e106ca3e8e1d13d50c5e053801f293e461c182860307ea5714050946b08d61fa43e781cf03661df41ec841d05da09a463687270e023d0a182d44b014f1fec018409f814e027c8d0425d9c9a54720e1c07f2ab506de1db8511086106be2c68030834b4adc0d64199862e2f6a0cbc6cf005645f209bc56d08a5023e205808e8233037c38f405b80b6140208bc35504fd00962f481150a6e18340d7814f0832349cbec8c351822216c42e87b7109e236c0a2881f037e15440c985750892198c0128489089e20643c940f98832070a07bc9f512f228044df81190a6e23fc4df40c18be216642b385590aca5dda05cc59f0b365e42026c2fd07260fc4bb7844a808706cc1f8841b05fa18fc15280a12b89001e01880db000e44840e78601008610d446c9417017634141744043800e18541dd81e52cae010c06084a7009a0662021c007008614a40cc404387f6001c9c083bb0c2a078c08281372242073c08b867e800f036c0188007027604d409187d707f6505c30a81cf033213b417480b90aae0f1c30a800707f6505c09d8123039e04d43eb819909da0ba409e965705420aa4a2080432b1a03dc4f7851d2f6a065c3c2923d00fe10547178e3716562d2426e978681ef001c1fd89ef039e06dca0b813b0fae048c09a8305075a010c07b84ed05d20a84716851d032e01fa07bc199036d035e03f8e2c800f27bc07c800701ae01fc03e80f7032d06660e78388832f164c17a40f793de03e400380d700fa01fc0e78423166616641d784fd0f5a0c7a06bc0430c2a073c05580d708464a940f180d10292) (ReplayFast.packedGroup 6 0x5e680285bb1c663fe424793d520263d640c4835480bf03ac04e805f0d964dd4bea82e480bf027407581af2eda05e402f847704220b920bcc1af2eda02fc2bc809d028603ac8db847d1f9a1aac6a282e52d7a05e220acdd324011046074849b0e023b947948f17230a3cfa1ffd0811e7a0adc87f40b58ca21cbc05a4027804e4622049c03300be128404943f5901e21cc10943e98a262002063c0c7019a028c19443e5989a31b453c83e104850f3662683cb98e231b4a418a78878f5e24b4b41b998c62e1453c847f1845027e05681b922d900c604f8030874b0e94018432f865e00c2175c2eb00610ec68cc8030874f3e5c018405b80b600c21cbc53d00610e262d88030817302e401840c1818200c20f5c1eb00610dee5868030843f087c018436b8a2a00c20fbc1f700610d8e433803080d701ac018435589b600c219fc4e100610cf62678030855b0ab40184337a33600c2194cec300610c7e2378030863b111c018429d853a00c20b3c16700610c5ea368030860b1f5c01842af855e00c209dc13b00610bde469803085bf277401842cd995e00c2161c8cb006109f633f803084cf334c018425d9b3a00c2128d427006108debfc8030833f067c0184233b01a00c2115d57900610826a8f803083e3521401841e5a88200c20efd417006107368c68030832750e40184181a6f600c20b8d287006105be0f2803082a7495c018414da34200c20a3c6130061050e3158030827b18a4018412b8b3600c2090c5f1006104763fb8030822f1ff401841078a5200c2082c525006103fe31b803081d718d401840d98c6200c205bc62f006102b62f980308153122c2478e86805302a4056800100621f3c2cf84bb0b32128c25c84af0f5a27bc0a080b7005233fa062c3e917b500a6001807d00e234fc26c8d431a960ca401486832b2102de64b811317b502a605480ad861600c431a8d7f000212ec25184b9095e33046e58de5143e36f2054c0310152166400040a9806204842e181cd086a00d42e583cb0f9e490c0f180010b261eb463489ef1aae34b40a78d18812b13f4285406da89a00c201dc03107fe17dc01d81cd01b627bc06c80ad00da0b5c14082b109620ea4716807f0b3212e416a82a101d500ee01882d505b202b416b80db00761b3c2cc80b71a1a025401883ff04ea17dc6ee913b039a402c09e409580621ad403680db05aa0b6401d86cf0b260b5c63480a9074e03640568ed1018a27bc04a8fea807700c416b80db00da0b5405483a701b20ffc2fb803b0b3248a42d2403b80620b5c06d806d05aa02a41d382d901b202b41ff827505020ac40758003272e0a8c15085072fb60bdc68696070076317400a837b059a402a075c7ad1c820edc8248e63215641ac00e8da10a19036601880db07fe17dc16a80970b3233ac21a40a981520cfa05bc03107fe5132056c0ad0062036c16a80972cea166462b40ad85ae02dc07580ad05aa00c4a2080d90b32119c07f81050ead03fe018859907fe17dc0d982d102e218a4a2994771a46073206cc03101b627bc06c85a7072e18d467a40ad806203ac06d806d05ae0ea425880b713de51041ff86130b1a164c6c1846705aa0e5c3678635015a05bc64081470b1503ae01880eb01fe1664082d4d72cd103fe01880eb01b616642c984810022315a075c03101b601b416b83a9096202dca2080d901fe1d9407540ff8062036406d83a90962510434b80eb8a5e169206cc03107fe119cab78250815b00c42fb80ad0c6a10d432185a4815b00c4a298cf529ad01b603694e3036601b43e780db07fe02b429185692cd102b6a4f806c812b025428c8be51842163c56e4095989e2b442c48c14812332846528cb480db0b5403640898b3200c2036c2d905ae036c4f7880109e9013e03f849701fd013600f8043039e00c48c694270156044406d89ef009a013c634806d029e054c0c982691092025c41b8e1701fe04147ef80d9013901b6026803101b627bc05d804f284e463401a801f00860fd40e781b300da0b8416d808904560c3c1cc80eb01224d046fa83711626250c3e183e50412089c04a901681231ce410486351d05022613482e118d2007c0bf8089012205440f8812b092e3e52048c7c71c4e389431a8413092e387a044c17f05b631a401a801f0122099402f8739041202242d385670b610226a9f8fbe80db509c02181cf012e1b3c0568e8f0b4e18d42b384df13b60b42027c04d0062036c00f8043039e013c04480970d9e01b404b89ef0086385c0a68107224202742978e32820f025c0218c9d284e463401a85f7017606cc083871d019638dc0518117082d041e04b86cf1c6a327430980d9020e38cc2bc849125a638ba083cc9d1dee4f6a06cc0970d9e38d42088e3109f2122c719408980624634055804304d2022406c825c81130b6c00f81cf0e720824816803105b6007c0268739039e082431a9017039e03aa027c031009a036ca13918d003e010c0e78bcb1bea022417082db04d2588c02780eb892e2b72027d4271bea463430980350bee010c0d9858d0afa490c1cf804f0796175465885c728f9013e2c2857d07ea073c0d9858101463bdcae292d30e7208240274089809a00c4a138df5231a036c00f804307ea32742fb81b30b1a16142c0841109e21ada036c0ad1c6901360188593011200c48c6806d0542)) (q (ReplayFast.packedGroup 6 0x19c0d18e41076e355211ac12127be02fc2c083cf0782046ca8282b90686019c1d5839106d635520a5cfe130460b42090c12b011208d4090412985ca11542ce4121811206bc09580970252052c71781210d9e0c7a0a5ce2f027a052a090c12b0112025c0948e2f02420c7e71a849105ca03ac71f41218256022404b81210ed638ca090c0890242143c97780fe862b38bc0d78089020e052e719812709225f5471a4129811204ac06081290286000411a80eb012e05ac18f4129811204ac4f7807f0ab2159c060814301120004094812b01d6025c18a814b09160c7e9778e34825304840d992eb1b36176401c8128829706bc0448c9b1c62276cacd803902950c560958089012e0304189c0eb1c6508d603f8081133505ae2ac8567013e116c21c81af0112326c719814b0916566c4ed8e308297156409085d91b9e4e12060c14b018204ac044801f02d507be71a848b1c6105ae4f7809700fe38cc0adc49718d9052e09589ef0112025c09e80290296482403f8cbe8297030400f815a8183159c2b2812b0112025c0a589ef238e03041d783ad2b1a0dbc066807f239e37da0a5c14b005204f46af9208818304ac044809713de030404a80d682b70224297414b825602240a583af02b5052e0958089012e052c1d682fb0b45052e0a5845b02d6159c2b282fd046a0d0c0f791f1272a000c17897f322aa175c8f141efa72a1c340f742358256022404b83bb046a0c46188830b881e0c2c2468e8e862343c486c848f1d1108d60d7808924aa49aca0a8374829705ac0d785670aca04ac044809713de471c11a83af075a0d9c1b783fb019a01fc6fe814b050e3a3c74492550617122c2074235818204ac044815b812e056a0eece5b1cb2122c72e416b835e159c2b2812b0112025c33686cd17ae1a640b591c71e360774060815a83bb04841d6836720d2374c18380fe82d70224367866d0d9a1a4c5eb8699035e159c2b2812b08b61d840ee9001075a07bc1b3976b2eba0dbc83482e905a605ac12a41ef82425fcc1bd80fe83bb022409585650ace025c0ee81ef0b460a7c9cb945f05f507be04b834102b50776044812b012e0dfc0adc0950b45049e2db8485092638c2084c109069a0d248394109967a418a081cf15015a03fa080cf59031e3faa07ac1130a7d01ce22b8152803301cc03d80190a660404bc680391c6e405424680f51da9040671b812b00fe27ba03dc073003201ec73c8e8109163a2a03dc07b08aa123486d407ba1d6123c8684047805202dc09e93d5007a159c27c84e9024e05e43248047021202fc2a4400d820e02dc09e80bf0256117c23086490c8e002c00684cb0a9205e2039c0eb2051012605b813d08c2117c00586490c8e3f042658178808f00f408489592f59006600c80471c6e125480f40478d2e011c3b48210808f5f540a38697068a46dc6a68235008e15e407f8211008e00240078179020e132c77b864705c61b32023c531015a0322011c76b04210066080802300e6011c8d8815b062642040248019045a01ec1888fe327be0774bf981af1ef63b6423c941513b64d8ca19867d1f763cf41ff902706a2040c04d83f4803346c48408d4d08ce608c9358fbb204e0d441ac887310ee470c42183150ade051c2bc81af25ba4b4c9ef8f7b1db2417448f80190ca619140f7847d0616343218acd4d062a43ac4ed80f31e790c4e0ad821fafaa46dc00481af2f19056e01190c50d2e040421b8023218a1a5c1a28f2f008e03cc85d41019ffa1b2c18f800908fa19140d7845e80e7376c0398db4808f008c7378e8b0cda1a5c023951908c5011e34b866d196e3534bea91b7068a00247038465043e13a42788e8101e237ea011c0471cde04042c2802327aa0cb42294023820206bc9ef8e470cb616147108583204e15e40a3856f196e1aa46a692d31bf646c40118e5306220d6443991c303de0c2c0f48e932556130a080d2551ca6276c703982324d64d8c71090271d220d4415b8c050ae22eaa023cffd00fe11546a68453062a119c234856f035e160c2c293df204e3edc7e497d12362011c32d823f20ee0d441ac887310ee470c42181ef25ba056c1858f7702020c4a234cd4d08a60c54233925520ee276cc11926b26c63ce47db902721e60adc1a889b90ae227220c8c47b032211e2233c0bf0256082423d81918c8a0642229c9ef025602fc3564315816e04f4274831502f215e4225c47b08f20044bad4449896a2202223c5ab1c1d10e609081b31b364bac96980ca815302a473e845521ad10de0838210884b123c2458e0e882f43940549102881f437c22a8e7e880b35c461143c3875e0dd41d64385824202b49f74315824204f42ac817885031a5c1084259a04a38fc24a9002838f174c2e8855b264905e62ec8029878600a20b3c06f08e211541c240798a82169a02fc05f3046059c02f927d0ec6027498480eb05a219a48be942d04221b3c20782811f9a1f543ef84050ee608b4168825904c601e47e48179062a199445d416780be608c075805f0ec602740e381671b5a025c0f6c2650a55059e80281c71c6616ec2478ff92026059cbb68565285a084434c8fc9035e4064140867d1fba19948fe83471811071e09581a12eda0b947fc89470b75017e3b1805e8313071c005895882f315340f68fc880bf027402f80eb1f0e05e46d695290a55) (q (ReplayFast.packedGroup 6 0x344f7807903ce05e40d881c310c60ae48d8926b2696028e8ba96d680f3147c169403d801a070c28f80490b4e150c91081c30b9e00a42e9800d0a3e0c3c01c80490b4e08cc2bd854304da1d7c05a8079007a27bc0d883ad075e15840518014816b033c01580b480f3151403c40a38146174c2e780b70052070c28f837324760ae2051c0a30386041c16c80cc814702dc09e8029007a0c3c0e1800d020e27bc0d980cb039204ec0078013014617640be8193036105f62be817c807b147c01e82d3b0460ae601c830f0a3e03063b5826c807b00f4b998039061e070c00689ef0a3e06c4060876b0eb645d48d8826c8183070c00696d6807b5ccc005830f0386003428f803d0b4e012616e8120807b02dc09e800d020e27bc2bd85870362079c0bc84cb0dba193c32586df0f8a10841af82d28073147c083832f007204842304039861e003419780c10a3e041c4f78009007a00e4075812108be191423e891b00920ae471f40c1820e147c3b380c100e90cbe16e81c2861f070c006851f05ba025a0e1cadf0c22106400689ef0a3e143c38081c285cb03a43808dfe83fb0cbc1c6916a83df1ce416784bc83270b741d74183aa7e3002084d00f16e103265e48cdf1a5900360318183021200a405b813d025602fc083800d08ce0a3c0fe400d8212060c09580bf0036041c0068125019a032417197e504d9003608480bf0036041c0c991cf06920424083800d238e0f041e98f12832704240c18345199200320c1c76b0211043605685070ec603fa084c0bf0212064c0f7812b030604341578769024e06ac0d082e4821b043429583370ec20a4e1498c4c85cb0c9c1c4803324264d6c1f38370821302fc0f782e5061e06840d587c718d20c9c1c48005041600cc2b9935b02123012187c769024d0b9605f87c705ca02fc0f7812b03060abc634810d066e014c0d0852103e504361878449021a02b4284430fab36049cb99978c85cb07bc0958187060e03fc05682e511020d5418842e5860e07bc02981a10f2e06040f780530a5601641328f0c83df02fcbea82e4830704ac0f7979d061e014c09581ef039602fc1938182861f07bc05f97d483df07bc172c0bf08ce0b920f7c12b017e061c2958039228611949ef83e7000a0c3c8069005200e3f1c0f781ab0342069c7f4820b1eae009e1a68026861f14ac05f812b007211941f38005228631a42b9820b034606840ce814b03de16a48099019095a38ca093c1ef061d014e0938052869303ac031876b02bd0d167568eaf090e3aca1a1c063017e119cbea8128865743a487e848d1d3505660ac831f0523007c6114159852210340ac8c4c852329e4135c26b042e1482135c31f003e308c634860d0a1e036c4f781b3063e1cfc206832d029e5f0442d912f10c2220c89a88a712c231341958c710f9e04740f2840328ee2e1437180b307be559ca5682911b5210145d5826b1f362f6a196cc69065a31c408e827d15bd0cb656f8c4d125a1a6c5c2836318090cae2f58deb2e465874b0286f328c90c7e626851918d90c6e24b89fc86331a04359921d06b107be0f7848d08aa401a172c37902530b9409485ac861f401418d901285eb39cc22a90c68197366c06581708237046c02342b987de123c195428f9a9234f424384951a820de464d424d860e342211ad1e51f2508660198d5c84173e147c4848b1f0d05a6126816883bb13a40bc40f5851e03d4377840882eb107c0bf416991be0c3a081c6cf09661b3c082816905c21b3c08282a9020505a6157814c829707740a5908f08aa42420a5c48f091a426a054c44701523dcc2468f7481b3064c10c406780ce052c99b8121000205540c9816902ea050c06c821904164fba10cd59b01cb0394b998460841700e427884652a0a192410540e5ae6648e4072945b074905d60a59823266e0c420aac1210b4d04060808e328153111c21284551ee102760aa900d091e38ea033c14b266e019c2c2831100ce15f40a38001046a052c99b8121013a118404f817522ce566a04ec0670b0a02fc11a814b266e048493c809d087e3d3204ec03d028e4f7c22180a9013a0b7c3d680070432499c1b58679071e262a10cc44700fe02044ce89950432262a054c1b5007a4f7cbc883411bc2117415c809d85f60df2033c23502964cdc09093df05ea019c2e485d7055e02749bb87b1228619dc27785a7206e068c0548de12b060ae417484bd058e152a15cc2df083e0fc4bbe40a98f5a0a743f0811d0905027609085a705ea019c157823502964cdc09093df034606741a0809d08c21194322831901510276090814b27be06740d1834105ea019c1578235266e002481b809d01523904a408229858e12f2054c0a9076e0ae2054c19f22d60474179409d855e4f7c356845f0c8a56c41148e41096e0c7c054811d013a43ba17ac14b266e04840d480ad0d5a118422f87b1001247f481b86490c8a068c1cb87c90452367c18f4067846a052c090806723fa0da2033c14b0002068c03382f485730e3c58b4067a66e04849ef85c51c82019c114864d0c8a488423285d9060e40da11ac14b266e04849ef838500724b549f786e709e21194324864524425ef4000823505724b4c18381432b6205fc1d381a3033a0d0418f83198632390218fc3b7096e105a15cc121266e4f7c0da83cf078254140bf82b915ea) (ReplayFast.packedGroup 6 0x34177805f060e060402c879701ce02f4183879700520034178805f03c6019c052808d8e2a200202fc30703c61e5c0c080670052003406d815d0166023402f833304ae0bc2059c3070f2e00a400682ee814b00a400680b2811b0c1c3cb808d014902ce17782570665019e059806700de041401480db001a0f946114067817e02d4006819702564dd403340b5817e4dd405a8c68816702fc006812b00c602cc2248379023902ce09580bf18d20de4059921307ce02d611a800481670de403181ed015a0abc282850300c6036c15497e6814b00a400682f080cf0f9c909815e8053003405f80630052019c02980a504ca1552052c0530d9e1552033c0b50166019c05f800d014a01bc0d0823701de145c08340ef8a1e2e7c0658611191d032e0988ae6814b04f405b80290166018c09580bf014a09b44ed828f0412112c32581790482066a052c0290166018c006803d84221a5c2ae4029816a019c031812b001a061c01e8029016e04f408b80a504221b3c8ff83552f1a4adc127864d04d213a40d696bb2442338c2ec40a58256018c01e84a503e202d405980a5023e1eb408b812501b6019c0068e3f01de08dcbf4982305c2032c12480c5025302bc5c240ef8256018c01e80b50166045c092806702520f0402381ad304603a407741298256018c01e80b50166045c0928067017e11048fa83c9008e06b4444982301dd047e1f883a281df38fc12480ef05cd045e09580b300ce003490992e9093640b201ec12b00c64f7c05980b500ce10a40068187022e02b407f8739060e00f40d381cb082100f601e806308ce02d4094403d8166061c0958063022e02b407f830708ce02d405f800d0342049c0cb86cf2f1a093c01e90368167019c031812b017e03ac08f819101660684093978d2f3a5aecacd40b3817e04ac03180eb023e0644634813924260f9c0594139817e04ac03180b501d6047c0c88129834a049a08fc0eb00c602fc006805306f2003403180eb00a604760d080bf18d214ac0cb80b3816607ca029c053050204a208bc3550892114c093410782d20bb2060c343024d02d60068067034608dc2a74067817e006c05a841d00c604ac03380a7033e07c41fb948f29ae11040d582090181033e09e84eb02f10306093951104d9019e05a841d0562018c09580bf001a019c07582d7291e1eb413480cf073602942b5946701824b9c0d38106819f0ac403380eb04d204ac20e948f0f5a0b5c05a8063001a033c0d381ab2fce041e9c78107018a06dc12380af1d65041e21481871fe240847af91851fa1033e0958063017e030410491a50c8a07fc2a540c18f5a03ac06080cba04240342478e3e81830edc0408e3e80cf019c059c00d00c6056a033c2b104d202cc05a8063025602fc03380c111c61eb2060c0b300c6000405a812b001a03041f8811f1635030680981b7203102d61588063001a09a436740b3817e1f1c6348063001a0b6c367806703e60de41a140a395fe2d5451380a32ba102961de966c81472d545a886ef15fd01e605282c103ed00f620d836d077a47d2012c6492da90046148803d18e207945c2840d001a27bc008800b004a2b7c13e8a79015e06f45ed81390762096c63186e3189a38ac15a838b04762eaa012c03d18e207945c281a9081a00344f78011001601e453c80af062e06f46348bdb004a04e4631407983a200f463881e5170a103400689ef002233346268159016623ac38080a3225e55546348217035e1d4c03c8c62814700f463881e5170a00344f78831297608ea03cc00d13de002c897955518d2085c16e807f088a239201ec00d13de0044005803d14f209f456f807917b6361c1568c6280f30f8c00689ef0022002c01e8a7904fa2b7c2168c051bd62eac298840d05b2209c2c8831718d100f600689ef081a17bc88c8b85007a0b8c5a2403d881a32a403c4011801a045c08e8c7113de308c206801114f232a401e8b4500f30e2c0dd8e2b009331a40d78c62807b045c611811d18e2004453c85ef081a44641718b848023045c611800d13de004456f8049007a318a024c1171846004456f811d18e237ac5d583e3001a27bc2168c050c22103439f85e71b0e2f6c41382d9168a2e141c5895519720a143c1878d0f0e1ba4447403dab1a00e61568bda8023002c08e8c71001a27bc08b8c23081a0f8c1838007007244845c296b3115244d401e8bdb025a0e1c044800100fe004418a876902d6168201ecc23081a0c1409d8c05080a0444685884b18d2085c03f40398016045c61181d1065a09ac62681af042e318c17b8596805f14bc005c51f001a27bc03f800a80230c740178df52fee0602005c51f001a1dac00f8011012e4abc12b82dd229a002c183800d0a3e08640f0832502de608c6fa83c508460cec258853a80231db471f400b803e01240058039061e147c060800d0a3e169c07580291abe08ca005c00d00f2004401e8039061e041c28f80490ed609b439e800b2f95012602481c280f3070c0248011001a147c2d3807900720c3c0604079836602dc09e8029020e147c006847d0466192c39e82410311004601e81c3001a004400480491a1a04fc00780b7020e0fec16c95c4807b0c3c0e1800d020e27bc28f813d016e00f403c81b103ce05e405a800f0dba0ae400691b124d6019405140b5827a00f428f80b7061e)))) (q (q (ReplayFast.packedGroup 6 0x133472d8e610d12008423688c5119e05dc3a18e5f011a399a010c05700a2392c1638e02802f00241168021012e59d400b932f042e0cf40c04021802200841168009012e12d400b8037015a03fc1578f1505760532010c22d0012025c25a802d002e00dc0a1803f18da00846348009045a59d41f68017265e00b401b80230e7207cc3808f050e8a3c0201fc0ad2c620bc4176802b013d00b61169532804f1af43608026804300241168217012d005e1168009012e085c00b84bd001208b404b84bf045a002402c8f27058e020c6054017801208b4b5c8009045a59d41f68083012e00dc26684bf096a27bc016805d26823c9c31d92ed002e03545f3803f07ae081c11e8f6b1d963ea4843809b004222d4b6d403f801227bc0118c69012203c401f823d1dc6062c777403f9e563c84775803f1e450246048823d1d4a3b242b98ece81233b6c75385731da500b6004802d05ae007c1168037012e12fcb3a83ed010602445dd80d520ea02741b8924b11be075204ec9ef013a3c7c07881831d490276117823d03063e9a048c22d012100b6004822d012e12d425f8083013a00b49a08069013f017c605409d801208b404b84b5006e0cdc157822d001200dc04b84b5066e17542839543012612fc09080832cea1d8c19f82f3117a5a7438182a718160d0410e83092365020e1168009012e00dc05684b501060b5c01585c9029a024602696b6810708b40048037012e12d404983ad075e024404140938bae03b4194409184ea0b6417e842122a60fa412e4083845a01a600882f2806f041404b4027815a194488486fd0d91008e01184a9004612ac0138023042e00da031c091069e35cc1188d8e806f46946c54027804e12740114027845a008c0348027010608b4322847308ea00dc698810500c6017ca768093033e007cb624093829a1724082810d2e6100de69c810502a60ca42df80371b1a1324101820100120054190829b021e0d6c0ba83ac8107008c116810500d2009c03186510cea054c10b84810556017cba1833100da5eea031c0ad00c501a608280ad0d2e127c337865100c7131c8848d31066d009e0318023020a08b400484ab093a085c8d2805f18d207ac0418153004e4e4c003864507ce048c240806906e20bec1b0808701e601f44dd8f2a810f1344732408380460414116849d00be07ac2e4806305e634c40864063804608b424e8062804f0414013815280c7041402f81eb098e172400f82df2d8a054c01b804d018d017e15182a102a5009e01b80c68047008c8d8822d00be5d84b20802700be008c21f801f045a5d84014806313fa14448124063810638fa013c05f0046009c8d8822d2ec2018c004926b30460dc417d85a501d614e2031c22d00a60024c11805f045a0eb40d791b124d6018c043800b05e1021e116912905d1017e011805f045a021c8d88d8a810f02fc04b4063817e10841e1405f845a014e004815480471a5c01197d5028e02b414080478ed203fa013c22d259e009a015c43f01fd009e116802702424f7a013d1b1045a024c6c54009808e009c0318009010e0024023802700c60204004805f008e018c013812b017e014c015813d0352129490f84e9038e0e9a029c009008e017c0d48063004e04ac0bd802bb04609b2004c009027a017c031800d042219340d486cf005604ac04e830d008e488434c91ff005200042979547013e033c0da83c907a6459c7b44009813a018c00682110d32065c8ff805f0352011c0d1812b017e00a402980ff0f725e3418382ef001240dc0728421057902760318027025603ac029978d2f3a002406c8143008e04ac031800d04221934910800101d6014c03a80bf0d32065cbc680092a0213ec04f82810d9e009cbce805f18d20674a4f9037013a039c16a80a9138604a42a340a980c600340cb8004813b04ac03193df0286011c0d1819d017e00340b782eb030a5c62029c00d00c6014a02fc029001a200402f4053804e014a043c0eb0103608c093405f801a017c031852f013a009c031806700be02fc04e8047004e018c095800d0d9e08440cb802b0c9a1a642ae813d016e5e3404080092a01017e04e80470346067401380630256003404380ad01fe0c1c188813704224f7cba8834100bd021e04e802700c604ac0438075026d021e04e804703460674013806302560b4405480b9010d027602380633045021e0a587ad03320272040c84103b9011e0068063004e02043678263008e06b2040c02700c60204075808704b2018c2334087810203ac013806300cf019c71f408180c60304013c1a1004d00ce013800d006608b403185110d9e020471a4067a04a123c808405f80c604ac3d6805f206238ec075834320321234806404780c602fc006804680bf00a406d8bc91a5a5dc4097403381a6009c006856f006606b40318047808e03ac0298343256e049a023c0631abe38fc02f80470586157424a97d52049017e031800d00a640741a192b7061500ce2b78b4506ee0e7401980cb0866229c89783b2806700a4611402780c602fc9ba806701d6009c193852a804f02fc031937518d2019c07581ab034e04ac02f81870396484c946803327be082c0598087004e1b52059d375039631a49ef818701ca0354013c02707ce0012052c4310c7a3c1a013c5731eae3fa480380272019017e18387970052) (q (ReplayFast.packedGroup 6 0x91413b819f076a2f540de8c1a806b59d41f640318246019424e92390a0900560828014805b00446364017829e023a005d2b1002e00240168017001600c401e90248063005c71f8495058500b608d89ef003305947c940179f26005c3548311003200c474484911ce61aa41888009005a169c9ef856f0b063a6c8d8847d050e395495581e91d3100c67c9849508aa430c93590fd0062541c87d403188aa1254861802d27be3f2411f80090b4e15bc8d881e920fd00b60d784788033005c354831100023e4c33e869d0d4a1a8400c849508aa430c6eb90f920fe43f4016823921f60d6432b877310e60c64392894a80331aa418886a10d4a1a7432680011d1232fc74b8e551d3612443a28e73005a3a6432b83190032471c143402d8c8a1934004856529ae1ea42d3845f03520ec427793da802f3e4c0168e891d1e00d434c86970d2a00c472a856d1cfe0cac03a857306a204841168016806b00b401a85211d1100d60168e8f007e3a2401a856d256e4b34131844c806b02b401a403f801227ba018c64d0d321a5c34a80071caa39fc19583510ae6005a016cf93005a43c401f92b71ef211c41aa821f21b200c487e80410c9a1a6400c926f20fd010600888e6806300440cb402d805a00c401fc13700220a02018c0090062004418d40358a6a03fa018cf93256e058a016c49300120bd401689ef27aa059a016c49305ea0c440048f93005a49541ea908302ce276ca1993631e8244142bb82b7137615c44dc402d9bc60c440008147035e160c2bc92d327be441427d8edd20be46c403d90830cc20a2431c402b805227ba013c03506ba148cade40238d0a0bfa010c52b01d6057a00bd2b925460d2a00ac009002a08b4003802505e20bcc16282bf002e00841fc95b7193e3dbc0114021845a0082011c22d2a0a171410d83ac802f1924056805f2726329c14f93970a12175cadb4015845a0bcc00387d1004a0bc46c5829f0c924e4c13a80ad002a11649cb91f10602575c2eb8b111f360a2c17d82cb07f9005602f8d8a800f005c0118007002a0b44082826c80430ebc9334015802a041400b80eb000e008c0334015800e005c0108027002a362c031822d272a4e5c14a839304e5005601080270836002400c89ef08ae005c00380230fa608b4090802b058e0afc16b821d04360b249ca97a91276131c37095050c7e13fc0e683730282005418183d108763804bb181008057008400489ef002e001c11680ad005a4c8c07481f7060e4d140158ca724cd00b600b822b00fa0b92013c021003e002400c821713de001c00b822d0f8e009c01882d70e72523401640318042009c116801f05da0b1c1648019042e1f1c00489ef000e005c016c07d003e137c0028e331c721d1420940278042006410b87c7003e005c0038023045a009c16b93951b15009e176873904f21a9cbd44021803200440104019800e005c0118126800f08b4003802700a6051c00580ad008d001e11686cf004208b436782171cd208b436781050672048405680511996067c003843f00563c5408196c2800f08b4367821702420144665819f020a0ce4049800913de005c056803f0836001c00c837107424b6c96187491e2a0a641288205005a03d46ec8e0b031a3d2a016c6cf020a351c0908ccb033e3e6416b81570e86029200cc051007e001c11681211996067c00486cf042e006400b8dd300621ae40168226806308b40908051001200fc00386cf042e374c92182510032005c3a48253005b0b5c04c4007845a048436781050672024c0048019002e02b41838007046e08ac0a0922125b600c40b081f50082176436c802d207900fe116812100a2332c0cf86cf020a0ce40498217002e0024056803f060e001c11b822b083e569408581f701fe0b5c21e80e1257a0acc3a4403f833e27bc03e804d007d014611686cf020a0ce400c8017015a014421f802b1e2a4b0c50c4051809a002411686cf042e27bc03e83f1066a006400b803b007e07c438a80a7292900fe0bf822d024231a40438383044a301c52a80f9181d00ee1f8823704560184b104019802e0024116866f00320ce436786c9020a5fd402f80210e9207fc100822713de067c14e83352a2e5ccc1fe83831809006601d822d002e02b400580270032014c3ae8316807708b409086e32fea1d240059795004f002c2598026805b04143718f15020a005c05689d9005608b40828023002e0b440138021845a002401083ad075e0bf4082801705e20bcc210802d007e4d1c01d85d5066e0aa4194403f802e02b42eb8c9f0dc6326c28482a1196500ee11682f108420bf49a3833900c5008600b822d007e0bc4179802d00420ce4651822d1c82018c8aa9396804300fc11682f105e600b40048021002e008c044810505a2024c10b81f518d2455401d81fd00fa03da016c421020a0b24163821d043609e412f87030ca201cc22b80c301260ca400a85d518810086004802113de0e2c6114021807e0d1c00b8023045a39640168e59045a0bc416482b10042392c3488221042500fe004822d05f60bc4179803f045a005c16480511f323902028c017020a0b3c15083fc807f08b4179800905f6041400b8023007e3964847909500a201f44fe40518e8a1d0c848909305464b0c821823120c500fe116800905f6005c016807d13dd00b617982f1020a) (ReplayFast.packedGroup 6 0xb04006840105aa13145888ff4801b00440028003035203fc007902d09361e5c8dd82cd007e0004034800d020a0702006c005030e01fc71f826504320082003c0eb202d000e00a8001853a00ac00680030002073c0168c7114f22f6c1389157168a0b845c24001846e08ac0e783f1072601e4ac785d5000207641b282670299000e015829d046e073c01480190006001a00cc0110112016c0ad807f0031001e01481410f5a2f6c0898f5f1dc20312001c29d001a08ac20f8029036a001c00f8b45000600041cf82170075007e0088005036a08ac20f8237053a003400380ad039e00a400f80a305b656acb5d82232b49001e1f8800700f256da00fc3f1001a00a41708b45000e1924326864f060213cc071401b80fe025c00cc3131c7d00560048c2280270024611804d002631c453c91571709004e0048c2300220b5c2a7400d80323132004c019189a001400a800d005a0024214912118e22e1400d8adf00260c14211824d17b6595c0b68387051a361c3b88bab0232318a00dc40b1af602140a78048802b002406d89ee801b002406d89ef003210a4004800d002a442c4558145115244d41c08217011231a40a88195022204ec0964015800a00442988bfd020a200407f400d805a0024602807f080e0e0488588ad106e013c05581df02e20f6c088884a801300b4214800d002603440044013802212f439c849b041900266388a7922ae2e1400489ef0026213c45491cd2b0a04cc5d54013a2ae2e142f7842913de5c74ab58bdb18c60fe4044849700fe03f4411883306ee21e4009400d98e25dc42148019189a00b453c8adf0b5e17bc2058ce71972229c45486e3225e213caa4800d03f6074c6348149035e00cc631967713dd00360558adf005a1d0407882d5168a001c00680150a2240940759012802b00440a984b50029006600884cd003227bc06d83cc8033004400c84cd063e0134400901d005e12e425184bb095e40948088e3f0586012c03e8f66803300441e54013880a27ba007c01103dd00360088024801700441784005828e31a4002801f027a0014006802b029e002a006c69b180a00140148147060e17342e5841b001a003c12a80131bfe566c026825307e60b8416b82a5052e0a8426a805506ae2762009c0050052051c1838dd3083617342e585c90b7a00d420a83ed28260b841cc801306060944129934105b60db41f3801904fe0f641fb8719096a575c1494019828e3472007c1431f2500360a38005005601fc03e804300de00a418381430112146c0a0800d0cf2063c17083991bb2094c12a9764801b00140148147060e3d647a580f304aa3b7a002c00b001e001400683070e02126ca1a400f883200141838605001e308c00c803119cd00660078c23028e31a4b228419000a006c183860514a20064018c8a7225e075c0a480328033051c00d85cb2eea0f1c1ee81f9148d003e002800d18d9001600880050016051c634964518090016005814718d20014ab6896110c2349c4f74005801600140a383070f6a003c035837102923f7c181836d08420062007c00f029200c40a38c69001618142e685cb184627bc0478ded170a45545ed403180160c1c00cc49b0e02076a007c14718d21ed40078005060e006401e873909361c0401885731e6500f69d294a5012900c6183873909361c047784019801600140a38c691f06053c4f7400f860e03a4163800f000a051c183825506e2051c068800b18d2547443089610389003e3da80d1286e002e1838ade800b0c1c1bb800b000a003c5718019142210bc5644019801e0c1c4c0400f800a002c1bb814718d227bc20c95552e8244bcb0c84c0800b051c00585a70022050c09e804505e6003c00c800b028604f402282271fb2172438e889706ee051c183800502fe09541ad8395248601b41ed83bf2936010401e4005801e00640a1813d008a089c0a38b350f863f6438e8c69060e3e4c816800506a600f2002c1431f2604f418385bd000a10ac11a8215006245d2022d121063e407200cc143001e002c0a383072d0650448c383a9075e320462b94d724363f6497c97012e4d003e0078307028e05fc1ab835b0b9a172c0088019072a4d2200cc00b001e00640a18147060e374c1bb924300da0f6c4f780418f5a051c6348307019240c200cd67d1901003e0a1800f28ee00442de85c9020a140c25a800b028e31a418380151f2627bc00c814f287a2a54a9f83951a5a40c2007c13d001e00441d7831f2cfa0102007c00f072a002c0a385bd04c6092c02282dd05c6050c3b79299267641a42968434808b0c7c0a1901c801f0c1c2e685cb0b7a0ea409d83fb064659f409a81df001e453c05092e3084e0b7418f804190024072007c307001e5ba416a84270081002e00580892561002e02281430112002a022c147060e05fc1ad8357008a00442e685cb04c64d22022c13d01120202020c5cd0b960a0a01ec9fd060e03a439c8a3f136e3c1200ed1cf0e3a1b8c0668217011200f400e8a35171a2e242f68537037e214446e8040803b1b8c38e8217011200f48e780cd14f2146404482170bda0facabd8ce92d162a8c4a68243109a214c428801d076a09bc022912f11aa237427184e50cce16e4020845118e622d4aaa80dc8083061c08a85530f0a09dc54d403da39e2dfc5388c5518a20fac01185e90f0a))) (q (ReplayFast.packedGroup 4 0x2c13d80271f3600e2005c0070012461c055802d22422e1467b8017115a31a441b8217009d001e0088007009a30ba003cc23000202ec0094003802600060088003001a003c00a8001059a448424d831f000d000600880150002000c016803f14f2002c18f849722d6085c0448c230f0a31a463183e10045002e0088003002a1004000800d007e061c3e781b5001602ac14b82a10032007c24d84bd04520b54068815d098a2c444ec83b9165d007e007800680330044007801f0936001a005c011000a100400781870f9e00640588c4d0e2a007c24d800b202e041403f8e39229a095c1999136803f061c0da84bd05820b542628b111fd6041401b80d6803300440078187036a3adc24d84bd05820b542628b111d5500560088001000600b417782cd097a00540688019239e03ec53c8833109e5dcc7e18c4c80330014008800105de12f4068802d00060b3400a8069045a08a406f87970562003c006803f099a006480b8fdd14f21a2c00f80211c6601dc038820f10e622dc09480fb1d6220ecb07892b1ff21d342274021800a004417784bd01be1e5c034808b22a209840b98eb11fd602bc084401f800a061c03f98231c66099410c8388803303ac0064015892e0224611840d03710036008803f030e000c3e78001036a003c816849b097a) (q (ReplayFast.packedGroup 2 0x7c416f89ef0a1e44b45d582d705b6006c082801c8007000c0164009805a001c004800b14f2339c45388a9225e213cbe096790091002e0008ade8013000456f8007000229e44f78ce70066229c0a4912f2dcd001e06d89ef00022b7c0038009230e00b4201949f0f9e036c0d985310c2244b417c8bab180a) (ReplayFast.packedGroup 0 0x8adf000a0044001802d0012001c6118029014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36142 : (runProg 6 (evenMask 217) (s36142,get4 s36142 0) p36142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h64 h72 h80 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u63 := (R (R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124) u127 127)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s36142 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3312 u124 124) u127 127),(R (R Z7451 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z932 u81 81),(R (R Z5054 u60 60) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1535 93),(R (R Z5681 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2364 109),Z6734,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z160 8),Z3527,Z7618,(R u8 Z160 8)⟩,⟨Z1095,Z5176,Z1095,Z1095⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5860 u60 60) u124 124),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2577 49),Z6858,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z406,Z3771,(R Z7839 u64 64),Z406⟩,⟨(R u93 Z1287 93),Z5325,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1970,Z6180,Z1970,Z1970⟩,⟨Z2769,(R (R Z7076 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z562,(R (R Z4929 u39 39) u103 103),Z562,Z562⟩,⟨Z1419,(R (R Z5481 u39 39) u103 103),Z1419,Z1419⟩,⟨(R u108 Z2222 108),Z6406,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u113 Z2934 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3335,(R (R Z7476 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z982,Z5079,Z982,Z982⟩,⟨(R u93 Z1590 93),(R (R Z5728 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6774,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3593,Z7709,(R u65 Z226 65)⟩,⟨(R u88 Z1133 88),(R (R Z5214 u39 39) u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1848,Z5976,Z1848,Z1848⟩,⟨(R u113 Z2615 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z489,Z3823,Z489,Z489⟩,⟨Z1335,Z5359,Z1335,Z1335⟩,⟨(R u8 Z2050 8),Z6260,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2786,Z7118,Z2786,Z2786⟩⟩,⟨⟨(R u108 Z600 108),Z4954,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1451,(R (R Z5539 u60 60) u124 124),Z1451,Z1451⟩,⟨(R (R u108 Z2289 108) u124 124),Z6510,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z2989,Z7318,Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z87,Z3424,Z7512,Z87⟩,⟨Z1009,(R (R Z5112 u60 60) u124 124),Z1009,Z1009⟩,⟨(R Z1655 u80 80),Z5775,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2499 49),Z6793,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z291,Z3642,Z7746,Z291⟩,⟨(R u88 Z1177 88),Z5258,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1867,(R Z6028 u64 64),Z1867,Z1867⟩,⟨Z2666,Z6949,Z2666,Z2666⟩⟩,⟨⟨Z508,Z3857,Z508,Z508⟩,⟨Z1357,Z5388,Z1357,Z1357⟩,⟨(R u109 Z2116 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,(R Z7162 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R Z694 u16 16),Z4989,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1487 93),Z5598,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),Z6580,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3045,(R (R Z7398 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,(R Z7560 u64 64),(R u65 Z125 65)⟩,⟨(R u88 Z1032 88),(R (R Z5145 u60 60) u124 124),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1760 u97 97),(R (R Z5819 u39 39) u103 103),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2529 49),Z6835,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z343,Z3716,(R Z7790 u64 64),Z343⟩,⟨(R u88 Z1238 88),(R (R Z5290 u39 39) u103 103),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1946,Z6104,Z1946,Z1946⟩,⟨Z2731,Z7039,Z2731,Z2731⟩⟩,⟨⟨Z541,Z3885,Z541,Z541⟩,⟨Z1400,(R (R Z5435 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u108 Z2173 108),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u88 Z2879 88),(R (R Z7200 u16 16) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z772 u80 80),Z5022,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1503 29),Z5636,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2332 45),Z6668,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3197,(R (R Z7419 u16 16) u80 80),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3316 u124 124),(R (R Z7456 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z941,Z5063,Z941,Z941⟩,⟨(R u29 Z1555 29),Z5696,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6747 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z177,Z3538,Z7691,Z177⟩,⟨Z1114,Z5188,Z1114,Z1114⟩,⟨Z1822,(R (R Z5869 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2587 49),(R Z6862 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3794,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1304 u81 81),Z5340,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1974,Z6204,Z1974,Z1974⟩,⟨Z2774,(R (R Z7080 u16 16) u80 80),Z2774,Z2774⟩⟩,⟨⟨Z567,Z4937,Z567,Z567⟩,⟨Z1427,(R (R Z5491 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2235,Z6418,Z2235,Z2235⟩,⟨Z2953,(R (R Z7301 u16 16) u80 80),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3352,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨(R Z986 u81 81),Z5086,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1606,(R (R Z5735 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u108 Z2466 108),(R (R Z6779 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z244,Z3615,Z7719,Z244⟩,⟨(R u88 Z1137 88),(R (R Z5227 u39 39) u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z1852 108),Z5988,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2628,(R (R Z6932 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z496,Z3830,Z496,Z496⟩,⟨Z1342,Z5364,Z1342,Z1342⟩,⟨Z2070,Z6280,Z2070,Z2070⟩,⟨(R u63 Z2802 63),Z7124,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4959,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1462 u124 124),(R (R Z5562 u39 39) u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R u108 Z2293 108) u124 124),Z6524,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨(R Z2993 u124 124),Z7345,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3436,Z7519,(R u1 Z91 1)⟩,⟨Z1018,(R (R Z5124 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1730,(R (R Z5789 u39 39) u103 103),Z1730,Z1730⟩,⟨(R u113 Z2508 113),(R Z6805 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3649,(R Z7762 u64 64),(R Z295 u72 72)⟩,⟨(R u88 Z1181 88),(R (R Z5265 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z1906 109),(R (R Z6042 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2676 u124 124),Z6983,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z512,Z3873,Z512,Z512⟩,⟨Z1368,Z5401,Z1368,Z1368⟩,⟨(R Z2133 u97 97),(R (R Z6326 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7172 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4999 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),Z6596,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3049 u124 124),(R (R Z7403 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,Z7583,(R u65 Z129 65)⟩,⟨Z1039,(R (R Z5154 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1765,(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z6839,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3735,(R Z7796 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z5304 u60 60) u124 124),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1951,Z6128,Z1951,Z1951⟩,⟨Z2743,Z7054,Z2743,Z2743⟩⟩,⟨⟨Z546,Z4906,Z546,Z546⟩,⟨Z1406,Z5445,Z1406,Z1406⟩,⟨(R u108 Z2178 108),Z6360,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u88 Z2884 88),Z7209,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z883,Z5027,Z883,Z883⟩,⟨(R u29 Z1507 29),(R (R Z5650 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2336 45),Z6680,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3207,(R (R Z7435 u16 16) u80 80),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R Z960 u17 17),(R (R Z5070 u60 60) u124 124),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u29 Z1565 29),(R (R Z5709 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6758,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R Z189 u72 72),Z3564,Z7699,(R Z189 u72 72)⟩,⟨(R Z1119 u24 24),Z5198,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1830,Z5956,Z1830,Z1830⟩,⟨(R u49 Z2591 49),Z6874,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z459,Z3800,Z459,Z459⟩,⟨Z1318,(R (R Z5344 u39 39) u103 103),Z1318,Z1318⟩,⟨Z2041,Z6224,Z2041,Z2041⟩,⟨Z2778,Z7085,Z2778,Z2778⟩⟩,⟨⟨(R Z586 u16 16),Z4942,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1439 u60 60),(R (R Z5500 u60 60) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u108 Z2272 108),Z6432,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2965,(R (R Z7305 u16 16) u80 80),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3392,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨Z992,(R (R Z5094 u39 39) u103 103),Z992,Z992⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5748,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u108 Z2473 108),(R (R Z6784 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u8 Z262 8),Z3619,(R Z7732 u64 64),(R u8 Z262 8)⟩,⟨Z1148,(R (R Z5239 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1856,Z6000,Z1856,Z1856⟩,⟨(R Z2649 u60 60),(R (R Z6938 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z500,Z3843,Z500,Z500⟩,⟨Z1347,(R (R Z5374 u39 39) u103 103),Z1347,Z1347⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z6294 u16 16) u80 80),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2820,(R Z7136 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4964,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1468 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),Z6540,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2997,Z7354,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3454,Z7527,(R u1 Z101 1)⟩,⟨Z1023,(R (R Z5130 u39 39) u103 103),Z1023,Z1023⟩,⟨(R Z1736 u33 33),(R (R Z5799 u60 60) u124 124),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6812,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z300,Z3672,Z7771,Z300⟩,⟨Z1193,(R (R Z5277 u39 39) u103 103),Z1193,Z1193⟩,⟨Z1931,Z6068,Z1931,Z1931⟩,⟨(R Z2680 u124 124),(R Z6991 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z522,Z3877,Z522,Z522⟩,⟨Z1380,(R (R Z5412 u60 60) u124 124),Z1380,Z1380⟩,⟨(R Z2158 u44 44),(R (R Z6334 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2869,(R Z7187 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z724,Z5005,Z724,Z724⟩,⟨(R u93 Z1495 93),Z5615,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),Z6616,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7408 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3498,Z7597,(R u8 Z146 8)⟩,⟨(R u29 Z1057 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2553 113),Z6845,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3760,(R Z7807 u64 64),(R u8 Z357 8)⟩,⟨(R u88 (R Z1252 u72 72) 88),(R (R Z5310 u60 60) u124 124),(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨Z1957,Z6140,Z1957,Z1957⟩,⟨Z2750,Z7064,Z2750,Z2750⟩⟩,⟨⟨Z554,Z4912,Z554,Z554⟩,⟨Z1410,(R (R Z5461 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2205,Z6378,Z2205,Z2205⟩,⟨Z2893,Z7257,Z2893,Z2893⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z5034 u39 39) u103 103),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1527 93),Z5656,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),(R Z6700 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7441 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3326,(R (R Z7465 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z971,Z5075,Z971,Z971⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5721,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6766,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R Z193 u72 72),Z3582,(R Z7704 u64 64),(R Z193 u72 72)⟩,⟨(R u88 Z1125 88),Z5208,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1844 u44 44),Z5968,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2605 113),(R Z6882 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z478,Z3816,Z478,Z478⟩,⟨Z1327,Z5352,Z1327,Z1327⟩,⟨(R u8 Z2046 8),(R (R Z6236 u16 16) u80 80),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2782,Z7092,Z2782,Z2782⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4948,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1444,(R (R Z5513 u39 39) u103 103),Z1444,Z1444⟩,⟨(R u108 Z2279 108),(R Z6448 u64 64),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z2972 u60 60),Z7310,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3397,Z7492,(R u65 Z68 65)⟩,⟨Z999,Z5105,Z999,Z999⟩,⟨(R u88 Z1641 88),(R (R Z5758 u60 60) u124 124),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2490 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z281,Z3635,(R Z7740 u64 64),Z281⟩,⟨(R Z1171 u24 24),Z5248,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u108 Z1861 108),Z6016,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2653 u60 60),(R (R Z6943 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z504,Z3850,Z504,Z504⟩,⟨Z1353,(R (R Z5382 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u45 Z2089 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7147,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4976 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5587,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2306 45),Z6560,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u63 Z3012 63),(R Z7376 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,Z7533,(R u65 Z115 65)⟩,⟨(R u88 Z1028 88),Z5139,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1751,(R (R Z5808 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u49 Z2525 49),Z6830,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3703,(R Z7775 u64 64),(R u8 Z308 8)⟩,⟨(R u88 Z1231 88),Z5283,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1938,Z6084,Z1938,Z1938⟩,⟨(R u113 Z2713 113),Z7022,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z535,Z3881,Z535,Z535⟩,⟨Z1391,(R (R Z5423 u39 39) u103 103),Z1391,Z1391⟩,⟨(R u108 Z2164 108),(R (R Z6341 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u88 Z2875 88),(R (R Z7194 u16 16) u80 80),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z748 u16 16),Z5017,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2328 109),(R Z6628 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7413 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3505,Z7608,(R u8 Z154 8)⟩,⟨(R u93 Z1077 93),(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5847 u60 60) u124 124),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2557 113),Z6851,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3764,(R Z7814 u64 64),(R (R u8 Z376 8) u24 24)⟩,⟨(R u29 Z1261 29),(R (R Z5319 u39 39) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1963,Z6164,Z1963,Z1963⟩,⟨Z2755,(R (R Z7071 u16 16) u80 80),Z2755,Z2755⟩⟩,⟨⟨Z558,(R (R Z4918 u60 60) u124 124),Z558,Z558⟩,⟨Z1414,Z5471,Z1414,Z1414⟩,⟨(R u108 Z2217 108),Z6392,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2921 113),(R Z7271 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z926,Z5043,Z926,Z926⟩,⟨(R u93 Z1531 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),Z6720,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3305,(R (R Z7445 u16 16) u80 80),Z3305,Z3305⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3313 u124 124) u127 127),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z5 1)⟩,⟨(R Z933 u81 81),Z5057,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1536 93),(R (R Z5683 u39 39) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),Z6737,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z161,Z3528,(R Z7622 u64 64),Z161⟩,⟨Z1102,Z5179,Z1102,Z1102⟩,⟨Z1818,(R (R Z5863 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2578 49),Z6859,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3773,Z7840,(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),(R (R Z5332 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1971,Z6184,Z1971,Z1971⟩,⟨Z2770,(R (R Z7077 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z563,Z4931,Z563,Z563⟩,⟨Z1421,(R (R Z5484 u39 39) u103 103),Z1421,Z1421⟩,⟨(R u108 Z2223 108),Z6408,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2942,(R (R Z7296 u16 16) u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,(R (R Z7477 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z983 u81 81),(R (R Z5080 u39 39) u103 103),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u93 Z1591 93),(R (R (R (R Z5729 u39 39) u60 60) u103 103) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6776,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3596,Z7710,(R u65 Z227 65)⟩,⟨(R u88 Z1134 88),Z5218,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u108 Z1849 108),Z5978,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2616 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z491,Z3826,Z491,Z491⟩,⟨Z1336,(R (R Z5360 u60 60) u124 124),Z1336,Z1336⟩,⟨(R Z2051 u39 39),Z6264,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2787,Z7119,Z2787,Z2787⟩⟩,⟨⟨(R u108 Z601 108),Z4955,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1453,(R (R Z5543 u39 39) u103 103),Z1453,Z1453⟩,⟨(R u108 Z2290 108),Z6512,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z2990,Z7323,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z88,Z3427,Z7513,Z88⟩,⟨(R Z1010 u24 24),Z5113,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1712,(R (R Z5780 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6795,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z292,Z3644,(R Z7747 u64 64),Z292⟩,⟨(R u88 Z1178 88),Z5259,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨Z2667,Z6950,Z2667,Z2667⟩⟩,⟨⟨Z509,Z3861,Z509,Z509⟩,⟨Z1358,(R (R Z5393 u39 39) u103 103),Z1358,Z1358⟩,⟨(R u109 Z2121 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2843,(R Z7169 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R Z695 u16 16),Z4991,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),Z6584,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7400 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3467,Z7579,(R u65 Z126 65)⟩,⟨(R u88 Z1033 88),Z5146,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1761 u97 97),(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2530 49),Z6836,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3719,(R Z7793 u64 64),(R Z347 u72 72)⟩,⟨(R u88 Z1240 88),(R (R Z5295 u60 60) u124 124),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1947,(R (R Z6110 u16 16) u80 80),Z1947,Z1947⟩,⟨Z2734,Z7047,Z2734,Z2734⟩⟩,⟨⟨Z543,Z3886,Z543,Z543⟩,⟨Z1401,(R (R Z5440 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u108 Z2175 108),Z6350,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u88 Z2881 88),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z773 u80 80),Z5023,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1504 29),Z5639,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2333 45),(R Z6670 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3198,(R (R Z7421 u16 16) u80 80),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,(R (R Z7457 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z957 u17 17),Z5064,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u29 Z1556 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z183,Z3540,Z7692,Z183⟩,⟨(R Z1116 u24 24),(R (R Z5190 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1824,Z5874,Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z6869,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3795,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,Z5341,Z1307,Z1307⟩,⟨Z1975,Z6212,Z1975,Z1975⟩,⟨Z2775,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2775,Z2775⟩⟩,⟨⟨Z568,Z4939,Z568,Z568⟩,⟨Z1430,Z5492,Z1430,Z1430⟩,⟨Z2241,Z6420,Z2241,Z2241⟩,⟨Z2956,(R (R Z7302 u16 16) u80 80),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3357,(R (R Z7484 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z988 u81 81),Z5088,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5736,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u108 Z2467 108),(R (R Z6780 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z247,Z3616,Z7720,Z247⟩,⟨Z1138,(R (R Z5232 u60 60) u124 124),Z1138,Z1138⟩,⟨(R u108 Z1853 108),Z5992,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2640,(R (R Z6935 u16 16) u80 80),Z2640,Z2640⟩⟩,⟨⟨Z497,Z3832,Z497,Z497⟩,⟨Z1343,Z5366,Z1343,Z1343⟩,⟨Z2073,Z6284,Z2073,Z2073⟩,⟨(R u63 Z2805 63),Z7126,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4960,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1463 u124 124),(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R u108 Z2294 108) u124 124),Z6528,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,⟨(R Z2994 u124 124),Z7348,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3437,Z7520,(R u1 Z92 1)⟩,⟨(R u88 Z1020 88),Z5125,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1733 u33 33),(R (R Z5792 u39 39) u103 103),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2511 113),Z6807,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3651,(R Z7765 u64 64),(R Z296 u72 72)⟩,⟨(R u88 Z1182 88),Z5266,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6052,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2677,Z6984,Z2677,Z2677⟩⟩,⟨⟨Z513,Z3874,Z513,Z513⟩,⟨Z1369,(R (R Z5405 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2136,(R (R Z6328 u16 16) u80 80),Z2136,Z2136⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7173 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z720 u80 80),Z5000,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5609 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),(R Z6600 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7405 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,Z7585,(R u65 Z130 65)⟩,⟨Z1042,Z5155,Z1042,Z1042⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2550 113),Z6840,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3756,Z7803,(R (R Z351 u72 72) u103 103)⟩,⟨(R u88 Z1249 88),Z5305,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z1953,Z6132,Z1953,Z1953⟩,⟨Z2744,Z7057,Z2744,Z2744⟩⟩,⟨⟨Z548,Z4908,Z548,Z548⟩,⟨Z1407,(R (R Z5451 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2182,Z6364,Z2182,Z2182⟩,⟨(R u88 Z2885 88),Z7240,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z894,(R (R Z5030 u39 39) u103 103),Z894,Z894⟩,⟨(R u29 Z1508 29),Z5653,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),(R Z6688 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3208,(R (R Z7436 u16 16) u80 80),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3323,(R (R Z7462 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z962 u17 17),Z5071,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5714 u60 60) u124 124),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2409 109),Z6759,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3566,Z7700,(R Z190 u72 72)⟩,⟨(R Z1121 u24 24),(R (R Z5200 u39 39) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1831,Z5958,Z1831,Z1831⟩,⟨(R u113 Z2602 113),Z6875,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z471,Z3811,Z471,Z471⟩,⟨Z1321,Z5345,Z1321,Z1321⟩,⟨(R u8 Z2043 8),Z6228,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2779,Z7086,Z2779,Z2779⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4944 u39 39) u103 103),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1440,Z5501,Z1440,Z1440⟩,⟨(R u108 Z2273 108),Z6436,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z2968 u60 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3393,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z65 65)⟩,⟨Z993,Z5095,Z993,Z993⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5750 u60 60) u124 124),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2475,(R (R Z6785 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u8 Z263 8),Z3620,Z7735,(R u8 Z263 8)⟩,⟨Z1161,(R (R Z5244 u60 60) u124 124),Z1161,Z1161⟩,⟨(R u108 Z1858 108),Z6006,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2650 u60 60),(R (R Z6940 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z501,Z3847,Z501,Z501⟩,⟨Z1348,Z5378,Z1348,Z1348⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z6296 u16 16) u80 80),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7141,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4966,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1470 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2301 45),Z6548,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2998 u124 124),Z7362,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3455,Z7528,(R u1 Z102 1)⟩,⟨Z1025,Z5131,Z1025,Z1025⟩,⟨(R Z1737 u33 33),Z5800,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨Z2522,Z6813,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z302 8),Z3674,Z7772,(R u8 Z302 8)⟩,⟨Z1200,Z5278,Z1200,Z1200⟩,⟨Z1934,Z6070,Z1934,Z1934⟩,⟨(R u49 Z2682 49),Z7003,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z524,Z3878,Z524,Z524⟩,⟨Z1383,Z5413,Z1383,Z1383⟩,⟨(R Z2159 u44 44),(R (R Z6336 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u88 Z2870 88),(R (R Z7188 u16 16) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z745 u16 16),Z5008,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),Z6620,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7409 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3500,Z7603,(R u8 Z147 8)⟩,⟨(R Z1065 u17 17),Z5163,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1799,(R (R Z5840 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2554 113),(R Z6847 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3761,Z7808,(R u8 Z360 8)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5313,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z1960,Z6148,Z1960,Z1960⟩,⟨Z2751,Z7066,Z2751,Z2751⟩⟩,⟨⟨Z555,(R (R Z4913 u39 39) u103 103),Z555,Z555⟩,⟨Z1411,Z5462,Z1411,Z1411⟩,⟨Z2209,Z6380,Z2209,Z2209⟩,⟨(R u49 Z2895 49),Z7259,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z920,Z5038,Z920,Z920⟩,⟨(R u93 Z1528 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),Z6704,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7442 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3328,(R (R Z7466 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z979,Z5076,Z979,Z979⟩,⟨(R u93 Z1580 93),(R (R Z5722 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,Z6768,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3585,Z7706,(R u1 Z195 1)⟩,⟨Z1127,Z5209,Z1127,Z1127⟩,⟨Z1845,(R (R Z5970 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u113 Z2612 113),(R Z6883 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z483,Z3818,Z483,Z483⟩,⟨Z1328,Z5353,Z1328,Z1328⟩,⟨Z2047,Z6244,Z2047,Z2047⟩,⟨Z2783,Z7093,Z2783,Z2783⟩⟩,⟨⟨Z593,(R (R Z4949 u60 60) u124 124),Z593,Z593⟩,⟨Z1445,(R (R Z5518 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u108 Z2281 108),Z6496,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z2978,Z7311,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3399,Z7495,(R u65 Z69 65)⟩,⟨Z1003,Z5106,Z1003,Z1003⟩,⟨(R u88 Z1643 88),(R (R Z5764 u39 39) u103 103),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2491 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z282,Z3637,Z7743,Z282⟩,⟨(R Z1172 u24 24),Z5254,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u108 Z1862 108),Z6020,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2654 u60 60),(R (R Z6944 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z505,Z3852,Z505,Z505⟩,⟨Z1354,Z5383,Z1354,Z1354⟩,⟨(R u45 Z2095 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7148,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z671,Z4979,Z671,Z671⟩,⟨(R u93 Z1484 93),Z5592,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6564,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u63 Z3016 63),Z7383,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,(R Z7538 u64 64),(R u65 Z116 65)⟩,⟨Z1029,(R (R Z5140 u39 39) u103 103),Z1029,Z1029⟩,⟨Z1756,Z5809,Z1756,Z1756⟩,⟨(R u49 Z2526 49),Z6831,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z314,Z3708,Z7782,Z314⟩,⟨(R u88 Z1232 88),(R (R Z5286 u39 39) u103 103),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1940,Z6092,Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z7025,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z536,Z3882,Z536,Z536⟩,⟨Z1392,(R (R Z5428 u60 60) u124 124),Z1392,Z1392⟩,⟨(R u108 Z2165 108),(R (R Z6342 u16 16) u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u88 Z2876 88),(R (R Z7196 u16 16) u80 80),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z750,(R (R Z5018 u60 60) u124 124),Z750,Z750⟩,⟨Z1500,(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),Z1500,Z1500⟩,⟨Z2329,Z6656,Z2329,Z2329⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7414 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z157,Z3506,Z7609,Z157⟩,⟨(R u93 Z1082 93),(R (R Z5170 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5850 u60 60) u124 124),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2558 113),Z6853,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3765,(R Z7816 u64 64),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R Z1278 u17 17),Z5320,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1967,Z6172,Z1967,Z1967⟩,⟨Z2757,(R (R Z7072 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z559,Z4919,Z559,Z559⟩,⟨Z1415,(R (R Z5473 u39 39) u103 103),Z1415,Z1415⟩,⟨(R u108 Z2218 108),Z6396,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u113 Z2927 113),Z7278,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z928,Z5045,Z928,Z928⟩,⟨(R u93 Z1532 93),(R (R Z5672 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2361 109),Z6726,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3306,(R (R Z7447 u16 16) u80 80),Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3314 u127 127),(R (R Z7453 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z934 u81 81),Z5061,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1553,(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),Z1553,Z1553⟩,⟨Z2382,Z6742,Z2382,Z2382⟩⟩,⟨⟨Z165,Z3530,Z7688,Z165⟩,⟨Z1105,(R (R Z5180 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1819,Z5864,Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z6860,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3774,(R Z7842 u64 64),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1972,Z6192,Z1972,Z1972⟩,⟨Z2771,(R (R Z7078 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨Z564,(R (R Z4934 u60 60) u124 124),Z564,Z564⟩,⟨Z1424,(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),Z1424,Z1424⟩,⟨(R u108 Z2224 108),Z6412,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2946,(R (R Z7298 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨(R Z984 u81 81),Z5081,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u93 Z1593 93),(R (R Z5730 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6777,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R Z7711 u64 64),(R u65 Z232 65)⟩,⟨(R u88 Z1135 88),(R (R Z5219 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1850,Z5980,Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z6921,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z492,Z3827,Z492,Z492⟩,⟨Z1337,Z5361,Z1337,Z1337⟩,⟨Z2067,Z6272,Z2067,Z2067⟩,⟨(R u63 Z2789 63),Z7120,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z605,Z4957,Z605,Z605⟩,⟨Z1456,(R (R Z5556 u60 60) u124 124),Z1456,Z1456⟩,⟨(R (R u108 Z2291 108) u124 124),Z6516,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨Z2991,Z7324,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3433,Z7516,(R u1 Z89 1)⟩,⟨(R u88 Z1016 88),Z5117,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1723,(R (R Z5783 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z6800,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z293,Z3645,Z7754,Z293⟩,⟨(R u88 Z1179 88),Z5261,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R Z1894 u33 33) u39 39),Z6032,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2670,(R Z6958 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z510,Z3866,Z510,Z510⟩,⟨Z1359,(R (R (R (R Z5394 u39 39) u60 60) u103 103) u124 124),Z1359,Z1359⟩,⟨(R u109 Z2122 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,Z7170,Z2846,Z2846⟩⟩,⟨⟨Z715,Z4993,Z715,Z715⟩,⟨(R u93 Z1489 93),Z5603,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),Z6588,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7401 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,Z7580,(R u65 Z127 65)⟩,⟨(R u88 Z1034 88),Z5148,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1762 u97 97),(R (R Z5821 u39 39) u103 103),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2531 49),Z6837,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3722,Z7794,(R (R Z348 u72 72) u103 103)⟩,⟨(R u88 Z1242 88),Z5296,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1948,(R (R Z6112 u16 16) u80 80),Z1948,Z1948⟩,⟨Z2736,Z7049,Z2736,Z2736⟩⟩,⟨⟨Z544,Z4904,Z544,Z544⟩,⟨Z1403,Z5443,Z1403,Z1403⟩,⟨(R u108 Z2176 108),Z6352,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u88 Z2882 88),Z7204,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z774 u80 80),Z5025,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5647 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),(R Z6672 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3205,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,(R (R Z7458 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z958 u17 17),(R (R Z5065 u39 39) u103 103),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5702 u60 60) u124 124),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6755,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z187,Z3559,(R Z7696 u64 64),Z187⟩,⟨(R Z1117 u24 24),Z5194,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1825,Z5938,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z6871,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3797,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1309,Z5342,Z1309,Z1309⟩,⟨Z1976,Z6216,Z1976,Z1976⟩,⟨Z2776,Z7082,Z2776,Z2776⟩⟩,⟨⟨Z573,Z4940,Z573,Z573⟩,⟨(R Z1437 u60 60),(R (R Z5496 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u108 Z2269 108),Z6426,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2963,(R (R Z7303 u16 16) u80 80),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z989,Z5090,Z989,Z989⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5740 u60 60) u124 124),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2469,(R (R Z6782 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u8 Z258 8),Z3617,(R Z7722 u64 64),(R u8 Z258 8)⟩,⟨Z1140,Z5237,Z1140,Z1140⟩,⟨Z1854,Z5996,Z1854,Z1854⟩,⟨Z2644,(R (R Z6936 u16 16) u80 80),Z2644,Z2644⟩⟩,⟨⟨Z498,Z3841,Z498,Z498⟩,⟨Z1344,Z5368,Z1344,Z1344⟩,⟨(R (R Z2078 u72 72) u103 103),Z6288,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2810 u39 39),(R Z7127 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z612 u80 80),Z4962,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1464 u124 124),(R (R Z5564 u39 39) u103 103),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2297 45),(R Z6532 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2995 u124 124),Z7351,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3451,Z7522,(R u1 Z99 1)⟩,⟨(R u88 Z1021 88),Z5127,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1734 u33 33),(R (R (R (R Z5793 u39 39) u60 60) u103 103) u124 124),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2512 113),Z6809,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3656,(R Z7767 u64 64),(R Z297 u72 72)⟩,⟨(R u88 Z1183 88),Z5268,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1924,Z6060,Z1924,Z1924⟩,⟨(R Z2678 u124 124),Z6987,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z518,Z3875,Z518,Z518⟩,⟨Z1370,(R (R Z5409 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2156,(R (R Z6330 u16 16) u80 80),Z2156,Z2156⟩,⟨(R (R Z2866 u24 24) u64 64),Z7180,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z5003,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1493 93),Z5613,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),Z6608,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3051 u127 127),(R (R Z7406 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨Z139,Z3495,(R Z7587 u64 64),Z139⟩,⟨(R u29 Z1044 29),(R (R Z5157 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R (R (R Z5832 u39 39) u60 60) u103 103) u124 124),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2551 113),Z6842,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3758,Z7805,(R Z352 u103 103)⟩,⟨(R u88 (R Z1250 u72 72) 88),(R (R Z5307 u60 60) u124 124),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨Z1954,Z6136,Z1954,Z1954⟩,⟨Z2748,Z7060,Z2748,Z2748⟩⟩,⟨⟨Z550,Z4909,Z550,Z550⟩,⟨Z1408,Z5452,Z1408,Z1408⟩,⟨Z2187,Z6366,Z2187,Z2187⟩,⟨(R u88 Z2886 88),Z7243,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R Z906 u17 17),(R (R Z5032 u39 39) u103 103),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1509 29),Z5654,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2338 45),Z6692,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3209,(R (R Z7438 u16 16) u80 80),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3324,(R (R Z7463 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z967,Z5073,Z967,Z967⟩,⟨(R u29 Z1567 29),(R (R Z5717 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),(R Z6763 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z191,Z3575,Z7701,Z191⟩,⟨(R u88 Z1122 88),(R (R Z5205 u60 60) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1834,Z5960,Z1834,Z1834⟩,⟨(R u113 Z2603 113),(R Z6877 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z472,Z3813,Z472,Z472⟩,⟨Z1322,Z5347,Z1322,Z1322⟩,⟨Z2044,(R Z6232 u64 64),Z2044,Z2044⟩,⟨Z2780,Z7089,Z2780,Z2780⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4945,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1441,(R (R Z5503 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u108 Z2275 108),Z6440,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z2969 u60 60),Z7307,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3394,Z7490,(R u65 Z66 65)⟩,⟨Z997,(R (R Z5099 u60 60) u124 124),Z997,Z997⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5753 u39 39) u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u108 Z2478 108),(R (R Z6787 u16 16) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z264,Z3632,Z7736,Z264⟩,⟨Z1165,Z5245,Z1165,Z1165⟩,⟨(R u108 Z1859 108),Z6008,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2651,(R (R Z6941 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z502,Z3848,Z502,Z502⟩,⟨Z1349,(R (R Z5379 u60 60) u124 124),Z1349,Z1349⟩,⟨(R Z2082 u72 72),(R (R Z6298 u16 16) u80 80),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2835 u127 127),(R Z7144 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4967,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1474 29),Z5579,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),Z6552,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,Z7371,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3456,Z7529,(R u1 Z103 1)⟩,⟨(R u88 Z1026 88),(R (R Z5135 u60 60) u124 124),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1749,(R (R Z5804 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2523 49),(R Z6817 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3675,Z7773,(R u8 Z303 8)⟩,⟨(R u88 Z1228 88),Z5281,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1936,Z6072,Z1936,Z1936⟩,⟨(R u49 Z2694 49),Z7004,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z525,Z3879,Z525,Z525⟩,⟨Z1388,(R (R Z5415 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2161,(R (R Z6338 u16 16) u80 80),Z2161,Z2161⟩,⟨Z2872,(R (R Z7191 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5009 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z6624,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3501,Z7606,(R u8 Z148 8)⟩,⟨(R u93 Z1070 93),(R (R Z5165 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1801,(R (R Z5844 u60 60) u124 124),Z1801,Z1801⟩,⟨(R u113 Z2555 113),Z6848,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3762,Z7809,(R u8 Z366 8)⟩,⟨Z1254,Z5317,Z1254,Z1254⟩,⟨Z1961,Z6152,Z1961,Z1961⟩,⟨Z2753,(R (R Z7068 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z556,Z4914,Z556,Z556⟩,⟨Z1412,(R (R Z5465 u39 39) u103 103),Z1412,Z1412⟩,⟨(R Z2211 u44 44),Z6384,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u49 Z2908 49),Z7266,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z922,(R (R Z5039 u60 60) u124 124),Z922,Z922⟩,⟨(R u93 Z1529 93),Z5661,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2358 109),(R Z6708 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3331,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨Z980,Z5077,Z980,Z980⟩,⟨(R u93 Z1581 93),Z5723,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6770,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z207 1),Z3589,Z7707,(R u1 Z207 1)⟩,⟨Z1131,Z5210,Z1131,Z1131⟩,⟨(R u108 Z1846 108),(R (R Z5972 u16 16) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2613 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z486,Z3820,Z486,Z486⟩,⟨Z1329,Z5354,Z1329,Z1329⟩,⟨(R u8 Z2048 8),Z6252,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2784,(R Z7094 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u108 Z595 108),Z4950,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1447,(R (R Z5524 u39 39) u103 103),Z1447,Z1447⟩,⟨(R u108 Z2283 108),Z6500,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z2979,Z7314,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,Z7496,(R u65 Z70 65)⟩,⟨Z1004,(R (R Z5107 u39 39) u103 103),Z1004,Z1004⟩,⟨(R u88 Z1647 88),(R (R (R (R Z5765 u39 39) u60 60) u103 103) u124 124),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2492 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z283,Z3639,Z7744,Z283⟩,⟨(R Z1173 u24 24),(R (R Z5255 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1863,Z6024,Z1863,Z1863⟩,⟨Z2660,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z506,Z3854,Z506,Z506⟩,⟨Z1355,Z5386,Z1355,Z1355⟩,⟨(R Z2107 u33 33),(R (R Z6310 u16 16) u80 80),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7158,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z692 u16 16),Z4980,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1485 93),Z5594,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R Z6568 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u63 Z3018 63),(R Z7387 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,Z7552,(R u65 Z117 65)⟩,⟨Z1030,Z5141,Z1030,Z1030⟩,⟨Z1757,(R (R Z5811 u60 60) u124 124),Z1757,Z1757⟩,⟨(R u49 Z2527 49),Z6833,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3710,Z7784,(R Z326 u39 39)⟩,⟨(R u88 Z1234 88),(R (R Z5288 u39 39) u103 103),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1941,Z6096,Z1941,Z1941⟩,⟨(R u113 Z2719 113),(R Z7026 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z537,Z3883,Z537,Z537⟩,⟨Z1394,Z5429,Z1394,Z1394⟩,⟨(R u108 Z2166 108),(R (R Z6344 u16 16) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2877,(R (R Z7197 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z767,Z5019,Z767,Z767⟩,⟨(R u29 Z1501 29),(R (R Z5630 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z6660,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3183 u61 61),(R (R Z7415 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3512,Z7610,(R u8 Z158 8)⟩,⟨(R u93 Z1083 93),Z5174,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5854 u60 60) u124 124),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2575,Z6854,Z2575,Z2575⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3767,(R Z7817 u64 64),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u93 Z1281 93),Z5323,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1968,(R (R Z6174 u16 16) u80 80),Z1968,Z1968⟩,⟨Z2763,(R (R Z7073 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z560,Z4922,Z560,Z560⟩,⟨Z1416,Z5476,Z1416,Z1416⟩,⟨(R u108 Z2219 108),(R Z6398 u64 64),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u113 Z2928 113),(R Z7282 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z5051 u60 60) u124 124),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1533 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2362 109),(R Z6730 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3310,(R (R Z7448 u16 16) u80 80),Z3310,Z3310⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z3315 u124 124) u127 127),(R (R Z7455 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z936,Z5062,Z936,Z936⟩,⟨(R u29 Z1554 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),Z6743,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z175,Z3531,Z7689,Z175⟩,⟨Z1113,(R (R Z5187 u60 60) u124 124),Z1113,Z1113⟩,⟨Z1821,(R (R Z5866 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2586 49),Z6861,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3793,(R Z7851 u64 64),(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),Z5338,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1973,Z6200,Z1973,Z1973⟩,⟨Z2772,(R (R Z7079 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z565,Z4935,Z565,Z565⟩,⟨Z1425,(R (R Z5486 u39 39) u103 103),Z1425,Z1425⟩,⟨(R u108 Z2225 108),Z6416,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2952,(R (R Z7299 u16 16) u80 80),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,(R (R Z7481 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z985 u81 81),(R (R Z5085 u60 60) u124 124),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1604 u127 127),Z5732,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6778 u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,Z7718,(R u65 Z233 65)⟩,⟨(R u88 Z1136 88),Z5223,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1851,Z5986,Z1851,Z1851⟩,⟨Z2626,Z6926,Z2626,Z2626⟩⟩,⟨⟨Z495,Z3829,Z495,Z495⟩,⟨Z1341,Z5363,Z1341,Z1341⟩,⟨Z2068,Z6276,Z2068,Z2068⟩,⟨(R u63 Z2796 63),Z7122,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4958 u39 39) u103 103),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1460,(R (R Z5560 u39 39) u103 103),Z1460,Z1460⟩,⟨(R (R u108 Z2292 108) u124 124),Z6520,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,⟨Z2992,Z7326,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3434,Z7517,(R u1 Z90 1)⟩,⟨Z1017,(R (R Z5119 u39 39) u103 103),Z1017,Z1017⟩,⟨Z1729,(R (R Z5786 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u113 Z2507 113),Z6801,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3647,(R Z7758 u64 64),(R Z294 u72 72)⟩,⟨(R u88 Z1180 88),Z5264,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z1905 109),Z6036,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2675 u124 124),Z6982,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z511,Z3868,Z511,Z511⟩,⟨Z1360,(R (R Z5400 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u109 Z2128 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2852,(R Z7171 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4994 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1490 93),Z5604,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),Z6592,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7402 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,Z7582,(R u65 Z128 65)⟩,⟨Z1035,Z5150,Z1035,Z1035⟩,⟨(R Z1763 u97 97),(R (R Z5824 u39 39) u103 103),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2532 49),(R Z6838 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3733,(R Z7795 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨(R u88 Z1245 88),(R (R Z5300 u60 60) u124 124),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1950,Z6120,Z1950,Z1950⟩,⟨Z2742,(R (R Z7053 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z545,Z4905,Z545,Z545⟩,⟨Z1404,Z5444,Z1404,Z1404⟩,⟨(R u108 Z2177 108),Z6358,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2883,Z7206,Z2883,Z2883⟩⟩,⟨⟨Z776,(R (R Z5026 u60 60) u124 124),Z776,Z776⟩,⟨(R u29 Z1506 29),Z5648,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2335 45),Z6676,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3206,(R (R Z7434 u16 16) u80 80),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,(R (R Z7459 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z959 u17 17),Z5066,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u29 Z1564 29),(R (R Z5705 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z6756,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3563,Z7697,(R Z188 u72 72)⟩,⟨(R Z1118 u24 24),Z5197,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1828,Z5954,Z1828,Z1828⟩,⟨(R u49 Z2590 49),(R Z6873 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z455,Z3799,Z455,Z455⟩,⟨Z1316,Z5343,Z1316,Z1316⟩,⟨Z2030,Z6220,Z2030,Z2030⟩,⟨Z2777,Z7084,Z2777,Z2777⟩⟩,⟨⟨Z579,Z4941,Z579,Z579⟩,⟨(R Z1438 u60 60),Z5499,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u108 Z2270 108),Z6428,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2964,(R (R Z7304 u16 16) u80 80),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,(R (R Z7486 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z991,Z5091,Z991,Z991⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5747 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u108 Z2472 108),(R (R Z6783 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u8 Z261 8),Z3618,Z7723,(R u8 Z261 8)⟩,⟨Z1146,Z5238,Z1146,Z1146⟩,⟨(R u108 Z1855 108),Z5998,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2647,(R (R Z6937 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z499,Z3842,Z499,Z499⟩,⟨Z1345,(R (R Z5370 u60 60) u124 124),Z1345,Z1345⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6292 u64 64),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2817,Z7132,Z2817,Z2817⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4963 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1465 u124 124),(R (R Z5569 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2298 45),Z6536,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2996 u124 124),(R Z7352 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3452,Z7525,(R u1 Z100 1)⟩,⟨(R u88 Z1022 88),Z5129,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1735 u33 33),(R (R Z5794 u39 39) u103 103),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2515 113),Z6810,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3665,(R Z7768 u64 64),(R Z299 u72 72)⟩,⟨(R u88 Z1184 88),(R (R Z5274 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1930,Z6064,Z1930,Z1930⟩,⟨(R Z2679 u124 124),Z6990,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z519,Z3876,Z519,Z519⟩,⟨Z1378,Z5410,Z1378,Z1378⟩,⟨(R Z2157 u44 44),(R (R Z6332 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2867,Z7183,Z2867,Z2867⟩⟩,⟨⟨Z722,(R (R Z5004 u39 39) u103 103),Z722,Z722⟩,⟨(R u93 Z1494 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),Z6612,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7407 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3496,Z7589,Z141⟩,⟨(R u29 Z1050 29),Z5158,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1789 u33 33),(R (R Z5833 u39 39) u103 103),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2552 113),Z6843,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3759,Z7806,(R u8 Z354 8)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5308,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1956,Z6138,Z1956,Z1956⟩,⟨Z2749,Z7062,Z2749,Z2749⟩⟩,⟨⟨Z551,Z4910,Z551,Z551⟩,⟨Z1409,Z5455,Z1409,Z1409⟩,⟨Z2189,Z6368,Z2189,Z2189⟩,⟨Z2887,(R Z7247 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R Z907 u17 17),(R (R (R (R Z5033 u39 39) u60 60) u103 103) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1510 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),Z6696,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u63 Z3229 63),(R (R Z7440 u16 16) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3325,(R (R Z7464 u16 16) u80 80),Z35⟩,⟨Z969,Z5074,Z969,Z969⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5718,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2421 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3581,Z7703,(R Z192 u72 72)⟩,⟨(R u88 Z1124 88),Z5206,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1837,Z5964,Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z6880 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z475,Z3814,Z475,Z475⟩,⟨Z1323,(R (R Z5349 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u8 Z2045 8),(R (R Z6234 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2781,Z7091,Z2781,Z2781⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4947,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1442,(R (R Z5506 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u108 Z2277 108),Z6444,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R Z2970 u60 60),Z7309,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3395,Z7491,(R u65 Z67 65)⟩,⟨Z998,Z5100,Z998,Z998⟩,⟨(R u88 Z1637 88),Z5757,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R Z2485 u80 80),(R (R Z6788 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z267,Z3633,Z7738,Z267⟩,⟨Z1167,Z5247,Z1167,Z1167⟩,⟨Z1860,Z6012,Z1860,Z1860⟩,⟨(R Z2652 u60 60),(R (R Z6942 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z503,Z3849,Z503,Z503⟩,⟨Z1350,Z5380,Z1350,Z1350⟩,⟨(R u45 Z2084 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2836 u103 103),Z7146,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4971 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),(R (R Z5584 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2303 45),Z6556,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u63 Z3011 63),Z7372,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,(R Z7530 u64 64),(R u1 Z104 1)⟩,⟨(R u88 Z1027 88),Z5136,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1750,Z5807,Z1750,Z1750⟩,⟨(R u49 Z2524 49),Z6829,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3691,Z7774,(R u8 Z305 8)⟩,⟨(R u88 Z1229 88),(R (R Z5282 u60 60) u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1937,Z6080,Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z7013,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z531,Z3880,Z531,Z531⟩,⟨Z1389,Z5422,Z1389,Z1389⟩,⟨(R Z2162 u44 44),(R (R Z6340 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u88 Z2873 88),(R (R Z7193 u16 16) u80 80),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z747 u16 16),Z5010,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),(R Z6626 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7412 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3503,Z7607,(R u8 Z152 8)⟩,⟨(R u93 Z1076 93),(R (R Z5168 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1811,Z5845,Z1811,Z1811⟩,⟨(R u113 Z2556 113),Z6850,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3763,Z7813,(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u29 Z1255 29),Z5318,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,Z6160,Z1962,Z1962⟩,⟨Z2754,(R (R Z7069 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z557,Z4915,Z557,Z557⟩,⟨Z1413,(R (R Z5470 u60 60) u124 124),Z1413,Z1413⟩,⟨(R Z2212 u44 44),Z6388,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2916 u61 61),Z7267,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z923,Z5040,Z923,Z923⟩,⟨(R u93 Z1530 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2359 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3304,(R (R Z7444 u16 16) u80 80),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3333,(R (R Z7474 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z981,Z5078,Z981,Z981⟩,⟨(R u93 Z1582 93),(R (R Z5725 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6771,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,Z7708,(R u65 Z221 65)⟩,⟨(R u88 Z1132 88),Z5211,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1847,Z5974,Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z6890,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z488,Z3821,Z488,Z488⟩,⟨Z1332,(R (R Z5355 u39 39) u103 103),Z1332,Z1332⟩,⟨(R u8 Z2049 8),Z6256,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2785,Z7096,Z2785,Z2785⟩⟩,⟨⟨Z599,Z4953,Z599,Z599⟩,⟨Z1450,(R (R Z5529 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u108 Z2286 108),Z6504,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z2982,Z7316,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3422,(R Z7500 u64 64),(R u65 Z71 65)⟩,⟨Z1005,Z5111,Z1005,Z1005⟩,⟨(R u88 Z1650 88),(R (R Z5766 u39 39) u103 103),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2496 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z290,Z3641,Z7745,Z290⟩,⟨(R u88 Z1175 88),Z5256,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u108 Z1864 108),(R Z6026 u64 64),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2661,Z6946,Z2661,Z2661⟩⟩,⟨⟨Z507,Z3855,Z507,Z507⟩,⟨Z1356,(R (R Z5387 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u109 Z2110 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,Z7159,Z2840,Z2840⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4988 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z6572,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3023 u60 60),(R Z7394 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3464,(R Z7556 u64 64),(R u65 Z118 65)⟩,⟨Z1031,Z5144,Z1031,Z1031⟩,⟨(R Z1759 u97 97),(R (R Z5814 u60 60) u124 124),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2528 49),Z6834,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z340,Z3715,(R Z7786 u64 64),Z340⟩,⟨(R u88 Z1236 88),(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1943,(R Z6100 u64 64),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z539,Z3884,Z539,Z539⟩,⟨Z1395,Z5433,Z1395,Z1395⟩,⟨Z2171,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2171,Z2171⟩,⟨Z2878,(R (R Z7199 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5021 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z6664,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3195,(R (R Z7417 u16 16) u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3524,(R Z7611 u64 64),(R u8 Z159 8)⟩,⟨(R Z1091 u81 81),(R (R Z5175 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1815 u97 97),(R (R Z5857 u60 60) u124 124),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2576 49),(R Z6855 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3769,Z7833,(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u93 Z1286 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1969,(R (R Z6176 u16 16) u80 80),Z1969,Z1969⟩,⟨Z2768,(R (R Z7074 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z561,Z4928,Z561,Z561⟩,⟨Z1418,(R (R Z5478 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u108 Z2220 108),(R Z6400 u64 64),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u113 Z2933 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z931 u81 81),Z5052,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1534 93),(R (R Z5680 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2363 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7450 u16 16) u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36142 ok36142)
