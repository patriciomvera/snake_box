import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s20058 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150503874056812068880) (lf 57349) (lf 57349)) (node (lf 26941189316623) (lf 8265105225299742343240) (lf 26941189316623) (lf 26941189316623)) (lf 1728715) (lf 3342663)) (node (node (lf 9597722763) (lf 9298167905236374257692) (lf 9597722763) (lf 9597722763)) (node (lf 8389140541) (lf 747672310840082440) (lf 8389140541) (lf 8389140541)) (lf 1908967) (lf 1008895936393117712)) (node (node (lf 14161191059) (lf 963864884029161516) (lf 14161191059) (lf 14161191059)) (node (lf 1044949476249747652) (lf 8560036925811680657422) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 139104933028053) (lf 1008913530995081268)) (node (node (lf 1368227) (lf 1135006070465888308) (lf 1368227) (lf 1368227)) (node (lf 15101206673) (lf 891802892078989348) (lf 15101206673) (lf 15101206673)) (lf 3178765) (lf 702640710331105296))) (node (node (node (lf 1409359877) (lf 1008892084880654364) (lf 1409359877) (lf 1409359877)) (node (lf 4362477613) (lf 9298122900026426048596) (lf 4362477613) (lf 4362477613)) (lf 15101304989) (lf 3490135)) (node (node (lf 95118293082253) (lf 1116991671687872542) (lf 95118293082253) (lf 95118293082253)) (node (lf 1728707) (lf 9002893888271801679880) (lf 1728707) (lf 1728707)) (lf 15906726091) (lf 1008895937198424092)) (node (node (lf 12147925125) (lf 9298122878036193493036) (lf 12147925125) (lf 12147925125)) (node (lf 59928820162573) (lf 6493992585651732906004) (lf 59928820162573) (lf 59928820162573)) (lf 2040023) (lf 109964249595968)) (node (node (lf 3288653861) (lf 109955995140150) (lf 3288653861) (lf 3288653861)) (node (lf 102762089264516544363790356) (lf 8560118003799113007142) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3522845) (lf 1134986279256309776))) (node (node (node (lf 2617319431) (lf 8264952078723155656732) (lf 2617319431) (lf 2617319431)) (node (lf 101167217803412) (lf 6051162634893771505672) (lf 101167217803412) (lf 101167217803412)) (lf 827459) (lf 3514795)) (node (node (lf 9731956871) (lf 1117002666804314142) (lf 9731956871) (lf 9731956871)) (node (lf 12027664485213765386246) (lf 6494001588452941152268) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 139104127590605) (lf 138546787147806)) (node (node (lf 10134659209) (lf 116553870213166) (lf 10134659209) (lf 10134659209)) (node (lf 8707854109071898132620) (lf 7674584207470803320854) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16712016057) (lf 954873077803057219)) (node (node (lf 3825606665) (lf 1135023662652096566) (lf 3825606665) (lf 3825606665)) (node (lf 12617996333166656897094) (lf 8707800048277673082928) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3408175) (lf 1116971880478523408))) (node (node (node (lf 13356032135) (lf 8265042150715703230492) (lf 13356032135) (lf 13356032135)) (node (lf 66524279136309) (lf 8559928836122088685576) (lf 66524279136309) (lf 66524279136309)) (lf 7315693637) (lf 3416479)) (node (node (lf 79724190736521) (lf 94562295332908) (lf 79724190736521) (lf 79724190736521)) (node (lf 57729259986953) (lf 6051198666989325418510) (lf 57729259986953) (lf 57729259986953)) (lf 129757943038128) (lf 117653516083246)) (node (node (lf 85837127663780156267462668) (lf 1117010363385823278) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14027432137) (lf 7305703376888051138596) (lf 14027432137) (lf 14027432137)) (lf 8389402689) (lf 1135023662652096579)) (node (node (lf 90673421238059478307651620) (lf 1117004865827602496) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 66526426865737) (lf 936857580050448454) (lf 66526426865737) (lf 66526426865737)) (lf 3350935) (lf 1116971880478588944)))) (node (node (node (node (lf 1106053) (lf 9150539902853831098384) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 9298276015816687157320) (lf 61026049777679) (lf 61026049777679)) (lf 6510321741) (lf 3391821)) (node (node (lf 1155085) (lf 1008900880973791262) (lf 1155085) (lf 1155085)) (node (lf 4094009373) (lf 7231916385199915925512) (lf 4094009373) (lf 4094009373)) (lf 1892519) (lf 1134996725959720976)) (node (node (lf 46731190509573) (lf 7527172396562072010796) (lf 46731190509573) (lf 46731190509573)) (node (lf 1044949476249731208) (lf 8560081961807954444302) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 136905641074869) (lf 4496818230)) (node (node (lf 125906229436549) (lf 8265060178308352278580) (lf 125906229436549) (lf 125906229436549)) (node (lf 16309199059) (lf 936838889829171236) (lf 16309199059) (lf 16309199059)) (lf 3457297) (lf 8264843985735028801552))) (node (node (node (lf 4630683653) (lf 774704901438930972) (lf 4630683653) (lf 4630683653)) (node (lf 11879686289) (lf 9150593984532266614870) (lf 11879686289) (lf 11879686289)) (lf 16980353229) (lf 3277145)) (node (node (lf 112711552966797) (lf 116553870131230) (lf 112711552966797) (lf 112711552966797)) (node (lf 97926681079912863791333380) (lf 936823495189987336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16980484331) (lf 1134992876326379548)) (node (node (lf 117110136348821) (lf 98960341893166) (lf 117110136348821) (lf 117110136348821)) (node (lf 100344827939109294114947084) (lf 7674584206371291693076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 136355684073686) (lf 116553870237760)) (node (node (lf 3825606695) (lf 123151745286198) (lf 3825606695) (lf 3825606695)) (node (lf 134705007206597) (lf 1044926379995103270) (lf 134705007206597) (lf 134705007206597)) (lf 3473695) (lf 7379472327789397770256))) (node (node (node (lf 4764852231) (lf 900805692213346332) (lf 4764852231) (lf 4764852231)) (node (lf 1098979476296204436) (lf 7674476113383164837896) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1990885) (lf 3211631)) (node (node (lf 26939175854093) (lf 1117004865827602462) (lf 26939175854093) (lf 26939175854093)) (node (lf 14430052551) (lf 6789194529629104635916) (lf 14430052551) (lf 14430052551)) (lf 9298226494919463764140) (lf 94568939257900)) (node (node (lf 1220745) (lf 138546787123246) (lf 1220745) (lf 1220745)) (node (lf 114362766901390) (lf 6789149499130388987926) (lf 114362766901390) (lf 114362766901390)) (lf 1007731) (lf 1117002666804314179)) (node (node (lf 10920724719606016802824) (lf 1117015860944044086) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 12617996333166656798742) (lf 7674728341350577111096) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3375413) (lf 7527082309176361648144))) (node (node (node (lf 1140924421) (lf 7896125283639350624284) (lf 1140924421) (lf 1140924421)) (node (lf 4362543157) (lf 7674521149379438624776) (lf 4362543157) (lf 4362543157)) (lf 15638241477) (lf 3383707)) (node (node (lf 11879456911) (lf 810742495222071340) (lf 11879456911) (lf 11879456911)) (node (lf 57730333745221) (lf 6125057700878335901710) (lf 57730333745221) (lf 57730333745221)) (lf 1990867) (lf 136350381572142)) (node (node (lf 1288046537603203086) (lf 1135043453861691438) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 15101206729) (lf 9002803831672416895012) (lf 15101206729) (lf 15101206729)) (lf 3195139) (lf 1117010363385823299)) (node (node (lf 90673421238059478307602444) (lf 1117009263874179136) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12691900407449987481672) (lf 114356591984720) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3506497) (lf 954842291477413904)))) (node (node (node (node (lf 1138823) (lf 9298122862643030704144) (lf 1138823) (lf 1138823)) (node (lf 11142328842320922066958) (lf 9298113888429124780108) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 8389369941) (lf 3375445)) (node (node (lf 42334217707533) (lf 116553870065694) (lf 42334217707533) (lf 42334217707533)) (node (lf 1441187618913452080) (lf 9002803816279254106120) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 16712016103) (lf 85766403702812)) (node (node (lf 10182981059645083369476) (lf 9150503889449974857772) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 15772262603) (lf 9002839848374808018958) (lf 15772262603) (lf 15772262603)) (lf 9298276040563618513108) (lf 123156241842230)) (node (node (lf 1026919682161262724) (lf 9150539922645040398388) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16309182611) (lf 7231916401692590342182) (lf 16309182611) (lf 16309182611)) (lf 3162391) (lf 79167924453392))) (node (node (node (lf 13221568645) (lf 8264916049926136627228) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412517) (lf 828752495148040219) (lf 64324987412517) (lf 64324987412517)) (lf 6510338079) (lf 3440987)) (node (node (lf 7527046286980976582794) (lf 109955995140126) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 117111478853765) (lf 1098953083654438920) (lf 117111478853765) (lf 117111478853765)) (lf 139104127639725) (lf 112155286855710)) (node (node (lf 47832447049751) (lf 4295409710) (lf 47832447049751) (lf 47832447049751)) (node (lf 112713566560397) (lf 6789194534027151147028) (lf 112713566560397) (lf 112713566560397)) (lf 66528306077785) (lf 123151745310784)) (node (node (lf 7046897703) (lf 963880277192015926) (lf 7046897703) (lf 7046897703)) (node (lf 990909030104334484) (lf 7674674293757002055728) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326247) (lf 8264916043329066860560))) (node (node (node (lf 10134560903) (lf 1134992876326273052) (lf 10134560903) (lf 10134560903)) (node (lf 30239992635415) (lf 5534662808028219293704) (lf 30239992635415) (lf 30239992635415)) (lf 1892515) (lf 3482023)) (node (node (lf 44533509398543) (lf 1117009263874179102) (lf 44533509398543) (lf 44533509398543)) (node (lf 8486466154191170060422) (lf 828739303156154380) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906709713) (lf 954857684640227372)) (node (node (lf 101165137297544) (lf 1135017065582231598) (lf 101165137297544) (lf 101165137297544)) (node (lf 1712209) (lf 7231871364596804927524) (lf 1712209) (lf 1712209)) (lf 114852565098911132447113276) (lf 1008918477656555596)) (node (node (lf 3154485291) (lf 954873077803057216) (lf 3154485291) (lf 3154485291)) (node (lf 118211594469526) (lf 9002947957855609290808) (lf 118211594469526) (lf 118211594469526)) (lf 3359031) (lf 9150395787665754980368))) (node (node (node (lf 9731907717) (lf 7896161312436369653788) (lf 9731907717) (lf 9731907717)) (node (lf 16644513972) (lf 7674584199774221926408) (lf 16644513972) (lf 16644513972)) (lf 15906676901) (lf 89619861717008)) (node (node (lf 11879456909) (lf 9297969755648862617644) (lf 11879456909) (lf 11879456909)) (node (lf 48933703852041) (lf 7305649321597894688782) (lf 48933703852041) (lf 48933703852041)) (lf 66528305913909) (lf 98966985687092)) (node (node (lf 1286289) (lf 1116991671687888948) (lf 1286289) (lf 1286289)) (node (lf 15101206673) (lf 828752497295687716) (lf 15101206673) (lf 15101206673)) (lf 3449251) (lf 1117015860944044099)) (node (node (lf 130303739076749) (lf 1135024762163740736) (lf 130303739076749) (lf 130303739076749)) (lf 778323) (lf 3195205) (lf 1134986279256588304)))) (node (node (node (node (lf 1335435) (lf 774704900767727644) (lf 1335435) (lf 1335435)) (node (lf 26941189365777) (lf 9150593979034708475980) (lf 26941189365777) (lf 26941189365777)) (lf 8389369885) (lf 3539285)) (node (node (lf 112709673787531) (lf 138546786975774) (lf 112709673787531) (lf 112709673787531)) (node (lf 680003) (lf 8560117987306438590472) (lf 680003) (lf 680003)) (lf 16712016073) (lf 918823944650850332)) (node (node (lf 117110136283283) (lf 9150539918246993887276) (lf 117110136283283) (lf 117110136283283)) (node (lf 1679437) (lf 9002947934765865107470) (lf 1679437) (lf 1679437)) (lf 9298276040562678857908) (lf 138549404860470)) (node (node (lf 88859811120685952352403462) (lf 9298122882434240004148) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933972254741) (lf 9002803832771928522790) (lf 48933972254741) (lf 48933972254741)) (lf 3391773) (lf 918813493921300496))) (node (node (node (lf 11074183301) (lf 963856087935991836) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593337380) (lf 107758045659163) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6510288977) (lf 3375457)) (node (node (lf 17043571204107) (lf 123151745286174) (lf 17043571204107) (lf 17043571204107)) (node (lf 8412634141899923931268) (lf 6125057699778824273932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906676909) (lf 123151745310750)) (node (node (lf 14429642899) (lf 136347495350318) (lf 14429642899) (lf 14429642899)) (node (lf 130305886822541) (lf 6493992586751244533782) (lf 130305886822541) (lf 130305886822541)) (lf 8120901689) (lf 138549404860480)) (node (node (lf 7046832165) (lf 1008918473160097846) (lf 7046832165) (lf 7046832165)) (node (lf 1098999269653250196) (lf 7674728336952530599984) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3375405) (lf 918813493921431568))) (node (node (node (lf 11208351879) (lf 1008892084880932892) (lf 11208351879) (lf 11208351879)) (node (lf 1396146674501730326) (lf 6789041405042750504968) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 8929278100447367282850) (lf 3187075)) (node (node (lf 44533509398537) (lf 1135024762163740702) (lf 44533509398537) (lf 44533509398537)) (node (lf 57729796874311) (lf 936825694213242892) (lf 57729796874311) (lf 57729796874311)) (lf 15839592656) (lf 1116987276527599660)) (node (node (lf 1286173) (lf 1008922871206674478) (lf 1286173) (lf 1286173)) (node (lf 53331750363153) (lf 8560036937906308562980) (lf 53331750363153) (lf 53331750363153)) (lf 16980476124) (lf 963886874261880899)) (node (node (lf 26941055082509) (lf 1135017065582231616) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287348809) (lf 9002947964452679057476) (lf 53332287348809) (lf 53332287348809)) (lf 3359035) (lf 918813493921497104))) (node (node (node (lf 1006739467) (lf 8265105201110486532124) (lf 1006739467) (lf 1006739467)) (node (lf 11585104750432842235930) (lf 6494001586253917896712) (lf 11585104750432842235930) (lf 11585104750432842235930)) (lf 7449944167) (lf 79169334018064)) (node (node (lf 14027202705) (lf 1135001672419295276) (lf 14027202705) (lf 14027202705)) (node (lf 128106595147973) (lf 6494001589552452780046) (lf 128106595147973) (lf 128106595147973)) (lf 136905641320629) (lf 954862082686738484)) (node (node (lf 319523) (lf 954862082686713908) (lf 319523) (lf 319523)) (node (lf 114912724066449) (lf 7674728330355460833316) (lf 114912724066449) (lf 114912724066449)) (lf 3178761) (lf 1135043456478969976)) (node (node (lf 129754184654988) (lf 9150503904843137646664) (lf 129754184654988) (lf 129754184654988)) (lf 1007699) (lf 3211591) (lf 9298059812248247402512))))) (node (node (node (node (node (lf 155655) (lf 9298077826646756917264) (lf 155655) (lf 155655)) (node (lf 61026184060967) (lf 9298122893429356281928) (lf 61026184060967) (lf 61026184060967)) (lf 14765670602) (lf 3457353)) (node (node (lf 13624254603) (lf 9298275991627431346204) (lf 13624254603) (lf 13624254603)) (node (lf 4094074925) (lf 8560036922513145774088) (lf 4094074925) (lf 4094074925)) (lf 15638257863) (lf 1008885487811190800)) (node (node (lf 14161207443) (lf 1008900880973955116) (lf 14161207443) (lf 14161207443)) (node (lf 936859236700815496) (lf 6789194530728616263694) (lf 936859236700815496) (lf 936859236700815496)) (lf 139104933028021) (lf 1135006073083625524)) (node (node (lf 1351717) (lf 8265042163909842763828) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 936838888352776228) (lf 1728595) (lf 1728595)) (lf 3375377) (lf 702640711002193936))) (node (node (node (lf 4630585349) (lf 1116978477548159004) (lf 4630585349) (lf 4630585349)) (node (lf 3288702993) (lf 9150593983432754987092) (lf 3288702993) (lf 3288702993)) (lf 14832804045) (lf 3539287)) (node (node (lf 112711552868493) (lf 1135006070465789982) (lf 112711552868493) (lf 112711552868493)) (node (lf 1613893) (lf 7674737322161552801800) (lf 1613893) (lf 1613893)) (lf 15839617226) (lf 1008892084880957468)) (node (node (lf 14295408773) (lf 9150593961442522431532) (lf 14295408773) (lf 14295408773)) (node (lf 59928551661581) (lf 6789140490831622602772) (lf 59928551661581) (lf 59928551661581)) (lf 16711999703) (lf 112161125400640)) (node (node (lf 3825524773) (lf 112155286831158) (lf 3825524773) (lf 3825524773)) (node (lf 102762974726246480931749908) (lf 8707691956389057855526) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3359007) (lf 774698303832293392))) (node (node (node (lf 4764803079) (lf 9150395794262824747036) (lf 4764803079) (lf 4764803079)) (node (lf 134152768102564) (lf 6493884492663606050824) (lf 134152768102564) (lf 134152768102564)) (lf 106994141370981130044981282) (lf 3539297)) (node (node (lf 79174434898054) (lf 1135017065582231582) (lf 79174434898054) (lf 79174434898054)) (node (lf 12027736542807803314182) (lf 6789149493632830849036) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 139104127590573) (lf 94568939110444)) (node (node (lf 12416376981) (lf 117653516058670) (lf 12416376981) (lf 12416376981)) (node (lf 8707854109071898083468) (lf 738672808166719510) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 136905641238713) (lf 963880277192015939)) (node (node (lf 7046897713) (lf 1008923970718318646) (lf 7046897713) (lf 7046897713)) (node (lf 103366625961301253300994070) (lf 96764405940272) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3440943) (lf 1134986279256440848))) (node (node (node (lf 7305658333200028598407) (lf 9150485866255372320796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362543159) (lf 9002650693891923230728) (lf 4362543159) (lf 4362543159)) (lf 7852564549) (lf 3473789)) (node (node (lf 9731956877) (lf 900814488306303020) (lf 9731956877) (lf 9731956877)) (node (lf 48933703852101) (lf 6789068429939049660430) (lf 48933703852101) (lf 48933703852101)) (lf 1990771) (lf 123156241842222)) (node (node (lf 10537312397) (lf 1135024762163740718) (lf 10537312397) (lf 10537312397)) (node (lf 15101206733) (lf 7674638258362913259556) (lf 15101206733) (lf 15101206733)) (lf 8120967233) (lf 1008923975214694486)) (node (node (lf 90673421184014633310388236) (lf 1135019264605519936) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 66526963769417) (lf 8560226107782356140102) (lf 66526963769417) (lf 66526963769417)) (lf 3375425) (lf 1134986279256506384)))) (node (node (node (node (lf 1138821) (lf 9298113855443775946768) (lf 1138821) (lf 1138821)) (node (lf 11142049619144025096206) (lf 7896161338824648720460) (lf 11142049619144025096206) (lf 11142049619144025096206)) (lf 8389402717) (lf 3457357)) (node (node (lf 15944059559947) (lf 1116987273641295902) (lf 15944059559947) (lf 15944059559947)) (node (lf 8389107757) (lf 7674638242969750470664) (lf 8389107757) (lf 8389107757)) (lf 15503777959) (lf 1134986279256612880)) (node (node (lf 46732801187861) (lf 8265042159511796252716) (lf 46732801187861) (lf 46732801187861)) (node (lf 1663051) (lf 7231952417295469838350) (lf 1663051) (lf 1663051)) (lf 139104664461525) (lf 112155286855734)) (node (node (lf 810742502000967812) (lf 9150503893848021368884) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14295916691) (lf 9002947946860493013028) (lf 14295916691) (lf 14295916691)) (lf 3490065) (lf 9150287701274697891856))) (node (node (node (lf 9463472261) (lf 774704902110019612) (lf 9463472261) (lf 9463472261)) (node (lf 11879678096) (lf 9298167937122211463254) (lf 11879678096) (lf 11879678096)) (lf 14832738461) (lf 3342681)) (node (node (lf 6346382602072256233604) (lf 123151745204254) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97926681115941660810297348) (lf 8560226073697495678984) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906726093) (lf 98960543219742)) (node (node (lf 1237015) (lf 1008905279020367918) (lf 1237015) (lf 1237015)) (node (lf 100344827939107644646129676) (lf 738671708655091732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2039929) (lf 117653516083264)) (node (node (lf 3288653833) (lf 136347495432246) (lf 3288653833) (lf 3288653833)) (node (lf 121510330671253) (lf 91266847801382) (lf 121510330671253) (lf 121510330671253)) (lf 3490079) (lf 7527046280379342618640))) (node (node (node (lf 4764917767) (lf 963856087936057372) (lf 4764917767) (lf 4764917767)) (node (lf 31339772796967) (lf 630578720528236552) (lf 31339772796967) (lf 31339772796967)) (lf 1876131) (lf 3244399)) (node (node (lf 44531361898509) (lf 1135019264605519902) (lf 44531361898509) (lf 44531361898509)) (node (lf 15503794375) (lf 7674638245168773726220) (lf 15503794375) (lf 15503794375)) (lf 201218077835366) (lf 94562496806956)) (node (node (lf 1515669) (lf 918844280247222318) (lf 1515669) (lf 1515669)) (node (lf 13960298638) (lf 792716003695263766) (lf 13960298638) (lf 13960298638)) (lf 2072701) (lf 1135017065582231619)) (node (node (lf 10920940892388130586632) (lf 1135030259721961526) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 12617996332616565440534) (lf 882806687940509752) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3391797) (lf 7822230214356251344912))) (node (node (node (lf 4899086345) (lf 8265060165114212745244) (lf 4899086345) (lf 4899086345)) (node (lf 66524816023605) (lf 6125057697579801018376) (lf 66524816023605) (lf 66524816023605)) (lf 15638241445) (lf 3309953)) (node (node (lf 14026940559) (lf 7527082324569524437036) (lf 14026940559) (lf 14026940559)) (node (lf 48933166948361) (lf 6493992582353198022670) (lf 48933166948361) (lf 48933166948361)) (lf 2007157) (lf 136347495456814)) (node (node (lf 1288081172555055126) (lf 98960341909556) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 1712329) (lf 7231952429390097743908) (lf 1712329) (lf 1712329)) (lf 3219847) (lf 1135024764781297750)) (node (node (lf 97318390243469) (lf 1135023662652096576) (lf 97318390243469) (lf 97318390243469)) (node (lf 778333) (lf 1098992666073038928) (lf 778333) (lf 778333)) (lf 3522881) (lf 963849490866372624)))) (node (node (node (node (lf 1335431) (lf 9150593946049359642640) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 8265105227498765598796) (lf 1450033) (lf 1450033)) (lf 6241820701) (lf 3391829)) (node (node (lf 42334217805837) (lf 117653515911198) (lf 42334217805837) (lf 42334217805837)) (node (lf 565315) (lf 7231952413996934955016) (lf 565315) (lf 565315)) (lf 15638257865) (lf 89620667170844)) (node (node (lf 12147925139) (lf 9298077842039919706156) (lf 12147925139) (lf 12147925139)) (node (lf 13758980235) (lf 7674728318260832927758) (lf 13758980235) (lf 13758980235)) (lf 9298276040563618513076) (lf 123151745310774)) (node (node (lf 8412526040113556504708) (lf 9298113875234985246772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8929188018558074372242) (lf 7674638259462424887334) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3277079) (lf 810727101253795856))) (node (node (node (lf 10000375941) (lf 9150359765465805717532) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864341) (lf 828752499644497956) (lf 64325255864341) (lf 64325255864341)) (lf 6376054815) (lf 3473755)) (node (node (lf 7527046286980775231620) (lf 112155286831134) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 117111747289221) (lf 6493893502061884063756) (lf 117111747289221) (lf 117111747289221)) (lf 130307900154029) (lf 116553870237726)) (node (node (lf 10256632915856606773254) (lf 109955995058222) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 130306155323589) (lf 792714904183635988) (lf 130306155323589) (lf 130306155323589)) (lf 66528306077753) (lf 123158389325888)) (node (node (lf 7046750217) (lf 1008916274136809526) (lf 7046750217) (lf 7046750217)) (node (lf 1098999269653364884) (lf 828759094365454384) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3375401) (lf 9150359758868735950864))) (node (node (node (lf 11208302727) (lf 900805692213428252) (lf 11208302727) (lf 11208302727)) (node (lf 11437233557518980268054) (lf 6051171642093026263048) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1990891) (lf 3424627)) (node (node (lf 26939175837705) (lf 1135023662652096542) (lf 26939175837705) (lf 26939175837705)) (node (lf 1646665) (lf 9002839847275296391180) (lf 1646665) (lf 1646665)) (lf 15906709681) (lf 963864884029186092)) (node (node (lf 237595) (lf 1008918473160097838) (lf 237595) (lf 237595)) (node (lf 53331750395977) (lf 7305658340891777351716) (lf 53331750395977) (lf 53331750395977)) (lf 139104597410012) (lf 1008918473160097859)) (node (node (lf 7181033515) (lf 963880277192015936) (lf 7181033515) (lf 7181033515)) (node (lf 53332287348821) (lf 9002902928456405270596) (lf 53332287348821) (lf 53332287348821)) (lf 3408183) (lf 9297969740255699828752))) (node (node (node (lf 13490069641) (lf 8265096193911231774748) (lf 13490069641) (lf 13490069641)) (node (lf 499763) (lf 738665111585325064) (lf 499763) (lf 499763)) (lf 16443547845) (lf 810737552788455440)) (node (node (lf 14026940557) (lf 94562295398444) (lf 14026940557) (lf 14026940557)) (node (lf 57729796874249) (lf 7674584203072756809742) (lf 57729796874249) (lf 57729796874249)) (lf 68727329169461) (lf 98960543236148)) (node (node (lf 1843357) (lf 1135006070465806388) (lf 1843357) (lf 1843357)) (node (lf 1712273) (lf 8560118002699601379364) (lf 1712273) (lf 1712273)) (lf 3482023) (lf 1117015865977405536)) (node (node (lf 96768634421388) (lf 1117015860944044096) (lf 96768634421388) (lf 96768634421388)) (lf 778315) (lf 3260741) (lf 7527172381168909221904)))) (node (node (node (node (lf 1597579) (lf 85766202179612) (lf 1597579) (lf 1597579)) (node (lf 4362477615) (lf 9298167931624653324364) (lf 4362477615) (lf 4362477615)) (lf 15101305045) (lf 3359063)) (node (node (lf 112710479093899) (lf 98960341893150) (lf 112710479093899) (lf 112710479093899)) (node (lf 1614019) (lf 7674728314962298044424) (lf 1614019) (lf 1614019)) (lf 1117020816129425608) (lf 918820090991370268)) (node (node (lf 10537312389) (lf 9298113870836938735660) (lf 10537312389) (lf 10537312389)) (node (lf 59928551710789) (lf 78072708268046) (lf 59928551710789) (lf 59928551710789)) (lf 2040051) (lf 138546787147830)) (node (node (lf 15436406946) (lf 9150593965840568942644) (lf 15436406946) (lf 15436406946)) (node (lf 64327403610133) (lf 7231952430489609371686) (lf 64327403610133) (lf 64327403610133)) (lf 3440925) (lf 954842291477135376))) (node (node (node (lf 13221666949) (lf 1008892084880785436) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593337364) (lf 107760394633284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 12986944728738600517712) (lf 3408225)) (node (node (lf 25840603766799) (lf 136347495432222) (lf 25840603766799) (lf 25840603766799)) (node (lf 8412670170696942895236) (lf 6493992581253686394892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16980484301) (lf 123158389325854)) (node (node (lf 14429642887) (lf 138546787041326) (lf 14429642887) (lf 14429642887)) (node (lf 8707854109071898132676) (lf 6789140491931134230550) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 66527500640313) (lf 138546787147840)) (node (node (lf 3825508361) (lf 1117004865827602486) (lf 3825508361) (lf 3825508361)) (node (lf 1761367) (lf 882802289893998640) (lf 1761367) (lf 1761367)) (lf 3391789) (lf 954842291477266448))) (node (node (node (lf 13355835527) (lf 1116978477548437532) (lf 13355835527) (lf 13355835527)) (node (lf 1515577) (lf 7231763262812585050120) (lf 1515577) (lf 1515577)) (lf 1876069) (lf 3219847)) (node (node (lf 10035244958226898321416) (lf 1117015860944044062) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 44535120453641) (lf 8707800028486463782924) (lf 44535120453641) (lf 44535120453641)) (lf 15839592624) (lf 1116987273641484332)) (node (node (lf 10478020865789331144716) (lf 1117009263874179118) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1513262256791060552) (lf 9002758795676143108132) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 139104597410012) (lf 1008922871206674499)) (node (node (lf 59926672416805) (lf 954875276826345536) (lf 59926672416805) (lf 59926672416805)) (node (lf 66526963769431) (lf 1044942872669519940) (lf 66526963769431) (lf 66526963769431)) (lf 3391803) (lf 954842291477331984))) (node (node (node (lf 5033271307) (lf 9150548916650155622428) (lf 5033271307) (lf 5033271307)) (node (lf 4362575925) (lf 6789149491433807593480) (lf 4362575925) (lf 4362575925)) (lf 7449927751) (lf 918813493921603600)) (node (node (lf 7674638247921714299016) (lf 900814488306450476) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 110514274869385) (lf 6789149494732342476814) (lf 110514274869385) (lf 110514274869385)) (lf 139104664576213) (lf 963869282075697204)) (node (node (lf 352291) (lf 963869282075672628) (lf 352291) (lf 352291)) (node (lf 14027432081) (lf 882795692824231972) (lf 14027432081) (lf 14027432081)) (lf 3211529) (lf 1135043453861691459)) (node (node (lf 129753983254668) (lf 9298077857433082495048) (lf 129753983254668) (lf 129753983254668)) (lf 104576584825608356753915930) (lf 3227975) (lf 7822338300747308433424))))) (node (node (node (node (node (lf 548871) (lf 7896161305839299887120) (lf 548871) (lf 548871)) (node (lf 61026184060943) (lf 9150593976835685220424) (lf 61026184060943) (lf 61026184060943)) (lf 1810525) (lf 3162443)) (node (node (lf 13624270987) (lf 94561087356958) (lf 13624270987) (lf 13624270987)) (node (lf 4094074909) (lf 9002758780282980319240) (lf 4094074909) (lf 4094074909)) (lf 15638257831) (lf 1116982327450206224)) (node (node (lf 115458788458643) (lf 1116987273641459756) (lf 115458788458643) (lf 115458788458643)) (node (lf 1044945627757707400) (lf 7674638246268285353998) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 136905641205973) (lf 1135006070465912884)) (node (node (lf 3557138469) (lf 9150485879449511854132) (lf 3557138469) (lf 3557138469)) (node (lf 5839167571) (lf 8560226089090658467876) (lf 5839167571) (lf 5839167571)) (lf 3408145) (lf 7822122127965194256400))) (node (node (node (lf 1409392645) (lf 1134992876326076444) (lf 1409392645) (lf 1409392645)) (node (lf 35737416605713) (lf 9298167936022699835476) (lf 35737416605713) (lf 35737416605713)) (lf 16980353237) (lf 3178841)) (node (node (lf 95118293049477) (lf 4295409694) (lf 95118293049477) (lf 95118293049477)) (node (lf 46734412161093) (lf 891787498916200456) (lf 46734412161093) (lf 46734412161093)) (lf 1941613) (lf 1116978477548462108)) (node (node (lf 14295670933) (lf 9298167914032467279916) (lf 14295670933) (lf 14295670933)) (node (lf 100344237589254090412032012) (lf 7231862348601457147924) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1990871) (lf 112155286855744)) (node (node (lf 2617548809) (lf 116553870213174) (lf 2617548809) (lf 2617548809)) (node (lf 134704470319301) (lf 9002839861568947552294) (lf 134704470319301) (lf 134704470319301)) (lf 3408159) (lf 6641602564839673528336))) (node (node (node (lf 1543626759) (lf 9297969746852769595420) (lf 1543626759) (lf 1543626759)) (node (lf 134152768102548) (lf 6789032397843495747592) (lf 134152768102548) (lf 134152768102548)) (lf 1892581) (lf 3195235)) (node (node (lf 1187857) (lf 954875276826345502) (lf 1187857) (lf 1187857)) (node (lf 98531217821732469624815622) (lf 7674593209172499939340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 130307497500845) (lf 810742501865848876)) (node (node (lf 1237129) (lf 123151745286190) (lf 1237129) (lf 1237129)) (node (lf 13624729743) (lf 8560027923010472411158) (lf 13624729743) (lf 13624729743)) (lf 136905574121656) (lf 1008916274136809539)) (node (node (lf 7046832137) (lf 1117010363385823286) (lf 7046832137) (lf 7046832137)) (node (lf 12617996333166656897046) (lf 1098975073886994480) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3457327) (lf 810727101388193808))) (node (node (node (lf 1122313) (lf 9298059818845317169180) (lf 1122313) (lf 1122313)) (node (lf 66524816023607) (lf 6493920521460625080328) (lf 66524816023607) (lf 66524816023607)) (lf 15906709733) (lf 3506557)) (node (node (lf 97316511015053) (lf 1008900880973807660) (lf 97316511015053) (lf 97316511015053)) (node (lf 57729796874309) (lf 6051207674188580175886) (lf 57729796874309) (lf 57729796874309)) (lf 13651140117478999998514) (lf 123151745310766)) (node (node (lf 14832345237) (lf 1117015860944044078) (lf 14832345237) (lf 14832345237)) (node (lf 1712333) (lf 792723700276658212) (lf 1712333) (lf 1712333)) (lf 211114555015264) (lf 1008923970718318659)) (node (node (lf 90673421238059478307651596) (lf 963886874261880896) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12691900403601495457864) (lf 1044943972181147718) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3408193) (lf 900799095143661584)))) (node (node (node (node (lf 1204357) (lf 8265105194513416765456) (lf 1204357) (lf 1204357)) (node (lf 11142328842871013457958) (lf 8265096220299510841420) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 6510321693) (lf 3244369)) (node (node (lf 24740957921293) (lf 1135001672419213342) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107741) (lf 792708307113869320) (lf 8389107741) (lf 8389107741)) (lf 7047258185) (lf 85766403506204)) (node (node (lf 10182836931262867980292) (lf 7822338316140471222316) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12175328511995280900106) (lf 7674674275065304383502) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 139104664461493) (lf 116553870237750)) (node (node (lf 1026919682631049378) (lf 9298077846437966217268) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 16309215443) (lf 1044925280483475492) (lf 16309215443) (lf 16309215443)) (lf 3195157) (lf 9297861653864642740240))) (node (node (node (lf 10000343173) (lf 7822194192156302082076) (lf 10000343173) (lf 10000343173)) (node (lf 3691421747) (lf 9298276023513268551766) (lf 3691421747) (lf 3691421747)) (lf 16980353181) (lf 3359067)) (node (node (lf 7526974222789667537028) (lf 136347495350302) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 117111747322053) (lf 9002947931467330224136) (lf 117111747322053) (lf 117111747322053)) (lf 15906726061) (lf 10939269150)) (node (node (lf 30238650327059) (lf 1116991671687872558) (lf 30238650327059) (lf 30238650327059)) (node (lf 100344827939109294114897932) (lf 8560027921910960783380) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8121131097) (lf 123151745286179)) (node (node (lf 7046832167) (lf 138546787123254) (lf 7046832167) (lf 7046832167)) (node (lf 134704470204565) (lf 1098969576328855590) (lf 134704470204565) (lf 134704470204565)) (lf 3522847) (lf 7822194185559232315408))) (node (node (node (lf 4765048839) (lf 1008892084880850972) (lf 4765048839) (lf 4765048839)) (node (lf 31339772796951) (lf 9002641686692668473352) (lf 31339772796951) (lf 31339772796951)) (lf 1925351) (lf 3285391)) (node (node (lf 26939175854089) (lf 963886874261880862) (lf 26939175854089) (lf 26939175854089)) (node (lf 15503909063) (lf 7231952416195958210572) (lf 15503909063) (lf 15503909063)) (lf 1648378493627318318) (lf 918828892922937388)) (node (node (lf 12416360585) (lf 1008916274136809518) (lf 12416360585) (lf 12416360585)) (node (lf 13960265870) (lf 6494001601647080685604) (lf 13960265870) (lf 13960265870)) (lf 8389566573) (lf 954875276826345539)) (node (node (lf 10920940896786848202760) (lf 1135043453861691446) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 14430134471) (lf 936849883469054008) (lf 14430134471) (lf 14430134471)) (lf 3424565) (lf 7896017190651223769104))) (node (node (node (lf 9740205138888510980100) (lf 9150503880653881835548) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8120705081) (lf 6493992579054663139336) (lf 8120705081) (lf 8120705081)) (lf 16443613413) (lf 79169333739536)) (node (node (lf 97316510998665) (lf 8264952087519248678956) (lf 97316510998665) (lf 97316510998665)) (node (lf 57729259970569) (lf 6789140487533087719438) (lf 57729259970569) (lf 57729259970569)) (lf 68727597867093) (lf 138549404860462)) (node (node (lf 1288081172555055118) (lf 954862082686631988) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 14027399313) (lf 7305739405685070168100) (lf 14027399313) (lf 14027399313)) (lf 3260675) (lf 1135024762163740739)) (node (node (lf 130304007577765) (lf 1008923970718318656) (lf 130304007577765) (lf 130304007577765)) (node (lf 761931) (lf 9003056057440805912656) (lf 761931) (lf 761931)) (lf 3547567) (lf 1008885487811166224)))) (node (node (node (node (lf 1597575) (lf 9298167898639304491024) (lf 1597575) (lf 1597575)) (node (lf 3288719405) (lf 9150548943038434689100) (lf 3288719405) (lf 3288719405)) (lf 8389369933) (lf 3424597)) (node (node (lf 81000834017446539126980612) (lf 123151745138718) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 581699) (lf 7674674271766769500168) (lf 581699) (lf 581699)) (lf 16712016101) (lf 85766403784732)) (node (node (lf 14295408787) (lf 7896161321232462676012) (lf 14295408787) (lf 14295408787)) (node (lf 1925323) (lf 936826793724870670) (lf 1925323) (lf 1925323)) (lf 9298276040563618382004) (lf 123158389325878)) (node (node (lf 3691372583) (lf 8265105214304626065460) (lf 3691372583) (lf 3691372583)) (node (lf 1744981) (lf 792724799788285990) (lf 1744981) (lf 1744981)) (lf 3326231) (lf 79168461324304))) (node (node (node (lf 11074117765) (lf 9297933718055750565916) (lf 11074117765) (lf 11074117765)) (node (lf 64324987297813) (lf 891820483057057819) (lf 64324987297813) (lf 64324987297813)) (lf 1843297) (lf 3539291)) (node (node (lf 7527046286980976582788) (lf 116553870213150) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8412670172896167502018) (lf 7674485122781442850828) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16980484325) (lf 117653516083230)) (node (node (lf 10256777031044682629126) (lf 116553870131246) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 130306960629957) (lf 9002947938064399990804) (lf 130306960629957) (lf 130306960629957)) (lf 66528305946681) (lf 136350381572160)) (node (node (lf 3825606693) (lf 1117002666804314166) (lf 3825606693) (lf 3825606693)) (node (lf 1098995421161226388) (lf 8560118009296671146032) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3424553) (lf 79169132544016))) (node (node (node (lf 13355786375) (lf 954848888547180572) (lf 13355786375) (lf 13355786375)) (node (lf 1396146674501828646) (lf 6124958618387998687240) (lf 1396146674501828646) (lf 1396146674501828646)) (lf 1925283) (lf 3252619)) (node (node (lf 44531361882121) (lf 1008923970718318622) (lf 44531361882121) (lf 44531361882121)) (node (lf 48933166964805) (lf 7674728317161321299980) (lf 48933166964805) (lf 48933166964805)) (lf 15906513073) (lf 1008900885470511148)) (node (node (lf 253979) (lf 1117004865827602478) (lf 253979) (lf 253979)) (node (lf 44535388905489) (lf 7674593222366639472676) (lf 44535388905489) (lf 44535388905489)) (lf 16980541676) (lf 1117004865827602499)) (node (node (lf 1417261) (lf 1008916274136809536) (lf 1417261) (lf 1417261)) (node (lf 48934106603593) (lf 936856480538820676) (lf 48934106603593) (lf 48934106603593)) (lf 3424567) (lf 79169132609552))) (node (node (node (lf 900799099506311300) (lf 9150539909450900865052) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 499755) (lf 8560027915313891016712) (lf 499755) (lf 499755)) (lf 16443547813) (lf 89619861782544)) (node (node (lf 11879456905) (lf 1008900880973873196) (lf 11879456905) (lf 11879456905)) (node (lf 57730333745161) (lf 738668410120208398) (lf 57730333745161) (lf 57730333745161)) (lf 139104933028083) (lf 98966985769012)) (node (node (lf 1843345) (lf 900818886352961588) (lf 1843345) (lf 1843345)) (node (lf 123709085556937) (lf 8707691955289546227748) (lf 123709085556937) (lf 123709085556937)) (lf 3514795) (lf 1135030262339436640)) (node (node (lf 129754184655012) (lf 1135030259721961536) (lf 129754184655012) (lf 129754184655012)) (lf 1007711) (lf 3293509) (lf 8265042144118633463824)))) (node (node (node (node (lf 1335443) (lf 954848888546902044) (lf 1335443) (lf 1335443)) (node (lf 3288719377) (lf 9298276018015710412876) (lf 3288719377) (lf 3288719377)) (lf 15101305037) (lf 3408215)) (node (node (lf 95117487743109) (lf 954862082686615582) (lf 95117487743109) (lf 95117487743109)) (node (lf 1630403) (lf 882780299661443080) (lf 1630403) (lf 1630403)) (lf 7449976939) (lf 954848888547205148)) (node (node (lf 12147990677) (lf 8265105209906579554348) (lf 12147990677) (lf 12147990677)) (node (lf 59928551710733) (lf 6051207677487115059220) (lf 59928551710733) (lf 59928551710733)) (lf 16712098007) (lf 109962102112320)) (node (node (lf 126455045701766) (lf 9298167918430513791028) (lf 126455045701766) (lf 126455045701766)) (node (lf 64327135043605) (lf 7305739406784581795878) (lf 64327135043605) (lf 64327135043605)) (lf 3473693) (lf 1008885487810887696))) (node (node (node (lf 13221798021) (lf 1116978477548290076) (lf 13221798021) (lf 13221798021)) (node (lf 134702591025317) (lf 5239505895649074839560) (lf 134702591025317) (lf 134702591025317)) (lf 15101296848) (lf 3473761)) (node (node (lf 25840603750411) (lf 138546787123230) (lf 25840603750411) (lf 25840603750411)) (node (lf 8412670172895966150788) (lf 6789140486433576091660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16980484269) (lf 136347495456798)) (node (node (lf 117657878806662) (lf 109955995140142) (lf 117657878806662) (lf 117657878806662)) (node (lf 8117504253868195217548) (lf 7231862349700968775702) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16712114409) (lf 918844280247222339)) (node (node (lf 7046897701) (lf 1135019264605519926) (lf 7046897701) (lf 7046897701)) (node (lf 48934106587159) (lf 936845485422542896) (lf 48934106587159) (lf 48934106587159)) (lf 3457325) (lf 963849490866225168))) (node (node (node (lf 11208417415) (lf 1134992876326354972) (lf 11208417415) (lf 11208417415)) (node (lf 35737953558581) (lf 7674485120582419595272) (lf 35737953558581) (lf 35737953558581)) (lf 7047258181) (lf 3375485)) (node (node (lf 10035389090457605750796) (lf 1135030259721961502) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 57730333745223) (lf 9002947933666353479692) (lf 57730333745223) (lf 57730333745223)) (lf 15839396016) (lf 10939269166)) (node (node (lf 10478164998020038606868) (lf 1135023662652096558) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1513262256791060496) (lf 6789194542823244169252) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 8389599329) (lf 1117009266760155220)) (node (node (lf 59926403915789) (lf 963882476215304256) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332287332425) (lf 1098986069003272260) (lf 53332287332425) (lf 53332287332425)) (lf 3440955) (lf 963849490866290704))) (node (node (node (lf 5033287691) (lf 9298122869240100470812) (lf 5033287691) (lf 5033287691)) (node (lf 4362575917) (lf 7231871349203642138632) (lf 4362575917) (lf 4362575917)) (lf 7449927719) (lf 954842291477438480)) (node (node (lf 1204243) (lf 918828887084367916) (lf 1204243) (lf 1204243)) (node (lf 128106595147913) (lf 7674593210272011567118) (lf 128106595147913) (lf 128106595147913)) (lf 139104664576181) (lf 1008905283517022260)) (node (node (lf 417827) (lf 1008905279020466228) (lf 417827) (lf 417827)) (node (lf 15101206729) (lf 8560172045895129923620) (lf 15101206729) (lf 15101206729)) (lf 3326217) (lf 702640708720492560)) (node (node (lf 26941189349415) (lf 9150539933640156676168) (lf 26941189349415) (lf 26941189349415)) (lf 1810643) (lf 3260743) (lf 7896125277042280857616))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8265096187314162008080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049810471) (lf 9298167929425630068808) (lf 61026049810471) (lf 61026049810471)) (lf 6510321749) (lf 3375437)) (node (node (lf 111060205011083) (lf 94562295316510) (lf 111060205011083) (lf 111060205011083)) (node (lf 8389107765) (lf 6789194527430081380360) (lf 8389107765) (lf 8389107765)) (lf 1892551) (lf 1116971880478695440)) (node (node (lf 1220629) (lf 1135001672419377196) (lf 1220629) (lf 1220629)) (node (lf 1044949476249747592) (lf 792711605648752654) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 136905641205941) (lf 10939269174)) (node (node (lf 125906229502117) (lf 9298059832039456702516) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430150867) (lf 8707800041680603316260) (lf 14430150867) (lf 14430150867)) (lf 3440913) (lf 7895909104260166680592))) (node (node (node (lf 4630618117) (lf 774704900902060060) (lf 4630618117) (lf 4630618117)) (node (lf 4362477585) (lf 9298276022413756923988) (lf 4362477585) (lf 4362477585)) (lf 14832803997) (lf 3211609)) (node (node (lf 112710479093893) (lf 109955995058206) (lf 112710479093893) (lf 112710479093893)) (node (lf 97926090784102505085681668) (lf 8560181037701221892104) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 68726792233005) (lf 1134996726765027356)) (node (node (lf 117108525670533) (lf 9298276000423524368428) (lf 117108525670533) (lf 117108525670533)) (node (lf 100344827885064449117683724) (lf 7305649324896429572116) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1892567) (lf 116559171977280)) (node (node (lf 7046750245) (lf 117653516058678) (lf 7046750245) (lf 7046750245)) (node (lf 117112149942421) (lf 9002947947960004640806) (lf 117112149942421) (lf 117112149942421)) (lf 3440927) (lf 774698305040252944))) (node (node (node (lf 2617368583) (lf 85766202376220) (lf 2617368583) (lf 2617368583)) (node (lf 134152566636692) (lf 7231754255613330292744) (lf 134152566636692) (lf 134152566636692)) (lf 1925349) (lf 3228003)) (node (node (lf 9346855575561) (lf 1008918473160097822) (lf 9346855575561) (lf 9346855575561)) (node (lf 12027736550504384708614) (lf 9002758782482003574796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 139104127393965) (lf 94568939175980)) (node (node (lf 1515671) (lf 136347495432238) (lf 1515671) (lf 1515671)) (node (lf 13960298694) (lf 6494001593950499291158) (lf 13960298694) (lf 13960298694)) (lf 1024123) (lf 1117002669690388552)) (node (node (lf 7046897673) (lf 1135024762163740726) (lf 7046897673) (lf 7046897673)) (node (lf 12617969311018801217558) (lf 7305793459875714990136) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3506479) (lf 810727102059282448))) (node (node (node (lf 1140924423) (lf 7822338307344378200092) (lf 1140924423) (lf 1140924423)) (node (lf 8120639543) (lf 7674512142180183867400) (lf 8120639543) (lf 8120639543)) (lf 16443580645) (lf 3539325)) (node (node (lf 97316511015049) (lf 1116987273641312300) (lf 97316511015049) (lf 97316511015049)) (node (lf 44535120437257) (lf 6124994650483552600078) (lf 44535120437257) (lf 44535120437257)) (lf 2007283) (lf 123158389325870)) (node (node (lf 120956816359564) (lf 1135030259721961518) (lf 120956816359564) (lf 120956816359564)) (node (lf 14027432081) (lf 8560081973902582349860) (lf 14027432081) (lf 14027432081)) (lf 3162371) (lf 1008923977362178134)) (node (node (lf 90673421238057828838834188) (lf 1008922871206674496) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12691900407449987498056) (lf 1044949469739286608) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3473729) (lf 918813493921579024)))) (node (node (node (node (lf 1335429) (lf 9150548910053085855760) (lf 1335429) (lf 1335429)) (node (lf 11142328842871013425166) (lf 9150539935839179931724) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 6241820749) (lf 3293521)) (node (node (lf 42333143965709) (lf 4295344158) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362543153) (lf 8560081958509419560968) (lf 4362543153) (lf 4362543153)) (lf 8121032777) (lf 774708756574732316)) (node (node (lf 10182981046450943836164) (lf 8265060173910305767468) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1679563) (lf 828740402667782158) (lf 1679563) (lf 1679563)) (lf 139104664330421) (lf 117653516083254)) (node (node (lf 1026915284114751620) (lf 8265096207105371308084) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430134419) (lf 6789194543922755797030) (lf 14430134419) (lf 14430134419)) (lf 3277077) (lf 774698303697960976))) (node (node (node (lf 11074084997) (lf 7895981168451274506268) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 9298276029010826690656) (lf 1482805) (lf 1482805)) (lf 6510338135) (lf 3391835)) (node (node (lf 7527046280383705464964) (lf 138546787041310) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 112713432342661) (lf 1044909887320686600) (lf 112713432342661) (lf 112713432342661)) (lf 139104127639757) (lf 4496818206)) (node (node (lf 30238650327047) (lf 1135006070465789998) (lf 30238650327047) (lf 30238650327047)) (node (lf 130305886871749) (lf 6494001592850987663380) (lf 130305886871749) (lf 130305886871749)) (lf 8121131065) (lf 123156241842240)) (node (node (lf 3825524745) (lf 918844280247222326) (lf 3825524745) (lf 3825524745)) (node (lf 1098999269653364932) (lf 7231952435987167510576) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3162407) (lf 7895981161854204739600))) (node (node (node (lf 9597689991) (lf 1116978477548355612) (lf 9597689991) (lf 9597689991)) (node (lf 31339772698647) (lf 5460875831733246869512) (lf 31339772698647) (lf 31339772698647)) (lf 1990887) (lf 3309935)) (node (node (lf 44531361898505) (lf 1008922871206674462) (lf 44531361898505) (lf 44531361898505)) (node (lf 14430036103) (lf 7674674273965792755724) (lf 14430036103) (lf 14430036103)) (lf 1648378493627318318) (lf 954857689941966892)) (node (node (lf 1515657) (lf 1117002666804314158) (lf 1515657) (lf 1515657)) (node (lf 13557612686) (lf 6789149506826970382372) (lf 13557612686) (lf 13557612686)) (lf 8389566525) (lf 963882476215304259)) (node (node (lf 10920940896786848186376) (lf 918844280247222336) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 14430036119) (lf 8560226100085774745656) (lf 14430036119) (lf 14430036119)) (lf 3506485) (lf 8264952072126085890064))) (node (node (node (lf 9731907719) (lf 9298077833243826683932) (lf 9731907719) (lf 9731907719)) (node (lf 16711622837) (lf 6789140484234552836104) (lf 16711622837) (lf 16711622837)) (lf 15906676933) (lf 774708755769425936)) (node (node (lf 114908697043081) (lf 9150395803058917769260) (lf 114908697043081) (lf 114908697043081)) (node (lf 57730333810761) (lf 7231862345302922264590) (lf 57730333810761) (lf 57730333810761)) (lf 68727597867061) (lf 138546787147822)) (node (node (lf 10551960965571011592206) (lf 1008905279020384308) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1843409) (lf 7674674287159932289060) (lf 1843409) (lf 1843409)) (lf 3326211) (lf 1117015863829921888)) (node (node (lf 130304007577741) (lf 1117010363385823296) (lf 130304007577741) (lf 130304007577741)) (node (lf 1007709) (lf 1099005860212703320) (lf 1007709) (lf 1007709)) (lf 3178821) (lf 1116971880478670864)))) (node (node (node (node (lf 1204363) (lf 9298275985030361579536) (lf 1204363) (lf 1204363)) (node (lf 35737416622125) (lf 9298122895628379537484) (lf 35737416622125) (lf 35737416622125)) (lf 6241755165) (lf 3490133)) (node (node (lf 95117487743115) (lf 136347495284766) (lf 95117487743115) (lf 95117487743115)) (node (lf 614467) (lf 828737104132898824) (lf 614467) (lf 614467)) (lf 15638241481) (lf 900805692213452828)) (node (node (lf 117108525670547) (lf 8265096202707324796972) (lf 117108525670547) (lf 117108525670547)) (node (lf 1663115) (lf 8560226076996030562318) (lf 1663115) (lf 1663115)) (lf 9150688575524852891828) (lf 136347495456822)) (node (node (lf 3154436103) (lf 9150548929844295155764) (lf 3154436103) (lf 3154436103)) (node (lf 64327403610181) (lf 8560081975002093977638) (lf 64327403610181) (lf 64327403610181)) (lf 3375389) (lf 79169132412944))) (node (node (node (lf 13221601413) (lf 85766202310684) (lf 13221601413) (lf 13221601413)) (node (lf 93089501971846011145191444) (lf 891820486613844036) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 53332690018385) (lf 3318163)) (node (node (lf 1171471) (lf 117653516058654) (lf 1171471) (lf 1171471)) (node (lf 7822338331541218279556) (lf 6789068428839538032652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906676941) (lf 123156241842206)) (node (node (lf 10256777044238822162438) (lf 123151745204270) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 121509793800333) (lf 6125057705276382412822) (lf 121509793800333) (lf 121509793800333)) (lf 8121032793) (lf 136347495456832)) (node (node (lf 3288637449) (lf 1135017065582231606) (lf 3288637449) (lf 3288637449)) (node (lf 9003002017000365523092) (lf 9002839867066505691184) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3457321) (lf 900799095143514128))) (node (node (node (lf 10134610055) (lf 963856087936139292) (lf 10134610055) (lf 10134610055)) (node (lf 1396146674501828630) (lf 6493893499862860808200) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 1990819) (lf 3449251)) (node (node (lf 44533509398541) (lf 1117010363385823262) (lf 44533509398541) (lf 44533509398541)) (node (lf 48933703852103) (lf 7674737324360576057356) (lf 48933703852103) (lf 48933703852103)) (lf 15638077617) (lf 1008900880973979692)) (node (node (lf 221195) (lf 1135019264605519918) (lf 221195) (lf 221195)) (node (lf 53331750395921) (lf 747687704002871332) (lf 53331750395921) (lf 53331750395921)) (lf 16980541660) (lf 1135019264605519939)) (node (node (lf 24741897609229) (lf 1117002666804314176) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882133) (lf 8560226106682844512324) (lf 66526426882133) (lf 66526426882133)) (lf 3506487) (lf 900799095143579664))) (node (node (node (lf 1138699) (lf 9298113862040845713436) (lf 1138699) (lf 1138699)) (node (lf 417835) (lf 9002749773083725561864) (lf 417835) (lf 417835)) (lf 15369543845) (lf 89619861864464)) (node (node (lf 14026940553) (lf 1116987273641377836) (lf 14026940553) (lf 14026940553)) (node (lf 99135164195684672269221896) (lf 8560027918612425900046) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 136905641320661) (lf 918833290969448500)) (node (node (lf 15033663632) (lf 918833285130879028) (lf 15033663632) (lf 15033663632)) (node (lf 14027432137) (lf 7305793448880598712356) (lf 14027432137) (lf 14027432137)) (lf 3547567) (lf 1135030259721961539)) (node (node (lf 1062946280693858444) (lf 1135043453861691456) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 680011) (lf 3162439) (lf 9150485859658302554128)))) (node (node (node (node (lf 7158066364012550996100) (lf 963856087935860764) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416622097) (lf 8265105231896812109908) (lf 35737416622097) (lf 35737416622097)) (lf 16980386013) (lf 3424599)) (node (node (lf 112709673787525) (lf 1008905279020367902) (lf 112709673787525) (lf 112709673787525)) (node (lf 1663171) (lf 8560172030501967134728) (lf 1663171) (lf 1663171)) (lf 7449960523) (lf 963856087936163868)) (node (node (lf 14295474325) (lf 9150548925446248644652) (lf 14295474325) (lf 14295474325)) (node (lf 59928820162629) (lf 6125057704176870785044) (lf 59928820162629) (lf 59928820162629)) (lf 2040039) (lf 109955995164736)) (node (node (lf 126455045701766) (lf 9298276004821570879540) (lf 126455045701766) (lf 126455045701766)) (node (lf 102762974726248130400632900) (lf 7674674288259443916838) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3490077) (lf 1116971880478392336))) (node (node (node (lf 1105927) (lf 810733699129049116) (lf 1105927) (lf 1105927)) (node (lf 134702591025301) (lf 5460866824533992112136) (lf 134702591025301) (lf 134702591025301)) (lf 843877) (lf 3490145)) (node (node (lf 9731956875) (lf 1008916274136809502) (lf 9731956875) (lf 9731956875)) (node (lf 1630279) (lf 7674584201973245181964) (lf 1630279) (lf 1630279)) (lf 15906480301) (lf 138549404860446)) (node (node (lf 1237141) (lf 112155286831150) (lf 1237141) (lf 1237141)) (node (lf 8707800064226900869260) (lf 7305649325995941199894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16712114361) (lf 954873083104755784)) (node (node (lf 7046733833) (lf 1008922871206674486) (lf 7046733833) (lf 7046733833)) (node (lf 48934106488855) (lf 8560226095687728234544) (lf 48934106488855) (lf 48934106488855)) (lf 3359023) (lf 1008885487811018768))) (node (node (node (lf 13355901063) (lf 7896107269240841109532) (lf 13355901063) (lf 13355901063)) (node (lf 3825655861) (lf 639585919782993928) (lf 3825655861) (lf 3825655861)) (lf 7852630117) (lf 3391869)) (node (node (lf 10035389090457605750792) (lf 1135043453861691422) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 48933166964745) (lf 1098955282677874700) (lf 48933166964745) (lf 48933166964745)) (lf 15570960560) (lf 4496818222)) (node (node (lf 10478164998020038606860) (lf 1008923970718318638) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1513262256791027728) (lf 7231916400593078714404) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 8389599297) (lf 1117009263874179139)) (node (node (lf 90671650296583557193433100) (lf 1008918473160097856) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 66526963769429) (lf 9003056050843736145988) (lf 66526963769429) (lf 66526963769429)) (lf 3506491) (lf 1008885487811084304))) (node (node (node (lf 80396297311661228071944203) (lf 9150593952646429409308) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 4362575901) (lf 7674593206973476683784) (lf 4362575901) (lf 4362575901)) (lf 6912794663) (lf 963849490866397200)) (node (node (lf 1543675923) (lf 954857684640202796) (lf 1543675923) (lf 1543675923)) (node (lf 128106595131529) (lf 747675609374965774) (lf 128106595131529) (lf 128106595131529)) (lf 139104933028069) (lf 1008905279020490804)) (node (node (lf 1351843) (lf 1116991671687970868) (lf 1351843) (lf 1351843)) (node (lf 14027399313) (lf 7674737337554715590692) (lf 14027399313) (lf 14027399313)) (lf 3391755) (lf 6346382602065745772560)) (node (node (lf 26941189349391) (lf 9298113886230101524552) (lf 26941189349391) (lf 26941189349391)) (lf 1810635) (lf 3293511) (lf 8265060158517142978576))))))
set_option maxRecDepth 524288 in
private def p20058 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc8e5c183bf058a17f43268593026e03fc62e42bb829e29c2013cb85004629c40a7802685530a6c15d402796de009c22d806705fe2de42308b8718522d540d484e280cf120424d4027899a019c55f8b6f16fe0a540258c2916aa11fc127814105fe2e0c5bc83bf004e0b142fc865b0be20aa419181a909c62e1a0a0c7d716aa2dbc07a81a916c5019e5b78b7f052a00ac6148b5503522d8c076807505fe2e0c5bc806716820504594802907320aac2f8865b009a3192033c04d052a093c1df806718b915a61198984899b05145a0445f88ce126a11fc2ff18e1019e014839901fe0aac09b85ef008719642c84023970a008c0218067099a08fc2a18b8b08be118c5c38b7918ee2afc06984e2847f010c0338c7316f2118411f4441835e2d520a1c29b006e3102021cc2916aa06bc5b78b7f1706010c0338441087e050c5c3814716820efc322406798de019a266cc6b16dd0f3e187834a83df093c1e740778be20e6432d862707d1019e0348c2916aa06bc5b7806718e607bc5bc406780ee2afc6148b55035e2dbc0bc806900ce2dfc23f808b852a09c4117814b028e2e0c5948b41077e03fc16285f90cb615a42c68007011604320f7c29304e208bc0a5814717062ca45a080ff0732303203bc07718e62de46148b55035e2dbc0a18b87170615fc2fa86370c9e07bc579847d971211f4104849d099907be0628c5080ef30a40348067018a2dfc5aa847f052a06ac5b181af16de05e40a5814717062ca45a080ff077e318c1628b790bf217fc01b865b0c6e17c42b4864f000e01dc0f7857b170d31e607f813698ef0a74232803705f2310619c82b8866f0cdc1988402873b0f3420142c3804231a20b1c39d1715010623d82c28067058c01980ac80472e140208022847f050c5c34041808214f46208b8b08be2e1a020cc2916aa06bc5b7804108b6110421f84810286126c5c3845f08c22e2c5bc82f916fe315c1dd82c504e217dc11f8659165215e4010806c98eb31cc5bc4c678a361162011c023170931062a08b6f0382138a011c1430045138e2698b62828712042698b630356138a011c1430046120c6334023828631cc5bc8023170631d45aa8041035e2dbc620857e98eb120c0cf4c7389060be4638c46909353106620806c8287050c637c48118cf319c636c54116dd319e0d784e3833e2d520a1cb7f18d62dbc2408b87170630a45aa847f02f2010c14a84e300da008459481430c8b0b142ff86370c9e15ee5c4849d0995138e14a857b0afa196c2f086450c02138c63382c498cb17e462144e389c631942214c6b835e31866148b54899f193c2674c3b872a30ea0a1c3bf02862d022bfc29300460aac63083990afe2e2c11f8b28879f0f3c5a04c6982962ca261dc39707362de461d8b28989b162c2d24c41988217c22bfc023055631841ca8b8b08ce313203fc57f00fd319e1dd852898cb12745c44c638526052c5c18b29077e0e6416282ab181217e20f7c1ef015e0c6419c8b7900460aa2630c29308c60e5c15542c1852a0b0261fc29d05f630fa62fc4e708e6116262ec1491651316e1cc82aa826b0a54162813518aa17f262cc48700aa0b4262bc4e70a7e14a262ac64d0b25122e030848a98a7047c21383b297a32f3c4c0828b11d12f3e140827b04fa23c22dec17f006a062a28cc30f0691145628c84490a2914ee32885bc8a6713bc27889ea810b0d341a380850185064e23b8192874f0e9c20145318a6214ec2998be68a7714c45e745338a6a2fb2298c53117d614cc5e645318a7614c45e84c518102030a627c081015d313627385169897060460a4c498536106c20e82bc8bab195c2ea4c47810202b2622c01308b1310e23f82c3852a0b0a3e5cc430fa613b43e54c4389de13c44054c418cb615ea307c6370c1d185632b8614987f00c415d4c3d88b213a42014c3b80760aea05ac50f0aad02c6058800b0169142e1ab80dc87db108c156833c865b142c27d8458864f0c9c1f6832c98730f1461bc5710b4d30d6214855898670c542514c318aae1564273846d08b130be01d82b68ad7001c2b58568985b11a415a419f8302067a1d4c3a50752100a615c43502ed30a60c08c27890a0672612c4230681308e5f9886d012220ca610c29b02fe00f400f4c1f870e100a60ec46f066a0ad260dc4230805001632d858c800711dc01e82b880030e6400180010009306626b8b00981b3034155400587ca0014313865b011e163408746298c9a18a230fc2331321168e30f85a2982f107418783630679304e60985a2982b12240cf4c138cd218e2091c127022e007a08ac1150246007a608c4230761301e25f8c06981f12940f04c0d822217cc2c7c64d0b1d302e27385109813196c2f8448b8916067a30dc6690c35301e1bb833e8c43162c31d45bb8cc216ea30fc6690cb915c62b8861e854f188432085d6800b001400082a707ca17c432d8626980b173432b859a9807167c33245738ae6162406e45998bca162e33085988aeb15d42c54c018bca172e33085ca97ff0a7c150840297fb0e141e245eb82a610640ae45af8cb216ba2bbc5770bd5171632885c48b7f19a42df4bfb870e0eca32fc6610cbd2fe62f18bf78cd2168a2d5c6410b55167e2ba859e97eb054c046815f0b0b03742cc86610b092fce5f98911011e1eca5f9c08d012620025f8c315068d) (ReplayFast.packedGroup 6 0x2c741cc8588877b1644169804d0bfa315402382ff16f604de0a78145029216c459e8b25077e31e2021c59100ee0bf417f8b7717020b4c02180008267107421e4043828a2cfc0a7814916da2c9c127804280ef01dc1a6410f826a10f203ec43907cd01de03e8b590b220bec5a88b5700020b4c03b8149163d01de21c807680fb01f457b81b1017b053c576407d829e164417d85b50b1a0004169814500fa05245b98b45049e2cb4021c0ff00520e642bf8293008e05e43138625181215ac02185af007e04cc21f80bd033101f6000859105a60bec2c685b5028a011c0bc81b102922cec5188a3305262c8c07f8029026e0e642f785f3074a163c314807d00f2010408783e907ca0a14206815f086e0ef4221859680ef01dc09b45b596fa06c45b545b1967a093c5b545ad88360ec208cc1190209168624085410935166659d8b3703522ce22cac34b061e020c056456f8ade2dcc5a781ad16b9164e187833c8b230c8c1a6458d96e22e340d88b568b132d0c2bfc43907d115f602a856c8af72d4c5b681a916c115e620083488adf15bc5b381a916b115be0d881c31699043608680078b1e001a2b6c483057504d61ff83488097012c09a456985122fd214dc29b18bd05760a9815c82d305540b4416d82aa05b22a8c5470aa1057e0a9815e82c3054c0b0415b82a6056a0b7c15502dd05ae0aa816a833305e40cc42c5852a0b1209bc2e9026d159e2f685ac8a6b17b42d044e58c8218fa271c6410c2d0e4e2f08392899f194430544cd8ca2180a265c6510b6d1276328858888bf195c22f448b8cae1732244c6570b6911063308440874f19841d3407f8cc201fa23ec6610c11110e334844288f719a42e844618caa1832186c65906190e9632c83a488bf194c27243fb8c6a0fea22ec63107f5116e31983fa888718b41fd44418c5e0fea186c605061909e62ef82788757177413c43a78bb609e2003c56d000d0e962b38006872715bc0034323853a31620c9c17f032501360268c4285a30a6c61742c785363072161c29b1859066e0c0819a832305fc0c8418d82fe06320c7c17f031d0ade14d82b6857b0a6c15e42bb853a0b42150c2a10725062e0bf818a85730a6c15c42b585360ad202ec05d1895000e14d8002855701240268ae8847f0ffc1a541ef817a04ca09bc029026d050e2378142833b17842d840018002053c0ce4027861e0d02000c00116de009c0ce818100a630520cec00114e206cc5aa8163830212240cd41418cc2184a09bc29308ba316a031c599052101861d2840280a30eac1d3403f85260aaa013c1b116a900060008b850a82000401f82ba804708bc020400180c22d545b78b8500a2119c5c58b8308d22de41cb802700020b4c241829d0046015416881ef0292018a028c02302922e0c013829d00020b4c0288b850a7a2e2c61d84830046015416883cd16de01845aa81ef00c600c461f82b908460eca031cb8b16de2ca412483b5046625b2028c027170a120c00082d30936008c5b78b8300c62e2c29a8b8508d20142031c027170a120c00082d308bd008e0118061970a009c241818100c20672028c149099900fe5c18027170a00041758c74804f2e140318c6d026e0504538805316aa01445a0824f16fe11fc0bc804f15e600fc14a8b83077e2e24104802682832dfc00082df170504de5bf8001026e2e0c16f82ba826f2dfc00082d317060b7c16a8a7116f200c409b80f500e9009e0138198826f2e145b78b630282121409b414196de2d8c0cf813783522d52045c30f080501b6221864709961954325406396fe00045c28b8305be0b545388b79090208fa013c5b10bc2180416340218cd2176413c4001970a000401080270a82009c02d8af300aa29c40308b55170606ac5b18c7316f2134c5c384610afe17c432d864908f9009e02a806100472d540138a70804300045c28023029e0082020c0ff073200a40884021970a000401185410046051c0208b55004600fc0048b4100c601b40628a7116fe11fc14a8b83077e0b142fc865b0b1a05e40a58b29004203fc0d58b63011609c455f822f09a604340888159072a0e6c09b8c47171630d4605406d94e22dfc23f829517060efc16285f70cb215e4161806c826f11a4233816316f10106011803f00ba01645798b4114e22dfc5c183bf026e03345b184d302962e245c38b2908f6010424e80ff0bfe04d431b80bb099d04de5a08a7117060efc6348021026d008e5bf802300a62d5423f8b6f00a22d041278295007e0c8a09bc06d0afa178430082c0804f06bc5b7402394e22dbc2208013090a066a000cb85004629c40138141029e0514241829d05fa0b441dd8b4117062dbc0628075091600c4016802b16f22ca455f8137000214ac24d846708b505060118a71170a009c0a78145028113365c18b7916520e645b78b8b04920ed430f414196de2dfc0a08b4109162e0c1df804b05fe2de409b8c5c8917093c63041418282133222dcb2916de2e2c12485350ad105065b780c500ea00b4594803116f2003c0258b83077e309c5aa824f026f14e409b4027804629c45c28027029e05021dcc1810915050624182fd053a0b445b7819f16aa07bc0a04027804629c45c280270a82051422d43b5876a0ff41dc413781fe0e6409b83e50b2a1784315445b96822dfc6148b5516de093c23f804b052a)) (q (ReplayFast.packedGroup 6 0x19a609283b48cc30224013465b883217da32cc09103c919261b584de8bb70dac26c4549885e192222fc3870bb510fe114843e82af152422f407f82ae01fa186c2970619181614486048b130a342c445af851616ba021c4730085062e01e818a8caf10b42ab4193807a064a302c4170c09018e20b80630c09049e09381668cab09f411282908ca3104c2fb4647882e191a326c487079a0aea325cc3902d50eb60b683ad01bd01e61b7802586960ffc21e400780f20094003464987a62ff2320c5030aa9162620c815e80a3192c320805113aa24f445887e501761c8438e83ff080a108420e841f10a6273c4ec808f051a057c2cb853517ee199c0b6843313a6148429285271866275c22c85890b5e23ec1b784d9023611ac0fd464180a2275449e88b10fca02ec2528641139e192c2028421083e214c4ec808f051a057c2cb853517ee199c0b6855108661624324464b80a22754322c36f0879190602889d5068310741b1843c823719141a540618ae20f2a028c7e5086a30ac030864106a20d5c4e7830f0856164c1a0816708de014408d82a880c310d403044c7898e30d2030c9d50c961024203840b081a273c4e889d900c2214a325c7e513aa22c4218893d017605b42d2858b17ee18e4326843b0c96274432888530c82194e08f81668ca307a447d865102be0a141468975016a2762328c089011e273c25f864f86ca009a326c4050876192c4e88425084e108c4ec8853139e0a34323c08f02bd1906458893d0fca02ec4ea843102da16a424e86470c81192e1ef83d30c93275c29089d28c8f1f941a88357139e0f3c187864598a2016c1a3464181121f9449e821d01b918fe4ec855d13ad18de28f8c66849709dc12582908c6b085c0e8829104f2092e125820a8c670cbc19a8402808700ec021463188460c3c60f462f8c5e18c40e281b315f118c658481ab160118be52a8a57035a2982316ca550342294a315c21d0c532bac57c81a514ad0d861b085188c4f00546224625806a11c40f8818e8b6f00bc0f685b6833b1e9404987c881df03bc0ce461f8a76179a088cbf30f15001e00381108c2f06e40004613853a0d1a306c4f50aad182e22684c88c130a741a740b5884a02d2302c09302bd180e25584b708b10ebe237846d075d180621685570ab213d42fe45ff870e0ec22fec4b5095211622fdc4fd0a1a1162227c44f088a145a0f4c40d0bed018621684bb06ca0c3c2ad80610675078e0f4827503c517e605b834e879f0d941e745f7851202340af45f5884e17c628085568bdf0304167834c8bdb10b42ac45dd84fa085c2ee45e180b60aea2efc2150bbb07440f245db823e0ec22ecc4f3047517461c78104805b00b403a405980b2312a245c48b0471173604481de8b6f11c40c743e785120f9c27985350cce16ba2dac0210b7207820c6c471031916c60ca820a8b5f129c20a85508b330e141eb83c48b23140c2ab4087862e02fc043458d897212b422c409d813a025c00f45898836107c4e884ed13b115fe2ea85a68afb107c223457b88e60ae22b5c3b90699142e0d28b9688ff04741224461832a0952223c4bd0ab110fe25f80a303f110de30a839e87d308b401041e78462079a1f2c3e506490f9e141840f01260586085816087cb133c2ce43bf88d606321dec091017608640b6850b075b12742d4439385fa15f21afc0210b720792188c47706210d6e15383c4868b18741e0434388ee00f415e433f88a6111c28b4311807a0aa217fc34508050b1618884a2858303c4115419188ea0642155c12517f507be09c8104833b00ac03a419988ee06420c5c477031d04de017818a808300a414980ff000e010209ac03105fe01d205ec5d304ad01f619f83ff068501de407881307a62022029c4f508b101360298c288097110431d404988020d2a002c34d07720012021c3ad05790016021800515d62ba40d480bc808700142c8800100e6053c0a281490ade0bf417f80490b32010c5a68b1f16ae2d440688399077e04d2021c59105a60514024814f000a166414a81490ade0bfc17e807308fe013402185f90bf617f4300846118aa18a40ce8137077e01dc02582ab072501de59081a9164501262c88005029e15bc17e857a80872d7c0d48b6a800b010c002814f15da14e457a400580861644169807705fa0bfc03e8b5316ae2d440248145166e0efc16085f90bfa001462a814f02922d3c58f804104c231e203ec59100ee0bfc17e804305a601f45c08b7b052a11fc02685f90bfa180462a819d026f011c0bc814f028a05245b88b431656093c07f8029033207bc2b5407d808e1644169807d009a17ec2fe846118aa164417f82d30002053c09b84d308720d6c18f853916e90aae000835f07b60f7c09ac805026a15e41d8407d8b220bf429c814f16d9012e23f8295008e05e407f80290ad602e402540778086053c2c6814f0a6e14e45b940438b220b4c03b82fd05fe010c5748af515e22bbc155847f028a2b941df82c50bfa18a403e439387320f9203ec14907ca0e6457040438b2201dc17f82fd05a6010c5a98b5716a201240a28b37077e0b042fe862902920f941cc8b1e8087164403b82d30002010c1de804d0c0206742fe8c5508fe0a540238179029e05140a4807d16e22d0c595824f005203fc0cc81ef072501f602685fd0c520f9c1df807c87cf) (q (ReplayFast.packedGroup 6 0x196e13f864683db06544b3416582ca09bc12d82810a9608bc06281ed0abe281403582270522179c24e865b10fe047455f86628cb70a0411389c90522179c26585e50b16196c2c486471246022450c84bf12ca06540e4818303f5198e03580db01be02241aa866302cd1aee164834c8ae715cc120425182aa2fdc2df82510041198e2158b1e8b9b0b241b583068b4702a458e450789f209120c7c507092a15120c3c1870a0e09220b2c28102ca0a6c0c780b7079e1c042e688e5126e22544a98415094e157c55f852112be11fc098843309d605ac2d185508b9b0a0405d8889118e07444c2853b0cc616bc275847e831f03142a5822f03da059414d82810e0204740c7893711ea22ac0e8855f139217342d2856b0a42270a2e6c5bb130a26e4120842b0ae7060c2e68166849715cc2d4418f8ee62bac28f85210a36063c37186e711ca22544af813102d2169432f847f09d6141c2d7863712a6180c619418f8a420a6c140811d0a8e11fc12084eb0a12141c0bf81830d7605540c7865d049616a42d385ab0b8a15c431a890b123a245c098843307aa2ff2125c5210ecd063e0aa82810a8e2fdc2df824b0ad6063c01046bb8d76233c5708637082214ec6198663094a1542575c29b05022baa3b9c5e317ee1dcc2908af1112a2b944af4af18ee614842f2865f0b76178c5fb811d05360a0423f824109d6141c0bf818315c21d9e0b6856b07d61d9c2a88637094a30ca570c6bb111218dc0e88c0f18651dce08e829b0502157c2f285bb018a2b84304c365061e10ac592418f83a224720b2c22705021dcc28f85210a362bc405b818f02ca24dc44a895f0c1204c42198291165b2fe40b54165818a02ec35b858d186611640bb850702c92bc63b98521018a152c11781ed05021c0408e8af1165a160c2f18b41136622ac4e1806b08660eb406d835501122c744dc4b4185022cfe1318290965b2fdc59188ab0ad6270a591c47b0b7e06541318b3895e324dc44a895f0c1204c459182908ee70a042af8abf0e0204743b98bf70bc62bae59d82908ee71dcc3b78aeb0a4e14942c68c33165a0902399c38718a51c06062817686bf09dc103825483d707b40f5836b1352240c4a2835f13be0c3c1e78347016e0afc16489ed1172046c219813107da05b44f385a7070a01822b5c0bb0f9107ae0f6872f0e660534380836b03d6126428f84d90a3616320f5c8b9135227cc133836b128a02ec10e8195092e2e3c2b584d303d515ae1b58b3e892f01642b541ed8e020dac0f68af11676125a595c5dd165314ec2ce4af186d6294e11585da892f05dc08e8b2b02ce046c1878af083db0dac30981ed1676126426c84ad097218dc131871083db1c040a6822706d60a0414885e50cbe125c24c85db09b22cf42a284a503da13ac2a88241023a2c2224bc701029a089c1b58b3f092e124c0cd8a5309a630cc0bb811d08fe0904273817f16512cfe26f84d903da12e4121824109ce04942884b3d86ee12fc26c4b3b84da098c4e44b3988c209dc1054a5394a62e3a59bcc510012313a596c18708b12cae2158af185020a6c14885e50b762bc2594c16508b214442138bfe964f12e40c381fa964b046c0b34b2397f205a258fc55f143105961218245030e05945ff84588c13098c49b418f853e182201cc243048a00e40c74b09882a1064435435f843207441458547094e02444c285b917ee16fc45c815501760d7c4d48251841609440b44af997ee05b20a6c701029a2be4115836b16120c3c08d817702962c76215816696130dac2ed84df08ca124c264845317e20b242944af98e0205341b58af78456137257ac401068d2bce2af892295e3157c5704aef890e14a2576c03706112b864b28923143207444c2429b843e0894472414d829a1cbc57084ad15da07b426a84d3029e052c1838309048e0b2c14d4aed86d6176c4f9872f0e66137c45c8945092626a40cd858d032a08742738525173227b40a3852d02622d2a570c14d04b6251445c80bb03d70dac39787331866136424b8493135211640ca852513da10cc098816d0afe09620a6c25b050207ac25284ad097212fc576821303da1354269861305222b841a682c90596315c0a6824695c3179432f828115c2053412384eb0aa2157c20a8a18829b05340928121057a0c22570c51f0a3618dc3138ae095db0dac576834b069a0ffc16482cb18ae05dc0a5816703e2091a576c36b0bb6184c25c84ad0502096c05b84df0926089c14885e317ee2bb4313845915c300640614a538abe2b844b245db8932137a0f5c26f14a60dac30985db092e124c619817702962bbc1a5834d07fe0b240b38c5703d6091a577c0b715de07ec1238c5109ce189a577c28104b6084c14885e317ee05fc22c8aed8a4a157c575c8db139228a4572c13102d12b860ca89c8957f259405d88da94e3112422285288c270a7c3094a5386d6137249ecbf905211e9601b82bc841b09dc106433b855a0cea094c12902cd1c064ce897d12da26744be82810dfa1c043d2892b043e294c47681d1127a16e44c28989095612dc31b4a538dfa1c0425684b90c6d1e964be82810f4926162538658927b2fdc290893d113d1e964be84990f4a24ac290899512de065413182910bc611ec12c8131113d25b62af899a927b02ec4ca87c9886605b23d2c21309b51c86098843302d5) (ReplayFast.packedGroup 6 0x71e609816a83672dcc0d881b3034e06fc23f41b196e6071c0d8847e836729bc0d98b4e96e72dcc5c181a3037611fa5c1cba1034a2a625b9cb7316b206bc53a4a8f951e2e0c0d381bf15012e0e53981b316ad2a3e5c68aaf034a2ea2442c885170529e65478b8f172e071c53c4a8f982a2a3c0d88a86982b06cc0d78bb497172e2c4f783df13c90f361e682fe820b044c0824c1188d61682607c08f1055303620584091195238639087d48f471e8c4704c09881610244f14bc386b227ea5d5c0cd01a22aa25c1c887111e08643cb48e19706238411187b4840308141008baa8f47089c3d1420984122f0a58ec4bf06ca2c72602c3ff068d30066028227180130163c8821b0f2d300610e888e97ff223c10a8886910b2ffc442821f0f1d2ffe10b82250f212fd65fa89e907ba275a5fec26d04c622b25fdc8bb04ce22925fcc35906ae252a5fac3e307be27425f9c40b0812101c5084b8b87b60f4c4f44b89843608844424b8788020d3a3d1c21b04421e8a5c2c42f07812e0e10e82150f4d2e060cc84f7989a1c821f9c4f707e52dfe18780a306ce30925bec4250ab11826212860880a7147c02945bd8b7a01f25bcc425065a155a5bbc3670b252dbe2788b2495c30ae41da498f931e2b844ce498f89de263a22fc42708bd189e579862708b125b64b6899c96db053c0e64ab384d22aca313c6270036030a261c4c309ff13fc2aa4b6b830a2d725b3c22d0a090586142841302c108360ca8267041a1182093c15302aa2082052c427014a049a2c1c0bb0759037e2c180de96c713ac592498f89da263a5b0c22d16490e361c6840296bf1474291858c84a707f41294b55890e30f25a9c1d105060e9a5a1c2870aa108c62dd83a70462078259cc25d12792ca62398516964b0a142268198960b31342b54af38032004c0614ae189e228922bac22d075513061428199180a15d2245c48b12fa13044b7448b956613042454ab393e609844d44a7d802e00340564a6d894a13ac2a84a5785920c1a11cc22d04ba08e24b6c25d139517c621285f0889b042c226464f805602b2315c4bb0aa5130612e82651335122e13589c88757122c1d544af8b7618aa029c429186a155c25784c100a5192e21484bb0c9d182628085528bb32fe439045c192da25f22d9c46b03ed15fe06d840107d915d608585d883330a14209810b02b900f601e81988a0b04c421982570afe05aa11cc291180208e2246c08900f911c6238896f04d226a2238c25f04c625f2229c08f03211136602823a87e7141422c419188320a342468588806b00d40c8429b8032003c0564165989a1812097c5030a8904b6235846704910436229844d0a51036e1568c1080ff15fc129406d9686295c06380cf159501a62388701085a0564036829b045e03140b2811d128a240c3968731135208ac0b388b903a2065404480bb041617042e385ab0aea05a40b680db01ba04bc09683f300d20d4424b807f021a2cba23ecaf3120511c6380806d018a059408e829b128a240c4fa88b9135207441458ae10b72261430489de87ef090423a8244828311f40a0832507ee0e7a14dc29b0b66251213cc5ab04f100e61218471007117e624c84d88b67087c10c890283cb2ca40f241df83a2077a2c3c38507ae04c41e2450b9652077a247c1bd172d123629a8ab2891311b423384d888ff29ec53581bd150511e625285ec865311f424e832901ba0c2c2fc43f1870a10cc325424d98a2002462341cd839a2d9c2858a8e839b07340d981bf169901b603680c5097a17b40bb420f85920f420f5c227043a25120e6ca6d034e29e20e5c50d098615520e4c28d0c8d055e0e081c503562e820a6c1a914f901b60b28945135206541178b25160a0874062806d029a275412d88b9017609bc4f9848f039a16cc2df847b167101b6062817702ca2c94062822f03d627544a289a9032a2c1410e88b901761cc43968b45023a11fc4ef824109d60d540c183ad01be0fc42c1858717ee16fc2448169041e082c0e481cb049a11e40e9848d02ae01b218dc31b073d17ae14685ea8a8b12642a24b518b1a30cc22c4b4b86ca0c3c5a04b45823a168a582c0c500d607ac4ea4ab38cce154252bca57156603545824b4394ae290c0658a8a96830b241a3404f809e01d400580c2964b05944fa4129884e04a258ec0a90856009a57ac57907a119660e886588e2b140c32084b5007119861b286608dcf12ac16242778a120494124416584ee1c040b281ed8a06195a0b2c16512ce087c46e80bb1396098c0f6462b894a079230fc4bd0c81170e25f81f685832bd41e842778e0204740b285c3085a059c58e86570cc617b427e850d0952129414d808904ee0b0413289651246236c13e81d10bba2b842dc42c18e2a1c4449b88ab11ea11642ee85b917ee15ac29389c284ef1294044861f04ee031459b8b25029e0b0411e862a84ef0a6c49b86e30dce239422c827d0caa178c2f2847b0b76079413b852704ae04c44af462b8176058c3154b25818a09040bf8035189e02bc00d808308b2121c1a7461f912a222432a861f0bb92c762e18af1897a17b2575c2c90605170e51789cb04ca259c10f88dd017607b64b381ed1646178c148827504e6082c2e185d504a92b865fb80bb07eb09441fa816c957f2ffc618477384fe08940314767844e0a42331c4bb1869)))) (q (q (ReplayFast.packedGroup 6 0x1a121c4cab50ede1cba14fc18102fe0a7c53d8c78847b0e2411e4337870e0cdc22f4c898836130c24d403d807a01f2565c5090a8a000a309c613159508e613d823894f7084c53d433b88460cea2e1c2290b85321e20d843c8bd3106c26142c589660b12118c2830461171e2f485c69647086c5914985851626120d8c25b036132161c3820e9907047c2d14c818432092a63bc277031619a2617cc310dc5170e05185c294f706040bf829f034206dc53d4b3996721c825e0c4eb05552ebe25e8c2e96d7126403a4a7984ba018a521c17f097a07ea37bc08f04950dd61ba80c502fe12f40fd85ed01551bc610f824a86eb031400780190c120dd21d8c14b07610dd632583748d9f1c9c1ee871c877b10c41de437586ea031411546cd97821bd413186f086eb1b343678149029e1bdc54883748def06040bf8c768d9f1b34367842d0ded1b3e36686cf02ce1bde1ba8a428d9f2d840a586cd08960604007817f1486069c53c8375023a047c15e86cf01221c8c37b826916d51b3e36a86c90d9e1b1413483df175e14f436c46cd844e088c36443758d9a0dd25b6cb6d034d092e5a880bb049531fe13f841702b931f60bf82408e071c0c37e46cd811a023c3664c7b88a2115c2944bb582fe091a353c6a7186215843504ac1842e0a4255dc13117691de636a82170dc518ae214862a8eeb085c03147038ac21c0a3b7c7790ede157c3ba4a91885a059a374c6d9042a1ba2542c18102fe08540ca818516990cee1bb833a948706040bf8ac11486069455d4a79830205fc53c4a7794ee2a145cc81a5152131e654381a5171d31de55d8ac103462b22542c1b703422a1263ac41b0c8931ae13d8c6a98e305fc0fd4c6f8b1631b62f28c6b84d20a42618c17515e601e234cc37d0bb51a3e11684c08c13198c05743758d1e024434c433386ea10f214dc6090a020ccc1da40ab801e006405584c705352f0612f82690e0d2d8620f8644956b1de439c855d0e691de62b085630ef128f612e8b668a1f12a42ac83ff09450aae12e8b608193143c155406d80da032451e8a5d01a62ad2056c0690fe9004603488128013004400480ac86c30b241b04bb587ae0fc2001c669000609da5d0c547082211025c8c367004d2de62338c0a96bf149c292845896a310c4622460d883e130e1b4843c89631834261855909621162003c5eb000e16220e3c431038e10ea3d2c3150695156e01b87a5057a11cc2ad4015802a2d42594c01516f1014e00a805287e700541f94af9802a2d7a31bc0150c6d163600a858c822b005408a4601802a18022fec0150bf9180e00a86028bf700542fd4123802a048a04ec01501390cb600a832c88b3005422c401f802a007a198cb530bc9078e0b383b1076600dc23983310571027e0c281e28133005404c809e8adf1e94594855a891f0db418441b9816e2be2050c0a103e506d61bf85da834f15bc0d381b5037206845d041a7834e068c247461383ba07645e0434f800230c45c8429f969e2d740d58a6e834f2e3c0d38bb4800b039c002429d82620fc2061c43b0037133c31e4015802a0dcc3094015853a005414f801b01860d3a609cc13087531a625d85ec98cf12f42aa4c65830a08845ae4c638bca1952630c16b189a0662079c42d01e6059a2c8c4290b212d6e11682610a0929de5b48b5b035629da62fc49909c119a6284866898bb0da41804c5b80ea06ca62cc41f087931560e48c53811e0f920d7c14d035d2bb60158aec96ab0a745aa4c1b883e164211ec30f183500d611e8034975f2edc1cb8bae936314844d84c51868226ba5cdc22105212c6e07c80f100f92c26310843a960f12ec3044aff850a05722c3c4330b0d288613f8a208c6b102c58445c78b8e18d2031c28900c52a7643483d310cd082654e82e5155d080e1008aff1636080c5834201840208245ca4adb8512057a510c28915b5280e5108a0307a627fa510c3d907ba288213bc26f04ed2e4e30288f283df044c0f74b91951606945c9414d829a2e6c0d58a92829b07040a641af95122e440d78bae989f11cc15e4c45817605b2064c06d019a03240688a48947b036406b8a3c80bf017c15d4c4392ba0f4c4b14c4193d60f4c4f84c3d91b20f4c4694c3b806e0ae23d2c3390f492eae5d58c3b01b2297a61dcbab1629111622282ba987310041ff83b2986b0a240ae4c31834206dc53f4c2f82fe07d2616c42d0ab52b6e146890694f329cc56d411987160462176c2ed17a915a6206856882af055c53c4c2984fe057a613c409080e276a56dcbb3151a06ec5b242d1862201f20f7c38f03dd076e0ed81d915b50ad600182b505a211cc1244c25951606bc5c94c1d88d20aa260ac40b080e27aa54cc40d0812101c43348cd95320f6c1ef88cc953323441e988d6948b291454380d715292a0e144822100c5055e0ab8a83035a070c53d4a8382ae2a0c0d48a9897ff12d425d82bc94e72ffc54081a114e52ffe0db81ab16ad2ff64e983e313dd2fee44386051035027e04f801e8c1711143054be188161034204886e975b0ebc264400b801600240614ba986ae273a5cbc6c9042a1b723a3c9e1120a181442d473f8e8e0f8c1ef873e8e8f1d1c1ee875c85c32f845f382e115512e3623782b48f4b11bc3d24b8997fa2fea5c1cb8917fd2dce1278bac88ff09fc13e8281106900be02a802f00e9) (ReplayFast.packedGroup 6 0x12f426e40ad815a260a0dec46d09420072007c00f16bd06ee00784b08133003c04c4015801e00520dbc00f1651014e00780528363003c1f941ab801e2d520d3c00f15f1069600786368303003c2c64115801e04520bfc00f0c01048e00785fc81ef003c30140b3801e17ea055c00f02450276007809c8143003c196401f801e2afa00ec00f08b10066007801e8027049419d840101b5003e0508375003202ac0078677003a1144225818102fe01cc24d814f034d003e0558019003a02845d78375001e1b643428221003a1144225818102fe004a007c0ab003202842b1801d06ea1144225818102fe02cc10d800f0d02004e039849b16d9003e007801318b20df41c0807481670dd433881750dc502ae0d2801d01422ebc0558c310e5e03dc00781ab0d9e112c15487270d9206c437a81850e3a0dd433b818102fe2d945ab8b7b03520a945b880b30e4506ae225800f0a022c1c57041a581420dd4055867700e6006207bc149003102ae009800f003200740c0817f034a069c24c807501422ebc38a8c3101561b3407b84bb06f6189a07bc01d1766007407b81710d1210e45d841a5829e0062059c42909760dec27085430aa502ae11081b6803300740508baf030205fc00c81cd186202ac36486d50ac61b640d886c30d8e1b343628195053e2d342a18a77046a052c59740ab803a02845d78375015619dc34085630d0a06c43388675150a19ca055c0b308a2112c0bf8181003a00640e6849b06fe028400781a5097631ec57582c9057a0b0405a814701550696050801d030205fc00c84510896073424d837f0c4d02ce0bf8181003a00640e680a1175e06c42a0801d01571b3414f4019814200745d78375015605d40db8221003200740508baf030205fc39781a503621bd40c281bb035606b40598a74837706040bf8a6b038a2d64059c4990d9e29ca00cc0a106ea00745d780ab016a00640b88175036e02cc58381a4836f1b2410d86c2816706040bf82210dea06ec0c28a4103562ae2055c677044219ba00cc0a1003206dc0b981750155006600e8baf001e006458385f5016506de00e80a1175e069637482b90ac62e5a0d1c62d035606dc57440a19862068c050821b037e1b8a050c01d030205fc0d281a703461ce41c484990e3a1cbc36e821d0cee085436485c30e460d4c05081bd03e60bfc63e81f509a205241a741a58346069410d86ed0ac230ba0d2c1a5034600740bf87390dba087410a86770d9202840de8175066a07ce383822d0e5e0a340a9801d0dba05fc10a86c90a8e1ab421881ff0b2e162404481f283ff2fdc01081ff02d9069661883888347069400e818102fe069c22b81a3053e090c36641a38292068a0d2c14b034705fc0c0801d16da00740c0817f04662d945ca81a503462a340a78bb2846700740c0817f04662c8459781a5034629940a78b30846700740bf837104660ce45b4854308a90ce6228844b073614b42a083b0846705fc00e8b5d08ae09245b4823306710dc61b8845702fe092428882350671115e29e845588a2112c22b84548a2300740c08b9903462eda1b8c01d08a2112c0c0845702fe053c1b88a770a8611561c48c890a210dc6228844b046a0e6c296837107630e24644875c86e309bc19ccc3105fd0cd613786f485ff1c0c37a42b98ef21cba0dfc5610dd906c61378714815309ec59c401d837e06c4054844b001e0dcc269801d09762ffc15c85f118f60b241a680e7060d00760df80a906e608a40d884550896132419a8339061e004c00e8457079e0d1c17f839d0a2619320dfc00f0362112c1d880a901e22e4421182a9085203e40df83708763003c0d8844b057202a407c81bf0c4e0dc62fc8388837f06c4054844b001e0dc462480f1004e06fc15c41b198620ec405483730362114400983890a42136424c82bb0d2703a41a6462788a2112c26c85550ab214f46028c7b0592126a2c9c26915050ec60d880a901d20dcc11f8558836302a407c80a9045202a407880a901ea02a407484a50426164c31381b10d921c8c34986dd0376181414481d103c906c60bf818109a606cc0d8823f00920d34054821308a2004c0ba83b106122a3c15d86890a421cfa344c6a10daa018c3a8462782e202a2304c093165618122c9c23f0b25144e1f682a0837f17a415e41bd8d4e1a4a0ddc6c90d26024c39140a98c1202a461881bb14861a220ddcc310c1202a40dd845508a2112c0c08013003a115c3138521027a06f42b086ed0d7e1c643b580bb032a04c457341bd80d21adc3888763147a1bf20ddc60918621dba054c60908aa1144225818108ae19dc36e8707032a02a41c48735037a099c31386ad01762bec0a78a55029601ac5da871d0bd21442054c6dd0e0e065433b845508a2112c0c0845702fe02a431386ad01762ba40dd826f15f502a611586dd0e0e065433b818102fe1b34618872f15e61ab40bb80bb01522ba457d8723029e0d5c52a8afd037e30620dec6cd0dea1ce4225818108ae1cd4289827109de2e92054c0a9097e31c20ddc181001e004c0de81bb03462c045b58a54948715843404609948605cc3044a43845602ac521460994f605dc0a5842d02ce003c00c8af10c1129ee0c0800f002605fc0bb8a7b0bda2ad42698c5a956b0604007817f00322bc424c8663036602bc0a48a9094f70dd433b86810ac6)) (q (ReplayFast.packedGroup 6 0x1cc406185a30dae07cc2f18bf703ff311437241f3804a01a437f865504ba1c4a0ddc02502af10cc195410186f215fa061c0250096047c3514053804a012c2fa86a28097014c02586a50ac61a52025c04300a6012c35485f10d3a0f4c06140a78366055c114818a81070ab40f94053808607fc04182ff18d2014a04dc09b014e0062029c017074204042168431064a00ec0298401073a0a4c14c8295052e28d451b84410b4a05b405b8b8682030ec435940f38e6e0f7c39440af88ce11946164053802e0e842168403062a149c00f4017885a014c32b85ed0a3e06ec27a81bd0a42100c1508017001a040454880af01e6038c1a542ff8ec20f7c1e983e50ef5020e0ff80830bea0bfc290876d0e360a6414a86c100c31c8409880610b4d0bfe21886c0810707fc021811f01060bfc0b88a9101120cdc39b86bd0d0e31a43aa83570de21baa19bc3db07d50bfe3b683db0ef5020e17f845f0562321409d813900320e1c08f84270806020c548877b0ac61cea17fc45f0e6611cc08f833707c60bfc3bd433788be1ccc239811f0e960bfe5488337187507fe205854702e20bfc0aa843103fe16942b0867916a21b7a1d8c3df0d790e861d0876907be1d621d0c3db07a61d7a196c6b507a61aca0b4c2930532101c1d040c780d205c43414043818e010c01283b102d20fcc3bb8765004a0cb43b8440f804a0994389432d804a1cc414982990cc62bc41fd832d0dae195c3ad86e504fa13ac3898217073e099430c857705210fce06383b102d20fcc20783710ef5103e2b183b102d21cec1f98371018d0fee2f686570952149c0504337866e047c54843f380860ec43b483eb8ac61caa0b4c1690ac2157439b43b1818e010c0bf83b10a421caa1d8c3b107cb14843b643b1804a14842b08764865714843b240c78086030e34f8695004a1a8c2b185210d49012e01286a30ac21a52021c02500861a8c217804b066a1a42025c68d008700940218171018e012c34180c3065a1cc403486ff0656178c2fa877104d6195457886d686570fac14c82950c360f02061c0250ea6030c5fb80250d7215ac37240c3885a0a4c14b86070c22030c1e184790655030e01282930532041c08f83a10eb5012e021842f00961ac419a870a8097010c0b883b1085e031c1ab84090186047c01d829305320a5c21d8a3b1472012a061c40905260a5c06143b18762031a061c0c315210ec633c85630d0e05fe28f817e818f0ec41f280c7085e0d142a385610e4a0d5c14c829708761abc31c815508850f9601286b908660cd438943c38112059a1d8c68b0eae00943bb8409085e0d5c14c8295087618e41c4c61b17090d16012840b082a1d4a196c025064a1d6c2078752864b101c204874c808705c46348042818f158433c40438086031c36082ff8ac21aba063c043085e031c19a871a818f055421785470816031a021c0250d0600943bb8025008610cc35c4043804a1cc435c815500d21bfc021875b19061b5c38982250151010e2a3829305320a5c20884f305fd00ee216855b152200ec02182bd08de30b217bc055088a30fa061c08901860c920b4c0250e6204ce2af87708197065412c40c785320a541a2402582ea00941a08725019619e41968417018e2d8439d40cb804a0d4406581330e49032e01281690e3e0d540ba8678818f0a4c14b8c54804b00941a0836f018e157c62c8756818f05d41c48341004a05a439e867b0e9e1914202841f0842106c3ab869b0e9a0f5435881530502151c1498299052a0a5c21980cb08b6110c22084cd0b2e169417b8589018e05b21c4c0250a420d043aa4025863205a4214852106de009462c843d190e10840ba800b07f60adc1c483b10abe1d221d8c3b107860f941f0867c87630fcc34e438985260e241d88bd506aa1a5a214c169083b0dbc012843d180a121c2f043fb8e961a2c1e186a887e70f8435243b187120f941e183b087cb1d241e18686868b07fc1a243c386aa0ce21d8c55f0e950e26343855f0d150e062448c0a86e3195c2f6846d0952003a1a7c09307ca18120b4c17506d20d3c0b4860d0d810d3e1c4838106e204cc20c834f02d20a4c14b86b1011e196c24c859d099e0cac25284d8871305a421e84210d190e061a781690abe1af21b8c1690cd90d3e0b486ae86730a4c14b865b082e314a0b4c60d02d10cce0aa8299052e0fec2b3816a82d305a40b983330a8e055414c8297067211042d2816d016e0da40124339880a0ce2199c43302ea0ccc1a7852b06820dc4290867f0e1e1d3c37081c901760dd65918596869f157c1a7876886c7003c1d984730bfd0cce1ba84110a8e055414c829702ea0cb433c83630886165c0e48725083a0cca1b1c43306c50dd62f4872882d305d40b9868b0d521cec13f84c306820ff43ab86ef0c8e02ec2cb8bf70ad605a43b6812b041d032e0aa8299052e0fec2b3853502da032c0af437182e61a94290869e86c71cac1a7c369087a0ffc5a0433b80e6054219cc419082a0ccc34d433585320a5409883c30c46159c390432d82e61a5217fc43708b900462af8010857301a43f642a980d2205214fc7ef0aba1fc2119c7ed102a157c40942219786286a105c195043a082a0ffc297053211020fac3630a3107ce24c83770611016e02d856c83b7076c30941cd931e266c51184f3145d07161b98229037f) (q (ReplayFast.packedGroup 6 0x16c6024017804a005c113821d128503ce28f851b0302136a00bc0170396005c51589f1002e03cc4908963004a23645a88bf70bc6045c32a40f3802e03cc0e5c17310fa072c1a08a168397005c4f8827f004a196c2c585e5138e072c14882651459081e1ab86f681e7005c515802513e2258c46c8b5117ee178c079887d04fe045c14841bb84ba271a08bc263138d03ce00b8025145627c44b188d9022e2d445fb86390bc616942c5843108120d5c32d86f1087621f42b18089145a03cc635899881e70474094826f01e6059c501854507fe13e428f81a50302128a00bc2930376005c0e58025068201e405b855f12c2271450a83750391072e1b7815714a6107200bc1bb0526005c0b9855f10f5005e140802502e620e41a088691096151c0ab881f105e02ec00b41bb85260d0414c8857051a00941498943039627bc2a389dd0392023c2cb836f116e269c05d825103760d544e985e900f227941c0824d00b213b456f8207158d072e0b9834110ae27740e481570b3a240429d81ca853305cc149c2930532257c140802500d2265446a80bb138609741488b230bc50a662b0829393da09dc012894313da22dc5a885a50b76162c0aa82930a8e0a64480828b03a207a41d388570856269c116897b023a09bc2b9429985260d940304297989a07a214ac961123e235c1de8a14852700944f6894313ba0d5c45b843101760ef41d689010aba27bc030836b00d6274a13bc55d13dd005e0f981d104a216e2003c017000d094e00b83a4843310442798b4283ff0df462f41f38432072e0e88984837716142c4418b845a11820b1c0b7079d045e58e8a16804b045c01281730f0d00963f580250f5e058c3de4025804a203c08b855f0afa20420b1c117004a203c2af8811083e198c2ac87fd094a18220abc36f00c104be2d285a7074e17541294025825e045c3ee87eb0f0e09fc0ab80250f9a306c0b188110426098c14885e50b1617ac083818781e6147c28d8014804b045c3f587dd04ba08b40ab87870afa2044260802482c71fac3ee87bd04de058c0ca826304362e3a0abc7af0f0e055c3e687bd0fd6045c3ee825d045a09fc0a9821703a2018c14887fd0bc61794010858b0a8e0fbc0cc8aff10222014083829b18b1055e3c387eb022e306c40887bd06821ff4099c4a70c1104be0b98117901a045c408812f0f0e04cc3f58563101e17c40b48c67100a1f345e087dc826704bc3c38117102220343d782890fd6158c40785f102d220143e687dd033209742c585e50522085c3de412f822e204440687eb0ac605fc4074117901a15843f540f384de061a06dcc67097a072c27e801509261362063c4990ad9018628d851f0302005424a84d88077045c06d402598ea201200bc03b004a01842b185610ef6198c3aa86bd0e2e10c400b835108720d4c19a8749018e1da200bc03b004a158c2b0877b002e1034149829706721a1c0e2834f0db5018601d80250e6e157439d86af0e121b7c03080f307b6109439585570ab2307c27d85270379018601284310cc61c9419a872b00c20d441a9871f018f0b24293850f180a007a030c017004a10c4206843b0c7218ec5fb858b16a2181433c81c50d9500ee063803b0a421cac3578025085e0a6414a8060818f1c2401dc521004a1584063803b0ec21db41e9842f0e360cd4360403b818e009400b840d02ae04cc21c812f03161d64369819918ce166c27586150075062e0998025002e0f4c36884c70e9a0ce40e2867c826705a401281bb085e07cc099818a83e7009421786b3066a1c320ddc75902661bea0abc16902ae04bc37d8169004a10bc0c5c6f3066a1aaa0b4c641096a12a40d2412f804a04bc3ac86f907b209bc28185450e8104be01283d307ba1bec3a1826f025d055e00b8025081a055c3ac81990266166c1ee86150e8600ec275862b0a8a1d3c12d8a8282af00940ab83d30e1a05a42cb8bf70e420cb20b4c169002d055e00b813302ae165c0b4c6050cc61d320abc02505320a541c44133804a005c0cc810b0b3618540b440c78be200942b0876d0e36000c3828a3d0d81000e137866904ee142423b8545034a000c162818a8087148c28e801c804b009402187650d7210cc14c829500c21c4a061c21714f102be00f840300a712842ac404b845a09845b74043804a012c3ad802500861ddc39887130a4a149c00b81230a1e155400784eb0a1a0aac37f404b8a4a149c01280430eee109409185530a1e0282021c0250e6204cc01286b902ae009400b84190a8e0ccc389852102621d9201dc01705260a6408583a2802f009402587310096009401d8777002e04ca01dc04b004a010c00b8771015e1d6c1f0874507ae1d943518293052a10b439880c7081e0b242928b4b00762f1c0a5814f00a6059a057c02500961a8c00b8771015e1d940b886b90d0601a437f8b5b0e2502be012804b002e1cc405781330eed02be012804b07f61a8a029c02500961d6c00b87710dfe13c402183e10e8a1a8c2168293052a15bc1828bd3015e145a00bc2970532009402586b902aa014c3ad80170eee14843b284331742169406140c7804a012c06386a281871c84389401780a6012c01280170d45014e02580250d72012c0dd804b004a1a8c0b8868302aa014c3bb854705320a5c0618345088216940ff40c3804a012c35181710d06) (ReplayFast.packedGroup 6 0x284a0b0c1930b79056e17881ce826f06145b24005826e0012029c21503a2008614481e4803f05c400f8841125625f422886631311007e00f8171067a24da00fc171024e0a0c24581d1003e27cc4f38859135213c4209810b045a08ec0b085c90b9e0224288802109c6277c1fc83a309760dec029401f824e0a0c2458217003e21fc4e4817d045a056c0ebc5e508ed007e245801f03ae22ac02588ce83af085c14182910bca162c25a81d6889b26a429189b8867b259441d804b12b10ace1988952846f23b44728831089a245a118c2b30679075e0cc850d015226fa0adc5cb0b1605740ad823704760fbc0ee81d7046109ce13985048a8708a422245338b0e30dc572444d84361132190c00106422dd2291c523126e2394299892b02d202d4208896512b2257c55d88948a6705c42c9883a8a47148c47a81711062222429988ed02d202d42088923122e2aec48e4533845a097451e891d0532245c5b782931245148e0b88532815f0dcc024823f069a121c0574451842e148c031816916750a662288298896b0dcc14c8489096a1552299c2170a66150c0b480b50822154c59d80628aa72084426887f10e62aec43c45438a462102299c217045e148c00fc01f1041148e2388062803f074410b827d109a02a412e887908ee178c1fa80b706e6149c1a5823f003d1046293841089eb030400c444d84fe13d2153c2670262161c15380ca82c30a140b084f1089901be03780188a330db419945178226048400c43f597ee0fd2289c21b04da0a42228c38708a11446481809310b105f64cd810b144505ee0bd817d0041143650f81991329142e61981a48a13313462241e783a2079a280c227167d13fe59184fd8bc613ee10d8b3e813f027c13485bb18c50b0e5c682c309c113e65fb85e304c611da27acc6f03311346049850b0c09133e1b98060899b16ac210433184ba08b41988476898b085c0544417882e30a2260c36915d503fe5eb8be705d62aaa003c0ff000d12ce4ed8abb13c112c64c5856312ed12a64d185631375128645985631191103e4c6856112ed0cfe207833e88f3200450789110ca221b223bc27d158111d64f4855d13d511ce47d860510a509de13b89f088c30a3425381d103c911761ab837888b721742ae885a885b31343a34123885a155c1b9855909ce048c24084870d26137a22cc72111e5115e3c286050f5911563d386050f05114621283af16f9113e140827f1049112e3028353161111161b984dc83cb181404981e483cf0a2c25385470c0a024c2cb859d0322008429d81e6886f23e42ae88f688030d4c1ab87a884070d4c1ab87f8837306e42cb40eb81d6080a102cbe9177a081458a4057870e0b245a086bb064a2fc402b40db86d6036a0f1c40103c5068e0d1862885f7029412842f785f60bda214c53d16f1108613e85c683c70ffc0f1441b881a10ea02bc31700ad104628780b30aaa12d4007440f8ac6158450e4403850209fc437436381d2192202bcc8500ae04541b143fb935a15744d543f39726211a194c63b065218f2182c47f060a2f421f5ca2102bd0ede11f83b687cb066c24284da841f0b3424d41398272083a1eec5590aaa109422743b189e2234a1d6c4650b650e9e5868bb1019a2a5219bcbbf1556033458b41c1984a070419b43a595522b640698bbc87430c04183839d8062313a1c4c54109c10de62188c1316a10cde0d48a7e835b2a2c53f81ad15550a7e205840912ad0296052852103f612f46338af116fa13ac19b829f0fde1e0c3ea87e900961f1a14fc56310121f843c582ab0fa107ee14f85630ac2205a052c0a5163a30aa052c1fb01490cfe4f1855d13c102960528c2a81df22ec2ae88bc814b148407780a48533143c00740ef8a4203bc19b85610ac628741ab896911be149429386f1002a022459341fb897a17b461540ef8a420a646338447084a0cfc22784bd0bda003c138819b08ea122423381fb06d6002407781b2860b0a1c142885c853330ac2908379014b0e0414c843116a22fdc31c8389014a0214182438997e602145fa813b08750e064a4855d128d0a6614c88ba86fb25fc2ae898086f3158c2b089cd133e25a412e827b068a237a13ac27504150dd617a82e915350d3e1348345843e24f45a840c9884a032219cc4df09ba12440c0433798ce143c29380b2866b121c240830686670b241604053854601f200fc053003d0cb6205840d10b90cae1878365068d0c9e4f0808f10b50c4e3e583131011054612e868e806700cc0a8432586d63012042c36b0592021214dc29b11a10c5618a897f13ee13cc4f443158a6626042768978860b0c1422f4313902e13cc3e843058af61cca17fc4c509660072055c313015504ee1ac8ba8827304ec09c42c5916a0f7c45d42a1880e1024462429b89e613b4450413982720062042c08502760b0214cc55d15e222f2128c01716c2094214ac5bb0bb909ae135865484a3005c1288c6902ed09460bb825113da00940348995002e2bc448e8225052a09445098025123a02444f68225002e17b4252809e852b09ec2dd8c6c84a30944331801684a309440bb42938a3e143c28d81a5024613fa128c017004a09442b18292803710241ee82a50876006c1934293885a111c0bf829484a3005c2168447004a277448088b7077a250a0e5c3df122900ee1c5803a822f))))) (q (q (q (ReplayFast.packedGroup 6 0xa26144840d02b90c5e20383788463108c18780c1017e0264118801880e313e4390406f80e201ba182c4dd09be124407b4189808a0c840c48251062e0c141968171099e05a423f836d0ac224821b6c56110fa18142c585e509f6271a196c32103120c5c18281690ac2285a182c8b713ba09bc2188251060a27c400189e5065a215c1b68375899e24021b6c093094e064400d84eb0a8a274a182c26f0a06187c0f680b50aaa1514480885713ca129418289d2862f06241288045062e0db41ba85630ac228b40b8887b138a0e040e2891e870309fc0e882170c0a165c05780b707e90dd62b188d686db0c5c0c4825113de22dc218855d13e205c442b835f0b4a162c30281c512010d7e1288193832605b2196c17104a10c5e0c4832113ba158c50a41898a420c84022832d0312158c2b0836d062e10440b089cd06c2249c1af82fa86c3085c1318062862f0db42b0856306c2104449383bd02e207ea0c4c32d064201141b6837507020d7c1b68375086207bc208845b046e18142cb8bf702da02dc1b987a50bde0d2c00783170912145c00c8189048d0dd6052837487030db41b0817106eb104411b83bd03f50db6208833e86c305c417d435f84520cf61b9852709ba14940c0432d882203ba190c321065a0944063c37b061e0f3c28f80c1068e146c0638348865b0c8419685630ac2198c516432d864227bc2ae866313e108f6195823d15dd0c861908045067a1484331835f065a158c2b0847f139a0f3c05b84fe865b198c218832d08b608dc1b283cf0a4e02dc29280f702da1b9c26c85a5001e162c234848d15b50d7e21f82fa86bb074410a85b0869303dc26c433d88560f3c1e6832a866327dc1f189d88643198c19088b70ac22362190c6630a4203be07785630ac2237a181c40b080e234a0c6c36703190ac61c382c906da01cc18182b102720c5c05f8348831b0b2403983610606030405f818c819311cc4e74045808a24a406480450ac20a4c49740c9808a24b42b18928808b01140648561111e000c290894112860c8444783d307e10c860988930831b0abc00c40c9808a000c02280c902d225740c6852112c60a7449d415b8932056a182c09300370d4c00d418d8a42310a064c16911310116064854b05b9001e022800702b9032618280c905ba104419880b5031a2582064c89711320f6c1ef889301922242182c321060a0b7405a833112c2256c14e8938866302d42b1894312822aec498432188220b72182c88f0ac6225a16ec3810ac615844b442d18c4207a20eec3db03b908e6047808d11d508de482855d120d08365fe83db07b2275a105c47b0b7e0874133820d06be082a0f0c3d307b621d20efc3d307b227420eec3d31321075e05184bf05a2170a0d9c3db07be21c20cdc27d042e077a0c6c3d312b506162b18561133d05f6272843a82c3158c2b08882807b0dec05184bf007a170a05ec22d16a602f20adc37f060d03c60c683bf09b501fe098807f15c903b611681950e4204c403f405f81820aea002c0f1000a25f444f801f133a157c4cd817d08e20584495896f032a08a447680f106f613640ad8521093212444ca8983033604c45d18b9f1692077402f8ac3173a03b416d82d715010586495896f032a03c41bd8229003e26742af899b02fa058426c815b0922066c5a7417d896e12ac0d2400588e205f400f800513ea153400f89f50a8e2514114890303a20a0c0c288b902aa07841d54005803e00141148925030a05f446e815501e20dec11484a502c2000400f8967124a0c6406289cb03661594295827114660cc20d9c66b0c1e0d72002c55f02fa15342a384a50452084c00f81d7036607440c2801f04522f3c078837b02c2001413889c9146215d2002c1d1030a007c1148bcf01e20dec0b08005115608b41d5815b14610016078837b0452058400081d1003e2f3c0aa83ab045a14840ad84d9000a126453789b305e22dc20ebc229042623940c28239126d05f623882290426007c0be89f5124a259c5e781d682fb08a41098547050e05f44818945117206140e881550b6a078611689a882fb157c0be82290426007c0f081b3911223d40d98521015224720f0c2870426075e0c281d103c216ec0eb417d92ca225449b82130a4202a44af40f583ca05f2078c0f101e908263d281a483cb07941ba80fe83cb0b8c17782f1153d073e55582e105ba2a8a0bec209155103d607a801f045205f418284d7077e0c840f281b3046e073a190c30501ea1254285430581f203d426c423b80920eda11bcab3030a0c8455e41e58b8226720e7ca1b163e277a0d9c47d124905f607a827101f2056e2a084d881eb08a400f860b033603d40be801f09a6135412d821302e203a4093815b00921e9411f8bac82b7063454787a5099211bc18481b302b623b44c4897d00c621020adc30502b6240c4ef885913ea0f9c4f3415b846e0a440c285e70002132c177815a8367281c4858983136625344ea8547066105f6114801f0c16066c0c684d301ea06ca00fc1c50cc60a4c0be89a913e622e400f8411016a27b44f38533032702dc057417d8a46231c22685231432007c05a8411141a2aec509401f8526007c33189030a46243a00fc01f0cc625f42918988803f198c0b8801f10b2277c141894503a2061410a84d0803f007c331844d0a4628644638b5b0532) (ReplayFast.packedGroup 6 0x6c13b83fb045a08bc07783cf0c622d2c02c83150a2a11d45fa8b2516e6101a057c0cb003609dc16e83fb067e03bc0aa817102c20dcc29385ef0a4a312c08082b1037e02bc19881e7046e0326114818109b902be1a9843101960b7406480af045208da080c22d0196006c13b822f062a145423a8b25080e04ac1278519174e0d4c0df40eb812e017a073c09712f5032e149801b012e032c290897b0ac22662065c2930a42032c2b081710036258c43e80e7018e285a073c5610036039c267892081cf085c0dd8062819705c400d8521116e27c442b80cb018e2772065c94302aa079c1ba40c9881a112a061c26f159502be1b9840d087618e45fb816d016e0812050c7210262055413d80a904ba08b4097405f830a0df2010c0f709b9006e0b8801b00be030c0108563014202bc3318425088e02d42b180c90196011451e89388197109422380b516fa129430488f7147a23ba064c56312aa12a448884c5131502be00d805f018600840b885630142103421783bb015e0f4c1d180c90396032c614859717ee064a065c0930cc6283a057c0e502e2158c050840d085e071405780b702da16942c58c290196024c507829d1375032e48c829d11ed032611481388143028405a884f147a210a050c3bb036621d414e884e8043030c02f801b02e2032c07280eb07b610342178101084a02d42238021087602844d18b5b12ed02861a88425088e143c2178353015e155c05b80a102da120424385a509be162c07383070191040607581010966268a080c42f0202071405781b907e504063908abb0b4a162c30281c511fd03ae33180eb084a26ac223817a81d70eec5c589e9053a26aa065c0c300be006c0b8885b106e0f6c0e2882b108e0d2c10a80b5107d030e00d866302e2006c02f80cb0ac6208c1dd88c90186233421280b5088e22842c9888a8187225c07588d1084a02d445684471142030c44540eb912e10bc1c2810101d6222a080c40d0c0a18242cd858b094a185431d843b063e0e7c27585548197006c33181710036017c250888f114a0714057888717f602dc2cb85bf06b9017e149801b81960b7400d80cb0ac615844e6801b019605c4077816104fe06c200dc01b087e032c1fd80cb046e05c400d80ef02c2103421781310e4216942d3858b0ae20fac61a8089020e017c08081c113ee16644f541c18aba15244f4405f87760f3c195848700bd06d61dd83d3188613ec4e040cb818e006e0b8801b02c2032c13f85630ac20b7407789cd03631c845fb84fc831b158c2b083611399032e0c6801b067e0eec16e80ef036208a41b9808707f6137c26e81310e4212040c085a709ce13a42ea8571036a10e41068073092e070406541b5885e0f2415f8c05069a0ecc0608114831b006c0b88be101de0eec5c5837307f604c40c683f113d506c60b88161046e03bc302859717ee1c841fd401b80360eec1b9851f0092030405f811503620aec07481b483632fc41a381b11871008631c863b17ee162c39082208037133c01081710036158412b837f093201cc184864909b211bc074820884af0eec5018be104ae0d0c4de829d14210d0e1dd8a03085e0d0c09888f9089626da1a1c3bb1406071c1f8835313fd095e43b829d10a1006e010817100360dfc24c807302b60c241dc834304ae09bc0c783630411095e1dd8a8f07a60efc620885504ae25e200dc1df17c20d2c00d89a3053a276a00dc42f07760f3409888f3134a2684049801b094e0eda1e6c1df038e0fc41a989d0871f25ac14e897884af0eec11782570b2e2fdc39083cd07ce26921a5c855053a211a010c4cf02e2008400183e5071e206c45988bd111e221c0a981e6804305c41a580450042158441288cb111a0d844574021903622cc45e8887094e07445c1802087cb226c2b088a286970d2c1c7c561104a232c44688af018622621a5c81b116622f445a83e7110d0c2e4f488ff042a26920dfc63f0ac2158c504418d82aa04c421785470aba27a41c285490c3a188c220856706162b9405b834a801b00340c6413986fe06fa006c00d027103ae11484bd037e0f9407541d7897e2dfc0eb407f832a08b412f807e8717021c27a4139871e04e2144c38b051105860b0845a80af0dac02b40e581ca02ba0ebc37b03ad022e211808a83130eec0c44413808a24aa04bc22f0311021e04b8086880310043d583591211076e0ed8000880f10c4630435b86b626621fcc07307c7126424743df885e10c445b43af84ba27321c5c3d307b6283a1adc3d313250a2650a83df141503961b2864b01ca0a22118c367046108560aa813104290a2625d84dc818f148406342799016157c404423f845a09e43904049847e01241048495075e1362130c26918c9095e12b88ff033223a212bc6050512276c085897684430fcc4d14203886a080c11088028223308c0884215845a10bc13083db017a095c1fc835a826f085409b408b8716022a14bc9270ac224120bdc42d0e4105ae14b856a800f19743328bf70b3e05ac5fb854702aa05b40bd8006876f27c409889ac875723fc1e9890083970eac0e583b6879b116448041b383c206cc43d43bf93ba0f4c4ed43b7923e0eae1e983db123101de21a825107b601da1d1c3db07b20f4c4fe436d88ae1fea196c4550fcd0c863318a268133026403e42d185a2106a16dc2db17c9)) (q (ReplayFast.packedGroup 6 0x264c1ad831680c700f460a808312f100ee02f803d0026018c0228b5117ee18e425f842300761984378403b807a006c21a8981081604e44ba803b02ed018e01e804500be00f4031837907a6026c4c9856112f1026e02f8b5117ee18e403181390176004c01e80770ac2087c47889870ad200ec422407780be004c01e88e912ea05ac01d883e80c7017c5a885ab0176055401e83ef08162604478842112e5017e00d805f002614841288169000601dc1e9806307e101de00d880b0ac21fa2031c1310195017e009803d00361f1c2b082930fa5004e01e801b0026143c03180a515e2111c63384bd098e09442028425008a017c03b80b30902136c26c821306a205f41bc4077807a05840ee845c80bf004c0318447084a101400d80a504a212f4633850f00be01dc059809b0262071c240835109b1018e009803d008a04a45a885a50b7604ac33180b50822025c031811d0bda2a44252808902f60d5c25484b30ac61774488417b99021bc448288ff157623ca031cb510b4a162c00d806306ae12a423c85630965018e54c8b5117ee18e42188063087605ac0e5412b807a01140948b510b4a162c009812b077a07a40b08c69107e158c4214161807a12c2095c03d11d2158c4774129807a0114009801b00be02d404b809b0e4216942dd8129023a17b454884a5011204ac3f78abb0fd104ae00d85630bba1eca094c01300be198c04b801b082202d403b817b0137006c3f085630fa9017e01e801b0f8e158c3e840138256006c0fd803d008a004c1a8835906ae06fc19f830f0656046c59e82f9180d004e00d81fb16a20bec052803d00be10c40098161168a0cfc204837907a60f6c04d808902522e2c2b08a268137006c04d81fa80272fdc31c85a50b16006c17d803d00be07ec206841b02720f4c1ed81bf00260cfc0e4865b13ed004e00d80a5097e004c1908561171504ae00d81fb007a017c2188097031201145a885a70ae2060421c8357067e08f4187832b021a29c415f81ab07922e142158131070a058409584368303006c0fd803d008a2d445fb863900be0624218818102c204740c280890252059c202842b08760cfc1de81ca830b006c0fd8c810de208da0c0c01b03f600f40228b5117ee18e402f8097086205ac20d83db052d05f60f08207051105ee39081310b4a0fc42c5836c8157303c47e409b843a092a041c3d306f1016612e8058807712641bb8083055a00ec180805501360fb4055857e82cb165c2c58bf70c762d44466843a827310bc1ac83d9087504de2138652825705ac0f484f7126904060aa823e80c72a641bc83d3153a0ef4416403d8036018c08087970faa04ac3f7803d0a1e2d6c12883710a4e1e0c0db812f80961fa2080c12b00c600f400d8101128e24c4097825106e20a6441b804b128104be4a3888f16b624c2080c03d0cc604ac031801b025e09441b88299010a309c080813b17ea0de2097c03d0cc604ac031850f045e006c1dd842f025e04dc62285a50b1604e40db848702f6047c0b28a9106a22cdc1a6417b8e8e2d6c1104165823e2a4404487a3049504e61dd8b8b184e0c2c1bc83f106ae04c42544137885e006c45d88b3110a221c1ed835708120a0c0e8809105a210ec40d863b095e17b2031c0630ac6006c09587e10036018c2b1812b0f3e00f412e87c10cc628f4400825105f60dc43d987750f15018e0958563007a006c33180631272225c4aa825d147a094417d837111ce1dcc41e4063807a04ac00d843500c609441b8817680c7087c3318563045e0eec097813904ba02a409b84a11116129403185ed104504e645688f7077a12a209bc21f0ac6097405480590942222c2f28091052904be63384bd09ce0f74294412b852600f601e801b03f603bc16e812b086231142d385d501d60fea095c5610ac609ec1d78344824709ec134876681e70d941a4403d8a4202bc01e801b163a03c61b280ed8a3608ac182403d807a02ba075c25f0315039e1b58060815f006c615403d8036005c01e83d3087202bc06480cb01ce24c44d2821d0496047c21383c281cf158413d834f127502be1ec801b015e039624c836b0c92018411540af803601442b08a3d1185016613d8290807b006c00b822f007a01641a880af00c208ac2ed80f117f2100413087b4815f0d44117801b00c208ac2ed80f1026e100202cc42f015e0a7c02c843b0c722fdc39080e6815f03ac12f80ae807b006c01e835100c2150411584de807b00f4072854101e503ae06480cb06f2102420589bc81cb006c00b803d04b6084c030836b01ca0a7c02c81c70262039e49885611275039621780af0192032c2c1837900d610244d740cb80361f8c2b087d4819322942b088ae815f10bc076818b181a05f42eb405991321584447403d845e006c11587a301e214fc5b28bc5029608d4599401b8196006c02c8563007a03ac25a8097132d00f602c85630196006c01e80e5096a285446b8123038a258443d891f0702271201ec05904f608bc2b1856101960b744e6825d015e00f449381d1042e11dc2f180ef02c60fd2057c0590ac2032c2b1801b145a0b7419f83730a4e14940b88161031a032449340598196006c02c80eb096a039a02cc01b00b212d40574101914a206c45a804b117502be07289dd02e2215c0e283df116e24040b2835e80b3032c0b88161015e) (q (ReplayFast.packedGroup 6 0x5d400f804914562374009801f133a01a45b389ca8093004c0ba80af0092265444f84cf11da25bc03884128093004c0578175024e151c02488791042004c2678831109a20ec12e80bc8093004c0578175000a007c05084cf06e6031c2ed84df09ba012424a84c900b62fc2050c013015e05d406480cb143e233c4df80130a8e02844ac40cb80260f9c267891d11122e0447a40c9802602bc0ba81270a8e133c063890f056626e205ec131017902be00980cb019e032c06480af02ea004c46d801312ca004c517854701422722065c0af01aa004c06540d580260324057855f02ea23740098b5b1395032600980c9002602bc2af81751339033e0ba8a288197157c0ba8a2a819305d44cd40af802605d400f40a580220944290803a813f027c44e84ed1145027e27783b0807705cc138803a80af03d40f2805701fe0b9c5ed405785e60bb201dc013091602bc02b80130076004412880c90e66073404f4057815e004c01d801104a2015c39981cd0149032628a811f08be078c1d4405780ae1452059ca871762035456440af80220dc412840a9819e2c0a052c097013f1e8c1158bb6812f004c2454089874e034406c8a5880ef004c4ea87f5043e253201dc01104a2148401d4069802625b201dc1730075018e14d88de807b004c119403b963a00ec578801104a2018c01e806900d7004c4b2855f12cd01a600980bb00d2157c14084ff139101a6009899d139609ec27f40638026277c4f980131172251405d89a9010a01440f58355041601ac06f403d8026018c46e403b80261fb44098af10abe2052008c173002600ec01e8013007600440448069002600ec008808900ee1f7c009879d0fda0a040d8407783da01da044c0130f9e227c4be8089050211c402f4089802605fc4ce407780260aa2008c0130076004401ec41300d21efa008c03b007a004c008801300ee022404b809b802601a204bc815016a201a044c0130f9e25bc44f848b04e6017a008c07f0022020e00982b880ff004c2e0403d80760114009899b0f9e25bc01e889e80ef004c3f6806912f9011600980690f3a204c55d87de807705cc009803b008a1e740098895043e01dc0098059115501de00985e308f603ac455403b82e6011401d8013147a24da01dc04500ee00ec143826900bd01de022803b02e6004c3df854701421f7a031c55f11b501160b980131172004c3f68013128a02ec03f89a88037004c4f98013003622e201dc1730026018c022803b12ce31a42f68af112a612944728091044a027a031c013008a05cc3df404582e6011202fc21f127a15aa022c0130076011440a805f11b9011601d80450026017c5788c691112231c2f68091094a17742dd85e504d60a4c46d405f8ad62fdc2f18122808b004c01d879d15e2004c3d88013042e02a43ef403d817614ca01dc01302e622e44fa817f13e6006e5ad89a8802f23843cb4013802e006c01e80130ac600ec02f8045043e018c0b48663082202d404b84a10542233421783570876059431d865b0b76208c57885ed1116129413e865880c7005c01e80130ac600ec14988a080bf1e4c0b4879e8077006c00980170ac200f445180ef0a4209442178003187a0c0c13787a1008a00ec4658357087618ec2c585bb0cb6209408e851f0a3609041fb8183002a2234048819a8077006c00b856100261e8401e8045043e228c077852104a210bc0018c3d060600ec21d805f0c7a209424e811d0856059c044816301b900ee00d801301de0d4401d405f802e09fc01e80450036004c2b088a301de1484128842f000630f4181843b0c8615dc27d80c8802f00f4022801b0026226c00b841104a202d445a83850f2e198c0b484a106ae0a841ef82c50876059431c863b0c360f0415f805f15e217b44438885094a0244194405f8036004c3cb8357007a226c05a88b510362fec0478c6709d6036c0a082a51161005e00980ef00361e5c00b835106ae22cc01dc06101d9005e009803d1136025c0778003116a0f4c2178045117a102c00d80af023a005c459843b0f2e18ec2dd81f3030e221a00bc013007a226c077801b168a03c2009c0170026017c137800302d200f40228b510b4a197c0318bf300760d44041856100c201da041c05f00760d5c21c835100c600f40228b510b4e15c400d801700261484128826f000605a41018a11093215141c283a1137a0afc09883c680ef0d5c1a8801b027623f44f18545051629b457b403b8026005c00d805f000605a40318bf3007a01145a88bf70bc616a42e280bb0a4209441bc83d3007601dc2b089c104ea06d203bc0e703bd00ee00d80170026017c2908251007a0114001816900c62fcc1bc83d30076158450883bd1235018e00b801304de1b9c0c781a48077017c5a885a90b8a02ec00d801700261484128800302d230541bc83d307560d744d2401780260a4c009801b0076148400b403b80be00f401d835700ee018c0224077807a103a031c05f00760d6421c8351002600f403b856100c2018a03bc9870a3e126428d80f280c700f403b838e807700f4022803b0776017c01e80630ac2087c378898d040e0224204884506f204dc1ad406380be00ec0318b5117ee18e4009803d181204e4073897480c700f403185610de223c4048898c80c700f44bb83bd11d100ee1dd805f007a011401d80630ac2) (ReplayFast.packedGroup 6 0x319c27580ed03ca01140fd4083803e020c0fd8095037602d40b0822d003e0a64128850502f9025600f80ed03ca07ec04a84eb008b0aac0228160812b007c09c81e501da020c3158a8303c1024600f81e503f6098c00f81e5012a0244076409583da0292048c01f02b202440b0809518ce17c427582ab037502561168095003e2c1c3158b630375025600f81390b260782048c01f0c3e025428180b50b2209bc2a281bb03c202c404882b5019e0a9456640a3818202440954045816a10440dd804504a1028604d80a502ed027e04f80a3014202fc55240c381360292048c09103c2024c07640918122023407a40c1811e0244045404b828204040e281b500960592019c64f006502fe05182d9155d028e04f80a105de0b5c55340a185e60bc416d409f839e0b8417a82df17c5027606f81b5031a05940c082a7038902660ba800c812f107c2ab4095813604dc00f813881172064045883516c20472045c82b023a0a042af883302ea209c3bf88290a4220bc131805e80c7027c031402186f60082041c0970106025c0458097013603aa045c265013607ea043c08b04620f3a03ec0f7013101ee07781e680d304dc2af8128804f11a423784e0801b009c034800d04520dcc19e844509be04345388481003a139c122824303e20252006c06904520dcc00680e906710036034800d018608a41b98027031e041c0a4812100fa0af424b81ae80d301ec002833d00d101ee0028171067a0122038c1c504ce0592013c22902e2009c00f807104de0dcc24b825b088a129403d80df030204040e2818d015e059420c828d032a04c412c84330ba6175c32f85ab0aa205bc296820080f701ac10d80870abe05fc0c5807b0381021e10d80dd031206fc03dc147014101be0b88070804f08a40a3802706e60b041648c1109bd009e1b981470296009c009806f09720b04199820e80df07dc0718af5059e174404e402786e6069c1c4401981b6059c2af80d480270dcc26f400d83ae004c11480a302e20d9c0438073001a03ec024807a8027004c04380a3045201bc1b381d7018202541578019004e0cec081863303f1009e1878147020a0ff41c8802705fe0b2c1a3406f86ce03ec0a2806f03de041408c83fd0af20bdc5bb4095810e0484089806f071603ea03dc07b097e2dfa03dc0c102e2049c0c080bf016e004c2e181b5003e02bc0b88101051a106406f8547018a075418c817b0622308400680fd031a10cc1c287c90b4a16a42c584410b8a05740af807b021202542c0830d04a6127c0e98197042103a6137850680fb01f40b880e9022a04ec0c1419383d2157c0f14183803e079c07780f5030607aa09dc11502e206942af85eb0b2e2fdc09d81e30a42072c3908192827717ac2c585e50b2e2fdc13f813b054606c41fc80030a42077c39081b7054a071a0efc1ab054a077a0d8c55f04fe007c03584fb038104ee23d855f0a8e055400f81b100d604ec0e08097045a01641f481fd04a906c60b881ea834b09fc00f81e903e631fc2c585e5036206940f5c521009106c628981ea834b0a8c00f83f90cd2036c15281b083070a8c1fc866901fe0a94078411582e20a8c00f816b02d218d408a81b5054a059c039801f02d605c408085eb0a6a199c14683e302ca13b40c14115803e05ac0b881010bd614d4333828d022a060e2d78551025212942a1411589d6007c0b58171020217ac2ce853b0b2e2fdc151854d003e05ac0b88101051a037c08a82050bbe04a208ac37302e2021c08a818d00e21f2409280b7047504562f78115076903a603e801f02e203a40f3816b018e07ac00f82a3002604dc0c184b7095606fc132827f001e06243908bf70bc62e6a0c1c37b16361372074c0c702e203a4077c1010abe03ba074c5eb0b2e2fdc1bd83cf016e03a437387c909ba12dc007818d0abe062a03ec07d077605c40c08049003e0374151855f02fe000c0dc818307f2061a0c1c2a5018e060a03ec01f034a060406e855f0a4205fa009c0a3097e0dec03e40058026001200fc013003d08160098510839b004c0e640ad802602b2093c013024d080e0098b3a83f7004c3ef41f38026259a0f5c013145d07a60098a1a83cf004c44041e580261fb20f1c0131431078600987fe83bf004c50f41dd802621320e5c0131371071e00989b2838b004c4d441c1802627220dfc013139506ee00988068373004c46741b7802626fa0dac01313cd06ce0098a228363004c51241ab802628020d2c01311a9066e00988788327004c509418d802627b20c5c013145106260098a2a830f004c45f4185802620820c1c013118d060600988b882ff004c46d417d80261e720bdc0130e5905ae00989f482d3004c4ef4167802627520b2c01313e5058600987ce8283004c4be413b8026266a09cc0130f6104de00989248257004c48741298026240a08fc0131245047600988308203004c42c40ff8026218207ac01310d503ce009884081e3004c43940ef802621fa076c0130f1103ae009881281cf004c40a40e1802620ea06fc0131289037600988dc81b7004c50340d580262812067c0130fe9032e009894c81931e342af878a817b0204070864e815f004c0ba89f4814306540988b4680e3004c02488b9003e27d42a3897d10b20a144f6894500d2240c0e88101135101a6009897d13da133c00d40498026)))) (q (q (ReplayFast.packedGroup 6 0x194109806d019a036405f8027019a00aa013c49915da015c0138c49098500ae0328bab01b203143d180150afa14b429b8b19162e119c19a8c8918150056113821d128d000601580a1018a084c03a80bb00b6000407e802d00aa0e4c0178483026a305c06783ad03ee00542568042805b0314027810e800302ec02d804d00ea00ac0508173005a03b40a2800107a203aa000c495092203141c9802f0682000428e801500ce0684562406783b2089c055402d80b6053c05d8075005602840b980c50426019c6398055005e120c0168c17093631d42338465075a04b40ed811301162b7459a80e90119019e02d8075018a013c08780a080b702ec03a802b0142084c08c83a500b6034c0488aa301ba2a6c2348066812331cc2418c750936305c1d6809081a7034c00c80e315aa31cc56b405b805601d410980a102320e9402d80d30032045c56a405b817602840158075042604641d284dd00b62a8c06e80f91535016e10980a109ba0464036805b0682321c0d380908233084c06c80d71496029c523811781f2137205dc0750426137a03ac36f014100ae01580c5014205cc1268341014100ae0508173018a02ec0158075001201540fa40bb814205cc08b80d1019a03141b7834102322a6c60080bb18ea041401e8227127d046601b8594822f028408c80d906de02fe58a8019017e2c4c08b8b168233028452f836f14ba029c0578a5b14c2045e01b8c75183900460088250822b006c0a041138226089c1118115022e13c42be88e8822f15f448241158446089c2be88fe814303140504113844e0c52082c0c5044e0412088c11101ea029c5444111951600645dc40f9990e03b43198b8c818f119c2408c888133157c04181750abe15f44658957100602ec0b9840309fe26f203ec12b0abe244c20f8645025501ce0538a96803b06e40b9807d118a22d406088d3050200743cd8227103a196c2c580730bca0a4203ec341037101ce13188a8803b05d40dc400581f201f404c800504de146c03983f90a42044400e801f09b2182c01c81bd068e0c8c02b401d89a612542488c33003901ce03e80c7013201f40028c7704de01cc15a4111818e01f2085c131165a13ea03ec083021601c4043807c821701c40b8809904260442038c20300e101f60028213003e05c404c807b144202740f784190226059409481c5036a13b4085865d0b5e15440b484a506f617bc293832b09b21494639807c8217037c09485bf02160d72089c07b144201ac2af810309f6047c0bf85e303a20fd4085c1630215027604e806b0abe040c27d817f0bb2062a088c083003e042e03d810b025205a423080de8217157c0c98a83023d025e27584f109da1f1c04b80a88213206c04788b2820f2f7c0538bee820b250410e87e88207157c0e0403f85a600fa00cc2eb003103fe174801881fb0d5400c40fb85ce006207bc2e5003103d6178801881cf0f5400c40e385be006206ec2d5003102fe17a8018815f0bbc00c40a9815e1fc204bc097017d02960b880a4800f106400340a785c60062039c07309320fe40ad83b9014d022604483a701522a1a059c0d114a1027e059809f1489036e53380d7147d024652483a50122031400c82c31536015c0b9808d07c20e5c088853d15590246062809b014a024206aca6514ce034452740cf8446089c47e405780ae0c2400c40bf803e0142056c38d01ed027e06c80d3159d01de183809f0031014604d8024807b0a9400c4025807a1484012403d807a01162a58044804b05dc00880248033006403b80c500a101de07a816680a3014400cc0190682006407380cf00ee02b405f80d50abe1fe206ac0ad017e00640ac841f0afa03742528558817f02fc13f80cf00ee099406a821f052217942c5865b01b6157c4fd40db96c2006206ac0cf00ee099400c894b0cb6162c2af85e512a2195407140cf8032148420e40cb895a137205ac4a5088902b60ba80198032030406d4019817e0064056827b019e097405a82510196017c0c340b58abe148403b4019803e006405f80b50a4206aa05ac01f01b60a0405a8bf70bc613ec0654077918203544eb80fb00ed03561a080d481f705d406a407780ee1fda07ac1750fc903b61fe843c81d7191408b807881d3042c11c819c8183152c5b08082811b0304433808d1219037606e87e50f521fcc30487b681cf05cc06e407793f201dc06e817301a901de13f8077129e02ec27f80be80ef196c2c585e504fe031405f8265052219542af8077043e238c2be895081c715f447140dd81fe037442f836f0a42214c62c88630abe219206ec3bb083902fe4d081c7114e31440e38173038e02fc0e389331092196c2cb836f17ee15ac4d889b518b2157c4db40bf82ea1f5a05ac721030d018e0cc8c03043100ee0628063062a02d4279803b110606642c585e512d2087c02c89cc816b073405a8341141d02d618a80c5007621d40318a270392162c2f2812280c7073405a899f062a25c449680630a9e02ec27f40b582ea0c4a058c20502d1010e22480430935028e140828b0251025604a814104fe03ca04ac27b050a0402041c083018a030c3808082812303140514083808a039c0b8816b03ce07cc0df827f09f6178c2f285bf0b16003409b860506ba058c0f440458122007c02280a50022104401240458106007c22384250376) (ReplayFast.packedGroup 6 0x94002843317ee178c2d385710b4a162c1408325057e003c1c283cb02621e040038c7e801f1eec27d87da800f169c2b885a5070a001c1cd83c08017006c01b80010022000c1b58783004a1e5c3f48433070a005c2d2858b000e0cb404b80610fdd001e1468153082a162c32f8ba102be0c742a840038092000600d8001000e011c00682b70016007a000c0230002000c02b4001800e00340118021008e14840008515000600bc01d852f04e20062003c36b00062bac003836b0051001e2e68003804600340a28333009e007a000c0010906126c233846b048611ac233814b048d00060018001025a051c1604001800200241ff84a3001d000e09f82c08003148401e8001003616dc26981490026000c0108027001a129401a8031049200b401f80070076262c4cf84531085001e2988039131a001c07e40398abe0102016c001029200f42db80270042004c0018031049200342528035007200840008149007a16dc0138013000600c4124801b09a60034003802d007613c429884ef01fa284201ec001028a149c01e84de80730114064831300720aac13c40458fde1e0c09787d4808325dc18a8453107d00fe3e887d30abe1f1a01ec2c105fa1194290849a806311b46054003870e000a016c041020e02bc07b8bdc80270004018846f00260022000c001005a011400d8b8c805b000452b802985f230140044001804e003402b84d3008a012c00d803f093200a40168001006e006414787e9007a053200cc019009a03ec039404d952603d45e5403f80ae00241ff84650a4e2d0424d4027828e0ccc0a7803f008a015c03b8b8d058e0cbc013403f88ca1682017c02f007e2ac407d8bdc800716b4001404b81da000a024c41d0005011e63a8002808b321c00140258bd2000a010cc590005007e03c800280370d0400140139892000a006c1750005002621e8002800f000c1648c5c800b130c001c007000a028401280030025001e0028521014201bc0124005814200941b9800509ba137c23284a5001200d400f8007001e037c06584ab0252014c0b44007814200941b9800509ba137c2328013008a001c211810d001a1322003c009038a05940c68181026210cc04180a1004a0dcc00284dd002600d400f8419051a0e54252811500361c8409280070b4e15442b884eb0a5a0f141c183b280130284012800d014201140108035003e02840418045008e00240998192808f028401280870025010e00e8b050b1101065f68bd901fe2faa01fc03f005d00ee01d8312806b05c401a403f81ea029c55040398fb61f1403187e2806f1f640118025006e316440140378f3200943dc87e70abe200429082510a8e055c3d58037016e01e201bc155099a1f22011c36f06e60094061837302ed008603580de8027020c2a5800d0046004c05180210139004e0028013088a15042148038804705c400f8021009207140c081b5031a2e040a04013800a004a010c083006e0084011801e804300fc290802102060712010c15902ee00840ac8177001a14840b281290082197433285bf0b3e162405883cf01be02dc1ae404189da001420c828d016a1542010c00d000a14842af811f0082024c0f1832b059a14940104041801a148408f854b0b12162c2f280710a4211dc035403f8a4200fc0da40378a42029400f807f009600dc01fc55f036500de2af8151038100d60b98051014900ce50e809913c500665e48bcd00322a52017cbd9155a00645f5400582ea0012016c3b900ba0f42015c26304da213a014c11117762ef407d8a8c804705c4028401f8052007c011808b099e01ea014c1dd004a026c04a80f30202097404180ef0a42066c070805f0309008e0ee808301de14840c281010336008c51e80f2804706140cd81310866008c0128005000603c439085a70ae200a41b585da80530e1407383c480470404112809b01e6016407785e317ee14840cd87210309005628485f6801301a408f4001804603143d18029014205cc00082130682055c12686450bd20054042802b020a002412883d7074900a605083690001008e050800106d2008c109802b0c890026014800901ae03641a880011496051c0a580db020a0e6c5268333066a315a014c0a10bd20002004c0a1000217a4050834101a20d4405081730052002401780bd005a0412017c3510052002406b8ad102922adc082839907362b341ce8ad2805b2c3c0a48ae307320e6c585839d162100260508173000203141098023013e29f40048c47010200dc01984c1027900a60148227043a005413389308057192417e83248053000405082130d31009e16680ac804700bc0508001006a0054050810f005e028400080350426009c0688bab008614e40448271045e052c06a814700560ee417c802d153605e402380230b1e0e6401480410be600fc05c8463003a031c5564023805e028400080351756084c0138147029609c4015802301a9010e0688213004e01dc1dc81ac806b084c24c81ff0426034419b806d0c4a185a017c213005e02840b9804d011200d431783b900ed00d6013821317560004050806d018a124c02181a3006a298c2968014809b084c0508173004e01b406281a90386295453084850087067c1a08008805f009c52e821300da137c24c8bab09ba029c0a18a5a805b29540688a7e805702cc53440278142)) (q (ReplayFast.packedGroup 4 0xd400580091106003c50e40098002001c001802506d6008401a800910ee2aec42840098016001c001836b00121014012802100360004002800d12ba2aec49d400d8866311400a85a50b16196c019807c801700040038003004a0dac01089f713d62aec4d64007803600040028035001a0044005885b064e001c2c4400b8002000c01280350016215455d8846801700042198155000600940028013011e002c02189408027000c012801b0002276c55d89a28023157c1408001001a001401a8011107a00ac02f4011850200040068433003600140078955188a2fdc2f185011375003e0008005011e105c2cb8bf70e4215ac49c400d80060dac010801b0002001401a800d089e157c41188c9112e023c20b821f0b1617945c48290801b00040018025003a0e141b58009080a0ffc00d8005006a031408488bb103622cc2c484ed07ae166c0c88615073e046c18f8ad8801716242cd86150b2e10642a3838509da0f5c221831b0321001e45d8001000a165c5fb856b128d0006000800d04a1001600680c100020044002878d015209fc3d084330f86042c3f14005800a002c00d8007086605b405b801e800f00dc000801100060dac3be87910266157c3c780610f3d0016005828117ee178c002879109f61e52002c00b003600dc00080110006) (q (ReplayFast.packedGroup 1 0x394001400780060004002803506d6006c01080070012237c4128899119622f413f821f011e105c2c585e5052209944574009800e000c1b580210036) (ReplayFast.packedGroup 0 0x1c0008005018a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20058 : (runProg 6 (evenMask 217) (s20058,get4 s20058 0) p20058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h103 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u123 := (R (R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127) u128 128)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u77 := (R u95 (R u93 Z1491 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u93 Z1583 93) 95) 127)
  have u91 := (R u127 (R u95 (R u93 Z1592 93) 95) 127)
  have u87 := (R u127 (R u95 (R u93 Z1594 93) 95) 127)
  have u79 := (R u127 (R u95 (R u93 Z1595 93) 95) 127)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s20058 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1154,Z5774,Z1154,Z1154⟩,(R u109 Z2322 109),Z3651⟩,⟨⟨(R u65 Z221 65),Z5185,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1504 29),(R Z6811 u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u123 (R u113 Z2603 113) 123),Z4030⟩,⟨⟨(R u65 Z441 65),(R Z5458 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1865 u108 108),Z7101,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2984,Z4452⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5606 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u120 Z2076 120),(R Z7532 u108 108),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3372,(R Z4756 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5068 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1212 20),Z5841,(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u109 Z2359 109),Z3722⟩,⟨⟨Z287,(R Z5244 u79 79),Z287,Z287⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6845,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2713 113),Z4170⟩,⟨⟨(R u76 Z499 76),Z5497,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1940,Z7203,Z1940,Z1940⟩,(R u127 (R u123 Z3031 123) 127),(R Z4516 u96 96)⟩,⟨⟨(R u20 Z990 20),(R (R Z5653 u91 91) u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2158,Z7582,Z2158,Z2158⟩,Z3458,(R Z4782 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5122,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1354 u89 89) u94 94),Z6717,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,(R u49 Z2493 49),Z3763⟩,⟨⟨(R u103 Z333 103),(R Z5274 u79 79),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1787 u39 39),Z6959,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2777,(R Z4247 u79 79)⟩,⟨⟨(R u76 Z593 76),(R (R Z5535 u87 87) u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1974,Z7312,Z1974,Z1974⟩,(R u123 Z3087 123),Z4563⟩,⟨⟨(R u20 Z1006 20),(R Z5691 u91 91),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z2210 u59 59),Z7662,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3538,(R Z4823 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5152,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1417,Z6742,Z1417,Z1417⟩,(R u49 Z2528 49),Z3875⟩,⟨⟨Z380,(R (R Z5420 u87 87) u96 96),Z380,Z380⟩,⟨Z1828,Z7039,Z1828,Z1828⟩,(R (R u120 Z2892 120) u128 128),(R Z4399 u87 87)⟩,⟨⟨Z696,(R Z5574 u87 87),Z696,Z696⟩,⟨(R u103 Z2057 103),Z7503,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u64 Z3280 64),Z4667⟩,⟨⟨Z1117,(R Z5722 u96 96),Z1117,Z1117⟩,⟨Z2256,(R Z7769 u108 108),Z2256,Z2256⟩,Z3613,(R Z4846 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,Z5786,Z1167,Z1167⟩,(R u45 Z2331 45),Z3672⟩,⟨⟨Z247,(R Z5217 u79 79),Z247,Z247⟩,⟨(R u29 Z1508 29),Z6819,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u123 (R u113 Z2616 113) 123),Z4042⟩,⟨⟨Z477,Z5464,Z477,Z477⟩,⟨(R Z1870 u108 108),Z7112,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2988,(R (R Z4471 u91 91) u96 96)⟩,⟨⟨Z929,Z5620,Z929,Z929⟩,⟨(R u109 Z2115 109),(R Z7542 u119 119),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3395,Z4763⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5090 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u120 Z1243 120),Z5854,(R u120 Z1243 120),(R u120 Z1243 120)⟩,(R u109 Z2363 109),Z3729⟩,⟨⟨Z293,(R (R Z5251 u79 79) u91 91),Z293,Z293⟩,⟨Z1735,(R Z6856 u108 108),Z1735,Z1735⟩,(R u120 Z2762 120),Z4183⟩,⟨⟨Z504,(R (R Z5510 u87 87) u96 96),Z504,Z504⟩,⟨Z1948,Z7207,Z1948,Z1948⟩,(R u123 (R Z3049 u91 91) 123),(R Z4527 u96 96)⟩,⟨⟨(R u20 Z994 20),(R (R Z5658 u91 91) u96 96),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z2179,(R Z7612 u108 108),Z2179,Z2179⟩,Z3464,Z4803⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5128 u91 91),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1359 u94 94),Z6723,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u113 Z2508 113),Z3820⟩,⟨⟨Z356,(R Z5282 u79 79),Z356,Z356⟩,⟨(R u103 Z1796 103),Z6971,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2785,(R Z4326 u96 96)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5540 u87 87) u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R u103 Z2025 103) u111 111),Z7321,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u45 (R u29 Z3124 29) 45),Z4579⟩,⟨⟨(R u20 Z1010 20),(R Z5699 u91 91),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R Z2214 u59 59),Z7689,(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3563,Z4829⟩⟩,⟨⟨⟨(R u20 Z153 20),Z5159,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u20 Z1424 20),Z6771,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u113 Z2551 113),Z3881⟩,⟨⟨(R u80 Z387 80),(R Z5432 u96 96),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1832,Z7082,Z1832,Z1832⟩,(R u123 (R u113 Z2933 113) 123),(R Z4410 u87 87)⟩,⟨⟨(R (R Z745 u16 16) u31 31),(R Z5584 u87 87),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨(R u103 Z2061 103),Z7509,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3319,Z4683⟩,⟨⟨Z1121,(R Z5735 u96 96),Z1121,Z1121⟩,⟨(R Z2268 u12 12),(R (R Z7799 u108 108) u119 119),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3618,(R Z4852 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4892,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1174 u31 31),Z5800,(R Z1174 u31 31),(R Z1174 u31 31)⟩,(R u45 Z2335 45),Z3707⟩,⟨⟨Z263,(R (R Z5228 u79 79) u87 87),Z263,Z263⟩,⟨(R (R Z1627 u16 16) u31 31),Z6826,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,(R u120 Z2659 120),(R Z4143 u91 91)⟩,⟨⟨(R Z483 u12 12),Z5478,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u109 Z1905 109),Z7125,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2993,(R Z4494 u91 91)⟩,⟨⟨(R Z933 u84 84),Z5635,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z2128 109),Z7568,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3422,(R (R Z4770 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5097,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1316,Z6357,Z1316,Z1316⟩,(R u45 Z2386 45),Z3737⟩,⟨⟨Z297,(R (R Z5258 u79 79) u96 96),Z297,Z297⟩,⟨Z1753,(R Z6866 u108 108),Z1753,Z1753⟩,Z2769,(R Z4219 u79 79)⟩,⟨⟨Z531,(R (R (R Z5521 u87 87) u91 91) u96 96),Z531,Z531⟩,⟨Z1957,Z7227,Z1957,Z1957⟩,Z3066,(R Z4535 u96 96)⟩,⟨⟨(R u20 Z998 20),(R Z5666 u91 91),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z2184 u108 108),Z7635,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3506,Z4808⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5136 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1374,Z6732,Z1374,Z1374⟩,(R u113 Z2514 113),Z3830⟩,⟨⟨Z363,(R Z5295 u79 79),Z363,Z363⟩,⟨Z1815,(R Z6985 u108 108),Z1815,Z1815⟩,(R u120 Z2878 120),Z4343⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5549 u87 87),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z2030,Z7491,Z2030,Z2030⟩,Z3183,Z4602⟩,⟨⟨(R u29 Z1044 29),(R Z5710 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2237 u108 108) u111 111),Z7709,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3572,Z4835⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5172,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R (R Z1461 u84 84) u91 91) u96 96),Z6798,(R (R (R Z1461 u84 84) u91 91) u96 96),(R (R (R Z1461 u84 84) u91 91) u96 96)⟩,(R u113 Z2555 113),(R Z3994 u87 87)⟩,⟨⟨(R u80 Z393 80),Z5441,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1836,Z7086,Z1836,Z1836⟩,Z2962,(R Z4422 u91 91)⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z5595 u91 91),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u103 Z2065 103),(R Z7515 u108 108),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3333,Z4699⟩,⟨⟨Z1140,(R Z5741 u96 96),Z1140,Z1140⟩,(R u45 Z2302 45),Z3633,(R Z4857 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5058 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1204,Z5808,Z1204,Z1204⟩,(R u45 Z2339 45),Z3715⟩,⟨⟨Z277,(R (R Z5233 u79 79) u87 87),Z277,Z277⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6833,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u120 Z2671 120),Z4154⟩,⟨⟨Z495,Z5491,Z495,Z495⟩,⟨Z1924,Z7149,Z1924,Z1924⟩,Z2998,(R Z4506 u91 91)⟩,⟨⟨Z962,Z5641,Z962,Z962⟩,⟨Z2151,Z7575,Z2151,Z2151⟩,Z3452,(R Z4775 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5109 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1329,(R Z6541 u108 108),Z1329,Z1329⟩,(R u64 Z2452 64),Z3758⟩,⟨⟨Z302,(R (R Z5263 u79 79) u96 96),Z302,Z302⟩,⟨Z1761,Z6946,Z1761,Z1761⟩,(R u120 Z2773 120),(R Z4235 u79 79)⟩,⟨⟨(R u76 Z542 76),(R (R Z5529 u87 87) u91 91),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1969,Z7308,Z1969,Z1969⟩,(R u64 Z3071 64),(R Z4546 u96 96)⟩,⟨⟨(R u20 Z1002 20),(R Z5675 u91 91),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z2188 u108 108),Z7644,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3527,(R Z4817 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5143 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1385 u31 31) u59 59),Z6737,(R (R Z1385 u31 31) u59 59),(R (R Z1385 u31 31) u59 59)⟩,(R u113 Z2521 113),Z3866⟩,⟨⟨Z372,(R Z5301 u79 79),Z372,Z372⟩,⟨Z1824,(R Z7009 u108 108),Z1824,Z1824⟩,(R (R u120 (R Z2887 u119 119) 120) u128 128),Z4358⟩,⟨⟨Z671,(R Z5567 u87 87),Z671,Z671⟩,⟨Z2048,Z7495,Z2048,Z2048⟩,(R (R (R Z3208 u94 94) u125 125) u128 128),Z4651⟩,⟨⟨Z1107,(R Z5715 u96 96),Z1107,Z1107⟩,⟨Z2247,Z7745,Z2247,Z2247⟩,Z3589,(R Z4840 u91 91)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5178,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u29 Z1483 29) u31 31),Z6806,(R (R u29 Z1483 29) u31 31),(R (R u29 Z1483 29) u31 31)⟩,(R u49 Z2576 49),(R Z4007 u96 96)⟩,⟨⟨(R u80 Z399 80),(R Z5452 u91 91),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1847,Z7095,Z1847,Z1847⟩,Z2976,Z4443⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5601 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2069,Z7523,Z2069,Z2069⟩,Z3351,Z4722⟩,⟨⟨(R (R Z1145 u85 85) u94 94),Z5758,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,(R u45 Z2307 45),Z3644,Z4866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1155,Z5777,Z1155,Z1155⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3656⟩,⟨⟨(R u65 Z227 65),Z5190,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1505 29),Z6812,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2604 113),Z4031⟩,⟨⟨(R u65 Z447 65),(R Z5459 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1866 u108 108),Z7107,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2985,Z4462⟩,⟨⟨Z883,Z5612,Z883,Z883⟩,⟨Z2083,(R Z7539 u108 108),Z2083,Z2083⟩,Z3392,(R Z4757 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5070 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1213 20),Z5844,(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R u109 Z2360 109),Z3724⟩,⟨⟨Z289,(R Z5245 u79 79),Z289,Z289⟩,⟨Z1712,Z6848,Z1712,Z1712⟩,(R (R (R Z2731 u85 85) u119 119) u125 125),Z4171⟩,⟨⟨(R u76 Z500 76),Z5500,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1943,Z7204,Z1943,Z1943⟩,(R u123 Z3033 123),(R Z4518 u96 96)⟩,⟨⟨(R u20 Z991 20),(R (R Z5654 u91 91) u96 96),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z2161,Z7583,Z2161,Z2161⟩,Z3460,(R Z4799 u87 87)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5124,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1355 u89 89) u94 94),Z6719,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,(R u49 Z2505 49),Z3764⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z5275 u79 79),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨(R Z1788 u39 39),Z6960,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2778,(R Z4314 u87 87)⟩,⟨⟨(R u76 Z594 76),(R (R Z5536 u87 87) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1976,(R Z7313 u108 108),Z1976,Z1976⟩,Z3093,Z4567⟩,⟨⟨(R u20 Z1007 20),(R Z5693 u91 91),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z2211,(R (R Z7669 u108 108) u119 119),Z2211,Z2211⟩,Z3539,(R Z4824 u87 87)⟩⟩,⟨⟨⟨Z139,Z5154,Z139,Z139⟩,⟨(R u20 Z1418 20),Z6745,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u49 Z2530 49),Z3877⟩,⟨⟨(R u80 Z381 80),(R Z5421 u87 87),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1829,Z7042,Z1829,Z1829⟩,Z2893,(R Z4402 u87 87)⟩,⟨⟨(R u80 Z708 80),(R Z5575 u87 87),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u103 Z2058 103),Z7504,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u64 Z3283 64),Z4674⟩,⟨⟨Z1118,(R Z5723 u96 96),Z1118,Z1118⟩,⟨Z2259,Z7770,Z2259,Z2259⟩,Z3614,(R Z4847 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4887,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1169 u31 31),Z5796,(R Z1169 u31 31),(R Z1169 u31 31)⟩,(R u45 Z2332 45),Z3675⟩,⟨⟨Z249,(R Z5219 u79 79),Z249,Z249⟩,⟨(R u29 Z1509 29),Z6821,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2617 113),Z4043⟩,⟨⟨Z478,Z5468,Z478,Z478⟩,⟨Z1871,Z7118,Z1871,Z1871⟩,Z2989,(R Z4479 u91 91)⟩,⟨⟨(R Z930 u84 84),Z5622,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 Z2116 109),Z7543,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3397,Z4765⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5091 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),Z5855,(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,(R u109 Z2364 109),Z3732⟩,⟨⟨Z294,(R (R Z5253 u79 79) u91 91),Z294,Z294⟩,⟨Z1736,Z6857,Z1736,Z1736⟩,(R u120 Z2763 120),(R Z4203 u79 79)⟩,⟨⟨Z512,(R Z5516 u87 87),Z512,Z512⟩,⟨Z1949,(R Z7208 u108 108),Z1949,Z1949⟩,Z3052,(R Z4531 u96 96)⟩,⟨⟨(R u20 Z995 20),(R (R Z5660 u91 91) u96 96),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2180,(R (R Z7614 u108 108) u119 119),Z2180,Z2180⟩,Z3465,Z4804⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5132 u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1362,(R Z6724 u108 108),Z1362,Z1362⟩,(R u113 Z2510 113),Z3821⟩,⟨⟨Z357,(R Z5283 u79 79),Z357,Z357⟩,⟨(R u103 Z1797 103),Z6974,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R (R (R Z2808 u39 39) u56 56) u63 63),(R Z4327 u96 96)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5542 u87 87),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R (R (R u103 Z2027 103) u111 111) u119 119),(R Z7336 u108 108),(R (R (R u103 Z2027 103) u111 111) u119 119),(R (R (R u103 Z2027 103) u111 111) u119 119)⟩,Z3158,Z4583⟩,⟨⟨(R u20 Z1012 20),(R Z5700 u91 91),(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨(R Z2215 u59 59),(R Z7690 u108 108),(R Z2215 u59 59),(R Z2215 u59 59)⟩,Z3564,Z4831⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5160,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1426,Z6793,Z1426,Z1426⟩,(R u113 Z2552 113),Z3891⟩,⟨⟨(R u80 Z388 80),Z5434,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1833,Z7083,Z1833,Z1833⟩,Z2946,(R Z4411 u87 87)⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z5587 u91 91) u96 96),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u120 (R u103 Z2062 103) 120),Z7512,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,Z3320,Z4686⟩,⟨⟨Z1133,(R Z5736 u96 96),Z1133,Z1133⟩,⟨(R u45 Z2297 45),(R Z7800 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3619,(R Z4853 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4895,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1201,Z5802,Z1201,Z1201⟩,(R u45 Z2336 45),Z3708⟩,⟨⟨Z267,(R (R Z5229 u79 79) u87 87),Z267,Z267⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6829,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u120 Z2660 120),(R Z4146 u96 96)⟩,⟨⟨(R u76 Z488 76),Z5479,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u109 Z1906 109),Z7129,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2994,(R Z4495 u91 91)⟩,⟨⟨Z934,Z5636,Z934,Z934⟩,⟨Z2133,Z7570,Z2133,Z2133⟩,Z3427,(R Z4771 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5099,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1323,Z6359,Z1323,Z1323⟩,(R u45 Z2395 45),Z3738⟩,⟨⟨Z298,(R (R Z5259 u79 79) u96 96),Z298,Z298⟩,⟨Z1756,Z6889,Z1756,Z1756⟩,Z2770,(R Z4227 u79 79)⟩,⟨⟨(R Z533 u12 12),(R (R Z5522 u87 87) u91 91),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1962,(R Z7231 u108 108),Z1962,Z1962⟩,Z3067,(R Z4536 u96 96)⟩,⟨⟨(R u20 Z999 20),(R Z5667 u91 91),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z2185 u108 108),(R Z7636 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3508,Z4810⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5138 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1381 u31 31),Z6734,(R Z1381 u31 31),(R Z1381 u31 31)⟩,(R u113 Z2515 113),Z3837⟩,⟨⟨Z365,(R Z5296 u79 79),Z365,Z365⟩,⟨Z1818,Z6989,Z1818,Z1818⟩,(R u120 Z2879 120),Z4347⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5554 u87 87),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z2041,Z7492,Z2041,Z2041⟩,(R (R Z3205 u125 125) u128 128),Z4603⟩,⟨⟨(R u29 Z1057 29),(R Z5711 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2243,Z7738,Z2243,Z2243⟩,Z3574,Z4836⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5173,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u29 Z1469 29),(R Z6799 u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2556 113),Z3998⟩,⟨⟨(R u80 Z394 80),(R (R Z5443 u91 91) u96 96),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1837,Z7087,Z1837,Z1837⟩,Z2965,(R Z4423 u91 91)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z5596 u91 91),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u120 (R u103 Z2066 103) 120),Z7516,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,Z3335,Z4700⟩,⟨⟨(R (R Z1142 u85 85) u94 94),(R Z5744 u96 96),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,(R u45 Z2303 45),Z3637,Z4859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5062 u79 79) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1206 20),Z5809,(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u109 Z2356 109),Z3716⟩,⟨⟨Z282,(R (R Z5236 u79 79) u96 96),Z282,Z282⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6840,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2678 u84 84),Z4155⟩,⟨⟨(R u76 Z496 76),Z5492,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1930,(R (R Z7154 u108 108) u119 119),Z1930,Z1930⟩,(R u127 (R u123 Z3026 123) 127),(R Z4507 u91 91)⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),Z5644,(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨Z2152,Z7578,Z2152,Z2152⟩,Z3454,(R Z4777 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5110 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1330,(R Z6543 u108 108),Z1330,Z1330⟩,(R Z2457 u16 16),Z3759⟩,⟨⟨Z308,(R (R Z5265 u79 79) u96 96),Z308,Z308⟩,⟨Z1762,Z6947,Z1762,Z1762⟩,(R u120 Z2774 120),(R Z4236 u79 79)⟩,⟨⟨(R u76 Z547 76),(R (R Z5530 u87 87) u91 91),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1971,Z7309,Z1971,Z1971⟩,Z3072,(R Z4547 u96 96)⟩,⟨⟨(R u20 Z1003 20),(R Z5677 u91 91),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2189,(R Z7645 u108 108),Z2189,Z2189⟩,Z3528,(R Z4819 u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5145 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1413,Z6738,Z1413,Z1413⟩,Z2522,Z3868⟩,⟨⟨(R Z374 u16 16),(R Z5304 u79 79),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1825,Z7011,Z1825,Z1825⟩,(R (R u120 (R Z2888 u119 119) 120) u128 128),Z4359⟩,⟨⟨(R Z692 u16 16),(R Z5569 u87 87),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z2051 u39 39) u56 56),Z7498,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R (R Z3209 u94 94) u125 125),Z4655⟩,⟨⟨Z1108,(R Z5718 u96 96),Z1108,Z1108⟩,⟨Z2248,(R Z7748 u108 108),Z2248,Z2248⟩,Z3591,(R Z4842 u91 91)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5180,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1501 29),Z6807,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2587 49),Z4015⟩,⟨⟨Z402,(R Z5454 u96 96),Z402,Z402⟩,⟨Z1848,Z7096,Z1848,Z1848⟩,Z2978,Z4447⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5602 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u120 Z2072 120),(R Z7524 u108 108),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3352,Z4723⟩,⟨⟨(R (R Z1146 u85 85) u94 94),Z5759,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,(R u45 Z2312 45),Z3645,Z4869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4883,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1158,Z5780,Z1158,Z1158⟩,Z2329,Z3661⟩,⟨⟨(R u65 Z233 65),(R (R Z5208 u79 79) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1506 29),Z6815,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2605 113),Z4038⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R Z5461 u96 96),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R Z1868 u108 108),Z7110,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2986,Z4463⟩,⟨⟨(R u20 Z894 20),Z5614,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u45 Z2084 45),Z7540,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3393,Z4761⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5071 u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1215,Z5845,Z1215,Z1215⟩,(R u109 Z2361 109),Z3725⟩,⟨⟨Z290,(R (R (R Z5247 u79 79) u91 91) u96 96),Z290,Z290⟩,⟨Z1723,(R Z6849 u108 108),Z1723,Z1723⟩,Z2734,Z4179⟩,⟨⟨(R u76 Z501 76),Z5501,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1946,Z7205,Z1946,Z1946⟩,(R u127 (R u123 Z3037 123) 127),(R Z4519 u96 96)⟩,⟨⟨(R u20 Z992 20),(R (R Z5656 u91 91) u96 96),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2170,Z7585,Z2170,Z2170⟩,Z3462,Z4800⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5125,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1356 u89 89) u94 94),Z6720,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,(R u113 Z2506 113),Z3767⟩,⟨⟨Z353,(R Z5278 u79 79),Z353,Z353⟩,⟨Z1789,Z6963,Z1789,Z1789⟩,Z2779,Z4318⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5537 u87 87) u96 96),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u103 Z2016 103),Z7314,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R Z3104 u108 108) u128 128),Z4571⟩,⟨⟨(R u20 Z1008 20),(R Z5695 u91 91),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z2212 u59 59),(R Z7670 u108 108),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3540,(R Z4826 u91 91)⟩⟩,⟨⟨⟨Z141,Z5155,Z141,Z141⟩,⟨Z1420,Z6752,Z1420,Z1420⟩,(R u113 Z2549 113),Z3878⟩,⟨⟨Z382,(R Z5426 u87 87),Z382,Z382⟩,⟨Z1830,Z7054,Z1830,Z1830⟩,(R Z2916 u59 59),(R Z4403 u87 87)⟩,⟨⟨(R u80 Z710 80),(R Z5578 u87 87),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z7505 u108 108),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,(R u64 (R (R Z3285 u56 56) u63 63) 64),Z4675⟩,⟨⟨Z1119,(R Z5732 u96 96),Z1119,Z1119⟩,⟨(R Z2266 u12 12),(R Z7776 u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3615,(R Z4849 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4889,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1170 u31 31),Z5797,(R Z1170 u31 31),(R Z1170 u31 31)⟩,(R u45 Z2333 45),Z3691⟩,⟨⟨Z261,(R Z5220 u79 79),Z261,Z261⟩,⟨(R u29 Z1510 29),(R Z6822 u108 108),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u20 Z2644 20),(R Z4123 u79 79)⟩,⟨⟨(R Z480 u12 12),Z5474,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1894 u39 39),Z7120,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2990,(R Z4487 u91 91)⟩,⟨⟨(R Z931 u84 84),Z5623,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z2121 109),(R Z7546 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3413,Z4766⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5095,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1255 29),Z5860,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2365 109),Z3733⟩,⟨⟨Z295,(R (R Z5255 u79 79) u91 91),Z295,Z295⟩,⟨Z1749,Z6860,Z1749,Z1749⟩,(R u120 Z2764 120),(R (R Z4210 u79 79) u96 96)⟩,⟨⟨Z524,(R Z5518 u87 87),Z524,Z524⟩,⟨Z1950,Z7209,Z1950,Z1950⟩,(R u64 Z3064 64),(R Z4533 u96 96)⟩,⟨⟨(R u20 Z996 20),(R (R Z5661 u91 91) u96 96),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z2182,(R Z7615 u108 108),Z2182,Z2182⟩,Z3467,Z4806⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5133 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1363,Z6728,Z1363,Z1363⟩,(R u113 Z2511 113),Z3823⟩,⟨⟨Z359,(R Z5292 u79 79),Z359,Z359⟩,⟨(R u103 Z1808 103),Z6982,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R Z2809 u56 56) u63 63),Z4334⟩,⟨⟨(R u76 Z605 76),(R Z5546 u87 87),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R (R u103 Z2028 103) u111 111) u119 119),Z7489,(R (R (R u103 Z2028 103) u111 111) u119 119),(R (R (R u103 Z2028 103) u111 111) u119 119)⟩,(R u64 Z3169 64),Z4595⟩,⟨⟨(R u20 Z1014 20),(R Z5705 u91 91),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u123 Z2229 123),(R Z7705 u108 108),(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3566,Z4832⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5162,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z1431 20),Z6794,(R u20 Z1431 20),(R u20 Z1431 20)⟩,(R u113 Z2553 113),(R Z3983 u79 79)⟩,⟨⟨Z391,Z5438,Z391,Z391⟩,⟨Z1834,Z7084,Z1834,Z1834⟩,Z2958,(R Z4414 u87 87)⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z5591 u91 91),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u103 Z2063 103),Z7513,(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3323,Z4687⟩,⟨⟨Z1134,(R Z5738 u96 96),Z1134,Z1134⟩,⟨(R u45 Z2299 45),Z7805,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3620,(R Z4854 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4896,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1202 20),Z5804,(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u45 Z2337 45),Z3710⟩,⟨⟨Z270,(R (R Z5230 u79 79) u87 87),Z270,Z270⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6831,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u120 Z2665 120),(R Z4147 u96 96)⟩,⟨⟨(R u76 Z489 76),Z5488,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7145 u108 108),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2995,(R Z4496 u91 91)⟩,⟨⟨(R u20 Z941 20),Z5638,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z2136,(R Z7571 u108 108),Z2136,Z2136⟩,Z3430,(R (R Z4772 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5100,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1327,Z6533,Z1327,Z1327⟩,Z2435,Z3741⟩,⟨⟨Z299,(R (R Z5261 u79 79) u96 96),Z299,Z299⟩,⟨Z1759,Z6893,Z1759,Z1759⟩,(R u120 Z2771 120),(R Z4231 u79 79)⟩,⟨⟨(R Z534 u12 12),(R (R Z5525 u87 87) u91 91),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1967,Z7269,Z1967,Z1967⟩,Z3068,(R Z4542 u96 96)⟩,⟨⟨(R u20 Z1000 20),(R Z5669 u91 91),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z2186 u108 108),Z7637,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3510,(R (R Z4815 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5141 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1382 u31 31) u59 59),Z6735,(R (R Z1382 u31 31) u59 59),(R (R Z1382 u31 31) u59 59)⟩,(R u113 Z2517 113),Z3854⟩,⟨⟨Z366,(R Z5298 u79 79),Z366,Z366⟩,⟨Z1820,Z6993,Z1820,Z1820⟩,(R u120 Z2882 120),Z4350⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5556 u87 87),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z2043,Z7493,Z2043,Z2043⟩,(R (R (R Z3206 u94 94) u125 125) u128 128),Z4611⟩,⟨⟨Z1095,(R Z5712 u96 96),Z1095,Z1095⟩,⟨Z2244,(R Z7741 u108 108),Z2244,Z2244⟩,Z3575,(R (R Z4838 u91 91) u96 96)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5175,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u29 Z1470 29),Z6800,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2557 113),(R Z4002 u91 91)⟩,⟨⟨(R u80 Z396 80),(R Z5449 u91 91),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1838,(R Z7088 u108 108),Z1838,Z1838⟩,Z2973,(R Z4426 u96 96)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z5598 u96 96),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z2067,Z7517,Z2067,Z2067⟩,Z3337,Z4702⟩,⟨⟨(R (R Z1143 u85 85) u94 94),(R Z5745 u96 96),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,(R u45 Z2304 45),Z3639,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5066 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1207 20),Z5814,(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R u109 Z2357 109),Z3718⟩,⟨⟨Z285,(R Z5240 u79 79),Z285,Z285⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6841 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2682 49),Z4163⟩,⟨⟨(R u76 Z497 76),Z5494,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1934,Z7174,Z1934,Z1934⟩,(R u123 Z3028 123),(R Z4514 u96 96)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z5645,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2156,Z7579,Z2156,Z2156⟩,Z3455,(R Z4779 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5112 u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1348,Z6713,Z1348,Z1348⟩,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3761⟩,⟨⟨Z314,(R (R Z5266 u79 79) u96 96),Z314,Z314⟩,⟨Z1763,Z6948,Z1763,Z1763⟩,(R u120 Z2775 120),(R Z4243 u79 79)⟩,⟨⟨(R (R Z564 u79 79) u91 91),(R (R Z5532 u87 87) u96 96),(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,⟨Z1972,Z7310,Z1972,Z1972⟩,(R u123 Z3080 123),Z4555⟩,⟨⟨(R u20 Z1004 20),(R Z5678 u91 91),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z2193,(R Z7660 u108 108),Z2193,Z2193⟩,Z3531,(R Z4820 u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5146 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1414,Z6740,Z1414,Z1414⟩,(R u49 Z2525 49),Z3873⟩,⟨⟨(R Z377 u16 16),(R Z5305 u79 79),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1826,Z7013,Z1826,Z1826⟩,(R (R u120 (R Z2890 u119 119) 120) u128 128),(R (R Z4378 u87 87) u96 96)⟩,⟨⟨(R Z694 u16 16),(R Z5570 u87 87),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z2054 u39 39) u56 56),Z7501,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,(R u64 Z3276 64),Z4662⟩,⟨⟨Z1114,(R Z5719 u96 96),Z1114,Z1114⟩,⟨Z2253,(R Z7751 u108 108),Z2253,Z2253⟩,Z3593,(R Z4843 u91 91)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5181,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1502 29),Z6808,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2588 49),Z4023⟩,⟨⟨Z406,(R Z5455 u96 96),Z406,Z406⟩,⟨Z1854,Z7099,Z1854,Z1854⟩,Z2979,Z4450⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5603 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u120 Z2073 120),Z7525,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3359,(R Z4751 u79 79)⟩,⟨⟨Z1149,Z5771,Z1149,Z1149⟩,(R u109 Z2314 109),Z3647,Z4870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1161,Z5781,Z1161,Z1161⟩,(R u45 Z2330 45),Z3671⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R (R Z5211 u79 79) u96 96),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u29 Z1507 29),Z6818,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u123 (R u113 Z2615 113) 123),Z4039⟩,⟨⟨Z459,(R Z5462 u96 96),Z459,Z459⟩,⟨(R Z1869 u108 108),(R Z7111 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2987,(R (R Z4470 u91 91) u96 96)⟩,⟨⟨Z927,Z5615,Z927,Z927⟩,⟨(R u109 Z2110 109),Z7541,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3394,Z4762⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5088 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1218 20),Z5850,(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R u109 Z2362 109),Z3726⟩,⟨⟨Z291,(R (R Z5248 u79 79) u91 91),Z291,Z291⟩,⟨Z1734,Z6850,Z1734,Z1734⟩,Z2754,Z4182⟩,⟨⟨Z503,Z5506,Z503,Z503⟩,⟨Z1947,Z7206,Z1947,Z1947⟩,(R u127 (R u123 Z3042 123) 127),(R Z4526 u96 96)⟩,⟨⟨(R u20 Z993 20),(R (R Z5657 u91 91) u96 96),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2171,Z7609,Z2171,Z2171⟩,Z3463,(R Z4802 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5127 u91 91) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1358 u89 89) u94 94),Z6721,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,(R u113 Z2507 113),Z3769⟩,⟨⟨Z354,(R Z5280 u79 79),Z354,Z354⟩,⟨(R Z1791 u39 39),Z6968,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2780,(R Z4322 u91 91)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5539 u87 87) u96 96),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R (R (R u103 Z2024 103) u111 111) u119 119),Z7320,(R (R (R u103 Z2024 103) u111 111) u119 119),(R (R (R u103 Z2024 103) u111 111) u119 119)⟩,(R u45 (R u29 Z3115 29) 45),Z4578⟩,⟨⟨(R u20 Z1009 20),(R Z5696 u91 91),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z2213 u59 59),Z7688,(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3542,(R Z4827 u96 96)⟩⟩,⟨⟨⟨(R u20 Z147 20),Z5158,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u20 Z1422 20),Z6756,(R u20 Z1422 20),(R u20 Z1422 20)⟩,(R u113 Z2550 113),Z3879⟩,⟨⟨Z385,(R Z5428 u87 87),Z385,Z385⟩,⟨Z1831,Z7055,Z1831,Z1831⟩,(R u123 (R u113 Z2921 113) 123),(R Z4404 u87 87)⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R Z5579 u87 87),(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨(R u103 Z2060 103),Z7506,(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3317,Z4676⟩,⟨⟨Z1120,(R Z5733 u96 96),Z1120,Z1120⟩,⟨(R Z2267 u12 12),(R Z7797 u108 108),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3617,(R Z4850 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4891,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1173 u31 31),Z5799,(R Z1173 u31 31),(R Z1173 u31 31)⟩,(R u45 Z2334 45),Z3694⟩,⟨⟨Z262,(R (R (R Z5224 u79 79) u87 87) u96 96),Z262,Z262⟩,⟨(R u64 Z1624 64),Z6823,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u20 Z2648 20),Z4130⟩,⟨⟨(R Z481 u12 12),Z5476,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7121 u108 108),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2991,(R Z4491 u91 91)⟩,⟨⟨(R Z932 u84 84),Z5633,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z2122 109),Z7567,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3417,(R Z4769 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5096,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1307,Z5866,Z1307,Z1307⟩,(R u45 Z2383 45),Z3735⟩,⟨⟨Z296,(R (R Z5256 u79 79) u91 91),Z296,Z296⟩,⟨Z1751,(R Z6863 u108 108),Z1751,Z1751⟩,Z2768,(R (R Z4211 u79 79) u96 96)⟩,⟨⟨Z529,(R Z5519 u87 87),Z529,Z529⟩,⟨Z1956,Z7215,Z1956,Z1956⟩,(R u64 Z3065 64),(R Z4534 u96 96)⟩,⟨⟨(R u20 Z997 20),(R Z5663 u91 91),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z2183 u108 108),Z7633,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3498,Z4807⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5135 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1368,Z6731,Z1368,Z1368⟩,(R u113 Z2512 113),Z3824⟩,⟨⟨Z360,(R Z5293 u79 79),Z360,Z360⟩,⟨(R u103 Z1809 103),Z6984,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R (R Z2810 u39 39) u56 56),Z4342⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z5548 u87 87),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),Z7490,(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,(R u64 Z3171 64),Z4599⟩,⟨⟨(R u20 Z1015 20),(R Z5708 u96 96),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u123 Z2235 123),Z7706,(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3569,Z4833⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5163,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u76 Z1455 76),Z6795,(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R u113 Z2554 113),Z3990⟩,⟨⟨Z392,Z5440,Z392,Z392⟩,⟨Z1835,Z7085,Z1835,Z1835⟩,Z2959,(R Z4415 u87 87)⟩,⟨⟨(R Z750 u31 31),(R Z5593 u91 91),(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z7514,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,Z3327,Z4698⟩,⟨⟨Z1137,(R Z5740 u96 96),Z1137,Z1137⟩,⟨(R u45 Z2300 45),(R Z7820 u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3632,(R Z4856 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4901,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1203,Z5805,Z1203,Z1203⟩,(R u45 Z2338 45),Z3713⟩,⟨⟨Z276,(R (R Z5232 u79 79) u87 87),Z276,Z276⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6832 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u120 Z2666 120),Z4151⟩,⟨⟨Z492,Z5489,Z492,Z492⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7146,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2996,(R Z4503 u91 91)⟩,⟨⟨(R u20 Z942 20),Z5640,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z2150,Z7572,Z2150,Z2150⟩,Z3451,(R (R Z4773 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5104 u87 87) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1328,Z6535,Z1328,Z1328⟩,Z2440,Z3756⟩,⟨⟨Z300,(R (R Z5262 u79 79) u96 96),Z300,Z300⟩,⟨Z1760,Z6906,Z1760,Z1760⟩,(R u120 Z2772 120),(R Z4234 u79 79)⟩,⟨⟨(R Z536 u12 12),(R (R Z5527 u87 87) u91 91),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1968,Z7307,Z1968,Z1968⟩,(R u64 Z3069 64),(R Z4543 u96 96)⟩,⟨⟨(R u20 Z1001 20),(R Z5670 u91 91),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z2187,Z7640,Z2187,Z2187⟩,Z3512,(R Z4816 u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5142 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1383 u31 31) u59 59),Z6736,(R (R Z1383 u31 31) u59 59),(R (R Z1383 u31 31) u59 59)⟩,(R u113 Z2519 113),Z3861⟩,⟨⟨Z369,(R Z5300 u79 79),Z369,Z369⟩,⟨Z1823,Z7001,Z1823,Z1823⟩,(R u120 Z2885 120),Z4351⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5557 u87 87),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z2045,(R Z7494 u108 108),Z2045,Z2045⟩,(R (R (R Z3207 u94 94) u125 125) u128 128),Z4615⟩,⟨⟨Z1101,(R Z5714 u96 96),Z1101,Z1101⟩,⟨Z2245,Z7742,Z2245,Z2245⟩,Z3578,(R Z4839 u91 91)⟩⟩,⟨⟨⟨Z194,Z5176,Z194,Z194⟩,⟨(R u29 Z1477 29),Z6803,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2558 113),(R Z4006 u96 96)⟩,⟨⟨(R u80 Z397 80),(R Z5451 u91 91),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1840,Z7089,Z1840,Z1840⟩,Z2975,Z4434⟩,⟨⟨(R (R u80 (R Z827 u79 79) 80) u96 96),(R Z5599 u96 96),(R (R u80 (R Z827 u79 79) 80) u96 96),(R (R u80 (R Z827 u79 79) 80) u96 96)⟩,⟨(R u120 Z2068 120),Z7522,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3339,Z4703⟩,⟨⟨(R Z1144 u85 85),(R Z5750 u96 96),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u45 Z2306 45),Z3642,Z4865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5067 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1209,Z5838,Z1209,Z1209⟩,(R u109 Z2358 109),Z3719⟩,⟨⟨Z286,(R Z5242 u79 79),Z286,Z286⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6842,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2693 49),Z4167⟩,⟨⟨(R u76 Z498 76),Z5496,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1936,Z7202,Z1936,Z1936⟩,(R u127 (R u123 Z3030 123) 127),(R Z4515 u96 96)⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z5650,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2157,Z7580,Z2157,Z2157⟩,Z3456,(R Z4781 u79 79)⟩⟩,⟨⟨⟨Z88,(R Z5116 u96 96),Z88,Z88⟩,⟨Z1349,Z6714,Z1349,Z1349⟩,(R u49 Z2490 49),Z3762⟩,⟨⟨(R u103 Z330 103),(R Z5272 u79 79),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1765,Z6951,Z1765,Z1765⟩,(R u120 Z2776 120),(R Z4246 u79 79)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5533 u87 87) u96 96),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1973,Z7311,Z1973,Z1973⟩,(R u123 Z3082 123),Z4562⟩,⟨⟨(R u20 Z1005 20),(R Z5688 u91 91),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2198,Z7661,Z2198,Z2198⟩,Z3536,(R Z4821 u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5151,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1415 20),(R Z6741 u108 108),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u49 Z2527 49),Z3874⟩,⟨⟨(R Z378 u16 16),(R Z5310 u79 79),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1827,(R Z7031 u119 119),Z1827,Z1827⟩,(R (R u120 (R Z2891 u119 119) 120) u128 128),(R (R Z4379 u87 87) u96 96)⟩,⟨⟨(R Z695 u16 16),(R Z5572 u87 87),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z2055 u39 39) u56 56),Z7502,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,(R u64 Z3277 64),Z4663⟩,⟨⟨Z1116,(R Z5720 u96 96),Z1116,Z1116⟩,⟨Z2254,Z7756,Z2254,Z2254⟩,Z3595,(R Z4844 u91 91)⟩⟩,⟨⟨⟨Z218,Z5184,Z218,Z218⟩,⟨(R u29 Z1503 29),Z6810,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2591 49),Z4027⟩,⟨⟨(R u1 Z408 1),(R Z5457 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1860,(R Z7100 u108 108),Z1860,Z1860⟩,Z2983,Z4451⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5605 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u120 Z2075 120),Z7531,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3363,Z4753⟩,⟨⟨Z1151,Z5772,Z1151,Z1151⟩,(R u109 Z2315 109),Z3649,Z4871⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20058 ok20058)
