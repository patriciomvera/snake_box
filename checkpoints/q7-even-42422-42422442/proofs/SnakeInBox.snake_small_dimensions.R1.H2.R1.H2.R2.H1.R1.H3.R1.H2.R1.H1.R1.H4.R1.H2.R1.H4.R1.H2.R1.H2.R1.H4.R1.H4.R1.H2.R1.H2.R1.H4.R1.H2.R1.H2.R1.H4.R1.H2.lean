import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s27752 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971124227833896) (lf 57349) (lf 57349)) (node (lf 12282388627) (lf 7527136360068471586846) (lf 12282388627) (lf 12282388627)) (node (lf 1810635) (lf 9298276011418640646208) (lf 1810635) (lf 1810635)) (node (lf 69826975260727) (lf 140750776483848) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7453250302387237781643) (lf 963875884313002048) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 385055) (lf 7084369471799921393704) (lf 385055) (lf 385055)) (node (lf 1876163) (lf 17181925384) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 1153051256509267982) (lf 3219847) (lf 3219847))) (node (node (lf 19059671060) (lf 9150296708473952649232) (lf 19059671060) (lf 19059671060)) (node (lf 15638012101) (lf 9298077842039919706156) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205487820840) (lf 137999849816102) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162439) (lf 1153055656032239652) (lf 3162439) (lf 3162439))) (node (node (lf 57728185999369) (lf 9150539902853831098384) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027399313) (lf 7896107282434980642868) (lf 14027399313) (lf 14027399313)) (node (lf 16040943791) (lf 1108013062084804712) (lf 16040943791) (lf 16040943791)) (node (lf 878296495001272336) (lf 1153055660595642472) (lf 878296495001272336) (lf 878296495001272336)))) (node (node (node (lf 1597575) (lf 1080971124496269356) (lf 1597575) (lf 1597575)) (node (lf 134153036538020) (lf 7896125284738862252062) (lf 134153036538020) (lf 134153036538020)) (node (lf 8389402717) (lf 963882478899740748) (lf 8389402717) (lf 8389402717)) (node (lf 66528440393833) (lf 936825693675880460) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 918828891648401540) (lf 918844288233209928) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1728707) (lf 8855337967672552390696) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 140754333827084) (lf 7047258149) (lf 7047258149)) (node (lf 3162383) (lf 891802890870751254) (lf 3162383) (lf 3162383))) (node (node (lf 1368227) (lf 7379472327789397770256) (lf 1368227) (lf 1368227)) (node (lf 114912724082885) (lf 7084369475098456277038) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835670185) (lf 138002668585016) (lf 136904835670185) (lf 136904835670185)) (node (lf 3318163) (lf 936857579513495608) (lf 3318163) (lf 3318163))) (node (node (lf 1351139264859242508) (lf 7379454321087469649950) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 64327135158293) (lf 8265006136212335362102) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192074449) (lf 140754334679156) (lf 132507192074449) (lf 132507192074449)) (lf 1116999919636250640))) (node (node (node (lf 4630814725) (lf 1080959579020197934) (lf 4630814725) (lf 4630814725)) (node (lf 66524279136297) (lf 9298167906335885885470) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510338079) (lf 1080987064327864416) (lf 6510338079) (lf 6510338079)) (node (lf 17249018089) (lf 8560226075896518934540) (lf 17249018089) (lf 17249018089))) (node (node (lf 9346855575561) (lf 963886881576763476) (lf 9346855575561) (lf 9346855575561)) (node (lf 8412670172895966150788) (lf 1008898683964227624) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 138001997414420) (lf 15369543845) (lf 15369543845)) (node (lf 3490077) (lf 140750776483862) (lf 3490077) (lf 3490077))) (node (node (lf 8412526040113757855906) (lf 783705508455759888) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14966988999) (lf 9298023799943902789678) (lf 14966988999) (lf 14966988999)) (node (lf 68727060930605) (lf 1062957274601717828) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178861) (lf 8707800059272789360708) (lf 3178861) (lf 3178861))) (node (node (lf 96218744414351) (lf 8855211861385427648542) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248672326) (lf 8855446061760190873654) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1990771) (lf 114354578161672) (lf 1990771) (lf 1990771)) (lf 900827138461597726))) (node (node (node (lf 11208351879) (lf 107214464335924) (lf 11208351879) (lf 11208351879)) (node (lf 2056363) (lf 6715398561528040243240) (lf 2056363) (lf 2056363)) (node (lf 15101305041) (lf 16844783624) (lf 15101305041) (lf 15101305041)) (node (lf 9335178535360133824700) (lf 1044913185855029262) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1543675923) (lf 131952335110256) (lf 1543675923) (lf 1543675923)) (node (lf 44535120453641) (lf 8264961094718503436332) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 138004682096662) (lf 16577847527) (lf 16577847527)) (node (lf 3424565) (lf 1107975676205924388) (lf 3424565) (lf 3424565))) (node (node (lf 127005875298439) (lf 7527136352371890192400) (lf 127005875298439) (lf 127005875298439)) (node (lf 53331750395977) (lf 1008901982499110958) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590573) (lf 140750777180230) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342711) (lf 9003056051943247773766) (lf 3342711) (lf 3342711))) (node (node (lf 12953428113) (lf 7084360459103108497438) (lf 12953428113) (lf 12953428113)) (node (lf 15101239497) (lf 8265060184905422045248) (lf 15101239497) (lf 15101239497)) (node (lf 139104933028053) (lf 140748628738056) (lf 139104933028053) (lf 139104933028053)) (lf 878296496611885096)))) (node (node (node (node (lf 286727) (lf 92369916510248) (lf 286727) (lf 286727)) (node (lf 31339638464533) (lf 8855301933377975222302) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827019) (lf 9298077857433082495048) (lf 1827019) (lf 1827019)) (node (lf 136905775440087) (lf 1107999865461932040) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3020038157) (lf 1008911876090257472) (lf 3020038157) (lf 3020038157)) (node (lf 21475369016) (lf 7896026211044618059816) (lf 21475369016) (lf 21475369016)) (node (lf 1892547) (lf 137998104985612) (lf 1892547) (lf 1892547)) (node (lf 3416479) (lf 936838887815544852) (lf 3416479) (lf 3416479))) (node (node (lf 1302673) (lf 6641584550441164013584) (lf 1302673) (lf 1302673)) (node (lf 1679563) (lf 8265105209906579554348) (lf 1679563) (lf 1679563)) (node (lf 108807751488355205353373736) (lf 1044926383417786406) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293511) (lf 1153029267886997542) (lf 3293511) (lf 3293511))) (node (node (lf 15637749925) (lf 8855446040869469945872) (lf 15637749925) (lf 15637749925)) (node (lf 132506252353741) (lf 900818889976905780) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 1071986464089030764) (lf 62129856946281) (lf 62129856946281)) (node (lf 878300893047848976) (lf 1153056760375722092) (lf 878300893047848976) (lf 878300893047848976)))) (node (node (node (lf 1597587) (lf 94568939765804) (lf 1597587) (lf 1597587)) (node (lf 65424767508503) (lf 8265096195010743402526) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369933) (lf 9298239989218691383372) (lf 8389369933) (lf 8389369933)) (node (lf 1693419988264583272) (lf 7674584201973245181964) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 25840603750411) (lf 1080973874818842696) (lf 25840603750411) (lf 25840603750411)) (node (lf 97926681115941660810297348) (lf 7822338313941447966760) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1130511268139532302) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 140748628738070) (lf 3522833) (lf 3522833))) (node (node (lf 29140078370853) (lf 9297933711458680799248) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724033677) (lf 7896026214343152943150) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150634525732254580904) (lf 138004547862584) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473761) (lf 140751447654456) (lf 3473761) (lf 3473761))) (node (node (lf 15906218149) (lf 9150341752166807830558) (lf 15906218149) (lf 15906218149)) (node (lf 14295916741) (lf 864791192469504054) (lf 14295916741) (lf 14295916741)) (node (lf 16175194321) (lf 76969572139016) (lf 16175194321) (lf 16175194321)) (lf 79173293203472))) (node (node (node (lf 107763146522757) (lf 95668451393582) (lf 107763146522757) (lf 107763146522757)) (node (lf 66524816023593) (lf 1080950780444147742) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 1135043453995942008) (lf 1827031) (lf 1827031)) (node (lf 2056427) (lf 1153035863212032012) (lf 2056427) (lf 2056427))) (node (node (lf 1224988445433233416) (lf 1008923977362178134) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 98531217821732469624815622) (lf 1116985075021316136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 138004547862548) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 1107999865461932054) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 7822230214356251344912) (lf 1368103) (lf 1368103)) (node (lf 16040730767) (lf 900815591442022446) (lf 16040730767) (lf 16040730767)) (node (lf 139104396091627) (lf 1130537660042870852) (lf 139104396091627) (lf 139104396091627)) (node (lf 3285391) (lf 9076843027138708570180) (lf 3285391) (lf 3285391))) (node (node (lf 12953444525) (lf 6641611579735509680158) (lf 12953444525) (lf 12953444525)) (node (lf 16577650887) (lf 9150666024534118629430) (lf 16577650887) (lf 16577650887)) (node (lf 16577880275) (lf 108856348950536) (lf 16577880275) (lf 16577880275)) (lf 1008893184392585246))) (node (node (node (lf 40133315338247) (lf 954870335600754742) (lf 40133315338247) (lf 40133315338247)) (node (lf 12953559213) (lf 8264925063722461151272) (lf 12953559213) (lf 12953559213)) (node (lf 1843409) (lf 138001997414408) (lf 1843409) (lf 1843409)) (node (lf 141304224686305) (lf 1107963581577740302) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 5704687637) (lf 6198817656675055681552) (lf 5704687637) (lf 5704687637)) (node (lf 57729259970569) (lf 7822284272944942678060) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 747687708499165220) (lf 16577781927) (lf 16577781927)) (node (lf 3309881) (lf 1153029267752779812) (lf 3309881) (lf 3309881))) (node (node (lf 8486322021408760414342) (lf 8855301925681393827856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750395921) (lf 7379517383576880857140) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368016167084) (lf 1130533262801600592) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3187075) (lf 1153051260267364422) (lf 3187075) (lf 3187075))) (node (node (lf 16174817449) (lf 8264952079822667284510) (lf 16174817449) (lf 16174817449)) (node (lf 1745097) (lf 8265096213702441074752) (lf 1745097) (lf 1745097)) (node (lf 139104664461493) (lf 127550328602632) (lf 139104664461493) (lf 139104664461493)) (lf 864783498371137576)))) (node (node (node (node (lf 1106053) (lf 864785697394393132) (lf 1106053) (lf 1106053)) (node (lf 1387139475112755220) (lf 7527172388865490616350) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 2056403) (lf 8265105225299742343240) (lf 2056403) (lf 2056403)) (node (lf 135805189939383) (lf 140753058463752) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 81000834017446539126980612) (lf 1116998271643877440) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1597507) (lf 9297978760649094119464) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 936833944040112140) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 936856480001851412) (lf 3547567) (lf 3547567))) (node (node (lf 1581201) (lf 7527028265980833103888) (lf 1581201) (lf 1581201)) (node (lf 1679437) (lf 9150593961442522431532) (lf 1679437) (lf 1679437)) (node (lf 136904835915945) (lf 1130534359494672422) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244369) (lf 9076861025044543668262) (lf 3244369) (lf 3244369))) (node (node (lf 15772000427) (lf 1080943083862753296) (lf 15772000427) (lf 15772000427)) (node (lf 5839167571) (lf 8855446060660679245876) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992464) (lf 1130538762238869612) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 900827137522073616))) (node (node (node (lf 1409359877) (lf 864786796906020910) (lf 1409359877) (lf 1409359877)) (node (lf 135252212596902) (lf 954849990877544478) (lf 135252212596902) (lf 135252212596902)) (node (lf 16980386013) (lf 9150593983432754987092) (lf 16980386013) (lf 16980386013)) (node (lf 141303956300021) (lf 7674593209172499939340) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 11745239183) (lf 963882483530252364) (lf 11745239183) (lf 11745239183)) (node (lf 125907571875973) (lf 9298077839840896450600) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 1062934733740933134) (lf 16443580645) (lf 16443580645)) (node (lf 3162391) (lf 936856480001851414) (lf 3162391) (lf 3162391))) (node (node (lf 99517413531813) (lf 7084333429808762830864) (lf 99517413531813) (lf 99517413531813)) (node (lf 130305886822541) (lf 819750798149206062) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 17181139000) (lf 16040960235) (lf 16040960235)) (node (lf 3162467) (lf 140753863868472) (lf 3162467) (lf 3162467))) (node (node (lf 8707709974640019669132) (lf 6641602572536254922782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16443482325) (lf 900819989488533558) (lf 16443482325) (lf 16443482325)) (node (lf 141303419347153) (lf 1044912086343319560) (lf 141303419347153) (lf 141303419347153)) (lf 878294296917508126))) (node (node (node (lf 2617319431) (lf 864790095440904244) (lf 2617319431) (lf 2617319431)) (node (lf 1548467) (lf 6715389554328785485864) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 137998238859272) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224719085) (lf 1153055654421626892) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 9731956877) (lf 1117015865977405536) (lf 9731956877) (lf 9731956877)) (node (lf 15503909063) (lf 783720901618548780) (lf 15503909063) (lf 15503909063)) (node (lf 7449927719) (lf 17181925396) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 140753863868438) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120682653817520134) (lf 810727106220032016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040648847) (lf 918829989951537198) (lf 16040648847) (lf 16040648847)) (node (lf 130307900154029) (lf 1130517868967493702) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457393) (lf 1153052359644790852) (lf 3457393) (lf 3457393))) (node (node (lf 11745435793) (lf 7527055295275178770462) (lf 11745435793) (lf 11745435793)) (node (lf 14430150857) (lf 7527172407557188288576) (lf 14430150857) (lf 14430150857)) (node (lf 68727597867093) (lf 747687700647411720) (lf 68727597867093) (lf 68727597867093)) (lf 1116999920575774750))) (node (node (node (lf 79791760605864921497911300) (lf 107214598553654) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16980091053) (lf 6715425583125804515368) (lf 16980091053) (lf 16980091053)) (node (lf 843843) (lf 138004279394312) (lf 843843) (lf 843843)) (node (lf 1157563659344281824) (lf 936826793187803150) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10256632915856606773254) (lf 6715326490739862650896) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 114912455614661) (lf 9298023798844391161900) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454227529) (lf 1130511269615927332) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522881) (lf 8781587017975575740452) (lf 3522881) (lf 3522881))) (node (node (lf 22542605918217) (lf 8855337954478412857360) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843385361) (lf 9150404814656219037748) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574827) (lf 1130538760359821392) (lf 69826572574827) (lf 69826572574827)) (node (lf 3441021) (lf 9076843033735778336848) (lf 3441021) (lf 3441021))) (node (node (lf 1080969475363537064) (lf 810734802801426462) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 2040009) (lf 9150548936441364922432) (lf 2040009) (lf 2040009)) (node (lf 9298276040563618382004) (lf 1044942872669356040) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 918826688060915747)))) (node (node (node (node (lf 1597573) (lf 918841537910636588) (lf 1597573) (lf 1597573)) (node (lf 1098981675319574692) (lf 9150485867354883948574) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9224371956932425629850) (lf 1135017065716875336) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9150697582724241866934) (lf 140753863868424) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 918813498284261508) (lf 1135014321366990912) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 680003) (lf 864783495888109608) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1062934733606715404) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 1062963868517138452) (lf 3293449) (lf 3293449))) (node (node (lf 123158188507280) (lf 756683910691487760) (lf 123158188507280) (lf 123158188507280)) (node (lf 59928820162573) (lf 1135001672554086444) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108474212521) (lf 140754334040102) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424599) (lf 891820483057057848) (lf 3424599) (lf 3424599))) (node (node (lf 1417261) (lf 6346436652957855711262) (lf 1417261) (lf 1417261)) (node (lf 16309215443) (lf 1116991672091082804) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 1130538762373087342) (lf 132507192107241) (lf 132507192107241)) (lf 954870333050617872))) (node (node (node (lf 2483134469) (lf 918829992434565166) (lf 2483134469) (lf 2483134469)) (node (lf 31339772813353) (lf 9298122870339612098590) (lf 31339772813353) (lf 31339772813353)) (node (lf 1135030266232471756) (lf 1008923972731666518) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 16712130793) (lf 7674728317161321299980) (lf 16712130793) (lf 16712130793))) (node (node (lf 11745222791) (lf 1117004870861127756) (lf 11745222791) (lf 11745222791)) (node (lf 8412670172896167502018) (lf 9298113868637915480104) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 16844505108) (lf 15906676933) (lf 15906676933)) (node (lf 3326231) (lf 1044943972181000214) (lf 3326231) (lf 3326231))) (node (node (lf 125906229469349) (lf 7895990169053459496976) (lf 125906229469349) (lf 125906229469349)) (node (lf 8707854109071898132620) (lf 7896071250339426730030) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930667) (lf 936856485035114564) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211625) (lf 9002902928456405270596) (lf 3211625) (lf 3211625))) (node (node (lf 11745452199) (lf 7527046288075924013086) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 8265096208204882935862) (lf 1761367) (lf 1761367)) (node (lf 17248952553) (lf 78069083783176) (lf 17248952553) (lf 17248952553)) (lf 878297595452440606))) (node (node (node (lf 4764852231) (lf 918841538447507508) (lf 4764852231) (lf 4764852231)) (node (lf 1466539) (lf 8264916056523206393896) (lf 1466539) (lf 1466539)) (node (lf 193520556818512) (lf 137999715434504) (lf 193520556818512) (lf 193520556818512)) (node (lf 9445872513900345131228) (lf 78069083848718) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14026940559) (lf 123158389571680) (lf 14026940559) (lf 14026940559)) (node (lf 44535120453701) (lf 810742499382820908) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 138001997414422) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 8560036937906308562980) (lf 3309863) (lf 3309863))) (node (node (lf 127005875314855) (lf 8855256889685120040976) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071978771065159822) (lf 9298122879135705120814) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104396091597) (lf 1130533262130511942) (lf 139104396091597) (lf 139104396091597)) (node (lf 3342709) (lf 8707800060372300988486) (lf 3342709) (lf 3342709))) (node (node (lf 16174669969) (lf 8855220868584682405918) (lf 16174669969) (lf 16174669969)) (node (lf 1843415) (lf 9150485886046581620800) (lf 1843415) (lf 1843415)) (node (lf 112434528969722038816768052) (lf 140748494503944) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 86869874860062))) (node (node (node (lf 1006739467) (lf 918841539252813888) (lf 1006739467) (lf 1006739467)) (node (lf 1040449) (lf 8264952085320225423400) (lf 1040449) (lf 1040449)) (node (lf 106994141370981130044981282) (lf 138005084798984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157561459784024256) (lf 9076734911060837531662) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10256777044239291965446) (lf 7822131135164449013776) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 128107132035271) (lf 8265042159511796252716) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 1130537657895387172) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227973) (lf 1153049058962374692) (lf 3227973) (lf 3227973))) (node (node (lf 57727112241161) (lf 8855355968876922372112) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101206733) (lf 8265006135112823734324) (lf 15101206733) (lf 15101206733)) (node (lf 132507192090799) (lf 1130533264412213352) (lf 132507192090799) (lf 132507192090799)) (node (lf 3383707) (lf 1153055658985029712) (lf 3383707) (lf 3383707))) (node (node (lf 1080969475229286544) (lf 8855256897381701435422) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 778315) (lf 9150593972437638709312) (lf 778315) (lf 778315)) (node (lf 69827109511283) (lf 936857579513495560) (lf 69827109511283) (lf 69827109511283)) (lf 963877533915988008))))) (node (node (node (node (node (lf 90117) (lf 1116999921246863400) (lf 90117) (lf 90117)) (node (lf 16308953267) (lf 7822284265248361283614) (lf 16308953267) (lf 16308953267)) (node (lf 2056413) (lf 1116998269160849472) (lf 2056413) (lf 2056413)) (node (lf 69826975031351) (lf 1044949469739221000) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1155085) (lf 963875879145463872) (lf 1155085) (lf 1155085)) (node (lf 1040431) (lf 7379517376979811090472) (lf 1040431) (lf 1040431)) (node (lf 1876131) (lf 698136016963354636) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 1153055654555844622) (lf 3285391) (lf 3285391))) (node (node (lf 19059671052) (lf 9297870661063897497616) (lf 19059671052) (lf 19059671052)) (node (lf 15638077641) (lf 918828890439909420) (lf 15638077641) (lf 15638077641)) (node (lf 108807456308923179341512744) (lf 1130511269750145062) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211591) (lf 1153056755543883812) (lf 3211591) (lf 3211591))) (node (node (lf 11342766245) (lf 9298113855443775946768) (lf 11342766245) (lf 11342766245)) (node (lf 16175079633) (lf 8265042163909842763828) (lf 16175079633) (lf 16175079633)) (node (lf 16040911023) (lf 1130538761970434152) (lf 16040911023) (lf 16040911023)) (node (lf 783715955024183312) (lf 1153056760107286632) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 1335435) (lf 1116999921515298860) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 8855355976573503766558) (lf 1499191) (lf 1499191)) (node (lf 794717) (lf 8855446073854818779212) (lf 794717) (lf 794717)) (node (lf 66528440393785) (lf 1098955282677137420) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1171471) (lf 954873085252239432) (lf 1171471) (lf 1171471)) (node (lf 1613893) (lf 9150485872852442087464) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 85221680791566) (lf 7852630117) (lf 7852630117)) (node (lf 3244303) (lf 936838887815544854) (lf 3244303) (lf 3244303))) (node (node (lf 1400995) (lf 7527046280379342618640) (lf 1400995) (lf 1400995)) (node (lf 130305886871749) (lf 7379517380278345973806) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579048063176) (lf 127553751547960) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375457) (lf 140750776483896) (lf 3375457) (lf 3375457))) (node (node (lf 11611234469) (lf 7527028273677414498334) (lf 11611234469) (lf 11611234469)) (node (lf 64327135043605) (lf 8855301946572114755638) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194345) (lf 140753998405750) (lf 16175194345) (lf 16175194345)) (lf 1134986279256350736))) (node (node (node (lf 11074117765) (lf 1080971124630487086) (lf 11074117765) (lf 11074117765)) (node (lf 35737953542185) (lf 1008893186406088734) (lf 35737953542185) (lf 35737953542185)) (node (lf 8523604055) (lf 9298276029010826690656) (lf 8523604055) (lf 8523604055)) (node (lf 1153058410315284712) (lf 8707800028486463782924) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 44531361898509) (lf 1008922877850550356) (lf 44531361898509) (lf 44531361898509)) (node (lf 1630279) (lf 9150666016837537234984) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 138002668584980) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 1044949469739221014) (lf 3522845) (lf 3522845))) (node (node (lf 8412490009117514285188) (lf 7084360451406527102992) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16040730823) (lf 864786794422992942) (lf 16040730823) (lf 16040730823)) (node (lf 62129722466349) (lf 1130533261996294212) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195245) (lf 9002947964452679057476) (lf 3195245) (lf 3195245))) (node (node (lf 131403384938639) (lf 9150359766565317345310) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134471) (lf 9150593966940080570422) (lf 14430134471) (lf 14430134471)) (node (lf 7986913395) (lf 127550328307720) (lf 7986913395) (lf 7986913395)) (lf 918823944785068062))) (node (node (node (lf 13355835527) (lf 864791194952532022) (lf 13355835527) (lf 13355835527)) (node (lf 2056347) (lf 7084333443002902364200) (lf 2056347) (lf 2056347)) (node (lf 1843421) (lf 107762541953032) (lf 1843421) (lf 1843421)) (node (lf 141304224751857) (lf 1062927584632946702) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 115460667555987) (lf 136352529105016) (lf 115460667555987) (lf 115460667555987)) (node (lf 57729259986953) (lf 819749698637578284) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 138005084798998) (lf 16040911047) (lf 16040911047)) (node (lf 3178809) (lf 140748494667812) (lf 3178809) (lf 3178809))) (node (node (lf 6715398561535624495238) (lf 7822284257551779889168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62127843418185) (lf 1080959576537169966) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307497500845) (lf 140754334302278) (lf 130307497500845) (lf 130307497500845)) (node (lf 3408249) (lf 9076843028238220197958) (lf 3408249) (lf 3408249))) (node (node (lf 16174817453) (lf 7379508364282998194206) (lf 16174817453) (lf 16174817453)) (node (lf 16711950549) (lf 8855355995265201438784) (lf 16711950549) (lf 16711950549)) (node (lf 139104933028021) (lf 107756703383560) (lf 139104933028021) (lf 139104933028021)) (lf 783718705078321192)))) (node (node (node (node (lf 548871) (lf 92367432998952) (lf 548871) (lf 548871)) (node (lf 64325255864357) (lf 9150449838557864919070) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056415) (lf 918844283602698312) (lf 2056415) (lf 2056415)) (node (lf 136905775440055) (lf 140751447654408) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5167521805) (lf 1008913531800387648) (lf 5167521805) (lf 5167521805)) (node (lf 1581245) (lf 8264961092519480180776) (lf 1581245) (lf 1581245)) (node (lf 1892515) (lf 882790748511567884) (lf 1892515) (lf 1892515)) (node (lf 3449251) (lf 140748494503956) (lf 3449251) (lf 3449251))) (node (node (lf 1581215) (lf 6715371526736136437776) (lf 1581215) (lf 1581215)) (node (lf 15772262603) (lf 8855401020266358947884) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803303) (lf 1130531060959739942) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342663) (lf 8707800042780114944038) (lf 3342663) (lf 3342663))) (node (node (lf 127554691580068) (lf 9150593946049359642640) (lf 127554691580068) (lf 127554691580068)) (node (lf 132505178579089) (lf 9150503893848021368884) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946257) (lf 1130534364192292972) (lf 62129856946257) (lf 62129856946257)) (node (lf 819744752043212816) (lf 1153056760509939822) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 7158066364012550996100) (lf 107213927465004) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 65424633159703) (lf 8855392005370522796062) (lf 65424633159703) (lf 65424633159703)) (node (lf 761933) (lf 9298276018015710412876) (lf 761933) (lf 761933)) (node (lf 1693419988264583224) (lf 9002749775282748817420) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 9961376916589078724614) (lf 1135017070347386952) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97926681115943859833552900) (lf 7896125290236420390952) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 936833944174329870) (lf 7852564517) (lf 7852564517)) (node (lf 3195157) (lf 108856349229078) (lf 3195157) (lf 3195157))) (node (node (lf 88253503491431971867082756) (lf 774698309201002512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121510062301325) (lf 8264961095818015064110) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150666052579047833768) (lf 138004682096696) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490145) (lf 140753058463800) (lf 3490145) (lf 3490145))) (node (node (lf 12684992653) (lf 9297915704756752678942) (lf 12684992653) (lf 12684992653)) (node (lf 16443416787) (lf 7896107283534492270646) (lf 16443416787) (lf 16443416787)) (node (lf 141303419347177) (lf 882782497342062600) (lf 141303419347177) (lf 141303419347177)) (lf 89619862372368))) (node (node (node (lf 1105927) (lf 95665967882286) (lf 1105927) (lf 1105927)) (node (lf 11511056563710617616424) (lf 9298275992726942973982) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14967038111) (lf 85221546491912) (lf 14967038111) (lf 14967038111)) (node (lf 2072701) (lf 1153049057351761932) (lf 2072701) (lf 2072701))) (node (node (lf 1225023080250851340) (lf 117660831432790) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12027736550504384708614) (lf 6715398563727063498796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 138004682096660) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 140751447654422) (lf 3260709) (lf 3260709))) (node (node (lf 30239724216359) (lf 8855247882485865283600) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040681671) (lf 7822338317239982850094) (lf 16040681671) (lf 16040681671)) (node (lf 132507057873101) (lf 1130538759554515012) (lf 132507057873101) (lf 132507057873101)) (node (lf 3309935) (lf 1153049061109858372) (lf 3309935) (lf 3309935))) (node (node (lf 11745468561) (lf 6715398556030482104350) (lf 11745468561) (lf 11745468561)) (node (lf 135804116164807) (lf 9298276005921082507318) (lf 135804116164807) (lf 135804116164807)) (node (lf 9224480056519836713138) (lf 114354578178056) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1008913529518686238))) (node (node (node (lf 40134926016521) (lf 1008906383028650038) (lf 40134926016521) (lf 40134926016521)) (node (lf 16980123837) (lf 8855220874082240544808) (lf 16980123837) (lf 16980123837)) (node (lf 2105569) (lf 114359611817992) (lf 2105569) (lf 2105569)) (node (lf 141304224686273) (lf 7231862345302922264590) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10182981059645083369476) (lf 6346391609265000529936) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 57729796874249) (lf 8265006130714777223212) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1130494776941264932) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 7674737337554715590692) (lf 3350935) (lf 3350935))) (node (node (lf 8486322024707295297670) (lf 864770301748576272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843418129) (lf 7527091336166825705524) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855504637150434525356) (lf 1130534362313244752) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3219847) (lf 1153056757825585222) (lf 3219847) (lf 3219847))) (node (node (lf 16174620817) (lf 8855247890182446678046) (lf 16174620817) (lf 16174620817)) (node (lf 2040021) (lf 9150539929242110165056) (lf 2040021) (lf 2040021)) (node (lf 139104664330421) (lf 17180327944) (lf 139104664330421) (lf 139104664330421)) (lf 900812289282998307)))) (node (node (node (node (lf 1138821) (lf 878307491996762156) (lf 1138821) (lf 1138821)) (node (lf 1387172460663054356) (lf 7822320294045380313118) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 1728667) (lf 1008916276150272072) (lf 1728667) (lf 1728667)) (node (lf 1117028513516142806) (lf 1108015258624950280) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 112711552835723) (lf 1116998268757762112) (lf 112711552835723) (lf 112711552835723)) (node (lf 565315) (lf 819747499614322728) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1130517865075179532) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 936857579513495572) (lf 3178761) (lf 3178761))) (node (node (lf 1843345) (lf 8264898028930557345808) (lf 1843345) (lf 1843345)) (node (lf 59928551710733) (lf 1008900882987483180) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803301) (lf 1130537658029604902) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391829) (lf 1153051258119880742) (lf 3391829) (lf 3391829))) (node (node (lf 11745452171) (lf 9298275985030361579536) (lf 11745452171) (lf 11745452171)) (node (lf 14430150867) (lf 9150593965840568942644) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662171728) (lf 140753327317100) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 918823943845543952))) (node (node (node (lf 2483101701) (lf 878307492130979886) (lf 2483101701) (lf 2483101701)) (node (lf 16510279858) (lf 8265105202209998159902) (lf 16510279858) (lf 16510279858)) (node (lf 14832804045) (lf 9298167936022699835476) (lf 14832804045) (lf 14832804045)) (node (lf 136905775554793) (lf 1153012773467504652) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10671480971) (lf 1008918477656555596) (lf 10671480971) (lf 10671480971)) (node (lf 125908377247941) (lf 918826691416653864) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 1130533258372415502) (lf 15638241477) (lf 15638241477)) (node (lf 3211543) (lf 1044942872669356054) (lf 3211543) (lf 3211543))) (node (node (lf 95119098552453) (lf 7379481334988652527632) (lf 95119098552453) (lf 95119098552453)) (node (lf 8707854109071898132676) (lf 7379562416274619760686) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 17181925432) (lf 15906726091) (lf 15906726091)) (node (lf 3195235) (lf 140753998102584) (lf 3195235) (lf 3195235))) (node (node (lf 1433647) (lf 6715389548831227346974) (lf 1433647) (lf 1433647)) (node (lf 16443416773) (lf 8265060179407863906358) (lf 16443416773) (lf 16443416773)) (node (lf 17248952557) (lf 1098955282677071880) (lf 17248952557) (lf 17248952557)) (lf 774708756708950046))) (node (node (node (lf 4764803079) (lf 878307492533633076) (lf 4764803079) (lf 4764803079)) (node (lf 1548459) (lf 7379472340983537303592) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 16844488712) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224719069) (lf 1153056753933271052) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 9731956877) (lf 1135030262339436640) (lf 9731956877) (lf 9731956877)) (node (lf 14430036103) (lf 7084360466799689891884) (lf 14430036103) (lf 14430036103)) (node (lf 7986798663) (lf 137999849668630) (lf 7986798663) (lf 7986798663)) (node (lf 3211559) (lf 747687701855387684) (lf 3211559) (lf 3211559))) (node (node (lf 88859811120685952352403462) (lf 7084369458605781860368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1071978771065159878) (lf 8265096203806836424750) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 139104396091621) (lf 1044943975603830854) (lf 139104396091621) (lf 139104396091621)) (node (lf 3482023) (lf 1153055658179723332) (lf 3482023) (lf 3482023))) (node (node (lf 16174669993) (lf 7822203200455068467230) (lf 16174669993) (lf 16174669993)) (node (lf 16711868629) (lf 7822320312737077985344) (lf 16711868629) (lf 16711868629)) (node (lf 68727597867061) (lf 90163711868936) (lf 68727597867061) (lf 68727597867061)) (lf 1134996726899245086))) (node (node (node (lf 9740205152082650513412) (lf 900825489529700416) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 532535) (lf 7379508369780556333096) (lf 532535) (lf 532535)) (node (lf 843811) (lf 129752774836232) (lf 843811) (lf 843811)) (node (lf 1157563659344281792) (lf 140747018272782) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10256777031044682629126) (lf 7084261372214724771856) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13490512069) (lf 864785694911365164) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 1044925283906158628) (lf 66527500738633) (lf 66527500738633)) (node (lf 3547567) (lf 9002947946860493013028) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241189) (lf 9298059812248247402512) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192721) (lf 7379562419573154644020) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574767) (lf 140751448268880) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473789) (lf 1153049061915164752) (lf 3473789) (lf 3473789))) (node (node (lf 1080959579624636560) (lf 7084369466302363254814) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 1117015867253227720) (lf 9298122889031309770816) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 9150688575524852891828) (lf 1098986069003108360) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 918826693899681832)))) (node (node (node (node (lf 1138823) (lf 954870334929666092) (lf 1138823) (lf 1138823)) (node (lf 134153036538034) (lf 9298059819944828796958) (lf 134153036538034) (lf 134153036538034)) (node (lf 1810525) (lf 8265096220299510841420) (lf 1810525) (lf 1810525)) (node (lf 1117028512710705334) (lf 140753998102536) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7527046280383705464964) (lf 105564056043584) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1614019) (lf 7527172394363048755240) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1130533258238197772) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 140751447654420) (lf 3326217) (lf 3326217))) (node (node (lf 303139) (lf 6641602564839673528336) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 7084360467899201519662) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803273) (lf 107762541953080) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359067) (lf 936856480001851448) (lf 3359067) (lf 3359067))) (node (node (lf 59926403915789) (lf 6420223629252828135454) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 1135006070600597556) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 140754334629998) (lf 141303419363565) (lf 141303419363565)) (lf 1008895936393117712))) (node (node (node (lf 4630618117) (lf 918841538044854318) (lf 4630618117) (lf 4630618117)) (node (lf 66524279136309) (lf 963857190132301854) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 9150666042126304673878) (lf 1826911) (lf 1826911)) (node (lf 141303956283625) (lf 9076680866765797359628) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11745353871) (lf 1135019269370642508) (lf 11745353871) (lf 11745353871)) (node (lf 7822338331541218279556) (lf 9150548923247225389096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 137999849668628) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 1062958370958917654) (lf 3391773) (lf 3391773))) (node (node (lf 99517413499013) (lf 8264925050528321617936) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707854107422429315212) (lf 8265006131814288850990) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478797) (lf 1130517868833275972) (lf 68726792478797) (lf 68726792478797)) (node (lf 3260777) (lf 9076689904751377694788) (lf 3260777) (lf 3260777))) (node (node (lf 11745419407) (lf 7822194193255813709854) (lf 11745419407) (lf 11745419407)) (node (lf 65426781003799) (lf 9150539923744552026166) (lf 65426781003799) (lf 65426781003799)) (node (lf 16175145169) (lf 1098956382188716040) (lf 16175145169) (lf 16175145169)) (lf 819744752982736926))) (node (node (node (lf 2617434119) (lf 954870335466537012) (lf 2617434119) (lf 2617434119)) (node (lf 1466523) (lf 9150359772062875484200) (lf 1466523) (lf 1466523)) (node (lf 193520556802128) (lf 91269867290632) (lf 193520556802128) (lf 193520556802128)) (node (lf 9445872513900345131196) (lf 882783596853772302) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1187981) (lf 1117024662070427760) (lf 1187981) (lf 1187981)) (node (lf 57729259987013) (lf 7084369473998944649260) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 138004279394326) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 1153012775078117412) (lf 3326247) (lf 3326247))) (node (node (lf 127004935774343) (lf 9150404794865009737744) (lf 127004935774343) (lf 127004935774343)) (node (lf 1071978771065127054) (lf 963865986225324078) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 139104396091565) (lf 1130534361642156102) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211639) (lf 9002947965552190685254) (lf 3211639) (lf 3211639))) (node (node (lf 12953428137) (lf 9150368773764572102686) (lf 12953428137) (lf 12953428137)) (node (lf 16711868617) (lf 9298059838636526469184) (lf 16711868617) (lf 16711868617)) (node (lf 139104933028083) (lf 91263223513096) (lf 139104933028083) (lf 139104933028083)) (lf 107212987940894))) (node (node (node (lf 9597722763) (lf 954868685058244672) (lf 9597722763) (lf 9597722763)) (node (lf 450607) (lf 8855247895680004816936) (lf 450607) (lf 450607)) (node (lf 1892581) (lf 135250333057032) (lf 1892581) (lf 1892581)) (node (lf 9482761497348356702400) (lf 1153035863346249742) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1302683) (lf 7895918111459421437968) (lf 1302683) (lf 1302683)) (node (lf 15638012103) (lf 900814491930394668) (lf 15638012103) (lf 15638012103)) (node (lf 62129453998121) (lf 140748495478820) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260741) (lf 9076861023945032040484) (lf 3260741) (lf 3260741))) (node (node (lf 31338833158153) (lf 9150503874056812068880) (lf 31338833158153) (lf 31338833158153)) (node (lf 16174948557) (lf 9150449850652492824628) (lf 16174948557) (lf 16174948557)) (node (lf 16175194343) (lf 1071984265065775208) (lf 16175194343) (lf 16175194343)) (node (lf 734173610343907344) (lf 1153056758496673872) (lf 734173610343907344) (lf 734173610343907344))) (node (node (lf 12282405043) (lf 9150404802561591132190) (lf 12282405043) (lf 12282405043)) (node (lf 1558297154291384394) (lf 9298167925027583557696) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 69827109511255) (lf 1044943972181000200) (lf 69827109511255) (lf 69827109511255)) (lf 1008898686447255592))))) (node (node (node (node (node (lf 155653) (lf 1134999476013858856) (lf 155653) (lf 155653)) (node (lf 8929043885775664726162) (lf 7896071241543333707806) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810587) (lf 1135012667670364224) (lf 1810587) (lf 1810587)) (node (lf 113038991888536552793096246) (lf 1062963868517138440) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1140957195) (lf 963877535526600768) (lf 1140957195) (lf 1140957195)) (node (lf 1040415) (lf 7527091329569755938856) (lf 1040415) (lf 1040415)) (node (lf 1925351) (lf 137998104690700) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 1153056754067488782) (lf 3293443) (lf 3293443))) (node (node (lf 1302559) (lf 711647914417700880) (lf 1302559) (lf 1302559)) (node (lf 1044949476249747652) (lf 8265096202707324796972) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108807751456828358694338600) (lf 1130512369261789222) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227975) (lf 1044926379994841126) (lf 3227975) (lf 3227975))) (node (node (lf 128104447402149) (lf 954842294296150032) (lf 128104447402149) (lf 128104447402149)) (node (lf 16174948497) (lf 8855337974269622157364) (lf 16174948497) (lf 16174948497)) (node (lf 1080995317913796782) (lf 140753058881640) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 878297594512916496) (lf 9076870070726705397868) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 1597579) (lf 1135001675037114412) (lf 1597579) (lf 1597579)) (node (lf 31339772698647) (lf 9150503881753393463326) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369941) (lf 1008918475173527628) (lf 8389369941) (lf 8389369941)) (node (lf 66528440295481) (lf 140746883760140) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 17043571204107) (lf 963880284506996808) (lf 17043571204107) (lf 17043571204107)) (node (lf 46734412161093) (lf 9298059825442386935848) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 137998238924814) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 891803990382395414) (lf 3408145) (lf 3408145))) (node (node (lf 1466531) (lf 8855211853688846254096) (lf 1466531) (lf 1466531)) (node (lf 121510062301381) (lf 7527091332868290822190) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579048063144) (lf 138004279394360) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408225) (lf 1044949469739221048) (lf 3408225) (lf 3408225))) (node (node (lf 11611234445) (lf 8264898036627138740254) (lf 11611234445) (lf 11611234445)) (node (lf 12544308438262509879364) (lf 9150449851752004452406) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419363537) (lf 140754334695542) (lf 141303419363537) (lf 141303419363537)) (lf 1134996725959720976))) (node (node (node (lf 13221601413) (lf 1135002774548742190) (lf 13221601413) (lf 13221601413)) (node (lf 66524816023605) (lf 9150666011339979096094) (lf 66524816023605) (lf 66524816023605)) (node (lf 6376054815) (lf 1117015861346893920) (lf 6376054815) (lf 6376054815)) (node (lf 2072827) (lf 9002947933666353479692) (lf 2072827) (lf 2072827))) (node (node (lf 44531361898505) (lf 1080980471888609364) (lf 44531361898505) (lf 44531361898505)) (node (lf 12027664485213765386246) (lf 1080956278002286632) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449944167) (lf 138004279394324) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 1071971067906097174) (lf 3178789) (lf 3178789))) (node (node (lf 8412526037914533249156) (lf 7379508356586416799760) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027382927) (lf 7527172397661583638574) (lf 14027382927) (lf 14027382927)) (node (lf 68726792233005) (lf 1130534361507938372) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244397) (lf 9076734940747651481668) (lf 3244397) (lf 3244397))) (node (node (lf 1071952929991475342) (lf 9297933719155262193694) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16577650899) (lf 9298167919530025418806) (lf 16577650899) (lf 16577650899)) (node (lf 16577896691) (lf 91262015422472) (lf 16577896691) (lf 16577896691)) (lf 918841536971112478))) (node (node (node (lf 13356032135) (lf 878307492667850806) (lf 13356032135) (lf 13356032135)) (node (lf 1126003272882405530) (lf 7379481348182792060968) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 15101305041) (lf 138001863180296) (lf 15101305041) (lf 15101305041)) (node (lf 141304224751841) (lf 1071934784021905422) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 3556941843) (lf 138549404876924) (lf 3556941843) (lf 3556941843)) (node (lf 57729796874309) (lf 7379562415175108132908) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 138005219033110) (lf 16040911015) (lf 16040911015)) (node (lf 3211577) (lf 7674728330355460833316) (lf 3211577) (lf 3211577))) (node (node (lf 8486322024707362447522) (lf 7896071233846752313360) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535388905489) (lf 1116988373556199470) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127393965) (lf 1130531063778312272) (lf 139104127393965) (lf 139104127393965)) (node (lf 3424633) (lf 1153049061244076102) (lf 3424633) (lf 3424633))) (node (node (lf 16174653585) (lf 7527082316872943042590) (lf 16174653585) (lf 16174653585)) (node (lf 1843413) (lf 9150503900445091135552) (lf 1843413) (lf 1843413)) (node (lf 136905641205941) (lf 108856349229064) (lf 136905641205941) (lf 136905641205941)) (lf 878297596123529256)))) (node (node (node (node (lf 286739) (lf 107213659029544) (lf 286739) (lf 286739)) (node (lf 64325255864341) (lf 9298023791147809767454) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826971) (lf 8265096218100487585864) (lf 1826971) (lf 1826971)) (node (lf 136905775308983) (lf 1099005860212703240) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 42334217707533) (lf 1080969474624847936) (lf 42334217707533) (lf 42334217707533)) (node (lf 17248559293) (lf 8855256902879259574312) (lf 17248559293) (lf 17248559293)) (node (lf 1990891) (lf 1130511268005314572) (lf 1990891) (lf 1990891)) (node (lf 3482023) (lf 140748628738068) (lf 3482023) (lf 3482023))) (node (node (lf 1843359) (lf 7084306408210998558736) (lf 1843359) (lf 1843359)) (node (lf 13758980235) (lf 963864886713696300) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 1062940781927301158) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457353) (lf 1153035864956862502) (lf 3457353) (lf 3457353))) (node (node (lf 11745468587) (lf 1008885489824694288) (lf 11745468587) (lf 11745468587)) (node (lf 132506252353681) (lf 8265096207105371308084) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 1130537662727225452) (lf 62129856913489) (lf 62129856913489)) (node (lf 864780748316999696) (lf 1153056760912593012) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 1089541) (lf 878300895061114926) (lf 1089541) (lf 1089541)) (node (lf 135801968418983) (lf 9150539910550412492830) (lf 135801968418983) (lf 135801968418983)) (node (lf 1024093) (lf 1117004866230616140) (lf 1024093) (lf 1024093)) (node (lf 1693419988264484920) (lf 1153011673955860492) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 9961448974183116652550) (lf 109964250038344) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 117111747322053) (lf 8855355982071061905448) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 1044920335231418382) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 114354578456598) (lf 3277077) (lf 3277077))) (node (node (lf 88255274378863047984037892) (lf 6641611572038928285712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323533) (lf 8855256906177794457646) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052578913616040) (lf 138005084799032) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3514795) (lf 1108015258624950328) (lf 3514795) (lf 3514795))) (node (node (lf 15906218125) (lf 756691607272882206) (lf 15906218125) (lf 15906218125)) (node (lf 134704470319301) (lf 8855337975369133785142) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057856721) (lf 891789696731021320) (lf 132507057856721) (lf 132507057856721)) (lf 107212048416784))) (node (node (node (lf 1006706695) (lf 107214061682734) (lf 1006706695) (lf 1006706695)) (node (lf 11511308765289750364200) (lf 1116979577463177246) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1826975) (lf 137998104625160) (lf 1826975) (lf 1826975)) (node (lf 208915598835804) (lf 9076861010750892507148) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 1225023080250851336) (lf 1080987066810892384) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 14430052551) (lf 7084333445201925619756) (lf 14430052551) (lf 14430052551)) (node (lf 7986864231) (lf 138005084798996) (lf 7986864231) (lf 7986864231)) (node (lf 3309861) (lf 140753058463766) (lf 3309861) (lf 3309861))) (node (node (lf 88858040197222780681601030) (lf 9150395787665754980368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624729743) (lf 8855355985369596788782) (lf 13624729743) (lf 13624729743)) (node (lf 132507057873069) (lf 140750642962500) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342703) (lf 9076861041537218084932) (lf 3342703) (lf 3342703))) (node (node (lf 16174669997) (lf 7084333437505344225310) (lf 16174669997) (lf 16174669997)) (node (lf 1108007568553951430) (lf 1116992771602710582) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 127550328324104) (lf 2007157) (lf 2007157)) (lf 1080953531370700830))) (node (node (node (lf 9740061023700435124228) (lf 1008913531129298998) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12685058221) (lf 9150368779262130241576) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 138002668584968) (lf 843877) (lf 843877)) (node (lf 141304224555201) (lf 7674584203072756809742) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 47830836371475) (lf 6420178585559972954128) (lf 47830836371475) (lf 47830836371475)) (node (lf 12101532530700077023300) (lf 8855301941074556616748) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9076870068535266164902) (lf 90170355810340) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408193) (lf 8560226089090658467876) (lf 3408193) (lf 3408193))) (node (node (lf 1384489) (lf 7527172381168909221904) (lf 1384489) (lf 1384489)) (node (lf 62128917192777) (lf 7896026217641687826484) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298226494919463764140) (lf 1130537660848177232) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3391869) (lf 8707908152260916215888) (lf 3391869) (lf 3391869))) (node (node (lf 16174817425) (lf 9150395795362336374814) (lf 16174817425) (lf 16174817425)) (node (lf 1843401) (lf 9298113881832055013440) (lf 1843401) (lf 1843401)) (node (lf 9298276040563618513108) (lf 891820483057057800) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 900812295390167080)))) (node (node (node (node (lf 1204357) (lf 900827139401121836) (lf 1204357) (lf 1204357)) (node (lf 134702322573477) (lf 8265042151815214858270) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056395) (lf 9150666034429723279432) (lf 2056395) (lf 2056395)) (node (lf 1117028513516142774) (lf 140753326931976) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 112711552835717) (lf 1116999922857476160) (lf 112711552835717) (lf 112711552835717)) (node (lf 581699) (lf 7379562412976084877352) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1044920335097200652) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 1044943972181000212) (lf 3211529) (lf 3211529))) (node (node (lf 1843393) (lf 9150341744470226436112) (lf 1843393) (lf 1843393)) (node (lf 59928820162629) (lf 1080958477025542188) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388457) (lf 1130538757541249062) (lf 132506789388457) (lf 132506789388457)) (node (lf 3539285) (lf 1153052357631524902) (lf 3539285) (lf 3539285))) (node (node (lf 15772016811) (lf 1116971880881782800) (lf 15772016811) (lf 15772016811)) (node (lf 16309199059) (lf 9298167918430513791028) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792662138960) (lf 140754334613612) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 918841536031588368))) (node (node (node (lf 4630585349) (lf 900815593925050414) (lf 4630585349) (lf 4630585349)) (node (lf 16510279846) (lf 8855401012569777553438) (lf 16510279846) (lf 16510279846)) (node (lf 16980353237) (lf 1008922873220038740) (lf 16980353237) (lf 16980353237)) (node (lf 16712130805) (lf 936825693676175372) (lf 16712130805) (lf 16712130805))) (node (node (lf 11745222795) (lf 1008918479804039244) (lf 11745222795) (lf 11745222795)) (node (lf 117111747289221) (lf 8855392010868080934952) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 140747891392526) (lf 15638241445) (lf 15638241445)) (node (lf 3277079) (lf 140750642249750) (lf 3277079) (lf 3277079))) (node (node (lf 125905692598437) (lf 7527055287578597376016) (lf 125905692598437) (lf 125905692598437)) (node (lf 8117504253868195217548) (lf 7527136368864564609070) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 891820488761327684) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342691) (lf 7674737355146901635140) (lf 3342691) (lf 3342691))) (node (node (lf 3154436111) (lf 7084324430306089467934) (lf 3154436111) (lf 3154436111)) (node (lf 134705007206597) (lf 9150503894947532996662) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175177937) (lf 140746883694600) (lf 16175177937) (lf 16175177937)) (lf 878296495940796446))) (node (node (node (lf 1543626759) (lf 900827139937992756) (lf 1543626759) (lf 1543626759)) (node (lf 1548443) (lf 7527046293573482151976) (lf 1548443) (lf 1548443)) (node (lf 193520556818524) (lf 16844505096) (lf 193520556818524) (lf 193520556818524)) (node (lf 141304224653501) (lf 738668406630432782) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1187983) (lf 1135030264486920288) (lf 1187983) (lf 1187983)) (node (lf 8486466154191170060422) (lf 8264952087519248678956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 16844783638) (lf 7986798631) (lf 7986798631)) (node (lf 3227943) (lf 7231871364596804927524) (lf 3227943) (lf 3227943))) (node (node (lf 100617059377319) (lf 7527091316375616405520) (lf 100617059377319) (lf 100617059377319)) (node (lf 999913480043151502) (lf 8855392014166615818286) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507057823949) (lf 1130531063107223622) (lf 132507057823949) (lf 132507057823949)) (node (lf 3178869) (lf 1153056757691367492) (lf 3178869) (lf 3178869))) (node (node (lf 12953444497) (lf 7895990176750040891422) (lf 12953444497) (lf 12953444497)) (node (lf 1761493) (lf 8265042170506912530496) (lf 1761493) (lf 1761493)) (node (lf 66528305913909) (lf 936838887815544840) (lf 66528305913909) (lf 66528305913909)) (lf 1135014319085289502))) (node (node (node (lf 9740205152083120300038) (lf 900827140743299136) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 532527) (lf 7527082322370501181480) (lf 532527) (lf 532527)) (node (lf 876611) (lf 138004547862536) (lf 876611) (lf 876611)) (node (lf 1157563659344150720) (lf 1153029266276384782) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 10256777044239291965458) (lf 7379409277394614468624) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 128106595147973) (lf 7527172396562072010796) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731139051561) (lf 1130531060825522212) (lf 57731139051561) (lf 57731139051561)) (node (lf 3178821) (lf 9076734923155465437220) (lf 3178821) (lf 3178821))) (node (node (lf 31338833174537) (lf 900799098767605776) (lf 31338833174537) (lf 31338833174537)) (node (lf 12396716465226405969936) (lf 7527136372163099492404) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13503521126143666995246) (lf 140754334384208) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3506557) (lf 9076861048134287851600) (lf 3506557) (lf 3506557))) (node (node (lf 1080969475363537040) (lf 7527091324072197799966) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 778333) (lf 963875881829974080) (lf 778333) (lf 778333)) (node (lf 9298276040562678857908) (lf 1107993268392067080) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 918841537642201128)))) (node (node (node (node (lf 1204359) (lf 1008900885470511148) (lf 1204359) (lf 1204359)) (node (lf 134152566751396) (lf 900806795349000222) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510321749) (lf 8855392030659290234956) (lf 6510321749) (lf 6510321749)) (node (lf 1112522164304265398) (lf 639588116658765836) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 918828891648401546) (lf 105561572532288) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1630403) (lf 7822320299542938452008) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1130537656284774412) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 1108015258624950292) (lf 3195149) (lf 3195149))) (node (node (lf 319523) (lf 6715389541134645952528) (lf 319523) (lf 319523)) (node (lf 100344827939109294114947140) (lf 8264952088618760306734) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803241) (lf 138001863180344) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391835) (lf 1044942872669356088) (lf 3391835) (lf 3391835))) (node (node (lf 164929764360204) (lf 6715371534432717832222) (lf 164929764360204) (lf 164929764360204)) (node (lf 8929188018558074372242) (lf 7379562420672666271798) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194349) (lf 1130538762775740532) (lf 16175194349) (lf 16175194349)) (lf 1008913528579162128))) (node (node (node (lf 2483200005) (lf 954870335063883822) (lf 2483200005) (lf 2483200005)) (node (lf 35737953558569) (lf 8855446048566051340318) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510338135) (lf 1080981566769725526) (lf 6510338135) (lf 6510338135)) (node (lf 17249018101) (lf 1153029266142167052) (lf 17249018101) (lf 17249018101))) (node (node (lf 6420178585566483398790) (lf 112161125810252) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8412634141899923931268) (lf 963862687690440744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 16844783636) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 1071965570347876374) (lf 3440925) (lf 3440925))) (node (node (lf 125906229502117) (lf 8855220860888101011472) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707854109071898083468) (lf 8855301942174068244526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792478765) (lf 1044942876092203076) (lf 68726792478765) (lf 68726792478765)) (node (lf 3309929) (lf 1153030369411907652) (lf 3309929) (lf 3309929))) (node (node (lf 16040452263) (lf 7895981169550786134046) (lf 16040452263) (lf 16040452263)) (node (lf 65427317907479) (lf 8855401025763917086774) (lf 65427317907479) (lf 65427317907479)) (node (lf 17248952529) (lf 140747017928712) (lf 17248952529) (lf 17248952529)) (lf 864780749256523806))) (node (node (node (lf 4764917767) (lf 1008905283517022260) (lf 4764917767) (lf 4764917767)) (node (lf 2056371) (lf 9297933724652820332584) (lf 2056371) (lf 2056371)) (node (lf 1843423) (lf 137999849668616) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345000124) (lf 891790796242731022) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14026940557) (lf 1135039058432458864) (lf 14026940557) (lf 14026940557)) (node (lf 40136939708425) (lf 7379517379178834346028) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 129752774836246) (lf 15638257863) (lf 15638257863)) (node (lf 3457325) (lf 936838887815708708) (lf 3457325) (lf 3457325))) (node (node (lf 100617059360903) (lf 819734305474789392) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770662473870) (lf 8855446057362144362542) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057627309) (lf 1130537660177088582) (lf 132507057627309) (lf 132507057627309)) (node (lf 3252619) (lf 9076734941847163109446) (lf 3252619) (lf 3252619))) (node (node (lf 11611218065) (lf 9297942726354516951070) (lf 11611218065) (lf 11611218065)) (node (lf 1761481) (lf 900825487046672448) (lf 1761481) (lf 1761481)) (node (lf 139104664576181) (lf 891803990382395400) (lf 139104664576181) (lf 139104664576181)) (lf 774711497837576227))) (node (node (node (lf 11476787339) (lf 954868679756505152) (lf 11476787339) (lf 11476787339)) (node (lf 450591) (lf 9150395800859894513704) (lf 450591) (lf 450591)) (node (lf 1925349) (lf 138005219033096) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 1153049057485979662) (lf 3187075) (lf 3187075))) (node (node (lf 1269907) (lf 8264852992934283558928) (lf 1269907) (lf 1269907)) (node (lf 14027399365) (lf 8265060173910305767468) (lf 14027399365) (lf 14027399365)) (node (lf 66527500509225) (lf 140754334023716) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293509) (lf 1153051257985663012) (lf 3293509) (lf 3293509))) (node (node (lf 57728185999397) (lf 9298077826646756917264) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027432081) (lf 9298023803242437673012) (lf 14027432081) (lf 14027432081)) (node (lf 132507192058031) (lf 1130534363923857512) (lf 132507192058031) (lf 132507192058031)) (node (lf 878288798419763216) (lf 9076861061328427384936) (lf 878288798419763216) (lf 878288798419763216))) (node (node (lf 12148170899) (lf 819742002056183838) (lf 12148170899) (lf 12148170899)) (node (lf 1827037) (lf 1008911878103760960) (lf 1827037) (lf 1827037)) (node (lf 69827109511223) (lf 1098987168514752520) (lf 69827109511223) (lf 69827109511223)) (lf 1008913530189774888))))) (node (node (node (node (node (lf 155655) (lf 1135014319756378152) (lf 155655) (lf 155655)) (node (lf 1482805) (lf 8265006123018195828766) (lf 1482805) (lf 1482805)) (node (lf 1827027) (lf 8855355999663247949896) (lf 1827027) (lf 1827027)) (node (lf 136905775538359) (lf 1098992666072973320) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3020005387) (lf 1008911880586788928) (lf 3020005387) (lf 3020005387)) (node (lf 1581121) (lf 7822239234749645635624) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1130494775330652172) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 114354578178068) (lf 3350935) (lf 3350935))) (node (node (lf 122056462254222) (lf 6346436645261274316816) (lf 122056462254222) (lf 122056462254222)) (node (lf 1663051) (lf 954857687458938924) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 1130517866820010022) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260743) (lf 140748628885542) (lf 3260743) (lf 3260743))) (node (node (lf 15637749927) (lf 963849493550907408) (lf 15637749927) (lf 15637749927)) (node (lf 132505178579145) (lf 9150485879449511854132) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 140754334580840) (lf 1974385) (lf 1974385)) (node (lf 810737552788455440) (lf 9076897092324469669996) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 1335443) (lf 1135014320024813612) (lf 1335443) (lf 1335443)) (node (lf 65424767508519) (lf 918821193858514974) (lf 65424767508519) (lf 65424767508519)) (node (lf 761941) (lf 9150666036628746534988) (lf 761941) (lf 761941)) (node (lf 66528306077753) (lf 6125057699778824273932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 25840603766799) (lf 1008916280780783688) (lf 25840603766799) (lf 25840603766799)) (node (lf 97926681079912863791333380) (lf 900812292907139112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1130494775464869902) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 936839987327189014) (lf 3457297) (lf 3457297))) (node (node (lf 1351717) (lf 9150359758868735950864) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 7822239238048180518958) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855486620552901755048) (lf 129752774836280) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440993) (lf 1098992666072973368) (lf 3440993) (lf 3440993))) (node (node (lf 11611185293) (lf 8855193846986918133790) (lf 11611185293) (lf 11611185293)) (node (lf 12544308438262509879316) (lf 9298023804341949300790) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17248952559) (lf 747674506507681800) (lf 17248952559) (lf 17248952559)) (lf 1135014318145765392))) (node (node (node (lf 13221798021) (lf 1135014320159031342) (lf 13221798021) (lf 13221798021)) (node (lf 66524279119913) (lf 9298239963929923944478) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843423) (lf 1135030259856408672) (lf 1843423) (lf 1843423)) (node (lf 2056435) (lf 9076734909961325903884) (lf 2056435) (lf 2056435))) (node (node (lf 44531361882121) (lf 116561319805012) (lf 44531361882121) (lf 44531361882121)) (node (lf 12027736542807803314182) (lf 9298275998224501112872) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986815079) (lf 129752774836244) (lf 7986815079) (lf 7986815079)) (node (lf 3195173) (lf 1098992666072973334) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113556504708) (lf 7527082309176361648144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040845521) (lf 9150485876150976970798) (lf 16040845521) (lf 16040845521)) (node (lf 110016382146554406048989228) (lf 1098986071620747332) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3211631) (lf 1153035866970128452) (lf 3211631) (lf 3211631))) (node (node (lf 11745468585) (lf 774706005782396958) (lf 11745468585) (lf 11745468585)) (node (lf 14967038151) (lf 1008906380545622070) (lf 14967038151) (lf 14967038151)) (node (lf 16443662547) (lf 107756703105032) (lf 16443662547) (lf 16443662547)) (lf 954870333990141982))) (node (node (node (lf 22541129293831) (lf 900827140072210486) (lf 22541129293831) (lf 22541129293831)) (node (lf 12953559221) (lf 7527055300772736909352) (lf 12953559221) (lf 12953559221)) (node (lf 17248821457) (lf 108862053597192) (lf 17248821457) (lf 17248821457)) (node (lf 141304224751809) (lf 1098956382188781582) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 3556941829) (lf 138551552360572) (lf 3556941829) (lf 3556941829)) (node (lf 44535120437257) (lf 7527136367765052981292) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 17181925398) (lf 16577781959) (lf 16577781959)) (node (lf 3277113) (lf 8781532974780047196196) (lf 3277113) (lf 3277113))) (node (node (lf 8486285992611741450374) (lf 8265006115321614434320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192781) (lf 1135002772065714222) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167116) (lf 1062963871671484496) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3449251) (lf 9076861042636729712710) (lf 3449251) (lf 3449251))) (node (node (lf 12953395345) (lf 7822230222052832739358) (lf 12953395345) (lf 12953395345)) (node (lf 16711852233) (lf 918839885556187200) (lf 16711852233) (lf 16711852233)) (node (lf 136905641074869) (lf 114354578456584) (lf 136905641074869) (lf 136905641074869)) (lf 819747502097350696)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783720904101576748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987297813) (lf 864777998329970718) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728715) (lf 954873080621727816) (lf 1728715) (lf 1728715)) (node (lf 135805995245751) (lf 1108013059601661960) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5167751181) (lf 1080971125838446656) (lf 5167751181) (lf 5167751181)) (node (lf 2105537) (lf 9150404808059149271080) (lf 2105537) (lf 2105537)) (node (lf 1925315) (lf 1130512367516958732) (lf 1925315) (lf 1925315)) (node (lf 3514795) (lf 114354578456596) (lf 3514795) (lf 3514795))) (node (node (lf 15100797073) (lf 7379454313390888255504) (lf 15100797073) (lf 15100797073)) (node (lf 1925323) (lf 8855446056262632734764) (lf 1925323) (lf 1925323)) (node (lf 136904835915977) (lf 1130533259983028262) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490125) (lf 1153049059096592422) (lf 3490125) (lf 3490125))) (node (node (lf 11611234443) (lf 9298239956233342550032) (lf 11611234443) (lf 11611234443)) (node (lf 8855446076609772716176) (lf 954862085505450036) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129722695761) (lf 1108015261108060268) (lf 62129722695761) (lf 62129722695761)) (lf 878307490117713936))) (node (node (node (lf 872488965) (lf 819750794189783086) (lf 872488965) (lf 872488965)) (node (lf 12282380454) (lf 9298113863140357341214) (lf 12282380454) (lf 12282380454)) (node (lf 15101305037) (lf 8855446078252865290324) (lf 15101305037) (lf 15101305037)) (node (lf 1693419988130267192) (lf 747674507715854348) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 10671497359) (lf 954875284275494988) (lf 10671497359) (lf 10671497359)) (node (lf 112713432342661) (lf 9150503887250951602216) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 1130531059349127182) (lf 15906709733) (lf 15906709733)) (node (lf 3326229) (lf 891820483057057814) (lf 3326229) (lf 3326229))) (node (node (lf 88255274414891845003001860) (lf 6715398548333900709904) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306960629957) (lf 9150404811357684154414) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 138005219033144) (lf 7449976939) (lf 7449976939)) (node (lf 3539297) (lf 140753461166136) (lf 3539297) (lf 3539297))) (node (node (lf 130303739076749) (lf 6420241643651337650206) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832804037) (lf 9150485880549023481910) (lf 14832804037) (lf 14832804037)) (node (lf 16175177961) (lf 936825693675814920) (lf 16175177961) (lf 16175177961)) (lf 756694358199435294))) (node (node (node (lf 1543577607) (lf 819754099167117364) (lf 1543577607) (lf 1543577607)) (node (lf 11511308769138242404392) (lf 1134993975972691998) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1843297) (lf 85221680726024) (lf 1843297) (lf 1843297)) (node (lf 208915598770268) (lf 1153051256375050252) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 1225023080250834952) (lf 1080987068958376032) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 15503794375) (lf 9150368781461153497132) (lf 15503794375) (lf 15503794375)) (node (lf 7449927751) (lf 138005219033108) (lf 7449927751) (lf 7449927751)) (node (lf 3326245) (lf 1108015258624950294) (lf 3326245) (lf 3326245))) (node (node (lf 88859811084653856798556166) (lf 9297969740255699828752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966907023) (lf 9150503890549486485550) (lf 14966907023) (lf 14966907023)) (node (lf 139104127639757) (lf 140754334285892) (lf 139104127639757) (lf 139104127639757)) (node (lf 3408241) (lf 1153051260133146692) (lf 3408241) (lf 3408241))) (node (node (lf 12953444521) (lf 7379481342685233922078) (lf 12953444521) (lf 12953444521)) (node (lf 15101255893) (lf 1135007170112225334) (lf 15101255893) (lf 15101255893)) (node (lf 68727329415221) (lf 17180049416) (lf 68727329415221) (lf 68727329415221)) (lf 1080971123556745246))) (node (node (node (lf 9740205138888510980100) (lf 100066497904694) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16980091061) (lf 783718702595293224) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 127553751547912) (lf 942181) (lf 942181)) (node (lf 141303956250817) (lf 1153011674090078222) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 47832447049751) (lf 6641539514444890226704) (lf 47832447049751) (lf 47832447049751)) (node (lf 12101532530700077006856) (lf 9150449846254446313516) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1908841) (lf 137999715598372) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 8707800041680603316260) (lf 3506497) (lf 3506497))) (node (node (lf 31338833174565) (lf 7822320286348798918672) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750363153) (lf 8264961099116549947444) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 1107999867945271376) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 9003056057440805912656) (lf 3416479) (lf 3416479))) (node (node (lf 864786797510852752) (lf 9297969747952281223198) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 2040033) (lf 954868682575216704) (lf 2040033) (lf 2040033)) (node (lf 9298276040563618513076) (lf 936856480001851400) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 900827139132686376)))) (node (node (node (node (lf 1335429) (lf 918828892922937388) (lf 1335429) (lf 1335429)) (node (lf 103366241173668) (lf 8855337962174994251806) (lf 103366241173668) (lf 103366241173668)) (node (lf 1663131) (lf 9298239987019668127816) (lf 1663131) (lf 1663131)) (node (lf 1117028513516011702) (lf 140753461166088) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 774698310208405636) (lf 1135012670153392192) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 614467) (lf 8265006128515753967656) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1130531059214909452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260681) (lf 1044949469739221012) (lf 3260681) (lf 3260681))) (node (node (lf 15101075601) (lf 9297915697060171284496) (lf 15101075601) (lf 15101075601)) (node (lf 44535388872717) (lf 1116987274044571692) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899561) (lf 140748629696550) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408215) (lf 1153056755678101542) (lf 3408215) (lf 3408215))) (node (node (lf 8633859947400709554314) (lf 1134986279391297552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916691) (lf 1008905281033994292) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792527921232) (lf 1130537662861443182) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 954852740864573456))) (node (node (node (lf 1409392645) (lf 900827139535339566) (lf 1409392645) (lf 1409392645)) (node (lf 35737953558581) (lf 9150548917749667250206) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353229) (lf 1117009264277127252) (lf 16980353229) (lf 16980353229)) (node (lf 17249018103) (lf 140746884055052) (lf 17249018103) (lf 17249018103))) (node (node (lf 10671480967) (lf 1080976073842098252) (lf 10671480967) (lf 10671480967)) (node (lf 125907840311429) (lf 9150539916047970631720) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443613413) (lf 140754333843470) (lf 16443613413) (lf 16443613413)) (node (lf 3293463) (lf 936857579513495574) (lf 3293463) (lf 3293463))) (node (node (lf 99517145063557) (lf 7822203192758487072784) (lf 99517145063557) (lf 99517145063557)) (node (lf 8707800064226900869260) (lf 7822284274044454305838) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 1130512371275055172) (lf 1941613) (lf 1941613)) (node (lf 3178857) (lf 8560181070686570725444) (lf 3178857) (lf 3178857))) (node (node (lf 61026049777679) (lf 7379472335485979164702) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653364932) (lf 918834387998048310) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419314385) (lf 738668406630367240) (lf 141303419314385) (lf 141303419314385)) (lf 783715955963707422))) (node (node (node (lf 2617368583) (lf 918833290969448500) (lf 2617368583) (lf 2617368583)) (node (lf 2056381) (lf 7822194198753371848744) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348688) (lf 90170355646472) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139104664527037) (lf 747675606019391502) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14026940559) (lf 123153758814275) (lf 14026940559) (lf 14026940559)) (node (lf 1646665) (lf 9297969755648862617644) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 138001863180310) (lf 6912794663) (lf 6912794663)) (node (lf 3260711) (lf 7674593222366639472676) (lf 3260711) (lf 3260711))) (node (node (lf 100616656707719) (lf 8264961079325340647440) (lf 100616656707719) (lf 100616656707719)) (node (lf 1071971074081079438) (lf 954858786970566702) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507057823917) (lf 1062958374113345606) (lf 132507057823917) (lf 132507057823917)) (node (lf 3228021) (lf 8560226107782356140102) (lf 3228021) (lf 3228021))) (node (node (lf 16174817455) (lf 8264925058224903012382) (lf 16174817455) (lf 16174817455)) (node (lf 15101255881) (lf 8855337980866691924032) (lf 15101255881) (lf 15101255881)) (node (lf 68727329169461) (lf 1044925280483049480) (lf 68727329169461) (lf 68727329169461)) (lf 89620801896478))) (node (node (node (lf 9740205152083120300036) (lf 918839888039215168) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 532511) (lf 7822230227550390878248) (lf 532511) (lf 532511)) (node (lf 942147) (lf 138004682096648) (lf 942147) (lf 942147)) (node (lf 1157563658807279808) (lf 9002947934765865107470) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10256777044238822162438) (lf 7526983229984559317008) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 14027399367) (lf 7896107278036934131756) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642313) (lf 1062939682415673380) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195205) (lf 1153035864822644772) (lf 3195205) (lf 3195205))) (node (node (lf 57728185999399) (lf 8265060158517142978576) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027432137) (lf 7822284277342989189172) (lf 14027432137) (lf 14027432137)) (node (lf 16175194347) (lf 1062977065811017832) (lf 16175194347) (lf 16175194347)) (node (lf 3539325) (lf 1153051260938453072) (lf 3539325) (lf 3539325))) (node (node (lf 1080969475363504272) (lf 8264961087021922041886) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 778323) (lf 8855446067257749012544) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 140750642249736) (lf 2023543) (lf 2023543)) (lf 954870334661230632)))) (node (node (node (node (lf 1335431) (lf 1008913530458210348) (lf 1335431) (lf 1335431)) (node (lf 1098981675319574692) (lf 7822338308443889827870) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510321741) (lf 9150539935839179931724) (lf 6510321741) (lf 6510321741)) (node (lf 2039929) (lf 9002650696090946486284) (lf 2039929) (lf 2039929))) (node (node (lf 918828891447050372) (lf 107215269642304) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1663171) (lf 8265042157312772997160) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 140747891376140) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 140753998102548) (lf 3244301) (lf 3244301))) (node (node (lf 1351843) (lf 7084324422609508073488) (lf 1351843) (lf 1351843)) (node (lf 100344827939109294114947084) (lf 810743598894448686) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789159081) (lf 138001997414456) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440987) (lf 140750642249784) (lf 3440987) (lf 3440987))) (node (node (lf 164933992292364) (lf 7084306415907579953182) (lf 164933992292364) (lf 164933992292364)) (node (lf 1744981) (lf 7527136373262611120182) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 140753864188020) (lf 141303419363561) (lf 141303419363561)) (lf 1080971122617221136))) (node (node (node (lf 4630683653) (lf 1008901984982138926) (lf 4630683653) (lf 4630683653)) (node (lf 66524816023607) (lf 9150593953745941037086) (lf 66524816023607) (lf 66524816023607)) (node (lf 8523620447) (lf 1135024762298269782) (lf 8523620447) (lf 8523620447)) (node (lf 16712114409) (lf 7674737324360576057356) (lf 16712114409) (lf 16712114409))) (node (node (lf 1187857) (lf 112163273293900) (lf 1187857) (lf 1187857)) (node (lf 8412670170696942895236) (lf 9150593959243499175976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 138001863180308) (lf 16443547813) (lf 16443547813)) (node (lf 3473693) (lf 1107994367903711254) (lf 3473693) (lf 3473693))) (node (node (lf 6641602578041397330052) (lf 9297942718657935556624) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027415751) (lf 9150449847353957941294) (lf 14027415751) (lf 14027415751)) (node (lf 68727060930637) (lf 1130531062973005892) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342697) (lf 8560226106682844512324) (lf 3342697) (lf 3342697))) (node (node (lf 16040452239) (lf 8264916051025648255006) (lf 16040452239) (lf 16040452239)) (node (lf 65426780905495) (lf 9298122883533751631926) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445818464107210014928) (lf 108856348934152) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 878307491057238046))) (node (node (node (lf 4765048839) (lf 1008913530995081268) (lf 4765048839) (lf 4765048839)) (node (lf 1400987) (lf 774711503340535848) (lf 1400987) (lf 1400987)) (node (lf 15101321425) (lf 10402332680) (lf 15101321425) (lf 15101321425)) (node (lf 9445872513899808129212) (lf 936826793187524622) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1712273) (lf 1135039060579942512) (lf 1712273) (lf 1712273)) (node (lf 57729796874311) (lf 7527091331768779194412) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 138004547862550) (lf 15638257831) (lf 15638257831)) (node (lf 3506477) (lf 1044925280483213348) (lf 3506477) (lf 3506477))) (node (node (lf 127005875364007) (lf 7379562399781945344016) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712209) (lf 9150593962542034059310) (lf 1712209) (lf 1712209)) (node (lf 139104127590605) (lf 1130538759688732742) (lf 139104127590605) (lf 139104127590605)) (node (lf 3277175) (lf 1153035867104346182) (lf 3277175) (lf 3277175))) (node (node (lf 16174653609) (lf 783713205037154334) (lf 16174653609) (lf 16174653609)) (node (lf 2040023) (lf 7822338327135587500096) (lf 2040023) (lf 2040023)) (node (lf 139104933028069) (lf 1044926379994693640) (lf 139104933028069) (lf 139104933028069)) (lf 774711505823563816))) (node (node (node (lf 13624270987) (lf 954870336271843392) (lf 13624270987) (lf 13624270987)) (node (lf 1040439) (lf 9297969753449839362088) (lf 1040439) (lf 1040439)) (node (lf 1990885) (lf 17181138952) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 9076861011850404134926) (lf 3195139) (lf 3195139))) (node (node (lf 1269899) (lf 8855148803294062952464) (lf 1269899) (lf 1269899)) (node (lf 128107132035269) (lf 9150503889449974857772) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820872) (lf 91269867438118) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3342661) (lf 1153052357497307172) (lf 3342661) (lf 3342661))) (node (node (lf 57727112224777) (lf 918813497277120528) (lf 57727112224777) (lf 57727112224777)) (node (lf 16174948553) (lf 864790092957876276) (lf 16174948553) (lf 16174948553)) (node (lf 16175194287) (lf 1130537662458789992) (lf 16175194287) (lf 16175194287)) (node (lf 756694357259911184) (lf 1153052362060709992) (lf 756694357259911184) (lf 756694357259911184))) (node (node (lf 16308936883) (lf 7379562407478526738462) (lf 16308936883) (lf 16308936883)) (node (lf 1810643) (lf 1080969472141819968) (lf 1810643) (lf 1810643)) (node (lf 66528440148023) (lf 1107994367903711240) (lf 66528440148023) (lf 66528440148023)) (lf 1080956280485314600))))))
set_option maxRecDepth 524288 in
private def p27752 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x876110825104393f360328fcca03b047c021813e8beb0c241aa45f18bea11fc2f8501b8852023434185452033067c3b986dd8ea61b725f6c5d30baa2fb203fc35b06a601fc05e50178992141280ac4c1028d01ee03d8096a02717142f74e43811a390a23ec47b08fa1612808c6eb0e7d04b608d8039033604b2807c07b0179403603d809a8c37191433a46178c2e121c30d500b81fe02620c7c123031e00aa755c0531d5540261138150a00f007c24b500589ae400e14a82c6a0030a5402f82c89fff07ec1324ff98242139424b4fe782a23b26378869292933b244a785d112913b262e985d513053b1603886c78d8e3af63b586949d771bc439b4eab852a0b1c0388ea78e021da43494ea185d60b7c6344e87892e191c2e484189ccf0c04291476d89b21492344c76d0d121d9639284548c571dc4315868b8d161d92153c293054d39963628e638ed21c02730c405082e0cd272fc11b025939663238e589cbb0ba448746c98526127c17282a68d3f1a7c3644e598b8e106272bc209094200f409746e3849a1b443b486e29cab17ac32e46ef8896041a04ec09d00260282373c433055a0cd2341c5450c9d1a06395872d0ddd197e21b865e88cb191432e865f0b8a12dc24b43b5801e1a0433f41c189660ae20b5c4b5030a149a034c4a102590026063804f00a601340e08eb71cba00241a48ebc8013013c0e08053018e3adc004861f1d8211a414785bd0cf1002602781c100a6012c0288ea5009a39740dd8fbf1d7213140638eb7017e0024760828f0b7a07da004c04f0382014c02580511d4a013472e81bb1f7e3ae40638eb702d6019c03480bf001200040c18ea11d56128428287390e761a0434186c70dce04b4127819903360a1c0fa85b51d750706063806700d2013c028804d00960ed472f8ea71fce04842758fbf02ce3b0c0c18ea31d5a070423283511d89070614e804b0c4a3b241e482d505e63ac40e08e8688cb3b0c26284a11d5a002400085050e721a04363812f04123a1a1dac04f00a2013472b83b5009e01341a283431cc90ed6275804f009a012c1da8fbf08ca0d1473344658096048427583b502ce060c7df816b00ce01a405f804f009a002400083451cc2395472c84c50942141439c873b0d021a0c36386e7025a093c0cc819b050e07d42da8e62876b13ac027804d009606ec1da861f08ca05547348e679cc2399c72c4e698b760be42954e67853a189473482f70d9f0f2416a44658c3e13ac0908169030e39847338e58876b06ec275806700d2012c1da8155053a0bdc16a83df15450ed6275812100ce01a405f804f009a012c2328169030e060c73086cf1ca90eb61d683b508313f1e22781189f7f048426f818702cd0706104808b1f8d01f603e81c1017911be302846f0a093afe21983389cb707ec11846e59fe21b92652c19903e92b760448adc99471d24373416b8446031c0338069009e0144029804d009600240008fbf19463adc72e8eaf1d4a06ec090816b02c611ec24284c309d2137c0c18ebf1d723a8475584a10c4a141439c86810d8e04b40cc819b1ff23aea651c223009e0144026804b19463a9c7f38fd89947088c05f804f00a2013472b8465853a013c026804b024213ac7ec81691cb60bc416a833f068a0d046528ca303a611947fec3c308313fde14d8ff69ff70a6c08f804700553fe619385b50ad53fde1608377057d3fd621984189fe7099c08c446588ca0c941c74fef8982011c15e46fd8e421bf27dfcfbf0446031c027805100a6012c7f78eb71fb23a9a7f7cfbf0446019c034804f00a2014c0258ff31d4a04840b5816309d2139426f81831d7e3af475c8ea11fde3aaa7f9c2231f7e013c028804d00963f6472bc3451cad3fc63b586c69fdf18943674fe98b8a18627dfc223018e019c034804f00a2014c026804b1fce3fa41a283431cae399409084eb02d2061c0c18e611caa3964367861f1ccf18943138e691cce17141e486188d9f131424f800900023efc282808d0e7e04b4343c6870d9d020607f80809fdb02fc08c4feb837209927f4ce5d03763a927f3ce5f03763a9a7f2c42f06120de419a4e5b8376396a7f1c12102d53f862e886890eda3e6a7efc76d0d123f7639284589fb73f2422b4fd9824213ac0b5469f8eba1a7a7dfc4c51f7d1ab635680ea9faf127c25285969fab1d2435647458eba1d127e9c43104de3f46322865e9f9f1dac37b4fcd89d605a27e5c6bb0e493f2636087249f8f002c0048001095a0a9c09786fd0e421b327e2c43706753f0e37087670d793f060858be69f7f002c000849f054e14147dec6f70ed61ce2599c27905062cca7ddc6e10ece1dc27dcc4db0a4514b623d86148a5714ac23d852c9f6f1a3c3ba475189c218523a7c76d0a821a243a785968d1b1a343a84fb584b207127d9c123024a09927d8c64504e215943304faf885a3eb62e9864c9f571bb435dc76f0d753ea614f82a108313e9e2168fa58a82193a7d1c1fb031b063413682649f4310b40804f9f8d821bb27cec13103ed3e6e216864c9f3312f415f47318d8a1bc63b486d08d231a44378467d8cfa1cc423c4f97826e062a7cac5930c9e1d3c360c76f0ed91a3e34786c09f2702247c8c10301962bfe35d876f0d49249e7c88aff0116249a7c8c089011e25ea22dc4230201116622d83f508b13e3e29a825f0831) (q (ReplayFast.packedGroup 6 0x14bc15f81508d47133476b8edd1baa3bb404284dd053a019c16b82d507721c043518ef30da21b3c77a46d182ea014426a862320d91a8e042806705ae3bb426e84b10d46148a266c6d11baa3bb404280651dba137403382d7053a0b541dc86cf1dea3a8c114804f20b6061c82c90770a5640b47788ee50b5e3bcc1498eef0b86188c006c4cd00191cce10686230d550d6e3b58742810b1b44042435786ae10241ad46d1a0de3bb2355c1750d43089c37180768cff02b4163c7690d4102160428dd4857f15d436d86eb0e99021677587331dae3a8c776806705ba3b94259829b1dba05d482f805f023a0a5416b90750da61b443b587690cfe1aac34982c700da0afc0228e891c52038404247598db6176437587588e673bb426f806705ae061c29484b31dca0b746ea400d8a5e18143ad87610ed61bac39986b908f2003407b46af84520ecc1638ef30d5e170c31186eb0ec21812163c39f07663a2477980e12085019e7768067058e019476b80631cda3754025801100363b74839817520be18e40398ef50d32414403b50739dae3b74751907309aa134477a8ef10b4641ea835c4dd20d541ee26e82fb0792148c23f8612a0e705d4112811d09ba3f9c0a880bf01821b4471487690d2601cc01a8ee5096641dc17a852303be025a163c067058e3bb281ac0db03612e0624285248df7171430946f78dee420a356c0a71d550b1e6ea8eeb1d460b1c76e804b20be0c041f883dd07d23b94839905f1dba0a5402584df1d1203843568ef5077e08a481a46ad9d123b7483d8b810df63bcc3a4820d07461ab283dce8917023bcc25483a305512e0625885c50be617b430c81fb04de085a163cea31baa3bac1638edd0096417c5c090739dae05d40398ec920e92e0676e84df205a3bcc744821d041a41cc31c83df1dea0efc5c042c782da3a8c6ea8edd0096417c03986990e421b641639075844a4192033c0671ba93f360908fcca0db01dc2e1860520f61b6a382c29b057d1bde05690250e091ac637b876b00be41b2162c7690d61019e77680670589416e26e8499030e420483b905aa0e308940a8506185360114845505ba0b63bba82ec1b30ae9416e2528ee4a06f0c241ac4067a0de019a03bc11d00ed1d2e02990888e03089475140a18a5e151a042c085001d019e05090710142019c0b6907520b23bc426f812102da059c0d98eeb20c24214267874b1ddd02860508051009a40dc76b40a1a0be02843808eeaa06f0cc47364701a0b601ca198c1bb1f7d028605f905d0e0200b401a90371dca0cc40d680a0a1271224245802aa0bb014c82e8ef51dde424c76b8ea3212b0a54115903320ca423682887088e03417477a80530e024232849d05d1dea134c0298fbf20b206cc8428ef10e971c2429787210e9615d42c38ef721230a3c2358678a11f014c039508d89a6400a845c3310579417682e908aa0d712cc83550878892106282ed0871dae014482e9088a0a74014380d0530e01421e843908b9dd61b3e14e84db05f61b3a843c053210e422682f8072a10f014c34d86eb0e16421682c8ef12107133c8015081830e16bc292507f845a0992163c1871dad0b1677682c7058941f617a8526a0f71bac3b050798ed61ccc23c5061895e05b48304169824205a2163d06f058d41de26e82f5096614a2163c2c702da41d617d90738d4614aa838ced702ea3b72001c003015941be3208ef6858f0b1c76e506d8e064012351c5b91ded0b1e7758053052a05b40ba8ed70242137c0b39059037606cc7788e6d099e0b1c38087050ed21d7434986a3015a000c0375009823a014403bc4d5201101d603a800100ed41ae17a8522a0d30a4c01a82a8a0cf3bcc1068e88a0c314942d58ef6858b3bb483082c4a0c706541324ebd9d7a1bda830cea3009e01d482dc6930ed21ac426e829d05f60b541e48ef51d46416c1148edca0b7137414e82fb05aa3a8c02783b901ee038474442c59dd63bb4029905f00e21a6439086d920b6088c8328ed709be418430f869b0dd61c2c14a8ea320663bd483184cf1de23bdc2cf906702aa149423f82c4a0cf0a542c2848d058b0b141dc8612a0cb047426b8150a0b7014c82f80710d361bac385905b200a3b5a830d05f20c23bd42698eaaa0c3418476b805320be01c434c87210dd218e482d82231dba093c1439063099e3bc477b846b0b3e19e2831d05f1d55416e26f812120b54186029905f20ba01c282fc0311d113f9e08e82251fce01d282ec69b0dd61c2c802505b830e05a282cc1bd1f7d40ee81d86daa0430894313820d0dc6408282bc011004212f41d982bea0ab411403950538ed21a4c03941ab8356069413250518e421b62827c48d0b09413624d8504a0971414824d003208f398c39b50458d361bac3859002a08708340755041852a0b122e0c4c70302181412685c1040e17ca81ad033206a03da7ccc29b1f31001602780f7000a01ca81fc03500e540f61159020a0771bac39f8500a0730b5c1798505093e3b9281bc033005e38a281ac6b50e0d40ce26983bf059140c680b80530e7a01cc817c7210d3140b6258863f0a51395e08d8e56a05717b40ff85f0a04304748105029823a089c0bb81511d76141a813c6d5204b1d743515023823a05d40a78ec900e54086265805b02a1407e08e80e1044a054407b86d70d6b1d2435a4221826e) (ReplayFast.packedGroup 6 0x5b425a81430332024418890d11e9a0c5c7ba82f90b76149a868c2f50579432670990d121923df2868c06302da384c0bc8f110376432e27581669d4f384c7538e7f2196433e7be90cd83023cb2865ce1321930cc4863cf11218b05d47964ea7805e030475350bf9c2642fc861cefb218305ec79650af9c260b5c17082dd215d3a9e0268ea6a17f3cb485ec16d1c2606047be90bb834e421a753cfb11d4e01ba85cc03f041204ba85bc05b044a1cfa85ac4bf028942ce0fd8232a10f12d40a143938726421a858c4330ed142be7ba8f4d09661d4a856c4df096a05a40b381451f46050a855c4c1028942a62608142a14f069c0a150a5851e3e22851c5a71f111b2e7ea86caa143069c04b509f86520e3a84ec2d705e60bdc7a68f750b1a409a19ec4cb02f2053a19bc33708020cf2380c49f0e02407a7d2c50906120ff41a941c383863e92818d031203d03c607080f0a1370a3c08c50998bb6125a84bc4550d0a1c9284ac1fb042d4236302871b0e75422e0ca8496a113101c2078358a097132424f904aa10b12bc2925083862a1b22840c5a30ed941ee25884db0c66149283ac309066541ce2188658a0e3126c2c784fea0df016c6ea4e89893e3a22836c0ed07691abe801858d0d5d419e24d858f0a05419624e86270a09407e01d901ea0c30944117505f89520aa282dc44d020d0c36320830ca0430894810505189b618cc37d450986120cd2283c50908da141a3b7c6250edd0c362dc852a81030c340405049862e0a9a821c63f076d40ce1b38aa0a0633ef48135029a04e127c01f87391f9e0aa2813c49f0a05408e27182d4a0433bcc8468ef6a03f0c5c3644fe79fce3bca80ac5170c7218fc802c5cb092d3fbe0569027029d3f9e38586db029d3f660de8fa589ca059a72ac3fd1ca93e3e22385f49dbb13ac16a4e6789ba0b52054c0a90769395620083548ef3108c22a476f899640a23b5c05120451d9e17190308ebf05d47f346e989961ba2355c0510d551d763248f8e8ea70a6c76e473380a21cca3a4c4af21011cd602f90948e5b0a54819472b80be41d2034c11b00d11c862108fa48e3b191472a46f38966399a095c11b025504be08d812e85570a4c1554153823a054a0a6c11d02990b2614a82c8829f04740a742cb852a0b2a361c6f30d851aa637986a88e1f1cb439546eb8e5a1c3a34dc6eb0d35003e390800e8e131c8438446b78e421ada386c7530e191a9e3a986a68dc31d9c37046858ede1a121fdc77907f51c6e3a4875e8e231d74388469d8ed61a7223cc73508f10fee38d83fa8d0b1c741fd400f8d0a003a7d8c05921053bde02f90649deb047c80a412d894e04b2779c05f20091bbe07d86ee8cbf191432f4e5782fa395a0e0c29b038105ae26f816a80fb018403e40e381fa038a2e5c6470b95065e091819682cf04840b34165824205920a3c11f028d051608f81448283047c0a04143823e050a0b1c12102c50aee14d82ba85830a6c16045358c9214d232ec6450cb9196e322865a8cb3191432c42d5853a0b52102c12504090e76150839c827f047c09f410781f6041a330c6450cc10af614d82bc85730a6c15c433180c20cc2778c0651fb13bae14d8fee9dcb10dc7d84edd86520af276bc02b0912059a35cc6790bc219da0a8c4cb023a1ae40a84ebb88020d62751c58909fd3a2626386b9207939b625c90608db71bac36d4dd582ee3bc23b4c30906711d8627086128eb73aec281471f82ee4082374c1770c4a01dc35ccebb0a091abe82385028777103c1e6406780ce37541dd81811db917060d980ac88df11341dec30906a50eee6ea875b1dba3754744803108de0b5c03382e91dca0b8c7758e6d1d4603841dd83b907923bd426382290d5e03dc35c86b70dd61c843b086e90c0a170c77984bd1dee18f42e043bb88de0b5c0338dd505c63bac76e8e8905d23b94751871f053613bc16a84c309ce13ac77a82351dae062c1148733203e1da41dd83bd07de0fac5458a87083a114c81cc3a50e4a1c4e3b787129cdb0a6c03386270c4a3bcc77a90570792139c16a474b81aa02f234cc44d023111be6ea80670e961a641dc83c91dea3a8c76e8625045239b4263846e9ddf04740db814e85530a4c15446998d321d6c6ea46999dba1a648448dd48d33375434c875b809e3a8a39fc11d02a11a6634c87210db21a6c375873f0e960a740338ea31dde3bc476b806509d61d6c16a8ef5098e40e2778c11d099641c23adc74b09ce3bbc34c87210dd21a6c375873f053a019c03282d52072131477881bd1fb2088c126875b0df6419a777c0670c4a3bd42738eee8e971d2c7754eef80ce187c31386fb1de51d2e6ea80531dde1bac34d874aa02303040384eef8e16019c776c4c9200511be39f876108dd39b6375869b0d720012714c03100e502d605a802a8ed33b7414e80671d461c7c16a84e709d63bd411a862504522a3a38fc06700ca415c76b90211de51c661e083fb0e321d9c38f475b8c6e3bda3a1c4c920911c067de90168da31a6c8088502899b1b6c23c86eb0e69000e001806c810b016c80f40679dda41bc2668ed71dba37540288eed00ce12c477980851dea1ccc74440859dda11fc04284dd0d470f2430940679dba375404286a31d46133476b822500c639b40ba8051023a3bb426e806705ae148c2c385a30b5e3bc477784d1036e))) (q (q (ReplayFast.packedGroup 6 0x1a4c73183211f0a000c7be84c5068a400c7b340699c26013c19083291c9a3e140018f7d098a19fc25080ad1eea01a47b390450cfe0c8470983291c9a013c0178072815b00bc26280c70b1a1b4403840699c260ca472686cb00063df42508e13009e0c841948e4d005e3e14262867f00e21a54349902f1fe20b1c39e80690a0606642c38f89068a39fc03c80ad0366037c14781f48643000c7be8ecf06423bec250833e8643384c16b80031efa0bac7ba82e31ece0ba47a68d911b1e1304775804706420c9438283a90682106219fc3291c9a000c7be8e1305d63dd41718f670ea600bc33f804f00da384c0018f7d05d23d341718f6705d63dd416b83291c9a00bc33f8d911b1e1a543498ff10de204bc7538fd5075e0cfc1e343af864a0ebc15c84bd1ffb3a741078f869d4f000c7be8f851c2601940318ea69fab384c0018f7d05c63d9c1758f7505ae3e1476e83451d4f3c448248e7e878f0f1c7fe47539c261b2e06090c08653000c7be867f1c261d4c16b82eb05c60ba47ba8f671e9a011419486cb1dd60aec24c84bd1df60e7c7c380331d3a3b3c10780e101d703ac09747539c261d4c0278ece8ea7000c7be87531df61284753867f1c2601cc34a8ff1025e3cb41048e9c8ea73a9c33f8e130ea639fc02680730ea63f5473f475381a2010c3a94fd59c26013402180031efa3e14349902f0de21cf47ea8f11209306dc19e46cb85e21b2a7eacf8500063df4262867f034e060c0a18499097e3cb428286271f0d3a9e709890f80623a723a9c1a700f51abe26286ae8d9701143a94185830a42b2186c20b06190be60368e12800719fc7c280031c9a0be40c481871df63cb478884d11c2600bc3658e9d121e436c036490f84124364709802f0d8a02240954697895a0a9a31dc4d1005e0304753430d895604ba17cc2f906190bfe16e900285f30bfc77d82f905ae384c0018e4d005e1b2c33f8f85018e01c434a8fcf065641dc7a6432b895a412217fce1300063934017867f0d2e0bfc26184dd1ece1b2c82a8e1285ff12d417f8f750b76149c17f82f99eea1a5c70980031c9a00bc365867f1f0a0be47b384cf20a90bfe17f8f4d0d2e0cac25a8e130006393401786cb0cfe0d7c0638317066e01c4488869503ca3f3c29282a709523e2431d8f8685ff1a5c19584b50006393433f8f851c263f5417f8f75018e243c83bc2f51ece40962678eaa921f149c0f2890e85ff16ec17f85269fab1a5c0018e4d0cfe384c26184dd09be3d9c7888eab1eea0bfc8694eab805e031c755469785ae0c32185c30b0a690cae25a8143028200441958f1109be42cc0b4432b896a050c0238f8509a23d340018e4d0d9619fc709832b0d261bc40a781b3036e39fc34b8f75066e031c734c31701aa244234bc5bb01b303640f9432b9c2600bc039806d05ce0b740608f7521823d9a001ce131faa000c016803321763bea001c0031faa16ec06e86cb0cfe3e1470986971e221344734869300e60b5c6528f6709ba0d142938e7f096a06dc77d832b029d39a67c284d100061b2c33f86f11cc6053c0db8e7f068a3d9c65290028d2f3cb40018fd50b761b2c33f8f851c26137c1988e7f204a01cc34986971cc6328c7d88f6705f239a47e6816b0a4e187c1118efb096209341058f86a04b137c16b8ca50a5605ac2938f670c3e3bec24c84b11f9a3e1c111820b025e1b96372824c8d97384c028804d1e220cc473f40eb8d9603aa7eacf85030e3c442688e1300a2062477d8033000616ec06e867f0656053c0db8e7f068a3d9c65290528657384c01986d30db23fc4817807305ae32941958f66994b384c85782dd008a3d32195ce13006636446c78469071e0d0419f832b065210647a683c3095a399c72f801b0022066404b40038cfe3e147098f75000606240c38efb1e5a3c4401984d1194a0b5c1738f4d008a12cc3828e9d073e3b3c0708209216e03ac7ea86d6994b3e1400181871e221344709805103123bec0198f2d0cfe437236acca50255000e7ba8e1300063c441988e7f018a1b5470983311cfe013426f867f1f0a40947a6803500e21a4c7318fb11ece0bec1865025808a12cc180870507d614a236ace1305ae0b9c1708f4d1ece0114259870520ee019486340038cfe3e14709805109a2432473f80c5036e053c36a86d9204a40bc00150c99f0a134470980511e5a19fc86490d321ae3d9c17a8f4d006a437603990db8d26436637890b71d9d435e33f90211d9d43560d9876aa1a705247968ecf046a43361128a82a193384c16b82e705c23d347b3804509661c148648063218f0f4c73350c389663d3285fc4d100a20314753c1b700e23b240a7430d861a3e2233fce131d4e42fc7be90c70cfe393402190c2a18f004400a80131c2643347a682e7218e16ec7ba50cd9c263fec86150c785ae05b470982dd1ece13742938f2d096a05ec77d467fa17e3df401680111c2619fc86350c1868a39fa33fce1306623efc73f81b3009a01e4060806f0cfe1a4a85fd0cd1c253a9e7c28e13217e393475390cf21823bec16b816d1c2636446c78f2d02ea3c44856816b00ca16ec7b382e11ee943068608e12a193384c83b8e691e9a0b9c7ba4ea79c2600bc7538f67219239fc02680c100de1a54349869d058e433c70980c100f201348698efb02e23c4403285c11f7d434e26e8e13005e) (ReplayFast.packedGroup 6 0x24634f80908e631cc40a750af84aa10148574c678686318c17482e32175318e63382db18c5430e86182e905d634e2861cc6b05ca318a860c69500d942f6246856ca1770d0c69a4069805e01a2298c5311ff10bf625c82fd064e0af219ec051067a01c285cc17b00e542be85290aea12703f407f9092a15f190432e4a71844e29c2856c04f00d94296258863f0a45428e18d82e9054d427e1e482329917427c18c83151915427e648831b1a711c7621a826f0e39155604781028a97152c2aa8496a13b0a6c14f8332a0fb154c2a48496a0ef17742f48496a0db10f421f8bf4a0bf121c23d85f2a0b3156419d505588463f52829c4231faa413e7e58454a08b108c815cfd520233f2c22b46a988b2032c354872e877711241dd835c9ffb0dec81b4fd58112040a7ddc43f0882283a7d8c3090675380e79f8e0305ba3d5a6f2c2d905ce37927c4c2e705ca38427c3cf471bee0bac7a54f85a056085a7bec4bf028d2e1e2ac833296d33df45c3823f16d13df61228237175d3dd625a81469ecf13a40b24f4d8736038a796c129048e13e476f4f1184d63f4277dc06102c53b3e25d81429d57121c8274ea78852193a752c5c907393a7625d8140863f0c7c1fc84509cff1b740cf4e4d828212fc25d86608d0710a434146cb8bae1b2a709c5e30cb9155e0ae822e8a9b155c2a684969bbb17347cd4dd58bae1932487c271121d371609882169b2307ec10d4d8f89721c1233fc4310cb90c7633f831c8d971b2c326490f8862243a652c4e502c930ee1cb80e28e2b1b0c38a490f8cd21b523b8c4f90b2d1d4e21685370c9d1b962e6821a875f11fc1d746d58ab63f42368c5fd0c0630ea365cfbb04251b1e2e88f9a87570eac20c469d8d161dc233fc6eb0ee9168625f814088db1dc4345862e875f12342b3433f89fa3842162c2c5067e017c02e8dc4867f0b146ee805b1b910b16027805100a63a920b5c4b320f90536186820b0dc901d685c86c700e9000e709890f000605341a88f671c260d247ba82e1067e05341988f11058a05ac0018e1306a2414c7b342c5800605341628e12867f05340018e13067e0b1602982c4867f053400182c51c26243c7098f7d05c61324822816b00e6384a19ec6930de20cf2034c06900e50cf62658051067a09ec39f42f98b42149a162c3511ecd070e1d1905e82d70534001816d036a05ac78841b580c2070a0b5d0c51c2505360b58f111c2639fc0268e9d00623cb40ba81b5017e01b40548ece81e3010c0a140a98d260b143788695023a42dc11280e108e2053405480f0836b429474e8e131e5a05ac7888175006239fc026833f08da06d47ba80c500da1a543498ff10de2053c0d983af03ea066417c812b1df50ebe851800285f3384c74e803102d63c4479681751cfe0134062806d0d26398c34a869d0332069c726807901220c4418b8f4d1dd60b5c77982f31ecd06d619f846d1d3a384c796816b1e2200c473f82f9036a1daa095c20902550be674e8753067e12647098f2d02d63c440ba80311cfe000c16b83af1efa136417c85270d2a1a4c0c48ff10de23bec6c7820903661b521d7c2d70932127c250849d1e9a3bec1d78f86867f3a747098f2d02d63c440ba80311cfe01343658f750ea60cfc7be86d100da01cc06082e91c9a3d34234867e8da305ac788833f1efa384c7968e7f009a1a4c3788dd51d9d0cfe3658f751d3a1d4c7098f2d02d63c440ba80311cfe0be434a86931fe21bc436881b31b1d0be6709804d00060be403980c11c9a329419f4d8f82d63c4470981751cfe0134001814f09ae0cfa3a9c5a900051b2e74e8e131e5a05ac7888175006239fc0268003018a01b4817873d0d96161c2d18f7d09960bac28146cb8d963df47098e9d006205ac7888f2d02ea39fc02680c500da1a4c37886951fe21b440d9814d044a3b3a368c1f703ea06240cc8e5f1df51b2e7098e9d006205ac7888f2d02ea39fc02680c500da40bc39e86930de21a547f884cb1cae0bac19e873f1df614140d981f703ea08ec11f8131128519fe17e909e868313041a045c180220512239c62700621d9a194c4c1008e0b020b5c0031cfe384c0b583290b46433a194c003037a13940b6816700ca004470990cf1ece0a54767816d1c2601342e08f2d02f63bec85e8e4d005e01e4060832180de1a543498e63058e400c82080ab08e641b20b5c00309ca39fc1908f7d20b2061c2d180651ece170419486951fe205ac33f83f10ed919fe7098499096a12c433f8efa82d7000c27281870b46384c0b585271df61264258867f80663ff409745c19c260b5c16e90c30a4d0c860018e7f1c260c8419482eb05c63dd419fc3431ecd0ca6709804d015a39341948efb006601ca194ce130306069c0218143098240fc7a64321800606f42728e131cfe01343498e6306523bec0c1832086531a547f88f2d1cae3a72190c16700ca3d9c1718eec8007000c76740d983760362056c02f009a4042034c00900e9000e1908e1306523934017867f009e01cc0348efb1c26013c19083291c9a3e140018f7d098a19fc34a902f1f9e1cf419f8f751d5602b480f8f67093212747a68f87008e42741d98704875f0ecc1a0c0470e090cfe34982c71cc61bc40348efb1c26013c19083291c9a19fc7c2833f1cfe3ec403c80c10c763d9c7888ea709d6060c2e08166867f)) (q (ReplayFast.packedGroup 6 0x40a197c323065e1062679c06505e60f2476e4ced806612843b34ce989363a8a1c9c43306120e4a255c4db095533761e48616998f1944658c4670ce132b617182e91a691abe26386210a09017e02f86ae8eb71d6c0a74c9586ee17d2637c22502a1317e2f0865c98b708cc778474b80be1d2a62bc0fd01fe1f8c3f2802a97030084803475f86ee159a3a5c4d71fcd0c9e24f82a685e30bc419347319fb6193a193c3271dd512ae31c8528835f010c0d74413808e03aa026c04d00e90cf6030833c865b06b4196809c87a733cc62f874b18dd01360b6841704aa101412d804d095612ec07581a90086011c0a0833504361d7c39883d308251d7e2d7816b0c7e2e02398c75f18de316c0bb8c5e8827105c02684ab02da03ac008840d082512ae026816d082e103406c83d30e62317c3a584ab18dd1cc6026816d01b20f4c20b840d0e6212ac66e4731809a05b406c83d3082e103439884ab89560bec1aa40d999d2315c62d816f18bd013606f804d01f611a408c828f18fd01362da816d19da12ec07581a9008600440a0816d03e606cc0fc825504b6086c67b875f01b23f64026828f1a6101360c08c95195a35ec0608079009a32c416b82f70dee354a658c417081a32c41ae475f8ebe331a67bc3030c7e14aa676c16d19e60c0c2558ce999da05ec0ba8ce899db33fc0b88cec99e71cc466ecd2302fe33b2398c1810e61331e691817919fd32c60b6825b030205d46848c9989d63f34032909f05a931ce6a982dd1a791d7e0c081751a111d2e0be818118ad1cc6637817b19e512ae2d784df218d0cf607f80fb037602f20d7c4bb035e050a0b5c5af095e15aa075c1a91d9d02b6255820f01d501d603a8d6701f6037c05641498112203a056c46902320a3c6c940a9876617ca03acd2700ea0a6c0568c99008a0cf43a58d0d18e61cc40b58cb1009a03140a48cf70066337466380a900d91d2e07e80ff02420194015407580ea0cf60b5840d082e0d7c1aa4075829233dc6a084ad067a02fc63982e70e62331c03a8d268e6305b40b5814919ee0d7c20b840d02e234340328412867b0d7c2028417066635040b58cb1029233dc0568c99081a097c8058199002231cc06282e7009a0cf40b681711a1a104e7ec8358867b12b40208ec51cbd05ae0a48cf7015a32641af80ff01f6034c12f8199067a018c0b580bd1a8206cc0df81bb008212b46c48d0d09a231cc0b880510e62397a19ec0ad1932034c0a48cf706be0cf463980611a1a05c46ab8c7305c233748108d26867b105c20680ff01f602f40df835282d702b464c804505360d7c069825f029233dc07e80ff01f6018c05e802b212606fc0dd81cd038e3624686816b1aee05cc2c687fe84bf105c20280ff013a025c0228332829302b464c835f082e03f420280ff008605247fd825e829305241af8417081a0d540568c99008603fc06990a08643028c1aa425f8666069c04f414980c631cc02580ad19320d7c0a481a704bd052665880c519ba0c840a48d0d031235dc265875f1a4d0c860a48d0d015a326402182d70642012c63982e105d60b9c6ab8d771a82337403190571962331c0628031067a05b485680a91a4d0cf625a825504b6086c0a24321815a3264021811f01fa03fc7fd802b053a350416c8d5682930d7c20b840d02920184190425f8086105c20280ff013e42a41994149815a3264021811f06be105c07e840d01fe00ac14e8355015a326407f804306be101420b80fd1ff60ccc068900a815b0d7c0568cb104be0cf40a48d0d03060f4a19ec25f18e60d7c20b840501060ce416b82e71dd635020a4cc731d92097c63980c7015a32c41af8417080a020c19c80fd01fe0cf46bb81491ff606247348d40829301440a48063219d0cf663980c7005e014403886951f9e097c1af8417080a020c19c901f1a823bac194c3e90651097e639802f018e33dc12f8d7705d605fc209833d1a19104e0568cb101fe03ec03081bb0e950f4e0dd80611fb2432a12fc0ad1962097c1988d0c84bf33dc7f78d4107a6097c0418255036231cc0b88ef287a712cc14d8c7306be105c20280830672103412d841305ae0b841e982bd0382355c3ae8011002e137436783b320093bce6398051005e031c0568cb106be105c2028083067201c43498e631de6035485d4ef385ea3bcc6ab4fef98e600bc06380ad19620b9c19586ff06621a6c686805108e305c403840ad815a31ca190c06506a902b6051835f082e10341ac8d2708e200bc061807901060f4c190816d0306061c0568cf71aee1a547f88e57198d0c860de804d189e355c66e8295064111c668684711d9305d469344719a1a0134061807901063fbc6c483d3015a3b2423843d386be105c202833905ae0b8417582e71aae35dc6a084b321a2070400890230b460f4c835447180f201346868cdd023a00bc056869521ba1cfc23883b501c2331a86ec2251a4d3fbe0db84d11fdd436e27382d4a1b3126c0bc8502a197105c2068c4f06a532ae27f8fbd203d320e0b9806698d710b43274c4f80ca432a625cc4f189603040618c6a9897312c0628c90989f313c64180c71955435e07d8118a1a70a1c08c502585c24092867cd0d19ba355c6938d6709ae0b843af50c998c631ba863c4af0a4d431614e83528c1b183411950bb92da023c49050afa15e148a34fc5db0b95) (ReplayFast.packedGroup 6 0x106c6a081270d7e3f52093c537024d235609e89be91a7075c89a41b9886635ec19d40b9a19645d409e90cb226a073c14780b904ce235446981fb209206ec10b9173231206e402190eaa197432c8c2cd67226944c62a08d94a22705dc6f050cb817e444c08c41b983f6160c0af81b92196125a889d13503ae04f4888813d050a444a881c36b011a033a5f0c17103763c1a5e0c4b50962087257cc13d14b201ac1f88af8817304f45e0910315d62fec05c8bc122062fec09e8aeb226a44c4691854517c144c67f68bc182162f048985113a2262c4a5e0c13d226a075c8c28bc08c3312342428618a313085c8b98142a0c712ec2b445838c92418a2c0c5810b06125a8c3c285188126fe14289be97c344245f05185821609f48885183850a2c4a865c64721954606021821ca2ff02240458afca2fb1aec7ea452d8b8a14b42f6517b873610628bcc5f70c5145de10d91731cb217b28bad10317f522ce45988b5005503c68b980f1042d45ce10b84bf0435458e187856c8aef0c241bd83590aee458a0d0c4370ab21982093c6dd024e0682858c37b216145c63b48333008a01ea89ad169226945be1418bfc8d2f0c5434b516d88660cca7fec44d1ff945a60859168a2d714dc32f51699bbe450a60dcd771835459e2748614a1ef43dc8055165988e0a14520512fa1e606725e0cbc115c144468888a409bbf0a048974ddb81122c4a6e8cddb1ba205f46ef516386f60d642bd84970a9612f419951618d7e1b740d04db9818e36e28afc0a3019545762268fa8a2b731141208bc6a2b313942c2456184da17a42b0865aa2af137c2925149859e0d5a2a6c54d13ef438424b49a593ee269209ed1491fda359c09e5155817607128a9ca4304fa2f1a8a8c41101c5452e16d8df8a293072409e4d27885a349a895c1fb2256059a89fc3fd08020d7289bc5b70b3e0d5a897c283148544ae274823296bf0c241ae4a69882a0d724fbc285158117968958de0827b44dc89781e3229204844fb81fb14d244fc147823309d2059c010806103f609b45af85e50a4a04f425882188bcb2d7c0fd826d0bca18cc87f8219034e43ae8a88cb496bf07ec136915321fe17948a7914b04ca43ac5af81a309f23844795817b1df117960fd85e4a2a70f4c0d3914b22a331fc0608c9ea29f34cc6c3818119014536274806102cd29a653482831581452e6de8e7d030239ca8a4d04913ef44fc4fb827b2285451e26d8614a1df43bc7d049f793ee2caa8a2c39d0831450e5b09141850a275a4fbc28113ed44fe085912ea27b43a40fe8264a25f3fb489b912f227307ec89c822ea25f44bc5d0912f04fe2ff287dc44d21f544ee7838de102f63b6a89cc23309d2059c030905a8bcb17947f3513783b644d6897913397fa0a0c59d5131948209f45e2512f850e440a896c5370b2d10a621483190c9d44ae6ec81731c21436686c8f9aa25309fc545512783060712892c9bf1aee28a2891c5e3224309bc6c8511f8d76040288ecea3043911967d48464a23704dc10b4c2f961e35dc617511984da06c488bc259042d44562ac865ea22344444df5113a00e3102888d00714792f068038bc0a21f09fc570510d86ae3f340e25109889a15fc884510b87fe103c19d4c3b83fa30ea093c1270439442605d8ffca20f049486f5105817e4392881c0bf0232359c8804f9d8d823e6c2e68f9ca20309d413c8b60a1ff19240c882648bcb09b409e85e5043143f6051905aa1d743ac5ae50fb820e43a605b90e88173401c5fb40b5817202d287cc13b043943de7db8f9aa1eb067c879c6dd0d7d43c62d981b0a1df3edc36350ed8bda086a85dc433217543ae0538a3ca1d302cc01550e783f61b927cecf9d043943966b38118a1c70964129821a919f207440f8496919b23344678496a1c30c3c29a50df83fa00aa0c6c26d031a3ecc0ff84969a4710b4691900aa1bb10a42a2864f0eea1a3c21550d98b9a087a868c0bb0231097e202841704be0ce2845cfb321160992867c043210d3eae7d58288a19707fc1324c1b99ee306a5afcb5f014e28fa863c47f08f618627f7cfef043d43161328fb30322125a785c29f2189320e6418f0a8b93172424b50c38106033a85dc2ad066542a60c8830aa14f0ddc19b50a1810634f2849c6bb19ed41ae1bb86e6a0b30ddc3b4504b8086429a824c1fb045d40c60fd81549d4f14fc753500b885a3f52803cfa7085a3edc7ea500582be08c27f7c25903613f9e303860b092d3bd62bb857b092d3bce18386849dbb11241ac45798af215f424b4cc78c7a331a02fc2df00bd3b3e26590d898cf319c86146f780b21bda380c2df0e013b2617290308c77015c31d4ec585b6412a674c4c519d11abe24e86ae85ff014c17f4cad886e4162631ccad18c504ae01e812a9bab0144824432b80720caa6a0c26f1a8134d62178d34865b0374196469780821a5a212c4251ba9070e01f81c28e93137c3a4472d80ba1cb26b3c44d1acd3a8e02390a89cd3019476e4d93808e3bd22aac41f06ce115a215c42b0aa91b9636086e51f35362613785eb043505560aa822e9af7103c1db4d77884e3f5267bc42b19ed359e05d81068797139c1e582d49aaf10fc22a4779887a1de26a9c23d051135062f1865a9a7b10b40814d3586120de419c4d278206348e36187770c9d34362b2865e9a130dec3b44cf78116)))) (q (q (q (ReplayFast.packedGroup 6 0x27ec4d4823f1339309613a8c249db30224769c08f11ed375e56d905312a5374621e8454934b26947698dd702e605fc6e84ed3934a06040bb8dd09baf374c0bc8ed2934b375c4d2816f02f637426ebcedf1db205d46eb511181f609b47d981a3027644f22e2c5c5097a17b2876c26d008a3fba86fc45521571c9435d8102a1330b54243839c9f8707f40714f9f9f66437c1324f059f3e0a22745c48708f617b273fc40106a5376e27e862e98bf09dc1408c3384fa2c82617c3690d5127ee124823d13f52ee64a98adb17722e7a612c99b047a272a505c99f141609044f94b4586de0da45a24bb986d202343544b958d220a22207c40f06b92e3610d85c5162745cc8764b11886a42aa521c27904ee290a587c08f0a8639fa026c40522220132584c2d10799084607482111869084e2ea8212960b033c088898d050a042c47e4aff897e17ba09ec13d18662e5209ec5d30279207e75d881f092d2b5624b8019028d2b060608e4891ab23545458a79046e2a5a2e4cfa90b92106251fc243048e2fe24d2cf0502e237a240fcb81004a02f2102c20504c9157e1238ede872704a454b436b8bce086a067c0cf0726290c1b5827717f90dae0678393148631042af881f1a1a30941b58cf701161afc35380cb014e07245b0481f8abe09ac067915b158202e45cb8b1322de04a47718bb91bb5157e067915b15fe2b021c9c0cf02163f0c6b38b60819f033c05f81191ace033c05f915b03ed033e06781c902160a0c8a040f58b423a7480e8d930371033e067915b017e0a1c0fc40cf8172033c07a8b78827b17445c640f58172042c07a40cf819e456c05f81f922b6207c587916904d619144d28b1109f202e456a813d1a623cac21b865f0abe149426d865d20be3ccc1c985fb1611207e4d280b9025245a4135916f1dc6091c0858a3e819f456c05f81f922b630bc4d28bb922d209ac62f80cf15c208e48b285cd0cba10dc09e40cf84d6317c5828c350d7e1a9c05c916f103a207c4d280bf03e642648bf813d15fa44941b5817b019d2ee68ad89a5017204a48b4826b18be45bc8b88ee304722ee40748e8aa2e3269409480b904d645bc05f81f3011244928b7c5a11d3a196a892c26b0c8a33ec7168fb3013a032484c4c2f934a2fdc5878129185e2bfa84cc26b224a42640af8234985f2c3c044826b18be44bc617516995fe26928b2c213160945861358c5ea2b705b44d24e8789ce3a1a2c1c4490b063b72686c2711a19454e1a48768a25312ec2b34213842630d275dc023003e02f2619c5d518652f0e5e18b7922522dba5e1cebb22522f0a75dcbf904762e8207cc3fd1d7503d614289e8800f03e400380f48bc3178477251438d7630d27dbcc351f6e109289ac34920b5317e21a8c5e842703a410951338ab21962894c237047e2e4a5e1c24517852f1e1398279178d443e14d829f019232b2725c437221d26964d280bf0232359c72551258c1642624d2c10b1c96073c4d251118a6e3c42887c55f0bbe196284cc4370cbe19742a7855f2131440e0ac82349c97440c7259142a21b137424b51039c96377a880c4370ab23422879c4370ab20c248b850cb84a208ca855c5e10cb1392e0858e4a9f8709d48b74e7f833e43cc2154e71817e434a51fc285147d392e880913295ff042c57f4b91808612d40a24affa2ca392c8b481c922222bfc8c18129172215048c34e4b83ae45a256acad5048e2c426edcb97048e31126bdc537066d35067d08ee3041e3e6a61ac427183703a408046cb885a03a43654be199ee3edc753413d817e04f25c8c08922c2402a57fc0b915aa401c5c846e182fe3caa35ec0472155084635e86e104212be635d86c11f4208347cd49bf896217ba46ac8d516de090c5d048d5847208f45bc42139f86084a469d0eb04c91d2601180170131194671a8de7018239c22c1c35d059a0e3a05cc0bf0172461408c413d813a45fc71b40b9a26a073c05c40c9804a006404b40b9827a44d405c826f019226fc0fd88d311aa086c2ee85e90ca2160c2a7874901122be23a4d135017209bc09e81fb0436194432289bf193e1d222c1d17f0ad6327c2c14af9919e057c82449bf83f603c246ac0b9019244d4147826f03f6191478884050e933fac82440c9851e0322093c26f0bd610d433040c98216454c09e910f011202e4085812704de032446a865f0e9238dc89a832d035e3ca477180c51ce62f844d247498172049c13780c911aa197c4df9129030205d472587491c6526fe093813d0172042c13780c911aa10dc32e865f0bba157c89a80bf065a06bc078812504b22bfc0dd89a502ea44ea46ac13d017e02748bf88d51582456c71b48d5827a02fc04e917f11aa38dc09e917f01721c7460d86bf0dba06740bd9128819302e438e813d11a609bc0648b13186a376c4df8d770cbe1afc29b8e7e819304f488780891b6a04f408580b90e3a03240518af904de197c21b865d0bba157c89a80bf065a03c4092825915ff2bfc88680190b01032606486a50d760a148924aff80f6025c88680250b012be609e80bf013a45fc6da48d595c2296458882411c6d049e469810b0172199c46a80b90cce2be409e80b904de178c32e843722fe049a46ac13d017209bc2f1865d086e1c7446a89bf9626310461a8c251aee2bfc88148d5827a02e413785e30cba10dc8bf88d5024f) (ReplayFast.packedGroup 6 0x34cc3128da4a37f0d0c69d51bd8c6e358a8ddc6490c8e047c14d84c1092d46e626484cb1a0946de6aa8d3f05ba31c28dac49f093a3522336c26b0cd946ce1b3853f0e6125e68d9898f0a8a25e28d9c5430a8225f280bc49f05b6405a8d8c4cb0a091d6e265875aa35f15043984ff586123fd28d6c25b045d1b8e3718ef6a35744ec0ba816f1bb146a62d7876888e300cc23851a7834e433a800c4d72001469612891a39cd208ba4b8d1a312e20d844bc51a386de0da4603496d86da0dcc4b651a181be036c19b519f84d6196a336c66d0cb93fbe13681311fdd114621684511f923e6a6bdc7250d761b0469e8c6b010635ea315c62b0c9945fe2f1917ea33b164c8cdc68d0e5145262ac9148a31309ac3359114a2c3199c8b051498cc62c4276ecedd06ad331e2d88cc699db05fc67650158066019a288c51120291cc62108730a27b0d8422c50df84fe2c82844c27d050a2cc27c2c7250ef11ee614187b89daf1fa473fc2791011322e13c827504e62cc2612c4e70df52e7e21f8441135901ee2d3807a861f108c86f407b80f6035403d838501f207640f581e50b660c3c337863d0c6e2e7c88e9074973f108c1ef8357189e04248cc823508aa1c9435d8b9f227a309473f4b9f84ee09f46458b9e9cff27cc684c27f141d27de09d82168ebb0fc41ef82d4861f01ec1c2844f233619d42d981eb03b20794187843701b63422187c30f0eba03541ab8c4f079208d23aec30f089e1d7433a499d82423b5a3aec127089e03541ab80f9189e45fc2ee91490c2608d2187c44f0cea035408480f922fe17a41ab829d024e108c844826f089e45244fb91891cfe0c3c3ae843b133a115262fc4b31f09267662f899d2279466e088807aa33310fc220843d147545261ab914905a20fca03dc28f00f5465e2058354a32b0ecc10d5193887e11044825117a22e23b28c8c2851685463e224835ca20f0a04883518d8882414a8c5c40b082a0d62207c72508ad101e203840ea30f006c0088096a30b13ac24b49f7824a27da76ecedd05a927de12c81ff13ed01ee03d8fc6869f0d3c15d454d892e06442a6518188f60b528bfc26f0cc101ee82d85a700f545a6205841506a54546142899680f701ec1f5844f00f616cc14781270ce92b8e142827d15c545164e3911184fe26ca883c28514dd2ee6478827f120906ae1a081a7066d06863ca83610f2101ee0d0866f089e04640d0807b0b7a46142268f0b016e02cc08f813b222243ec8839150834306840f1807a834301ec13681ab089e19d42ad8bb906120dec21b81a123060ce42f48f85808a1c125dcc44f023201ec0e681df0b7a16e422786750ab6186c13680a3089a02dc7859111042e3e1488c89a503f6020c8bf821e968b0a8424984890c2a0f3209bcb9d04fe2f7203dc1370cc606ac33785b30b7216f47e380a3017607bc31b863d043a060c11a807b17722d148c04bb9977230bc6049168985f02243544bb9a28a30bc13f8bb8a28b09d4895c27915a13b1625d856c80f73e5c0c5807b06820cda329c0531d8904de2278653026e41b48954137a28a19ac13786450356194c5f8844f013a046422685bd1e1604dc08c80fb1f6643ec1f98fc387363f0a8c0d18106c2257c13a8932a30325fc8bac27912c12f46581827915cd2d161b78369168a09d45e851458ca6113c895c1e90ce9302621586bb0d861c943bb84590d060d84604511b91ee43ce142897ea0db0dec8794f85a2563bea329cf850cd6194a7c2c44f051e19d25f8ceeb057212f410e451f896212d410c42af89661c120d5c1ab03be0fc4157434d8bfa180c5f842af86fe06ac28f834d07ba113c0f4867504de0c1448581d301463e14157911b03f641b2617cbe712d630bc878cbe7011625aa1a6c3f1069943b67e4864c869b0b341a681ab03a616cc0f4837f05e6113c33a9183014643b4836d06d04fe09e45dc506da1e209cc4b5906d20a62bca878cba904ea2cc2876c67504de07ec10b8183045d3e1603d8f84a1a33f544e341ab87e206aa1a7c04721d906ae1a781e30355416614182b184fe272a0d5c34f04da0ac41bf81ab1216113c33a855b0cc217a42dc830505820c2434c8352869f0ac41bf844f069d3e1613791750cc241642f482c0869f0a3c33a811904de113405980b723123c2c88342b183560dfc158826d027616e487883048563113c0d5837f0b720c141588047069e099c3358f849f3f36bc702831b1bdd39fe00b801904de41dc330490b87fa39fa0d5c3f10355194e227834fa1a207ba0d5c5b3059a0b3c031834f069a0a7422781aa843f246413f890a83570a3c08c86750c3603ec05d80b304de3ecc0f7911103563e7c883819120ee087a0d5c26f1f6600548c38049035646043299144a30f09bc02290ed0362064483b51858c7a08728bfcc2f156609fc5425177a2fe45da8c1c437066545fe0fe9144a17b11fc85e51758aa61564160514584ba07fc8a24f859f0a08728b8c11f0242062a8b4c95504e625828b2c8eb085623da09bc1370091456e15e8017092d45063d782770fd144f6392872f0d761a441449125940210ac4da511784fa24ba1d8cb3519ee24c2009c013002202f21d5c3b1075543c6022911721e143161b48bd0981325cc1b48c089dbf09b48624c8b88562b6a505c6bb085527ee6458074897312e415c499d9416)) (q (ReplayFast.packedGroup 6 0x97431a83b31719051e17482e31a3a347c27391ba80e700146308d0100a233540c48d2502da095c12e903d0db240bc039814705ae0ba468e8d93049746541a041479c5232f2039c189000a3494680816d19aa40f43788737099631840d480731a520bac8334073831200146928d0102da335481e86f10e6e1b4c7e784cb18c206a40d38d29191201cc68e814705ae0b8c1a08d1f07661c246968d2b0c4232e20a3c49b1a02335481e86f10e6e17dc26587350a061c2409ac5891a5501ce017849b214501a618d82a6800b06240b686490c8e047c00285f70c0a01a4685805120121b4c36c902f0e3e34fc149803500e601b48db82e7053a359412582070dae051c09a824d092d051e26a811d1efa051c6bf84990976170c6bc90790a5e0d0c6be46d78086325c0608345195d092e80486d71946089c32286ab0496187c1438d870b7a19ca38fc16d0312342c80486d9205e17dc3238645098246ec1268d93040e1aac30f86231afe173e1d985ec849b0624685805102da069c64b802f00da03040638caf1aca0d141a484ec80d30014302825d045e18942e7824d0c1201a46698d0f0452126c2c4875917920b5c1748d0307d60d02034c24d0c1215bc31284c70c0a17dc0b6805120121b64378902f0e6e32e4355820700d20b146a140698c1206240b691bb09da364c0d38c9b005e01a403682eb018235a41a28cb2849b1894263860502da161c0ef824d0a0e140417582e905c6126c38f873b1a7616f46a7473b8ece364a38fcd071a0634141788d0e849b189439b873b0e7a1bc4651902f2012334c0278229049a0b141038d931a05173e002860504ba08bc0b6871f03be173c395cd110b4e34622e7c72b0c4a131c02890090ede1bc416b82e905c61cdc28084990b9e1d9e10386aa8b9f1924323811f0b9e364c56a84e31a891c7e39586090ece126c66f871f1a1d1d9e31284c70a021cdc378875905d640243b38d108eb318943ac876b80a21ba23acccd304522f241f88bac8e57189426385870c121cac6878cd31a22126c2c7804f0ece141439b873d1cc640bc39682c50eb11d9e17482e30eb31c24682472b8b0e182431284c700a201dc37887370e3e338466f904d0b1e0ba4171870919b1182632486450c111c7e02880770de21cdc36c902f0c4a131c35582070e3e1ba40398069209a126401681470352069c64d471f8c4a1aac103805100ee1b6481782c505ae0bac17185cf0e1235141a083b319961c7c6cb470989c646ec8df45cf8bee102c20883cd1a6e0d041cf83b30b9d18160c48c7118ba315426586250c0a1c2430e8c7709c631a41df876a8e1305b481e86f10e6e016c31284cb0ede140416b849f093a319463c83b30681187632486450b0e162463a86098352418a302c16d207a1bc439b84cb0c92191c08f91bb18ca127c74490170a020b946348c6d053a125c25d8c750b12093e1a18c76800b062412e822f02da191c002824f006231f2127c647049e3454018c4e70061093e028815109ce360c672906f0db240bc1628d4b049e0b5c1a083b30c090b16174903e82a3014414e86490c8e047c8dd8497093212fc0a882c5006233946ce862718dd0b1632382c482a3191c0a882c58062360a0a8c64705d2352c018c3c90c3900160c4825d045e05b43238031237600145b68759236e18748dc83b90ed6021617182e91a6d001616286470c1200146388c5d18fa31941128615093e187c0a840058c12001404246098c8e336c6728cd919ae46e430e86150772187c1649047202d001611280050e5641bc6aa40058c8e1b5c36c86b5205e001403983b9006a18746a540858c8e342c6828d151a06185424f80350c3e1d9a018c2c503120974117816d098602146858c5d1a0a345417180310d2640bc731873d059241941dc8d130c6a185a018c2e300e600c465d4085858a06240b6808509c2360c63e8ce51abe0b8c83786d9205e093e0398031199d021626182c503120974117816d09da02141128c5519b63364171824f0c2e1d0c5d8424f99b20b8c23d84c30c8e19141dc860905921c0c3848fcf0e7a419467185ed07660e7c66b849f20d10216261818902da1cfc36c8709049e0ee46ae8cd9010a33026aec16d05921dac1718cdb010a33123b5c16d18aa0214629424f82da130c39f86f10e6e1b5c651847b0312192432286170c3e46f412781b3038e074c2b4876b204231c463b8c751973126c2c485008ed7130c0b6876b18e2413463a476b88f6130c3b58cb90499093e30b861f02da130c39f86f10e6e1b6481786d7194611ec0c48bb1049e161c0ef8d5d204231c480b82df0a023194636849b008e0bf463a502182da0b8c12691b7040e364a6aec16d0a0e31c412680731973081c01681469763315466d82e320ca339c3188ce2849f093c16b9020849f185c30f8d5d197231dc6be82e3049e09e45d84cb98c2e470c65c8bb0a387185c2b98cb91759357630b8b23197318dc6c382e319012efe6a782dd19012db663e8d5f05ba352a3accc5d1a0a0b7468147359a02335468f87351a5d1c6e32384db0c721852302cccf0e3e36722e7d1b90b9e334c6828cbb1a2608a41df820d16d9173e31282270b9e338c65c8cd9093a08342e187591ded173e312906f0dae1c6c2e783bf1aba1c7c66045cf844e19140428bbf16da18142e78ccca383) (ReplayFast.packedGroup 6 0x38a2000c4bf0016191c32284c10bda0e7c15480011dd9130631e86351b490b16264800b0c8e191430284bf0ea2140c28285870c3e13042f6839f1a9e334401f82a90dfe1a6c640805305891d4625f84c9005a002c32386450e9a34bc68e8cbd0c6a00fc2f6839f05521bd473187550ea233541dc805d05911d56680817918c11d360c0817718ba12fc323864518fa1d0631a85ed07aa1d42302c00b1a5a18140c08c788c0b140c28285870c3e13046d044d3954a2a742eb8a72805b134c01685bd01ae361a269c605005a134c3a0818116d11d062de8d3289a7002c2698587204e1cdc73185bd05fe3202302cd4f0b7a00b6302802c8e5b0fc426046ab9a1617dc12e8d25046205d41138a8c882719240de915880bf127c24d8412805b017c06b8d871b36353c0a38d95093e002c324802d08f616141a481bd196e346402c86e91a6500b60058005005a412c650831b064e1aac37a402d800a00b401d81430c3b069c650405f8c3a181402f8589028e365202fc0d70c3a1814002872d00be453c561472d8c3e187430284d30016353c24f84ff0e6e1aae731872d19cd1a8e694818118e9187606b8d870c0b19142a345e78c7a130202fc5f700be47022ecc2570b5b097410d4575828e35e22a3c46709eb0a3c33b44c18c8a32c206bc30301ad0dae0ba900881af035c2dd84c108d20e3a06bc0d708160b0c00284b505f229a2125c50f092d002e16b824b06d63bac00584f508ee2efa27ac4f505c20b7469d44f598da0b64632400b85ae0dac775800b049631a469b82e71aa213ce6b1847788ce11da17cc4d905f1130623c8005082a100c0a391a706750dae125800b05ae0dac1a0847908d2181423bc64508ed11e6002841508060cd40d7833288ef19042db867086d7092c16b800504ae09741b5852b08ee2e448ca824b000a0b5c1b5852b08ee06bc005841508060ccc2db860488ef001420a840308ee3a8c19a85ad06750dae1258005080610441b586bd20850dae12b825d06d511de20a84030aba16ec19c424b88ee002c16b800504ae097412591b688ef002c16b8005010a1af41a08477010b021463482db18c9053e7508c6d05c63542005c00b09821b5c0a78d3f05ae11e2260c14f05ae0bac2788135030205e468e811f09821d6468044f188ea11e61a080050d7a11de12b825d232911d630f864708ea1a8c6a544758c4a347209ac00504ae097409a824b84961af209ac0051a7604d46a484771a063f34734822306860ee41e48d451a96131423a85c3211911de26583431a8a11d439b86f11baa1dba23accb90827051c6a14135853a0b0c0028649082a098c205840304ba047c25f87591d0e04d41188d1d1a06089c547863d1a9d0d6e8da8d43198e353a178c227151d002e0a786d705ae00146388c651d461af47758341001613d424d849d09e213cc63a8c790aba179c561400b829e31948dd84e318ee102c14e811f0806192420a826309823a1c63e82d706820e7c7758311000a1af41038ea303321b5c638847908ea11dc0058c6d0b1a0ecc63c86210bb21d5c3a285470825002e23c814f18ca46ec2718c7708160a7408f84030c92105413184c11d0e31f43ac8c5d05ae130c00286d718e20bc43a0835b0c3a1bc439c8b6d00161cfc28085fd101511e608f814f18ca13043ac8c5d2376138c63b840b053a100c324841504c63a1c63e86d718e2047416b8341073e46ec26180050d7a081c1d98c790c42170c2ec87550cfa14bc209c41318e90bc68dd84e318ee3bac18880051d46066436b8c7105e231d430e80a0829f047c3238649053a11e424b84e309861d6435582e505d231b462e8c77068a31440db80570c3a051c63a852f0aea1d3436d814f16db05dc6304b698b7a320223cc6ab05ca0ba416b8c6d001b12fc25d849f052609741a2800d0096019462a8c5d18ea31e462884cb068631dc29781b708f231f4543c22f006111e608e85c3045611e436d8152801b11ec16a83b906860d1425f84bb093e0a4c63a8c7918a231dc1e48c5518fa015431085c3001a08a463046ab8dae1aac63846d7823e12d417e46ab85ce00d46b282d70307349400286470c8a097466d804f1932342c1178175044a2a4c0188d8320121b64817806d0dae060c30f86230bf635fc54484bf07aa17b20c1c1750c8a00145488a8f0d560fac1038a87216a175c6bf40318c8e00c2002c18300092bfe2d28d6295ab013c162476f868a32a23b3c03521051d663248647053a46123a8c6470e9713a430946a389ce1a8a3a1c49f05d241a239dcfbd236118262ce86088e6b18dc6c3471f96d22e745b9823b17b118165df8d6285fb1924323829d2219093602181a701a7034c80641478b6a182209ac649082a098c20584031a9634dc14e8e8680e7189481d9008805f00bc063807080bf191430f8cb0808f19242c281b30e9500160b6825d045e06240028c611a02349402884cb00e634bc0a380471a3a017c24f8647204e14142c3861f0c121d4409a8d2880bf1cf481782c4808f31840c48d25028e0144324841504c6102c201811f053613047438d1f0e8646ec2708d2b0816047c14d84030c92105413184c11d0e347c0238c61031234940a384cb02da191c322805f1a5a093409881a915fe34a430f904c80bf132c24e805f0a0634842c482fd1a5109366c982570c8a))) (q (q (ReplayFast.packedGroup 6 0x132424f8caa86eb000417fc47900d1092e3248645225100fe000847905861924322803f1a7e12d412582ff1a85092e01f8d3f000234ec1618649082a102c12585870b16351426c82c58b0a06fe0df83548497092c154c2c3000245a2125c03f1a7e12d40008d3b08f21924323811f09b2125c1258c8d0632168c45b424b800a00fc8d38d3e81af0b0c20a919680df0c64061837480d3192432284bb0d3900fe0168d1d03023192016c001005a11e43248645007e350c25d856701ae166c6a7403f800200b469d847900160014322803f154a2a6c2a2831914a6069c646403f807e00041618304808f06d41aa403f805a000423c800b000a19243238645023e12d4023806f007e352c26d8497100e1fd429f8800808f0b0c32486470fde125c26c9168807f12d4000802d1a76002c00286490c8e047c037803f00d2162c6a284d90826011c681403f823e0014000802d096a34ec23c803f0632412c646406f8586353c2cf916880d301a4400824b158501a628d850d1006125a01fc61f0c92191c32287f50e06125c1eb85051a9d00b60008479052a002c00286490c8e191408f802d007e01bc25282c5096a01a418a8a9b15621fd43f88ab3054e125c37a84c30a1e136426d850d155e2ab42c585391b3217e433e4069858a12d403784a5005a00fc00084790016001408f806907c60e7c15486ff0d36423c63643e38c8e191431f85ec80d3192432384030c8a10441db8d6d00d20e8c2698ab90fee14fc24b850d15690b16037802d007e000423c800b000a100c3228411058a12fc1db83e309920f9c6b683a315722aa429f902887cf420c7de85e687c735946bf831507462aa2162c06f094a00b401f800108f20a5400580050c92191c322811f07c60b146b2831515621fd43f88ab3054e2ab429c84970dea162c26186f11afa19f47fc84e11a16360c3008ef6858b0f8c037800108f2001416283150b1e2ab2162c4c900de1294016803f000211e414a800b000a19243238645023e412c1628c930b120c6c01d8d6b15621fd43f88ab30dea3f3c29c84970e7219f427090170bf235c21f1c06f005a00fc000800b000a161c1f1904b05890f8e037800108f20b0c00580051aca0c541828a9a858b129426485030e723f3c841803b192501be016800108f2002c32486470c8a01bc6b484bb0ace161c2678d65099240a41cf83a31ada17b431e8d7480df00b40008479001600141f183e70b1a01bc2cc83a3153a1fdc30282c51af1181600286490c8e191408f81af0976325c24b850d0acd01be002831715520e8c0378d7e8b1b000423c83e307ce00b400284c90c0a0c5c7648aa90b1a0e8c6cb86091b191816016800107c60f9c27782c3001600142cc83a3060a2a721f3c6470c8a12fc2f6861f0c7a18fc6c387011b2a00140d78ca087c700b400084790586002c0028649082a191c20584030822047c1db84bf0c0a1cf439a83e315360f9c55743e3881610541618353023e102c32384150c92001400582c3097e1cf439a8355036a194c1f383e30e81194e002825d0ca62aec56485f70c0608c454747418fde2a7c77a90328e7b0f441e787ef15362a7c24b8367154215ec1a94735897e0b0c0028649082a191c205825d0ca617dc39a87f9157a17f454482311ff20d4a39ac5f70c92191c12e85fb0bfe203454982311ff245a2381cab30bf62aaa329c4bf0c921914329869d835215b2329cd7920a2000a302c39f0c92191426490290b0e159c6ca863d051e19ca2f3c4c90b1e409a2ccc0051b1a06bc64e45058a1a19c2269cab10fea2aa424b85d10a1e2aba034c645153a2a942e88aa30c8235d201dc03b00d1133e2d58d7485ff159c2cc9168858b12d4002904b1935035e161916880df34b400287f50c92191c12e811f096a125c26f84db0462344c6ce8227150900b6016800119860b1423c800b000a100c20883b7097e035c0378cc4858b001418a8317199206bc64240d78c7e2a6c5578ab307a22aac82885fb199d01be3248645099201bc6428ec90b0e163c2b38cc880df0014825402d800211e4661802d0c8e191403785ed0c7a3342037c00119860b0c00580050c92191c12b864504ba047c666821b09a6051400c8043092e314c1828c85204a1364665402d800a095c201864504ba104425d84bf22e6332466683b7062a2aa455885d714e900060378001001600b406b8c811a66132483287371cc60bfc6a740d7805a035c8a7402d80de00b423384cf0c3e18dc6a582c50ca631f2267c6450b7a19c2162cd2f030231f2037c02d01ae360c39a802d01ae360c69f80010c8e0974162847b0976184c30a8d790772336c1178c7100de35f4164c5a9082501be01a805d0952002c26782c90e061c2c7e7869b054e01bc188831b017e325c260c1a701390b1601680d71b0600046928d3f0b9a0014324864704ae100c12e8411023e086c1db8cc5028a08341d1801914ee125c63884e902ea342a000c02d01ae00046928d7f1b060b142608d0b02ea31c2260c645097e191c3a0435b8b7a179a162c00101ae35fc32284bf005a360c31a82c51af2001469f84150806412c64b833b06362abc55886290d3a3e6a162ccc71b0d0006000849f09360d6a000c2c50e721cdc39e8fcf1cc640bc0008d4918f20bfe26482fe8003398c016800b0ea2000465f8c6500a6) (ReplayFast.packedGroup 6 0x5d4692403f80021b5c006800306be11e406280c7195e093464b403b805a0034001835f08f2002c00286490b1e126c01d8d03099605e40288ecf008e1cdc0d986f10e7e00fc18c8c8d2096093423d8ca91baa35142c285a71a9d00fe111800100060d7c23c800b000a2a6c559803108ea352c557860307b62aaa01dc003005a163c006800b0ece3f3c39c8ecf00760604680403b8016003401680030b1e1d9c7e787391d9e0c541af8479000a2ab481384c50e5500b600086d7053a0034001835f08f2002c3248647023e00b406e8d431af200d418b8c9b0076362c2718497097e363401f8d0f02f201441268cb3018a01c434a8fcf0386332201fc0dd000200ec6c5800500bd00ee06e8003000200fc6878005189e15bc1af803a807f0374001802d1a860c5c64d80010dae35e4006803506be11e40058179217e0934659402d80060d7c23c80d700021b5c001835f08f2034c006803500061b2437f869b01ba00b401f800c805b0034001835f08f206040348d288003000c1af8479000200b40348d58805b000469b802d1aaa000c1af800d060a11e40058005062a2a6c0c08d1e805b00340008d37006a000c1af84790016001408f84b5005a35642528315054e1be43a28147033205446ad81350b0e1db43208d6282a3162c0504147800234dc001802d1ab20c5400680350016129415386f50de212d400286490c8e047c8438019092e136c26f8d5f1a0a0dac68f41358c92191c26c8497116e167c6b1402d80021b5c001835f08f2092c2d58d62801b0034000802c801b0004634800306be11e4006806918e90376001835f05fd035e0348d4281a701a46bc406f9fb200ee0dd918a801b003414e8003001600143248647023e31c463b8c6509c6125c25f8c79007601bc83887391f9e070c629406f98e2132c62e805f80ca3f6201dc62718c10036001800b000a162c6388c65098a00346268ec9203e1be4388803b18a22db462e81bb189d00ee2c5806e801b000c2b7835f08f209348c540038002000c0068c71005b1b5c634400d800600b4000800d1aaa0004279400d80061b5c69f802d0dae00d417b81828007000400680031a6e1c246a24003801a00b40018001049e31a2001c00d005a000401d8d5b0006000468f81811ab62bfc6b1800b000a1cb45504003806a000c24d8001001619242c382c91a0a46e40288d1f0dd2357c27090d50b09011e0bc80510eb500ee006802d0006126c1a182f709de002c002825d1a56060401d8c99045e33846888a830452054201dc4eb09ce34443b58d98801b00b402f84c50006162424d800b000a191400680d31f9e0bdc0238181154a2a842de80d7006a00ec19385450c3a294a06bc4f10269011e001849b0016347401a803b064e011c64440d3898a1624297849b0016001439c87470a063b3c0c080d31a010036001849b0016318400687390a0613fc31386250e9a31e2006cc650006126c00580051f9e00ec626800d2095034e82e8c4e80bf000c0008d3718d200d426285890936002c68f8181204e1ce47e7803b064e323c023c31101ba1302006c2f70019000e0008003028e3562001c6d70aea0d0c005800504ba051c02f8d431b160a4c02382f701a6363406b80030792468c01840d7954e1fac26286af0b861cdc33e8d950ae216f455040d3828e0d6c6ca4047828e1a8a01fcad519bd00b623c802d00d235a2016c03f1a7600046a886d71aca127c00580471ada00b40698d6b01ae33a2069cd210002354436b8d65008e35b4016803f1a76127c005864909c6034c0d785870b0a069c0de8c931a0e1cec01d41af8002354436b8d651a42034c0238d6d005a34ec00585070e723f3c0e18cc281af1ce47e7803b034e324a023c0011aa21b5c6b2829d1a76192420a864704c6102c201811f097e1d6474384970986138c6b585891ae2341c24f8d2102ee01cc636403f9a7600046a886d71aca127c23c800b000a191408f8047192606bc6b4831b00763f3c39c803f1ada12fc06b87591562295468385411d9e31b201fcd3b093e00ec7e7873906360a4c0168d2119d235ac27182a901a600fa154c64501a62ac20d7c6490c8a3b12023c0011aa21b5c6b280050086050c25f8d6d005a11ec0d78d691a76127c14984790016191406b803f154a0fc4563403f8c8e35d401f8d71079218dc309403f8d5e170c2638737007e29543ee853b0cf900fe29e85450fe219f2016c6271a410006000802d007e011c6b280d79a42034e0c08c6c808f00041619169007e000416180470b3e35d2023c64909b2105420582c4807f00041618649082a102c154803f09b2168c162403f855200fc0698315005a000423c82c3000a10542058069008e0c846bc40d3855200fc000847901a60dd41258d79094a002c2098d0b01ae09341f18c9686eb034c00084790586002c1ba8305180d0dd615480d30826000423c824b005a163c190cd0f02f231d2069c375055200b400084790586001420a840b008e034c19083d7049a321c0bc8c4c87af329c0bc8c5086430b0c20a840b0641034e16184150816325c02181a701a60d521bac587055200fc00082c30016001420a840b06ea169c02383d71af2342c25283e38d6200ea1ebc40b082a001416180010552011c01f800b203e0f5c37a8e630c3e002c3238d1920020ee43b091c087af)) (q (ReplayFast.packedGroup 6 0x6bc10d826d03e906be3258489053a008414d81fb1fc619dc79e8f1f1e123ad46fb822502ea1b8a0c1c35f01a6116439286c11f36173435d8fb7073e192c0c1837b087206bc08c80fb089a17647d441af80020b5c32581af0f2a30240f18780835f1aec67b900b03c620620c1c78919ee0dec0d740d39f6e037c0a340699f6e0d7c00082a500e21c9422c814706fa22d2000c183049e092c4618fb7028e00041c080690496060c12788c300e21d8c06980010c96120414e84930536096c1d183f107ba0c142f688d111923b1c2778f5b077e18a212dc183049e092c461800121de0fc4468424f81a60936234846b08ba118c6b98d751f51092e1f48000830b042c3e5418381a611640c2818300020a6c39286bb0d8234f463580830a6e429a0c2c069030a1c94111c6bb0d8234f418d8c6a830b034c22c418381a6116403480010e4a01c412641359fde09b437287f7051e07ec43f8d5310d101a603483f1000101a6069813504460a74069829b03063d1c216808300d2061445c83371f4a14dc2b7859b1f2a236a0c2c06901a604d4045808f030a1e8441181e511b501a604180d3030604d4000824f00d23f7c7cd406981a601a414d81831a7234ec32584890926174412584391f52112430988c7118217ec7a2424b8306034c09a842d053a092c785890b08760374207424b81a60a6c0c18f4700d2000424983d104961d842cf8f450c423cfa127c29b1e8e192c240829d053e124c37383371f4a17b429b856f0b363d0c63585d10ee623143468f1b0c4e1642125c64b051e19ea0c1c00104960e040c1424b81a604d4111cd3d03871aec7ee418381a604d4000818306ee1e540c2837f0f3d061621691b31d4e14fc1fc831c8307020c0c181c3011606120e1c0010c96123c24085b10ebd0616000837701a601a409a81850002192c1f48438830b0a7c14d833b11723f7c14d82a11f361b1c2e683b7115d060e00083810536034c09a8001060611646fb8f4b0e4a1aec3608d3d1f3631ac0c186271e3d060e14d87a1030603041c38e7511b60d242c48f5083071e8400c829b004a026445c808b1c7904d6069800100d204d41c081471f6e0fa446141358002034c03483e911a2192c24084930536230c2f685d11e8501a614d806908d63d1a069c00101a60fb409a83f1030a0d7c03788d11fc2060a0c2c0d7026a060c1f483ed118502be14e829f089a02ba0c1c13507ba192c2408493073e17b40c183ed11a1060e3b18725053617447a98d491a8e11ac0c24135885a060c06b872507ba04d2057c0af06a9060e21681830e4a1d8c125813507b6070a0c1c6bb0d820d7c14d8d3d010631ac29b8337049a1b1c1f888b881a700041af842d0536034c111818300de092c39286bb0d8234f463580830a6e0cdc126c3e9115d092e22a8135087e0f44463418386be0f840c188ae80df230c45a843300dd088e069800100e21c943b183f103870fb41cf842d0c96120424985ed0386234422a843f11c5070e1f6835f05361b1c3ba868f1a7a020c0e1806f1cc2100c1ee81858ba23edc1af842d053a008400c829b026a217c464830509de18a42fb85ff043a21b40c28e5a826b04d422a41c38052008400c802511661de41ee88b0835f22bc7db8858830710bc0374151891e122424084930f3a2f8446641478f3a02e442f4135887e10f446540d78d761b042148d3c81a70c5c18a8d2680e31aec3608fa107463e6a000c019004a000445080d300e21e4404c808b19ee1aec36187250eee1de463588a708d60a6c71e831508d23922038c001114201c406b88a92366229c45682850269035e08980d6826b043c3e040dd85360a843608f9b0b9a0eda06bc001114201c421688a708aa1c9435d842b03ca2052069c001114201c421688a507b2229c22a87250d761b047d08d3d1f3631ac189868507420f54451407181a622941ec807081a7110c45640018002034c06b87c11ace20dc13a810b10e9035e2208379114d034e037842f00e3229c21f88ac800310b4069835f000211a4453845508a201c439284330d76228c1d18fa080e310b414d82a108aa114439285cd0d763e841d183b711450006069842d05360004038825b04aa35342338d1b114e115439286e515f22152000c35f085a0a6c12e82570002353c6788467114e347422a84510e4a082c372885481a710b414d806f085e229c6bd845480e301c4453806988ce1184034407186be0a6c22c84510e4a173435d86c11a7a31ac04185370372228c7db885500e21f0413e886703f6086c133827710e901c61af84510b9a116439286bb05361b0463585371a7a020c0dc88a31f6e2154397869100e2042c144887480e3042c08488750f2209d48298837102a071c7d187ef047a219a037c29f0536427419a85370106349a034c29b1a9a353c22f8fa880bf0e8c155404788f612142b5403f809e00cc85c403b80f2030437b40358bd63642016c0891211003600689a709ee26a2006c4fb09fa2912005c4310cd900161b48c268007002c1f880010016000c00286bd082a098c12b840b0806191400682ad22ed003600083290017095c0008341076600142d686bc800700041ee83d506810006002800306be00040058c4f00ca01ba005c02d00021b5c0068003001600ec69f8d0b006a129418a8051054e1bfc34d803f00e2) (ReplayFast.packedGroup 6 0x44d417b42a185ae1224240829d053610dc7d490af18ce31cc86440d3810a103c1a382a1071e034c21b8fa901f610b2150c40f07f20e0212dc29f05360a841d5825a87f30ddc1af818508460f6e22c87250d761224249810b07d20fc41ee835b07b61f6c309806904fa42cc4384381881e44d408c4085830a0a7414d83f908ee02140c2864501a619141c043f98c8a0fe414e8d6305362efa042c085236d10b645682850f8110a613c87be882722b413c8874881f0444207889f04ee04243ed440f850a09e408487be87f3034c1c0c3770002108c1af83e3115622ec21f838108ae1e9c1f3d0930e490f8e00088e687b7231c14287c687af09e447343d1887e11043ed43a7800222ea1d0c29d053e113405d8354871715948c14387891e120414f829b01920cd419b8375886e15a21adc423087e115c14287250efa424c3e24205840a1e7c1b488b6841f0a7414d8381060908161b3820e832f065c102433fa02230d2194c97106ce25b2190c29d05360c8470182db064f0b8c6f74321853a0a6c79a806f1ead0c76505872485530aa4686910e862708fc14442ff9f4620ca17cc42308a61c9435d8c3507d621fa17bc0010fa90b262c28356858b1f9414087b0855b09c42ad865a855709c436a42a98716037621b80dc854f30d438a83a6830b23640c2827911150a4e21a866b0ab63c420c2c8d9050a0612131c2671b21096e21a83b6849f19e4067424d9e8e0c6c724424b800222ec247848100320a6c012809f0ada209c047842b1c7a393c35d83151fb9088e450808f1029083e1b98794835f1c943608424828f0da422b413584e609e443840dd853e0a6c5c340d78efa0a143d640d3800222aa068c7db014e213205ec0bd116e151441040bd8a7e150440c40a180022262038c879054a21fa034cc1b10c100de2238f0a8003000401b805f80be0a7414f82a1049a11ac22e846305b235846b1841880bf0a6c235845d08c6353c6a68fa8806f000416b848909020a7406e803705ce0b641728e0101ae37ea01bc0dd014201a401b806900020b5c216848909020a7414d805f010634f4361877700de380c03882dd1c16190446885231f5a051c068913680e3000416b80690912120414e80d71ebd01be174914a80bf017c7db81af028d017e0348001053a01bc02f86c30eee31ac18d8e3f05ba36ba02fc069049601ba01bc16d0536116439286bb0d8201c41118fa11a7a3e6c6358037010612a429b833700be22bc37f8687025a019c06988590262206480580bd03d61e52069c5d301a5037614d806901ba3d1c14e8f3500020b5c24484811bde0b8c06b8f3e81bb000414e829b026a037479b815185d637b206ec29d053604d406e8f3c826b000414d82e11bee000416f82e1053637c406ec00105ae122424080d78c8216e429140a180d2000406b82d70912120414e829b014237bc7058df905b60372050c2d70912120414e813505b20b9470080a11bf504d616b848909020a7414d8df71bda0b7c0508df081af01a400082d70912120414e829b026a035c392845905ce0b841758f3d01423cda06bc00105361aec36080d71a7a31ac0418537066e1fd40358795021204443e2827710f104d600087fd00d6083a06bc00105ae1224240829d0536035c1118f471e6a0b8c06ece03014319042944069814204d43fe806901be00640148025004222cc000829d05361e740a88099011601ac6d68db51b560b6c2db8db080d3028409a87fd00d2230c1af80010866037435280df028e1e74103806b218610cc325848f0912120414f84930536093c19d85cd0bde43dc31e88cf0aba033a127c29b0542096a09ac0690142230c14d82a1026a093c45a825b88660eda127c0a1091e12242408493049e1a0c75388cf03be2332127c0a10eea1a3c125ccf7041f1e740d7c10902221f2c13b888a826b028409a864b091e122424080290042006424980250b9a17bc7cd82070eea051c347811106fa222c4598273085621b446781fb030709b46e2413580d202841f588c2814301a41af829b01be060c22c87250e5e1aec36086911f4234f47cd8c6b0106173429b81b90f32402c40d88c701421fdc7f7885b041a0a24142887f02161f1a050c35f00d2060c22c87250d7634f404186c118d614dc7d0829b1f3617340dc80df0f32402c25180370e5e1a44188800105ae1224240829d02da01ac09a8df71c02017c16d86f91c221d1429382f90b0e028470b413580321aec3cc900b10361b0463585371f36173469e80831f42120409a885b028a08341078dd28307037c0348183115e1e641258cf68307037c00082d7071e0d7c2168489090206bc125824f0f2a402c40c80d30c3e116439286c11f5a060c03d81df0a521fd4035833e849f088c7ee424b86be070a0d7c35f1fba10b435d86c1035e060c7d683eb0f4233dc45c41af80020a7414d807b1e7a37dc17185bb1e95060e3c48cf710b1034e1f588b8817b3e6c2e6864b091e120414d81990ad210ac39088b703722312034c0df06be000406984590e4a1b0463585370d7634f404182d70536060c1c78fb107fa01a405e81c9035e402c390879e835f042c3da8285105502f62478489053a008414f8025021602f42c2835c80d3060c1af80d308b21c9436086c71f3601a47db81191ace06bc416827510a506be08c8d670b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x227c14e83df07aa112c5a2887f186a0a0c17f88528143017c0c28019113e10fc3c780710136046407d864504fe2194050825b07e6448c17c40a180321a6402fc01907da017c43a409b80320d7c1b4837310f2037444740718032028202cc01907c60d6c41586791a1900de041829f05360f8c656835a8053108c012c071053a0a7c22a845908760d7c1a9402186e6116200cc11100321eb400c809b050607243c240198216026c0e48037030a00641e8815100e2123c2448481053a124c40f802510860dcc2118001108e115c33391610e4a44fc41e86bb054230d4010402585020a0c3ed401980321f4414288e2804320b41418860803305fc00c861f02a200dc0c2848f091212040108493004a14940b3810b103e0a3c21182c50052034c421402987a201c414e829105360dcc27c84571efe3d2c7b28e7d1e1e3cac39484d100b2034408e81b704821a340a985f90ae23f5c266402583b6026a00cc09b0052008400c802502d605fc0ed899c82ff072404d40d382a2034a0b5c10b02d612242478493090201c404d81c9103e187c14e829f231e184a0b5c61f02a2026c244848103b60724292816b0fca210c27c828f1f0505ae244848101360724038848f0926042c40f828f1d0a3e2c0db8f1682a3078c04d4147887e051a0a1c5e502e205fc787410fa2fa1c9206bc43f2089026e01b818501360d7c088810b01ae108c087882b0fb61104815410f806e061404d835f0222042c06b8423087e115c39286bb050a3f543da40eb830205f46ec40c99fb63eb204dc11100e20a6c04d829d01923e9205ec0a30d51026e01b8185040a026c08881a0813708142448481053a0a6c05e809b01d63d647a081430a4e07b408782dd1c09050e14d80bd01d63d0414e8f59040a38140f382dd021d03ae04d848f02d5026e102848f090200a40108019004a050c2b581e903da075c075809b133a019c19087ef04460e820a1c0bd040a0a7414d8f591e823db416d810f053a3d6414d8f4105b612040148021003200940ea81e7133a050c64187ee821f228440a8019004a026c7218790817b08140388537017a043c0a883210495054633585be821f02f4102832102a102f629b82050912120410780bd0a4e148c0c48667021e019a107c537040a122424081e90b7214a410782a98c7e467a107c019090207a40a180670042083c1c0424b902a22842a188a8821f006414d80251eee027c126810f1c9108162478481049615ac1028071053a0a3c154848f090215ac1aa438b887e414a1aac0bd1eed092e14e829b060a123c0b5824b0cd601c414e82a992163c42125c037030a0a7414d83050b72092a107c1d70b723efc70581711e190816088829d00e20d5c14f8353089a00dc0c2848f09121204249820503ae207a0a8c8a1102a151445541178d12193a087c19b103102be16f8150806f01c42348036810b318c6c24071810a0aa41ed838b074e0f6c03880af030a0214247848100320a6c012846308ba045c04c81e30ada27ec7d4810f011e022c3c0410f8536083c64d8315191901c60578185003200941aa8879021e02643c7808b113e1224249829b07de0f641f283ed112a221430980710bf638ea087c355021e1efc142889e821f02bc087818487b702bc0c2845d08c611ac04286451f5209542ce8fd0874338c40b98e4087031fd440385450fc10d6e45f808b0f590d5613c80af030a017c1f688ac841f11a46488c9308c611747d440af841e09e41c0820f06aa02bc1ad83a1084621e421f83ab87ce115a1d0c2790f1d0d6e1aa820f07020d6a1c3c2850f7d02be1c580ae80e301c443a435587160d54057c0af041e02142bf87b9050a083a1aac20f06aa02142bf82830f090d561078369070202142bf8283107506860d0836906de2282107c085041e227c1c088bf0716006401285a703da078c3d6882b01360da40468e48841f02142d38085070222fc1aa836906c21eb445685a3041d0d561aa8085070222fc20f84570e5e1a4439286bb071600a40108019053600942ce82891eee0e1c12681cd03be069c406899d23550d560428381117e0e2c14e829f053610ec22087db06aa02bc05187ad06d23d1c2ce8f7706361aa21c5c5a901090e1e45f842b10550d6e085811106b50be617c885280d301a44634381810a0aa61c080dd0b4a0aa217bcdf705ee38021c0c3e3000202142bf8283108d0c3e18783811f06188c79543818c42189c799430f9e623e343128f8085ef0b6c70840bd817a237c41385431175034e14087ce810b0c3c05f80d30912123c2c2808507420e0405f829f05360e1c142838b05ed0e0614f829b070e0e2c1f1430f81a612242478585010a0a7414f829b070202c472a8355066a10ec2238083061e06121c0c48f0912161404283a101ad034e0698489091e161404283a105ee0a141f140d38912123c2c2808501a60e841c041bf9f123e1a069c0d305ae123c24481bf088e06141fe80850b0a12041d586670a460444102832081a7123c24481bf088e06141fe8585010a0e841ed84230222081406943db87b619e41f8841287b70e041d5c48f09023c440e4856a87030e0414284288703227c1a3c2770fb50a861378e12837f12242478585010a0a7414f81be81a7061408c835b07b622b2042c469081e0d1c04280d305ae0e3c15083e3050a) (q (ReplayFast.packedGroup 6 0x5c01180971a1a1d22105c2390486218a102cd331f6507160908125045d068633c8fd0831f02243ef418d880214d20c2c9791246249429f892882ff006c008809882fb11241668c9482e70df43b4416b86de11620b4c08921ea41520b0c43f083a1a24212415d84de19720adc5d3048a18aa0abc42701d20a9a017c2e7005d054e067879a82a3087475181b8829f3eac7ea414d883a1152000c00122b504d60008ede825f00042a6411d8002160208dc0010aed045e0008ef481db000487d40b5800202d206ec00121d10346000818c813700048454077800214c2039c0010af101b60008fe680d3000483e40658002152a02fc00120ed00c6000818e8057000424b4025800200aa007c00f004a18dc03b402581a20094032800f0c8a026c0188d0705d63172018c0770c7a017c30f80690c8a132c03685870a021cdc37880311a5e41bc672403180d240f466a864500da161c265805f0006097412b821900d213bc039818b006231e41058c5881a7108421f90ed08a90346012806500d213bc007800303162a9c13c828f15290296210843f022d028621f876480cb003c3228065082a102c04d806d0b4e0d4a03bc46b051e186a036c46b09e9019612e8e69079213ac1198ef119320194322875d039e074c3394069800601b40348cee80db000c0be817719d501a60be81731a0100c663e800318b2318412e8c5d046205bc53840258062003c2dc828f0049014660c8b891f6e303a01fca1b13c600ce7db8a12806300040018cf51a4a003c32482610c8e0974638817b006600fc0c58d0b00a201b401880a11b0608c411380770fce2a4c3698ff1061a35fc052849709c635f40348d650b7a1aac2b98a61068a0712034c2e71a7e18f403440a58c8a2a440018cf50066126425e84b71cbe34fc6bc82e70a8235942de8a8c8143342c0018cf5006634940bd864704ba139c66d822f044a185430f8631029a35fa036c00f007e342c001818b1a4a33d4638817b04ba336c11790cc807f00040018cf518e200cc692817b0c92191c322812119b6013c036803f0d2a1a4c7e78ff11cc6026c1868d651afe02843ac84971aaa130c80140a1800633d425e84b71a7e1a5c6bc406d98e21914018806d1a7e0b9c052406d82421d646928cdb009e000c67a803302f6097425e8d7f061a1b34817806d014235940628caf19e606ec62d40318c8a026c01840a581363592017c32b1d7a00ba050c645013716f42a3407180a211c2034c6470c8a12f42e7405f8006128424e8cf88063053c6b28c7105c23552007cc8100be01a404d8d87001e00c40018ced19f9003e0018cfd0136361c02f8069190201c40078ced1ac501c604d8da51b0e34cc0018cfd190234641b586d31fe2395c668400f9b4a01c400784eb0eb901c604d8d8700be01a4640800319fa33b46b1807100d234cc0018cfd190205ec68c818b05e101c609080710136361c02f8069190234cc3ac84bd19ce353c11482e9175d01c602f80691a66000c67e825704ba368410c820b00e1026e02f809b0e36369204dc00100be003c699800319fa32040bd80330c920974208809b0c7e368418686c50de20dac68c812109be14440b4409b9a66028402f80690006095c12e809b043201c65b8822919cd01a6699861f00d201c46d2862301363682034c61f1a66000c32382570c8a09746c386272382368430a847b00d1017e068805f1ac639a412e909e80bf000406881210c92191c02f8d8709be125c0c380a480bf34cc0018cfd190205ec01982e30942339c01f86951fe2017c097400f84ba003c117800f1a66000c67e8c8102f600cc3248647081601840ab806502c2057465b81071ac62e040528d8705c6132453286ad13410296699800319fa32040bd825704ba12c4259851f1b422efc1058a72801f34cc0018cfd190205ec32486470816104400780651ac6339c0528da5079a08a41df8a891756056c5df82e3170212cc6c340a580ca358c640800319fa191c27486150c72187c6768d86801f003c6d280a5006300c46b140a59a3234cc0018cfd190205ec26b80a50db2034a052cd1909ae003c6d28d33000633f4640817b00661bf40528da1061a1b1437880d3a16e339a052c6450c6a14b482b8071073e353c3a18d86801f34cc0018cfd190205ec0198d19009601dc3698ff1061a368436c902f044e339c01f806d014a358c169800e814b415c5df400f99ce3464025800319fa00cc08d82610816018c65b8107018a35d41a18d9b038a06dc41789cb165203b4052800e81a30974117409b8006191c12b864504ba026a050c00319fa191c32282070416368431f89be8137085c4df40718c8e451a034c2172025017e0018cfd0412334201bc47b0c2500a6322866b009a0992012c6450c8219ca00cc2490511000600c827900320d1c00c800107ae009407d8645086a4572012c109021a00940148279003100a60c2842311960004473803700521c9435d805e806f061401b80599f961de2012c10d030a108c084801907be009439286bb04f200de3d681850206415401b805880bf108c00c806904de178c10d81fb0269006600c889f00be0064084838680bf00643c7805f030a227c21f842300e2026c22b87250d76415440981190c8a122424980d1014209fc1f883e910ca184c43f90b3186a214a068c0fb0032) (ReplayFast.packedGroup 6 0x47c7198e2d02de38da0a4c02703ca07640a4880f011e20e20a4c023004e079400b809f03f2071c0c78027070a0764090811f011a00a411285a3029207b40b8817b1e0d082e408808f10ed0816408889710ee151480c868283f316e408f81c7024226920f6c121023e39bc76d80d9036e20e20f5c109004d071e01381ed03d607640e2c7e304ea1fa20c7c0d5004d054e7898f0d1c66066c18c88168293048408f8f151dfe05c470b41439b6a066c70a40d980ce38b418c8efc811b048408f85b30b5e00a60a185e51db605e477c40278052009c0eb857f01b2226c04682850f79036601480270afe0864046c12102464552013c02701b2023414d8896811b0364013802903922094143808d11ba1e941b982270fa6110482240d9838a03643d582850ef503660e2808d089e04640468149038e054c01380290922120c0908017023e008c14781c9031e15a404b91ab01b1071e0e288e1050a1f320e2c149040a0714085888c838b02340a4837302a6042c07d8027011a0524210844f024219dc44d87e9087e115c39281c71f66092c0e28d18838f07e4013808d089e19dc08f826d04360a720a9c029038e073c408889b087e04920a4c029011a0346227828721c90236014808d051e4394235808d804e054c08a8029011a071c1058149053e047c67d84910916120c24a80d104ae0fbc2f7829d112e22442e98f00829300a40e3811502910a7e090811f227605bc132c1711bd5082e090824b1a3205240e2c1711901052612b87e8811b009c08a8257102222343c69007112d00a60a4820b03b60a3c248848b011a16140e2829f00522124404814b10dd00a6142810b00521f320c7c28f1a62063a112c121023e17946f08dbd0b4606dc70b408d8292078c04682c5113502360a481e3058a02320cec403080a3eca0a4c22506860674145828f004e005c011826506563ecc04b8149193d0cae40788450922120c0908d19049634cc0b787e303d215a4898884084cb089424a84830922122c40f819d051e0a2c19580270242029c3e987b3203609941a3818f1f66102c0078d1904960ddc0b790370f5e07a42c243478f66005c01180970112327a195ccb5196e3eca0cec2250232095c0ce4225858a0894113c0fb004e005c01187a5112e2094147828b1f66025c0448ca0844b0b1410280170046025c241810b03ea204487b90dd1a4621dc29b837b21620cdc382887b07e21744448420582161e320c7c28f05160812092c373235d03663ef818f0a82393a014c1210f761ebc01487b6804f03640138227024a0a2c138826f0f1a07d43c382890dda1aec61a879707ca4392092c6451f66009c06c8d31051e0caa06cc02701b204943c681cf044a0d0e3c182810ef5049601382870249089e06c81d303d20d0a092c2270f1a04840928787046e08bc3c54343804e1e3413a878281b3009c3228121023e1dfc1a180d91f650d0e013828b06571e3413c87aa8643199483942ff89f601ac17740ad81c202b217cc607040608ca178c3951fe903de070822901ed0b6e0c0847280df0b94037403584de00d2148c5512151092e0018cfc8447191423241f389720d3a097c117025d06ae0d481aa82ab0dbc1b98aa0815308041174091a336155201cc0390122397a014c57302963c52013c0a9017e191400b801f004e09c47d980fb21ae0a3c0ed81c9009a315c14087ae804f02fc00b8023012e02fc0138155005244046b381f4805300a40aac64504d60a3c7d9804d02aa073c0c78c9e82ab0a3c322826b1f66009c05f918903e6089475d826b086e1974625917106ee122c8524027817e19142488483004e0a3c13582251f661014788856b0b6a075c75d8c4a805302a47f640278052009c092820b02aa074c111887704f222f2111c2231022226c4469055087e090e35d87250aa908f643b82751071082e162819d9136023614188308053009c05480bf0c8a046407d8fb304de00a44088279105100a614880290fe621dc42b8243049500a605f81f906d23b5c0908125023e08bc4d2820b0b7638d2013c0a9002e007c013802301722074459885d011a00a4443819d0ff60494139827510d6055441f419d88561afc36e8129033900a605480bf02460494147826b02a607a401487fa841f108c081420b8416214411e884e815302fc235820f04ae02a408a82db08d20bc41f78891111a191417c826f0cae21447248e5106e2175443983e110f50be664f8fb285e30fbc44884310916120c24a86591fa209bc2f983cf1102226c30985fb1ca50b6e044808b1022343443b40a9822a243c23580bf041e089c054829104ae0fbc24184951122214416d85f310f603a42ea8e2285b7095c23580bf041e089c0548877121e0fbc1488891091612541c183e1079e226c3098873110217ec1b28e4681530fbc2188483092a15641c4833701521962113c26f044d0b1613c82751091089607d864504490a9e12b8676853b0a74428429f824209a41478d191a2e3eca14ec1c504e6213a14dc27911c9095e1ec825685230224045881684cb20e43e180a70f2509861c8815684af0fbc24584950c26095c111c2790445096e7e48dd084af0484092823084970a2437686bb20a908e62a0836d0e61089e092811f042d08961358fb2844709cc437421b8d821aec57c8d40843309dc13c87d6841f))) (q (q (ReplayFast.packedGroup 6 0x39ea018c03101010b3e1b790c485930f741c742c58bae17444f6423b84ca0a7c0e4823a853f042c1324297851e09961328297053e0b1450242c7803a0b52162c28517e90a7e086826480f30c2472c807884cb0a7c132827904ee359c51d42c1a0aa0af635d872500410aee87e8c2e841f1aec107424b987a1b445de4125824a0aec1258a388577042c0928bf30576359c13b8a38857704945f9827516b104960928115024a0aec14bc10d052d0aee5fa810d050a2812092c2bb050e049215dc1191ace0994092423d8ac617b2092c23d024a0a7a153cb0d050a26f2092c1d7024a30e40858285146504960df81c9021604941b98a35231a2c2a092c4212332049422b87250d76402c1428b0c853f439411e429d86f60c248508ebe84af0dbc822411f84da03ec0fd90ff023d08f611e8256853713e4123862e847b042c11dc23d050a08ea14cc181222508ee11d8a3a852f09e413b8a3a82af055c1da429587523fd2146c4f70c590a2e69a8d8f1fc9099613a827916b5096e392872f15f22e5212bcbf505062ce2126cfdf0d8d092e1428c3e847b27541418a3a84770a045ad4125937a049451a4227886e3b9418485650832171c8858769075a12f47fb80150739089615183a48447343435c8ee484371a247d642198d8e3f240a6420b8ab6113432280fb1dca10dc880830906f6460c72c84bd075a025403980ab0e0a0b3c23741f1986a1aec392814c837f06fc47d8d67127209d40858964837f0a144c3416f863a15520abc15702de07c444e8d6704ea212a0abc15703e21f620b7c15703e205ba0abc157084606fa102c2711a1a0ae425c84bd0cb507e625e82b883e3055c2118299052e10fc84b41ed84061a7a0e3c64501f60c241bd9101086e156420c833307360114038415782ae235c0e382791111071e0ab81c702ae0a1446b41eb8b9a36420f3c30920d5079612990e083c314cc7e841d58476084a0e3c10b0f9107161bb90ba837f0a6414b8441212d0676210825b1f5905c60b88ff4831f17347724171872e01a20abc11502ae22740c7842702e20fbc449418f82ae04541f2887c82eb13dc314417187b2055c4418299052a0a5c22185fb0e3105be08587d882af09dc08682790fb1054e2f58ee480bf176c02f414986120e2421785590cd244048c18659028f01147cc414385760ae40089180827b0ae425c84bd0cb104be7d782451e09048e2ea8156824307ec306411f83f645cc01e90b2823b30ec038411b9e5638440ba8f0e822f045c7a582dd1ec9045e17482e31e7903561f380d481db0de47c740df80c6399a06ec13d172630c42eb8c4281b7127416d40d9887e110451840d5883e051a05ac44706f20ef2056c3732089000600082fc81570004097409f80021722046c001023901e6000811a80e7000408b4071800203b2036c001016901a600080dc80cb0004111405f800201ca01ec00100d900e600080688057000403240278002017a012c0010055008e0008024803f10dc8994017807a02b2000c0270922120c011809f0246037c06d80d5002e079c0ee81d10002007c03c856a803f009c05f811f066e01c411e8337023e0364046801f06320c5471e401f9d0238547278f4f00ae00ba000c027002e008c06f80d503a200040c7849109160b22000c027002e00040e881e7106a09d44394001804e005c0e880d501be008c248848b0906007c24a82d70072000418485851db900e6013801703ba035406d80df0246027c01180bf0922120c01c91a100f30dd428440398922120c08f856b00e202ac7a78e751dd238f4253819b063201e401c40ab823e0b9c6ec8db502860c5c40b40719c92019c73d8f471eee01e4256819b049a00e200bc02701be048c04f80230916120c00b815300e20af429387ed01233e1c0df8f7305d2382a038c09f0246009c06f80db00461ffc0a9816f0fe6035405f812105ae05243fd83671e1a392473d8e0b00e2015c03c863b0d2a1a4c7f882c7025a02ac2c98441012105be3f98483002e047c0338e2d06c60c5c1b387ed1dd21fec1f082c082a7027c0a987e3004e036c0118491090605bc13a87e9051607840ce856902e505be0a98023004e048c686811103e1054e04f802703aa3b5a091c28f004e036c0918153086e0c24013837d013e008c0b9816f0fd207440b8418f85ea45c20b7c02702de07440a98123086e05cc1be8309004605c606a86450caa3ecc2068491091616141ac416f813e39fa0a9c09f004e05bc0a9816f013e008c013817103a20a9c3f4417182de008c0f8816f004e048c2418491004615a41be80db0906005c69a8769066e19ec21987050a4245c20b7c123013e008c01384910906079c0f0828d0ffe1f7c4028569033a15040b98c6b01064062091c28f03d6027c013812303ba4502091c12300460a9c10582048247008c04f812302e20b14446816f10ed05c604f802703a23b5a0b7cb0f1021048e0b780270246047c138903482df009c24884830ad607840a9c1cb03ba071204fc121023e027c4d241498226009a04fc023013e05b424584830c82149207cd1ab1e0e0994771409f8906008c0b6848b023e0484014852707e21492046c12102a5008e01180db004d008e01181f9038e063c01383850242047c046802902e6168c07c40238046009c0f28017013e05240fc81c70242) (ReplayFast.packedGroup 6 0x42c0c8856f04d206c429b8077000e078c0ed80ab005201a42118b9f012a467422b41a384fe2a320bcc0f7189e08b40bc4191800e078c0ed80ab07be06440d19159021611f484081ab805203f209dc15f027505e607b83bb21663f6423e85c0800b0da41b98c29000a174460e407f989e06d4030807e82b7299414089a0801b00341408a6d09ee29aa09dc611046904de12c81910466183c012413383b6001a095ca2d1f5a28ba08dc0e1020b046c14c8deb02f23c1a070d10701c103f6070828114de035453340f79de23bec6528f67077503864d68283133502ae1478006812b29ac14089a680e30dcc1b48b4c80d30dcc1b48aac8013108c19f400787aa113c08c8095000e0024038895304fe25aa003c44f21ca113c08c8007012a0024038806906de0f7409b406980d200240388d0d07be025407b4007889e04640038069001201c422483df012a0f7407080fd055a02ac2ee861509b60e54168811681fb0b3c07bc2f701ed001e0718095000e24c404a804f850625aa003c3df0012113c08c804f000d03de5f78c03049a3012003c44f02320414034809506aa001a071c44f21c901a6004807b00d102ae2b082ad055617741ff8b090155038615c84bd03e502561ea844f012a046205bc27904e627f2059c3f70299025604a81cd0012322c038c26d03f63d344fb8070812b0f7c04a8009009f013c377409584ee113c1ef8679089e0f741948006809f02cc05b826d1f86008c09d809521f2085c88c81ff0aca08f2003c007009d01960f08064819b0ecc7d840bd856a025419b409397de30d45bf40918cc63432028c30906f60d4a004c3d51f8e0f7400480bd0416108c1ef80cd07be002405e820b0be207341bd844f0cea01441ac80fd0121014622786750be2014407082451e62175413c809281c303847db82791891038613c8c3680a317c407180f701c209e42e8805101fb0dbc7bc40f784f22e62071c279171d02f622781190012073405e83dd01b6258c4b0894312be0d840e18c3481b709e413a8940817b0f7421180db059e116439286bb01c60b3c5ba905b011602f2071ccf7020203a45ef40db80120734071845904f2036a071c27905e9036e39286bb070e30d406d40cd819a028402e40e184f22e6a06dc275163d02465e98b731f6e2f6a02ec05d1309016e1b48a1080130f541ee844f023201a41ef80090846359c0488d0d00b60334392845906da24f413a8968819b1aec3608347130630d44a740919ace041400483df00d2113c194838f009e116416887250d823a6c0188049069e08147a38091074642947bc406987be113c33c405d92a23edc4cb405b92de25147db8972809326141418936806324cc14189748013113c08c83df00ba113c1ee800f0012012468685f1084600c46b380fb0612112402d85f7078a038420c80cd064a0adc08b84db0a56148c23f905b0c2a061c0548068819b17d42378f791e523a6c7058f5f00d2138406d80e31ee60804379871f05ba3d1a02dc449079a0e6c03840498612112433d843700b601c2004c3dd07be00242fb80fb001e112402e8309078a106420d843701c217c4227867b012a00c46b380cd064a0124099852b022e0ada066c46f09c20332070c36f06e6305c60a8b8502b62f5a066c0951ef23ca474d8e0b1ebe036c0d58f730de60122004c44f07be01742248031079a0e6407e905f1dca19ec1ff80951ace0f741dc80e10dde028c0048049026614ac1878117168e0a0c028400986be116439786910e521c34353844f0cf6417c261819905460d040fb80cd0d5205b400482910256440c07b871e82573a7c7b58f030596399409540f789860b4c27784df05da0b2c383870b0d6a1b6c1b58e8d01ee3aa2169c30f05a608a45d2827917990b4e76082e31d990a46798828906b1038623d830906720cd4237807706821364079802903160552018cd6701f6017418483dd001e0f7c22482d307860f241e384370be2038401885f1089e19e40718201020e3bc41a280f306de0dcc028827917ad03ce7bc8f291e1a3dec74d87331c1503861ee83c907860b446b383df052211fc2e5852304061bbc1a281ab070101761ee844f065204641ef8105000e19e4027c3dd071e0f7c1dc8ecb1ebe017474d8e0b01c203cc35a87070596410426184c905ba3dcc3798f46800f359c08283dd071e0f7c0cc83b905a60f2433c8ecb1ef6001c74d8e0b1e523c3402780f71de2416c62786b3046602cc0b68ff10402008c095813300cd0ade599805085230b4414886ee81fb0ffc19580950dde442c8a980fc806301a40184291865602541a28351066e03f614882b70049016e07e917a800f016c26a822b000e1adc36c873f02da07da1cbc2370d950e565998bdd04ea2d221c3cbef012709d45ab40318062024c01143858682363c0d84347868e2524326434f8cf617c47bc8949069d03067238e09018239e21c0cef1031607da1bac0c11c890d6e1628a2c800b0dcc002435986b22dec60085d717d50d665f68b7d0ba22dda1aac37306d22f8a1a7c993068f2534212898086870a144b54333850624c2195c5630aa20092018c03100450a6614c811a864f178c772431d96262e341cc83cc862f380c03783271e690bf613c82f78506437a17ac36f06d2302a16dc44f071e0ca40404117822e0bda040ce0b1582)) (q (ReplayFast.packedGroup 6 0x1aec13386e5020631ac7cd81db03f6020c29b85cd14c22cb44978be1164a0fa40dc8b2304db0a8c07e424181c210846e8827d0e4a099c36086c70dca07ec593423b809e060c06981dd04ce110421084550e4a1b940fd82b683bb04440ee823b03c626ba11dc22520a623b2112c43f13bd077647682670842276480389af01c2374439287270d161b940ed81fb1336272c27c85ff048218b2069c04f04760a44027823b04ee013c0c180d30476110421084550e4a1aec36081031f361b1c2e681dd04da364461941dd966e31ac29b8083159a43748588b3481a7013c11d8291009e08ec14c804f03063f1c11d84410842115439286c101a609dc136864b089e19ec3638f9b166e17340ee8d9107d2298c2958b2109f2090479540d38882192c13b80d28307013c14e82b303060a145b34183830604440f1807a8307044415c84410846115439187250e521aec389868d00f6038413e828505422d8c598894107220dcc0fd818314de1dc429b810319ee0fec0418b51060e098c21b8225067501ee220807a856f110488b9053056d0ae61428b6480f70a1403d42b784fa2b2a159c9dd0566277c82c82630bba42cc3a5904885670444476800313be0e2c4d742a1966200d45ab429d809e08ec13b9190853309dc59e429184ee2cfa11dc095139907ae392826721cd034e5a084210d12034a09ac8ed06e62762069cb3d0e422b3203dc23b1281013e084804f00f6034c0858b1a81a7042c5a1843f1262034c59a8369083e0eaa069c10b126204d45a08b43087e414c566826d01a607ac17e4135926203ec3228b43087e414c13f8acd16423b940fd90b3045e17a42ee84e90269056e21b815a84d34154567404f809e01ec085828316fd08f621f80ac842f414c56941f5a0a62b5a0d0c373185d04ce1b984590e4a1b040998a5b0d8e295a027c10900f6042c027411f8bfe2572027c04f089e0684211828317fe0dcc0fa80e11ba21c9439486a71f3a301408f905b21e2457a0d0c04f050606840ef827b22722ea20d0c28315e6415435d872508463744132845903270dbc1ee8bdc82a3414c576414f8bf6180c4ad41318d821aec69e864f010614dc0a8411d86d2411203dc10900f503de11f8b6a805715ec18480f700e600ac159916c80ff30842ff8bb680f709d410b827500fe09d408e807b01c20a1c227811f0846374439286bb04f233dc5a8411f886e159410581a080f709e4134837306d22d8c03d8b50823b09d408f811d01c209b43bc87250e5e1a4413c801906262d9c5378b310262064a08ec423225608f413c814f21ee09242e685d114de088408e8b56823f047c13a827916c901ee137807b222908962e6822484d30aec568411f823e09d4134821680b3016482a4269a246322a11ec27916cd08b658c9055132d047e13a8217045a047c645422d80fe08b4092843d04f208ee8298ad0845b0484645421784f22c7a102c663086e0a82100c7530539011e023908483ef07ec28f852522ae136c72d41eda18e18642b541c3822207b20d0c26f22fe06820abc28702ae070c5c941f382522a2a0f6c1f303da04241428a0683e709e40f64157947e091455f405385da014c0ab90c083db04245218bfc83c30e4409141c3849229e20d8c1291c5906ae2ee8038834f023c897842a80e301c449a41a592aa022456f419f96023f544be419383f61b0486c419183263ffa0bcc27513bd05de215891e82cf0dfc7244161869a17ec5d2415b8cce0a82087c10f08b105561b381550dbe067a0aac41f0e1e1bac18f414586ce0da449e413786c20da4490413386e63f7c390411b8856271a07ec37105fd03de32382f0816f09dc05b40e1800608ea055c60703d9025613a827904ee277a03fc2791281012613a827916a1009e13780270cb9001e2158af28007001c0e4800703c6000a018c27f11e1000e1ea8003026602ac03f83df189e001c134844901ee0f74018804903f60c7203fc0ab0006001c085813307be02541ee807e812b246414288e8809301740248283127e0584496407d89f218a2018cd0d089e0814194838f1e8e3d7c70582dd006101864768283120900361428c3512a1000e00181c9000d000e1ee8003000e02ac68683d50216078c1ef81330a5609a40068013012a018403e8c4f229a403c0b383851d16045c070400d9a1a11241ea810b03c614ac04a8c4f16be15bc755847d1fb2139400685ed00221c1408b80f703c6003c085852b04d204dc6c8814507a641fc070c30f02ed0256295811a80ff14ac082400d82aa056c04a800d0b2a466c22c402985024222001c00703c60f7c0ed800307ba14aa001c0070216000c05581e303b6113c0708449020a0b2403f4003800e000c0f181db07be00a429582cd06060d5a014c00703c6000c2278583082a105c05581db04d2042c0bc81a701fa06ac627802882f3001c0f1844f0592001c0f1800301560d5c16682da8053069c0d2802901ee41fc1dd406981d63842001c00703c60f7c0ed800306920f742958329021606d4055806882ef2d1c1408a1880ef022c71c40699e1a3dcc7948177001a0f740ad4003800e042c0f181db07be11f48408003034e05fc7ec800703b602ac01480e0800701a41ef800703b6078c0858191015609a4070800308fa4204082817911a501a61ef800703b6078c23e90811d56) (ReplayFast.packedGroup 6 0x1f42118069006204cc21f84550e4a1aec2158d6703f609bc2278169022219e4500865f086e153c013815f045d05a681880048267359c0998a48806301f46b3817d026610fc829803104fe04444f941339ace108c507811105960af4482407d84ee0a1403e81d70882414c0ec896a80fb09dc034807d0846110482984550e4a1aec215912302660444142827d175104ce879815b068501f603e81690882414c079407d8882414c03e80f90222064207cc285132901f6034826f01f20444211844108aa1c9c345827d050a2ea481890b31b222a642fb85cd00f903e62209053000a09f4142903112b901a607c80690266359c4758111136a060613c89c6826709dc07c80690846060422084550e4a1b0432685cd026604440a24133923e09f4131891c824309e4518406980d207641788069826603e42118d67030a067c0888069014a068c3928d570ef228ec09080b683471b0439080b184f22922052ca090a82029450740699ace03e40998185033e4374034843f233229245138a4d016228741b6824d01b101a621184551f9201a20cfc8ff0a8202944824185826603e46b389030222283413c8a4e826704cc0ec818483230a14601418585e204ce099818181f245440888277050a3012099c42301f2110422a87250d8209dc32685cd0e4204cc0b4c111058104ce4b4826304fa256208bc111039e001207cc11701f2110421184550e4a09dc5718133028b0a14579413384ce439c098c2851631045e8c680f9817e359c07181d7053a03e4829900703d503e60eb82671ace27041b984590e4a439c8a240f18d82377409840eba0a62bc2034c169028a1b1c4e14047811602244dc40438c8a07ec0fb828f009a0b4a01dc03b00d237aa01dc03b0dc23b8a01dc17b01d63be2002c0051ace113c01d909b0e3900ee2278d67023200141788043007614ac5e0830305f60c048ab876d051e03e4867890b1f4a011c788403b81e200142278d670232010c137864500760fcc147804d020a06ec7f58fcd037a07fc8b383ba80770bc40788005089e359c08c804304de19140d982d707ba185c147804d020a06ec7f58fcd037a44fc1ab865d1e220d7c10a8537065a116401d872901d61a347c182b30b2e092a079c2851321010e0788d67173e087c8298a5f04fe2942002c0f105e2359c2278671000a0f541f482db024a46642958191020a06ec7e681bd022e108c22a913f080e0d5c1db835f0b9a0a5a002c44f1ace3fcc178867101e204cc00283dd0a5604140dd8fcd037a0bb41dd40059ace0bc407881330846113c338861707e6466422a87250d761b040c08bc10a4a0c0c1809157090a3a2c12080f90ad203cc0218337000a083c8b2818504fa0692002c423000a0da47cd819e83030b5c30b81250266113c33881b3020a06ec7e681bd05660d5c1bb809d0076060415b413388462e7c0d184550e4a1b04148813320a62972148c9071f4e245a0c8c43d0846115439286c1052209f45488a8d1f4e2942078c2f11ace113c0fd819104de42540788ea303f609bc32291210bba45cc08c90b3045e07dc274809b067a0a3c37d90eb18fe35346c2804d07ba39720c8cd67089e07ec7f990b3045e36445c684e907aa1bea07fc0ff03210bc60eb80e2852f42ac14b8add011209f44db42ed971a07fc8b342db87664472169cfeb0209001e0038be685a310743bc8391207105de0bb8960859f16f42da865a859b022c0d242cba1a22412164c37306da25ca160c28517fd068e0d18ac482fb292413f89f8816302c40be41c586120712148c9a70522266215dc5fb15250ae688f8724807737ac7398f23007638da15bce1b1c020efc6e742b39f063d941df8ecc807700ec797429788a225ca120c105210e03e20eececb077e3d7a0ddc1bb020905a65158721137505163908240826b13e48bc40a1826a05140b480a1026a01ec02781dd022246240df811da3320a044de811d144105a6027807b026a0284140816883bb0444092416984ce28d408881bf024a0a5c07089bd161e05a48b58a20814304d4050804f00f60a040ee42b1a09e10aa150c0d511d50776088800303ba1c9435d82830235077620f845906d2464c22a41858622061435d86c1085631ac49440a183ba04d403d804f01410a663a7872081430f7c0888003014223dc4dc838b144d028615080a100060f5415982b105322402159c283138d0ac687b9053087e03642e88a4c8143462421180031206271482a86bb0142293a150c2830006292448282c1138d0a7652389030582271214cc8f923260862148c7211355090652282191455080635d86c1040108ee04181e6844b09d406941eb887e29220aac543011e055209ac13503bb0a0403d418389ee0db42cb413580f609d4027807b01a70a0c507407b8052013c4e48285163d00a6069804f053a01ec0f18029050a060a014c1830052044421f842104ce04d422b872504fe439c4e541838052277c5b18111088210844a0837308ae07ac13e8b30805300a414289dd22460ac2014c9df16ce448c01441458222038203dc145022201ea0a2c111135e0894476904506de060a038c14500e1060e1f889ce81a7034c0c1804f03ba276c13384410842115439286e504fa07ec59741dd81a60444027818301a6077411d824103c603842108dd104fa1ca438687250d82)))) (q (q (q (ReplayFast.packedGroup 6 0x2f72052c0190062024c05280a901a7034c4e640a9803226d400289e1141210cc2118fbb08aa1c9435d810301060df40f3850913fe364c1b68067025207444cf40318152024c13b801900622704511842b0d761c943bc80f08063006401889b906ce116439286bb04f2046a018c019161e00c2078c3d5146902c61f589da815309dc04980a904f200641f48a1c81530064054836d016102a621184590e5e1a4439286bb08660064002837d0152116c08180830a12364c0338209051102964da8a0102aa2822049c019000a02942118fbb08aa1c9435d809301fe001414289e0814b029413b801904f207640bc40a5814a006400280f1022e108c7dd84550e4a1aec082411784ee006413c8a31149202341b68a4d07e22872054c0050151029600c800508b21c9435d80f1014a041604980ff850a30d450140a581e21164392801904ee0292078c019000a03c44f0828516fd03c600c800504ee02a613c89f0814b1aec61a8120809313dc146820d0c5100660858049003204241ea82648033012400c80a5015203c41b4836f07d22bd2078c109124604dc1f48048819724ac1b48b02815310f4829810b0152108c00c80cb0856036e35d87251ba1032e08491748153029400c80a906d23f0413a8d6716a102a6084810b0151029608580cb003210f408480eb01b609e405240eb884624ac1d58b028197042c21e90450846006408484570e4a1aec0bb842b014309e44bf40198092032c078801906de042c1f48ae504f22bea00cc10b0031021621e8b1901922c5a00cc423087a032c22b872f0d221c9435d80f1010a001405080ff0206020c00c810504f244040ce80ea820b09e45774019810a2bcc58b801904ea297c0e98ad081ff2b6413c8ad281e3016406540db84f2247a068c2011f09032e068810b0212032a068c10b021202144b5827522122502059c97f132205bc49540a581aa2b9a042c43d021602840598085014a09e40a840a59ace0292042cd67009e02145b1827517fd02162118373015a115c0428af28167042405980cb84f2359c19940b3821202a64b58d6701b50296056828304f22b32050c3eb0091026e0858b42811b30d435d87250166048a042c7250e5e1aec348828904ea091413440498092042c6b38085070e10fc13c905315d102166b3810b0092042449b827512c501260848049010a10fc0f88085087e042c00282171285021600280850d7e1aec35387250ef20a7c085905b12d62bcc05180890326032a024c1091ace09e4143804f186a1aec392877904ca112c7db841d20b6028c06d827515a22d9c7c981a106d22d8c0e38048810b30d44a88d7715b101b64a7894b1f4e246a021c36f06c223da013c0ad1209001621180048047115439286bb04ea4492002c2070046009c002804f044a00a2011c111004500d68298902804f081c00282810051008e10380050142013c014828105061de439286bb0595001601183eb0046010c0028d67084600d404281d107aa009c5258a3721ba28940788f84804f008c02183d503a2021401a8423004e00146b3808d21ba01b48cc80f10ec901b6510806d1345023651c806d1355021601380051ace060201acd67000a009c0118035011a108c04280230086113c04d408d84e626ca021c0d1004f00140118d67008604444da8423004e283486e8a0107aa28146e880a500d308043924027889e009c04d4043811a00146b3842300d2049421e804320a6115448188f30e4a099c37281fb20a62ee2021c08d00d2049421180051ace27144da8dd104ce1c9435d86e503f626cc13f82ca800b008c1f5804303b20012036c0190d023742021c2770882108c22a8023000a04440368035028a1c9414286c1008501b600281110882108c03680050222008c054844108aa1ca434681270a6e09f45408ba3174a1dc41f4836d173902a60e8800480db01b422a409b822219e438e406d8e4a1b0413b827d17462e9c7d38ada800b008c1f58d67089e434c211806d011a04946e8809b000a110439286bb0d8209f48188dd700da0a14054806d04ce0a14116864d0b9a364482a895c81531084116409b800a40c4571408d87aa008a021c117008501b60118d67089e01a48b0811880d3008c2f580050442362410e90e303fe07f409c808d00da449a021cbff0e423012011cd670046010c4e38d670046010c03481d704f226d2034cd670046010c03489c10136359c8919110813710fc6b38023008626ec034826f1386053413f872713661a2c6c885cd206242cc09a89988087010c01181d704ee0512021c0690086448c0118ae2808709dc034802315c609bc818828514be010c579407d850a2c5a011c0231ace01f42118069004e02166b3808507be08148cc845504f21c945058a26810b359c05b903103b20012013c1d71f76414c0ec88f2804701a401180271ace448c05b403184f2289a013c02300fa01a48918d67004e27cc4fc815b02aa27d2013cd6707be4664829802702b63422013c02702aa282408888fe804f280408888f68047009c1438d6700fa01a41378645089e19e413980311b2203fc042802302be1bec859402383f6155c11880a920a2008c13c8f97020a26b2042c26f0c8a36442ee81fb22e6425407f85571ace3f0c81890b31ff641ec09d83dd01360f2413c8085143900c613c89fc804f) (ReplayFast.packedGroup 6 0x10e3bc8725001a006400380212312010c01989c080870034003826b08660c243bc87270d161ca434687250d7601742118019004200141b68043008e13dc08180830b2e14dc7e283b30cc1011e010807c808726c44e389c3020217ec02440359362024c4e2403380664624100813080670a1458a4027800a021456c4021801a0fa40108441020a009c829828512e9009e0108105000a009c02e844104ae108c091821b008d009e01380430042110412b810522a2017401380210882095c2118105000e003400c800504d619ac8c484351c9a197404e85cd006a029408b8455122200cc3934035929a245449381b0804f0084220825708460414006800500ba00d44c787a3129e264c0b782c909ee25f422b80f108661c9439480e701ca083c386868d0106021c013816d00a5009e010844104ae041402e8035132600144a7898f001a14ac48b80271e5900d601081050882095c079802108461104082804708aa1c9435d8103010e020c394868d0e1a0014006803500b203c407280e702da10d412b836d09ee0a1405987a900a7014c151912d1f61014e02982ee80b3110412b8122806b003421a800704d600842208257020a001472681230a560084082844104ae00d4023c44104ae03e201ac035050a2462021c1e9000d00d609484fd0abd009e2278d931d3a04fc80e81410b42004423d81b907aa0b54194838f062d008600683e9020a006401088f507162872010c027000e07a40104027808e001400c810500b2010c2118027087e00d47d6805b0ee9010e0828021000e0064002826b0cd646248b7809d1db2010c716812911d22e7c8224047820a006402e89011432011c526405d87d6003202dc01908461a3c387805d08a901664f889e3008e23ba019c68b0065009e4f88a4f135a174c7d684fd048e11b2010c00d07d20064003810500b2016c1b684590e4a1aec02e8021039e009a02ec3f5087e0b2a013c019020a016402d8027050602b4476405b91fe2924023c36f01ad008600c810500b2011c010836d09f60a64527823d1205016608e88f4808f0414003800d003200148b0826b086a14ac726811b008e3cb44748b9f20a5011e526843f015a2402010cb9f135608e44d0400d804200345838021001a006414289ba807f0da4808402d819603aa010c021001a04d4002828515b1008600c800d000a26c4010802d011a270a019c2471bb500b600c8007022223ac337800513623edc61a89c50d764624392809d008e26e489e836902ce26da010c019001a270400c800d000a26c420e810511d60dcc61a86bb0e4a115c21f89c6801b001400c8007020a00340198021231a00b2010c8f90846279c82a86bb0d861c943bb812b004228ac8c48058806700340828019000a00fc02d918d0846279c82a86bb0e4a0fc406c845706de00ca02dc05d11f100fe0068007003200b401f918903ae0164220904506d20a045a54059943e0354518403f801a00b400c918d14560364056402d801a041400c88f9050a2612006c02d001a00fc02c805b084a1dd4347905480b70034016803f00b2006402d808d050a312202dc08d1495016600c800500b2016c2208219050a2e6202dc2c521ed016600289ef088207d2006c10f020a003402c813500b5043e082800d00b2016c090808d0032001c8c4841d07e228941b4810e8243041400680590032016c00391891da6027433580e91c49016e00391890cd60064002805b0882414c08b405b813a0014477808913ca0dfc1b48e4880b300fc0168019000a016c02c8135011a291202cc059007d016e02c918d13d501661b9841d021d00fe082803f026a0014091403f805a041400c8005024100b61f8800d80320014016800d024e463401f402d805a1074082800700320014093813300b24624829810f0882016a02cc005003204cc20e8059021e023409a8373148904ce20e88f50266251209ac41d026703a40784127883a00341b7810e801b00b40828019000a10748c9812108aa1c9435d800c82470a144a8412191de0234480411d943a08f450b406d939e0a0c50e4059970a25144f18441015900b6082802d00b201b41ef8124823723bc1c589f080db041401680590032001421e87790e4a1aec8298c3511de0176142805c80b30f7c00381d72312107400c806d0032001403d811700b2047208bc8ef014a251a01dc03b0ef100b61ef802d00321074036d19908aa00ee8a18724805b041401683df000a049421e87790e4a1b04829806c805b001c082802d039e01ec1ef8019000a0a048cc905311dd00b61ef80070cce09ac00c8005089e45bc01d838f065202740338e0b1e5239240bd802c807710dc32e91990c7e00ec48480ad14f50416088800681e3110415c8454814b110405240338066286a069c1af0ef103461428281168502a603d8c35166d024e0ce89c280630da41d54023848633da003c019089e046407880310152008c211828500323eec8278006804700647dd89cd0846008a018c01901e23eec01880930152034c1ea842308aa1c9435d8103010644041428c0501a22fd207fc283139903c60548019012902a60ec8030814b108c15840318846029422084550e4a1aec01880a9050a001a054c0930062029416084230882115421987290d1a1c9435d84230206020c0f381730a6e0fac1428c030306)) (q (ReplayFast.packedGroup 6 0x288a078c11301d703cc47f810d01d502ce218815c80f704545f1407180f601c204ac285016501ee14781d7020901c6023810b050a03c2027c42f20e9008e02780ff0046002403840238046013c07f823f001203ea027c02300f6046c02782450129046e13c802280f700240118071049201ec818810f84ea03e2011c0e7021e0024011410f81ce043c0e9811780d20a0c02d4059850a0162001c0030385037600180dc821f000c127410580062c12067c003019d040e00188d48203000c5e340ff80062f0a07ec0031bbd03ee001895681f3000c49d40f18006275a075c0031311039e001896681cb000c4bb40e380062caa070c00316dd036e0018bb281b3000c5d040d780062f1206ac0031819034e0018a2881a3000c5f440cd80062d4a065c003182103260018a14817b000c4f440b9800628f2059c00311f902c60018bfa815b000c5ea40a980062fda052c00317f1026e0018b78812b000c5cb409380062b82046c00315f9021e0018aea810b000c52c407d80062a2a03dc003122501c6001898a80db000c5ae406980062cea032c003184501860018a4080b7000c5fe405980063102029c003188d013e0018c448093000c4c6404780062d8201fc003182500ee0018b828067191c3248024806300f411a402b8006044c0e1402980062bac1c98b788047000c0ab8bf916f2091c54b402180422ae42e98a76804317442ea8a7e80330d6c525400d888e1062004c0030171001e0a7805a800b000c0f98ae08007012400180050392001a002c0e300070034019843d0046000c002844d01f600a4015803100320084004803a8063008c0018005089a002407d8b67000e1084018802116a100ae014800500060024003820b005600ee06a8279166900ae004842316a2036c67b4029809200240144023801a00140858023000a0024027803b04f22cda011c009000a013c01d8b56800700cc0018023017e02141328279008e00fc0028009003200ac0278b41033a0fac59f403f884600fa023c0bf00a6011c03e40538012108c21f837308ae1c9435d82790151011e0048005009e00ec5aa403f817e10fc004807108ae1c9435d82790761008e00180090092008a006c04900f9000e0048b6300120014211844d009e03ec003804901c2000c4a0843d06e6115c39286bb19ee040c5a88083001a2d9c043809a8057113c111402186f6157401581c5017a3ff4007802080130a0c002810b04ea0024002804f0092001c07080d317de06741f58c028013002413a8005007e042c0038005089e30146868ee504161ae201fc005009e00cc024800701c230140c78064801309d4004403382160012004c049000e038421e80050012042c02490f117ce108c01f81028013042c4b54005809200cc004804713ba23b44ef807b000a001c07080d313a603544e88069000e0014004803311da01ec4ef80d513a2157402389dd01c2034c4e9816b038a273a023c007001200cc47689df00f60014070804704f22734149918901aa0162023c9df0122024a019c283000e002400281e3008d00260198009000e0384140828500f62d9c0ce80a48067002400280330526001a014c941004709e4498400985020a1403d813516ad0016046800514920a0c4ec400580fa0014004802300c20dcc0468029050601ec4ee8053016100a600385651dca17842e6828313b6108c6e885fb0e4e1a2c0e2817500d9001621e8009004601841b9808d005227c40028153149e108c39884570a6e1c9439486bb0d821c3469e8f9b010617347f783e9037226b41368a1c80530234004806106e600a4527805307d62932014c0230012108c0308373087a115c39286bb0206020c00384330aca0334772400980fa008c030808d001200a41418029000a10f41b98a310ef21c9439486bb0d821c3404a8a4f04ea283c22886c71f42076c1d18a4d135a03f41f8806c812b28c400283b9089e10dc19385651dca173416882a320ea0ddc1f9400980c202340048095050601ec4ee80d313a502560468061004600240038ee50b9a0a0c03d826113a5002621e8373146200244f84023810a4664030808d012a008c51340958506024e06a89d080c30184046c285050202342208b63012603840568ad081270a040468b63012a2d5c0498b6700f62d8c1b98053014b0fac5b240938846024c140808d16c602545ab83730882115c01987270d1645845b2807b000e3b942e6829b03b629ba04ac07b06e611040044093811a0a04142844116a2008c5b1408d85020a144a0408788420dcc12d8456810b000c00340538842014a03ec0e1000d01e601e900480cb09845f7405da0da01e202dc11f132901665a781e1169500d601a8c030bfe2ea2029c43d0191012600381cb022204240248033008d012604a803301fd011e04a8a0e808702fc166402b86f600aa01ac3b902c1009e204802680431134010403384ee0342016c07b163900a61038028804f1004032402181f605c2006c645044d001e0108007003204140068441050a00b2006c9b90542271a003c007001a00841ea802707d22bda013c019001a001c21180211ba21c9435d8033050a009c57d4033936e009e11d8102800f001c006801900420f54153400780ba0064003800d004200143bc8725008600d4019836d000a008400c805d008600d42118285004d) (ReplayFast.packedGroup 6 0xac0304017896612c425a800b00ce05b400b84af0966013c25884b50016019c24c816d0056061c0208099025a0c3472f8e450332027204cc4b5001612cc02084af009e029c28c816d0d8a1b34378902f1c160164786836b1d963dec85686cf0036004403180990101005e7938f1b1d5a005c74740a78a2a145c84840a19e86391418d805d83362f4202cc0a71e8d005e1d180168017002c28a851900b20194045805c80b312bc259835f0a2a002c0278058801700ac0058519011212d425984af0962145c01180a1022a0024044802306be02e44bd821d025e251a050c5190112008c1af80ba80171464004808906be12cc25784b1014202f4011800b009e25f205ec11101431464044805b0a320024044835f096612bc08980b9014202ee25984af009d02e6027896081673d1c70580251ee502c66e180731b7d02be05880af010e02146f440b19e36379c0128f24815f378c02f8f1c815b3b0c0438eb280df01bc75b40ab815601b403c8df6815738040438f3c8137026c7ad8e0700de3d0a054c085004a381a020c067202a01046f7409b81363ce403c8df28137021c04d4047a0b602ec02340a79c1601bc7af40a584121a82051cdf500da37fa04fcf451eba01bc704409b9bfa01b47034069835601a204ac0ff151e180c564404d8bfe17ec0268bce807314bc01c84d1036e0afa049ce0d1ede01e47b040918186031c6db40718216045407e8070811f24040458a24811b30b46248545162d0096174802480d701ac012408b86ca0092044c3710049021e1738024810b0b94012407d85c6009203cc2e1004901ce16f802480df0b74012406d85b2009202fc2eb0049015e180805e804f105c013403980ae0332001c039000501a60598002806700cc04f40539d32014c7104061819e008a02fc3e5038101760788058807b194401e8db91c3900ee01d802480130d8c01240038006002202dc003004501360268c370bae2e62026c5d10ba62e3a024c007037d00fe48c8279121900f606280c31b5100ee0578de51bc60b8478c403984de19a488a4031860a01bc0124029854a0096012802917ba00a401280ad050a04344ff4029822a00fc08a810b050a0322012c27704f200940868a1c803f243c1c4855904be19a400f8431088e0172012c279007d00163258587004a0fbc002402587de00a401285530a9200f433185af0c8617342da91610ab2448c1ef83f1097208d4734806f0076035413080ca805300942ad80030a92154c01882f9007205640af81ee804b00a4012802d921e078c0e6802c805301243318003071a0c8431f85be804b198c02d8049004a4624725911504a2094c1858072804b198c58891230092027402685bf06be01e47e8841b0862008c036802500e2042c0308e24804b198c02f805b00d2177c0128049009a16fc039807d0052057c1a28fb480fb00f488181ee80e701cc012407980be198c02d80690bbe0094128826b00e700f403c823102b207ba034c0490cc601342df835f059e0c8432c83fd0802106c1f8802300da0f7c8d2835d01463e4202fc0490cc601342df805f059e1964129818c80bf012402f84010a6a096431a823280c301840748f91014e034a030c2810179017e024866303ca3f42026c66300b60124289850b0a3a009402686630551016e2ed80ab07fe1962026c1ef032a14d420086591fa218cc86540498cc61674024804d233d012602481d307de00b2024c64b0b0e0fbc002859d0cc6000c02d81ef009206f4830865a80b7192c2c383ef000a198c00182ad055618d41fe8119046a06d4083405386360c64748404d8bb6177c03940498bbe017a014c50b0c1615f40af84ec80130024011c023021604740734023812a012200cc019022a037200cc0dd0046043400c402384ee0d62002c053011201640308023000a078c02c808900a601840118005039a00a406c827501c500a6139827b00d100160028085011e01c413d807c800b00140478101010d001600486450cd609ac0eb807122de0134002816302ca006c00e8487090a065a002c06d017e02740028e270296036c0d38092800b00140a58e2f02f6369a002c00501c1008e02c808900a6018401191891fd9008e08091890012040c06c80292292029402d85fd0046185c105808a8053462404d810301a2046c10880910051022e01480f51dc101b605f806c80c3022402c806103d23fb2030c1010216042406c405380c202c413c805280c3035c085827d00c1022602c8089000603ec0eb827b01f1022600180fb000609cc073406d81160224046405980da016405c406d9ace01b408582750151042613f805a81cb00840728ac6806f11fc01b40e58c96008455b85d714f9003621783090019023e88280bf033207ba044c089011e0392066c4d11ddd02be78d8f2105ba379a016c047022d008e0858d6702120f640118009021d008e6b3810907be0f641ea810b015e008c14486ed0d7609d40168c350199011e13c8046823f2e2c11b8bb4808f09d4023411d84f2012208dc09b01b203440ea80a4821f043c07340af815e042407340af8012026c05f83df014a008c1ea821301a101ee6b3811680df01ec18b806f015d04161e482f321b503fe2ff82ba81e70f1c84c407b862e01ec17382d91bf501ee6f882e11e6d0196079807b00c903ce032810d04ee))) (q (q (ReplayFast.packedGroup 6 0x642848bb48033022c0148076802700d40318021019e0344003801d0056032c03280b9017e01c41328005189600040198e69017608d4830806f09ce3a94036841901e21bec1a580271b2216fc00c90bd0152077c0d4806b0035001673482c3017626044808391084e111413e895b046a46b42fb806f1d4a0f0420c8ef30e2d00060198021019e01b426e8035005601c413280bf00ca032c031804b002239a400380d10176161c021803d0b5e168c0008013005a001401f80451fa23dd4828902d20c205b401b808b003e00e472380a51c6100de0738be4802716bc00080bb002600dc5e0852903be249c0468e49050a023a01bc5af0176019c0718019011601ec1ba8046802702ec11a9061006e41442558d910032004a021c981120209f44ad823520c241446c880db129a006413040358056033c73382d509ce00cc0538065019e399c811807104ca0b542738033004201b47348007017616fc0128235004602bc1148049176a06a4021808b1c9100ce0678e6901a202ec0108143068200ac06c91010022049473381050156008e0c589a5046a0252010c0cf01760344003802b0196008c008817f230e15740108e69006601d415781df134a26a41428ac8806715741a08074804300ac0119187002203440038065004202ec01a8033003208741a08040806b02ec82b8e8b0062077c816403381360abc01a4023819e0344003802b00ca008405d8083004600cc7368341028e16fc10e9023009b006401ac093006a01f40398e06806b37f402f8f5a806702ec0188025015e39a416a902309ce16fc05382350a6e08a46938bca8047033c068806518be008a017c0bb00ce006404d4021805a035c04e401f8116014a00dd04901ca3a0c7808ed11ca23de470c8f5300aa00ba009c047031216bc0ef80910002028402d80c51b65001e0668065017e033c06880170026006c734801f00421374733803f005605fc06f807104ca00cc11a8035000e3e3201fc5af0cb100d630f8035043a2f040c48528806b187c4a48359009a00f4060808b018d00ce0678013019a034400b80650036008426e8e690c3e33743098203045d008600f8013019a033c068801700ca006c07c8e69005601c405f80b90196187c01a84e7006e33748d2861305aa46b432e8d91091a018c0bf8033069616fc8b181a903be269401f80211ea63e040428080803f004c06680cf01a2005c032801b01f2032c038802b003e033c30f8c25006b033407c80cf1cd2099430f8235016e00d200fc01b1cd2099473380df02fe414411a80071ef63d540438e1a800f187c2fd807f000e022c040401b8082070402e4013817e02e403280cb00e2005c067802b019a034400d80d5016a010400982af00b9006e00f82650c3e01a474582d50036004482b80d9012e15740274069803e01a4284804f0aba461c16a8e6709ce0c3a034c00f1cd2187c1a08015043a46b46cf8617009a368a022c06901c1005605e8045065e363c0758015002203ca061c009016501e603c80c281eb021c0428e10818703d46e4407981863ae402f8eb680df0974543406180c23ac40378dca80c3018403c80871d5d03d66e680731b95028e05180f51d2a01e474b40f781720d4a07ac0a301ee017c749409981323dc470780791ec503ae19184b8815b019402e402581d602b4012805f1d6101860308dc6802715fc00940c380f201f4761405d818603d402e80791c21030e7b98f5f00fa382a058c2b30132077402ec07301e9016e18c805c8003000400b806500b5000600b80651c2a000404380651eed01d605e80c320e9000603a80b1000203ec061804f061202e405e8295078e0112000cd791a8612cc00040fb81f201947a740b18162019470a40b18162017c03a80f9002e35a407d83c3001903ee03a80f9002e35a402283a900190116069800d008a1c1423f847b058e0e7207cc0d1019e050a058c05f002e3d02051c0b11b81026604c8dff00be3d7204fc09f0146021c03c8f3a81ef01f40398dc081eb3d9402f8e0081e3033c05d861281db136400540678c7e17c201cc067062a39ac76a80391dcd00d630b8035014d03ae6e58dc7010a3732054ce0d015237ca071cbb501c62f92073c0c7023d038e60f8c2b072e2e2a063c24501ed024603380911c55011e70f8e77018e36ea002c005008d013e027804681c33f4c02340dda0e6011a02bc057008d007e00f804681b719fc023400d801a011a06cc28b008d035e0a48046816b02d402340d581da011a069cd35008d03461f28046819f0f6402340cd87da011a065c10d008d03261c1804681870de402340bf88c6011a05ec42f008d02ee1f780468173117402340a7814e02e470480851c1d02e601280871ee102ae0238309085e005415a80b918f631f405540b9808e0c2421780b91b02360c05540b9808e0c241bc842f00be35bc6b880ab81e60032053cf491bea017c7a2409980e601f4704407b81163e7a011ce670081005e23480468013005c004802280db3f94023406588d6011a005c52b0016148a02dce151eee01e47b44047808e016a030c06d1b91011e03880bf023201ec0238e708013002400b80ea80b314ac0058fb8808302ac02c4023a23604340114005921e001449340178112022c032400b8a2a002c053802b08d20182005c00b014e12bc28a8f77002e) (ReplayFast.packedGroup 4 0x3748d28fe8800f033400b80010176000c02c80ac8007005c06680010176003c06880cf0012002c0768003000e027a005c0170172029c04c8143002a36046b7805f18f5002603880cf0056099406680d10016004c00e8001019e03440668071001e019405c802b002e09940058013016639a411a80bb0012007401280af0036006431280f51e95007673480bb0682008a00dce69045208ac0578cff002900664ad80891791004e0058071019e00ac132801700ca0334058400b802e01940668001017603b40018018800f02d402b400587960074752400389ba002a000c0cd019200ac00080650082001400380bb0196240405f8065019e06fc06880010042004c00185af01a5000e1a0898100f2028c07780e912b6253484a8003043a17148654019816a015c0204005817e02e403280cf000a000400380d1017600642d785a3003601441ab8057066200bc830823503f62e3200dcfd101ba41448654019817e0194000800701a20084018801306120ce42ce80f6800b01940678001000e034405d8021017e0014009805d004246a2009c0bb027a015c0fc8bf10099001630b8061006200ec04f82290b5e2eec19b80191769000600380d1017600840678033006a00740158071019602e405f82650002001400980af004a185c05382291776)) (q (ReplayFast.packedGroup 2 0x13c0614005800202ec06780cd001e01940018007002e03440028e6900b200ac8d6800d01f2030a004c0010176033c066800f00ca02fc001800701a2001400484e705aa00447348d8f001646b400683af01e1002e86386190ace15a40d6806c8013139c00486fb01b6095413891a5001a07b2004c4e71fa2) (ReplayFast.packedGroup 1 0xcd000202ec06880cf00ca00ac00b800300b2001c27382d50022002400290c70e0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27752 : (runProg 6 (evenMask 217) (s27752,get4 s27752 0) p27752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h64 h76 h80 h88 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u25 := (R u31 (R u29 Z1473 29) 31)
  have u21 := (R u31 (R u29 Z1474 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27752 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4300,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1292 93),Z5259,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2315 109),Z5750,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3012,(R (R Z6855 u64 64) u68 68),Z3012,Z3012⟩⟩,⟨⟨Z244,Z4530,Z244,Z244⟩,⟨(R u31 (R u29 Z1567 29) 31),Z5352,(R u31 (R u29 Z1567 29) 31),(R u31 (R u29 Z1567 29) 31)⟩,⟨(R u113 Z2509 113),(R (R Z6028 u64 64) u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3320,(R Z7166 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z4781,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R u108 Z1858 108),Z5479,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2650,(R Z6408 u92 92),Z2650,Z2650⟩,⟨Z3642,(R Z7565 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z1009,Z4886,Z1009,Z1009⟩,⟨(R u103 Z2063 103),Z5611,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u103 Z2829 103),Z6666,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3992,(R Z7841 u64 64),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4356,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5279,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u45 Z2332 45),(R Z5806 u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3054,(R Z6909 u74 74),Z3054,Z3054⟩⟩,⟨⟨(R Z299 u78 78),Z4556,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5378,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6100 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3382,(R Z7311 u75 75),Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4803,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1951,Z5521,Z1951,Z1951⟩,⟨Z2674,(R Z6504 u92 92),Z2674,Z2674⟩,⟨Z3756,(R Z7697 u92 92),Z3756,Z3756⟩⟩,⟨⟨(R (R Z1121 u24 24) u30 30),Z5198,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2146,Z5658,Z2146,Z2146⟩,⟨Z2872,(R Z6708 u64 64),Z2872,Z2872⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4406,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1422,Z5305,Z1422,Z1422⟩,⟨(R u45 Z2386 45),(R Z5865 u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u108 Z3095 108),Z7010,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z354,Z4652,Z354,Z354⟩,⟨Z1763,(R Z5411 u127 127),Z1763,Z1763⟩,⟨(R u113 Z2558 113),(R Z6200 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3456,(R (R Z7369 u64 64) u75 75),Z3456,Z3456⟩⟩,⟨⟨Z931,(R Z4825 u127 127),Z931,Z931⟩,⟨(R u103 Z2008 103),Z5540,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2749,Z6550,Z2749,Z2749⟩,⟨Z3810,Z7743,Z3810,Z3810⟩⟩,⟨⟨Z1186,Z5218,Z1186,Z1186⟩,⟨(R Z2210 u44 44),Z5698,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2893,(R (R Z6756 u68 68) u74 74),Z2893,Z2893⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4468 u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1497 93),Z5328,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u108 Z2472 108),(R (R Z5988 u68 68) u92 92),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3209,(R Z7062 u75 75),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z408 1),(R Z4718 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1825,Z5449,Z1825,Z1825⟩,⟨(R u113 Z2612 113),(R Z6280 u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3566,(R Z7520 u92 92),Z3566,Z3566⟩⟩,⟨⟨Z982,Z4850,Z982,Z982⟩,⟨Z2041,(R Z5580 u127 127),Z2041,Z2041⟩,⟨Z2778,(R Z6598 u64 64),Z2778,Z2778⟩,⟨Z3857,Z7784,Z3857,Z3857⟩⟩,⟨⟨(R u88 Z1241 88),Z5236,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u108 Z2279 108),Z5720,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2984,(R (R Z6817 u64 64) u68 68),Z2984,Z2984⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4310 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1321,Z5264,Z1321,Z1321⟩,⟨(R u109 Z2319 109),Z5759,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3033,(R Z6861 u68 68),Z3033,Z3033⟩⟩,⟨⟨(R u14 Z261 14),Z4535,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z5357,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6060 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3331,(R Z7207 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4786,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5494,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2654,Z6426,Z2654,Z2654⟩,⟨Z3649,(R Z7596 u64 64),Z3649,Z3649⟩⟩,⟨⟨(R u88 Z1028 88),Z4894,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2070,(R Z5616 u127 127),Z2070,Z2070⟩,⟨Z2841,Z6674,Z2841,Z2841⟩,⟨Z4000,(R Z7848 u64 64),Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4366 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1370,Z5293,Z1370,Z1370⟩,⟨(R u45 Z2337 45),Z5812,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3073 u44 44) u64 64),Z6951,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z314,Z4576,Z314,Z314⟩,⟨Z1736,Z5383,Z1736,Z1736⟩,⟨(R u49 Z2530 49),Z6132,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3399,(R (R Z7331 u64 64) u75 75),Z3399,Z3399⟩⟩,⟨⟨Z894,Z4811,Z894,Z894⟩,⟨Z1963,Z5526,Z1963,Z1963⟩,⟨Z2678,(R Z6516 u92 92),Z2678,Z2678⟩,⟨Z3761,(R (R Z7711 u64 64) u92 92),Z3761,Z3761⟩⟩,⟨⟨(R u88 Z1134 88),Z5205,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u108 Z2164 108),(R Z5662 u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u88 Z2876 88),(R (R Z6720 u68 68) u92 92),(R u88 Z2876 88),(R u88 Z2876 88)⟩,(R Z4045 u127 127)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z4418 u127 127),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1431,(R Z5309 u127 127),Z1431,Z1431⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5872 u127 127),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7015 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4676,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1789,(R Z5416 u127 127),Z1789,Z1789⟩,⟨(R u49 Z2578 49),(R Z6216 u74 74),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3491,(R Z7375 u75 75),Z3491,Z3491⟩⟩,⟨⟨Z936,Z4831,Z936,Z936⟩,⟨(R u103 Z2013 103),(R Z5550 u127 127),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2762,Z6560,Z2762,Z2762⟩,⟨Z3823,Z7757,Z3823,Z3823⟩⟩,⟨⟨(R u88 Z1229 88),Z5222,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u108 Z2223 108),Z5702,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u113 Z2933 113),(R (R Z6770 u68 68) u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4235⟩⟩,⟨⟨⟨Z148,Z4488,Z148,Z148⟩,⟨(R u93 Z1528 93),Z5335,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z5996 u68 68),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3304,(R Z7066 u75 75),Z3304,Z3304⟩⟩,⟨⟨(R u14 Z478 14),Z4768,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1834,Z5457,Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z6350,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3586,(R Z7530 u64 64),Z3586,Z3586⟩⟩,⟨⟨Z986,Z4855,Z986,Z986⟩,⟨Z2045,Z5588,Z2045,Z2045⟩,⟨Z2782,Z6612,Z2782,Z2782⟩,⟨Z3866,(R Z7790 u64 64),Z3866,Z3866⟩⟩,⟨⟨(R u88 Z1245 88),Z5242,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5733,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2990,(R (R Z6833 u68 68) u92 92),Z2990,Z2990⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4326,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1328 u25 25) u30 30),Z5268,(R (R Z1328 u25 25) u30 30),(R (R Z1328 u25 25) u30 30)⟩,⟨(R u109 Z2323 109),Z5774,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3045,(R (R Z6873 u64 64) u68 68),Z3045,Z3045⟩⟩,⟨⟨Z270,Z4542,Z270,Z270⟩,⟨Z1659,Z5361,Z1659,Z1659⟩,⟨(R u113 Z2517 113),Z6070,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3339,(R Z7249 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4790,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1924,Z5500,Z1924,Z1924⟩,⟨Z2663,Z6436,Z2663,Z2663⟩,⟨Z3691,Z7625,Z3691,Z3691⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4900 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2084 45),Z5643,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2861 u64 64),Z6684,(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4012⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4378,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z5297 u127 127),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u109 Z2358 109),Z5844,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3079,Z6963,Z3079,Z3079⟩⟩,⟨⟨(R u103 Z336 103),Z4600,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1754,Z5388,Z1754,Z1754⟩,⟨(R u113 Z2550 113),Z6150,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3422,(R Z7354 u75 75),Z3422,Z3422⟩⟩,⟨⟨Z920,Z4815,Z920,Z920⟩,⟨Z1969,(R Z5531 u127 127),Z1969,Z1969⟩,⟨(R u113 Z2708 113),(R (R Z6530 u64 64) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3765,(R (R Z7731 u64 64) u92 92),Z3765,Z3765⟩⟩,⟨⟨Z1146,Z5209,Z1146,Z1146⟩,⟨(R u108 Z2174 108),(R Z5671 u127 127),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2880,(R Z6725 u68 68),Z2880,Z2880⟩,Z4192⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4426,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1485 93),Z5315,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5960 u68 68),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3195,(R Z7035 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z381 80),Z4700,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u103 Z1808 103),(R Z5430 u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2588 49),(R (R Z6232 u64 64) u74 74),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3498,(R (R Z7396 u64 64) u75 75),Z3498,Z3498⟩⟩,⟨⟨Z960,(R Z4837 u127 127),Z960,Z960⟩,⟨(R u103 Z2022 103),(R Z5558 u127 127),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2770,Z6572,Z2770,Z2770⟩,⟨Z3829,(R Z7765 u64 64),Z3829,Z3829⟩⟩,⟨⟨(R u88 Z1233 88),Z5226,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u108 Z2270 108),Z5708,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2958,(R Z6793 u68 68),Z2958,Z2958⟩,Z4244⟩⟩,⟨⟨⟨Z164,(R Z4512 u127 127),Z164,Z164⟩,⟨(R u93 Z1535 93),Z5340,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2497 49),(R Z6008 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3311 u127 127),(R Z7120 u92 92),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩,⟨⟨(R Z533 u12 12),Z4772,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1845,Z5462,Z1845,Z1845⟩,⟨Z2640,Z6364,Z2640,Z2640⟩,⟨Z3619,Z7542,Z3619,Z3619⟩⟩,⟨⟨Z992,Z4864,Z992,Z992⟩,⟨Z2049,Z5595,Z2049,Z2049⟩,⟨Z2789,Z6624,Z2789,Z2789⟩,⟨Z3876,Z7806,Z3876,Z3876⟩⟩,⟨⟨(R u88 Z1249 88),(R Z5246 u127 127),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5740,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2995,(R Z6842 u68 68),Z2995,Z2995⟩,Z4277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4336,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1355 u92 92),Z5274,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2328 109),(R Z5788 u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3049,(R (R Z6882 u64 64) u68 68),Z3049,Z3049⟩⟩,⟨⟨(R Z295 u78 78),Z4548,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5372 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z6082,Z2522,Z2522⟩,⟨Z3357,(R Z7267 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R Z4798 u127 127),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1940,(R Z5508 u127 127),Z1940,Z1940⟩,⟨Z2670,(R Z6448 u64 64),Z2670,Z2670⟩,⟨Z3719,(R Z7688 u92 92),Z3719,Z3719⟩⟩,⟨⟨Z1095,Z5193,Z1095,Z1095⟩,⟨(R u109 Z2121 109),(R Z5651 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,Z6696,Z2867,Z2867⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4386,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1415,Z5301,Z1415,Z1415⟩,⟨(R Z2381 u78 78),(R Z5856 u127 127),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u108 Z3086 108),Z6993,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u103 Z345 103),Z4612,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1759,Z5401,Z1759,Z1759⟩,⟨(R u113 Z2554 113),(R (R Z6172 u74 74) u75 75),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3430,(R Z7364 u75 75),Z3430,Z3430⟩⟩,⟨⟨Z924,Z4820,Z924,Z924⟩,⟨Z1974,Z5536,Z1974,Z1974⟩,⟨Z2736,Z6538,Z2736,Z2736⟩,⟨Z3794,Z7738,Z3794,Z3794⟩⟩,⟨⟨(R u88 Z1175 88),Z5213,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2189,Z5688,Z2189,Z2189⟩,⟨(R u88 Z2884 88),(R (R Z6737 u68 68) u92 92),(R u88 Z2884 88),(R u88 Z2884 88)⟩,Z4200⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4436,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1493 93),Z5322,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5976 u68 68),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3205,(R (R Z7057 u75 75) u92 92),Z3205,Z3205⟩⟩,⟨⟨(R u88 Z389 88),(R Z4708 u127 127),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1819,(R Z5442 u127 127),Z1819,Z1819⟩,⟨(R u113 Z2602 113),(R Z6260 u75 75),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3505,Z7495,Z3505,Z3505⟩⟩,⟨⟨Z971,Z4845,Z971,Z971⟩,⟨(R u103 Z2027 103),Z5575,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2774,Z6584,Z2774,Z2774⟩,⟨Z3849,Z7771,Z3849,Z3849⟩⟩,⟨⟨(R u88 Z1237 88),Z5231,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5714,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2970,(R (R Z6805 u64 64) u68 68),Z2970,Z2970⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4520,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u31 (R u29 Z1557 29) 31),Z5347,(R u31 (R u29 Z1557 29) 31),(R u31 (R u29 Z1557 29) 31)⟩,⟨(R u49 Z2505 49),(R Z6020 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3315 u127 127),Z7150,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z537 u12 12),Z4777,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1850,Z5468,Z1850,Z1850⟩,⟨Z2646,Z6392,Z2646,Z2646⟩,⟨Z3635,(R Z7556 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z999,Z4872,Z999,Z999⟩,⟨(R u103 Z2058 103),Z5603,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2817,Z6656,Z2817,Z2817⟩,⟨Z3881,(R Z7816 u64 64),Z3881,Z3881⟩⟩,⟨⟨(R u88 Z1253 88),Z5254,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u45 Z2303 45),Z5744,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3000,(R Z6848 u68 68),Z3000,Z3000⟩,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4304,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1293 93),Z5261,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2316 109),(R Z5751 u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3018,(R Z6857 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z247,Z4531,Z247,Z247⟩,⟨(R u31 (R u29 Z1568 29) 31),Z5353,(R u31 (R u29 Z1568 29) 31),(R u31 (R u29 Z1568 29) 31)⟩,⟨(R u113 Z2510 113),Z6030,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3324,(R Z7171 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z4782,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u108 Z1861 108),(R Z5480 u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2651,Z6412,Z2651,Z2651⟩,⟨Z3644,(R Z7566 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R u88 Z1016 88),Z4887,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u103 Z2064 103),Z5612,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2832 103),Z6668,(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3994,(R Z7842 u64 64),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4360,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1360,Z5281,Z1360,Z1360⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5807,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3056,(R Z6914 u74 74),Z3056,Z3056⟩⟩,⟨⟨Z300,Z4564,Z300,Z300⟩,⟨Z1712,Z5379,Z1712,Z1712⟩,⟨(R u49 Z2527 49),(R Z6106 u75 75),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3385,(R Z7312 u75 75),Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4804,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1956,Z5522,Z1956,Z1956⟩,⟨Z2675,(R Z6510 u92 92),Z2675,Z2675⟩,⟨Z3758,(R (R Z7704 u64 64) u92 92),Z3758,Z3758⟩⟩,⟨⟨(R u88 Z1122 88),Z5199,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2156,Z5659,Z2156,Z2156⟩,⟨(R u88 Z2873 88),(R Z6710 u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z4041⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4408,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1424,(R Z5306 u127 127),Z1424,Z1424⟩,⟨(R u45 Z2394 45),Z5866,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3100 u92 92),Z7011,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z357,Z4656,Z357,Z357⟩,⟨Z1765,Z5412,Z1765,Z1765⟩,⟨Z2575,(R Z6204 u74 74),Z2575,Z2575⟩,⟨Z3458,(R Z7371 u75 75),Z3458,Z3458⟩⟩,⟨⟨Z932,Z4827,Z932,Z932⟩,⟨(R u103 Z2009 103),(R Z5541 u127 127),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2750,Z6552,Z2750,Z2750⟩,⟨Z3811,Z7745,Z3811,Z3811⟩⟩,⟨⟨Z1193,Z5219,Z1193,Z1193⟩,⟨(R u108 Z2217 108),Z5699,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u49 Z2895 49),(R (R Z6758 u68 68) u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4218⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4470,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1498 93),Z5329,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z5990 u68 68),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3301,(R Z7063 u75 75),Z3301,Z3301⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4728 u127 127),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1828,(R Z5453 u127 127),Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R Z6284 u75 75),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3581,(R (R Z7521 u64 64) u92 92),Z3581,Z3581⟩⟩,⟨⟨Z983,Z4852,Z983,Z983⟩,⟨Z2042,(R Z5583 u127 127),Z2042,Z2042⟩,⟨Z2779,(R Z6600 u64 64),Z2779,Z2779⟩,⟨Z3859,Z7785,Z3859,Z3859⟩⟩,⟨⟨(R u88 Z1242 88),Z5237,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u108 Z2280 108),Z5721,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2985,(R (R Z6829 u68 68) u92 92),Z2985,Z2985⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4311 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1322,Z5265,Z1322,Z1322⟩,⟨(R u109 Z2320 109),(R Z5760 u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3034,(R (R Z6862 u64 64) u68 68),Z3034,Z3034⟩⟩,⟨⟨(R u14 Z262 14),Z4536,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5358,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2514 113),Z6062,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3333,(R (R Z7214 u64 64) u74 74),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4787,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u109 Z1905 109),Z5495,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2659,Z6428,Z2659,Z2659⟩,⟨Z3651,Z7607,Z3651,Z3651⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4895,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z2072,Z5622,Z2072,Z2072⟩,⟨Z2843,Z6676,Z2843,Z2843⟩,⟨Z4002,(R Z7851 u64 64),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4368 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1380,Z5294,Z1380,Z1380⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5814,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3075 u44 44) u64 64),Z6956,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R Z322 u39 39),Z4584,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1737,Z5384,Z1737,Z1737⟩,⟨(R u49 Z2531 49),Z6138,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3413,(R (R Z7344 u75 75) u92 92),Z3413,Z3413⟩⟩,⟨⟨Z904,(R Z4812 u127 127),Z904,Z904⟩,⟨Z1965,Z5527,Z1965,Z1965⟩,⟨Z2679,(R Z6520 u92 92),Z2679,Z2679⟩,⟨Z3762,(R (R Z7722 u64 64) u92 92),Z3762,Z3762⟩⟩,⟨⟨(R u88 Z1135 88),Z5206,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u108 Z2165 108),Z5666,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2877,(R Z6721 u68 68),Z2877,Z2877⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨Z88,(R Z4419 u127 127),Z88,Z88⟩,⟨(R Z1434 u12 12),Z5310,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2421 109),(R Z5954 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3158,(R Z7026 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4692 u127 127),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1791 u39 39),Z5419,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2579 49),(R Z6220 u74 74),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3493,(R (R Z7376 u64 64) u75 75),Z3493,Z3493⟩⟩,⟨⟨Z941,Z4834,Z941,Z941⟩,⟨(R u103 Z2015 103),Z5552,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2763,Z6564,Z2763,Z2763⟩,⟨Z3824,(R Z7758 u64 64),Z3824,Z3824⟩⟩,⟨⟨(R u88 Z1230 88),Z5223,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2229,Z5705,Z2229,Z2229⟩,⟨Z2942,(R (R Z6771 u68 68) u75 75),Z2942,Z2942⟩,Z4236⟩⟩,⟨⟨⟨Z160,Z4494,Z160,Z160⟩,⟨(R u93 Z1530 93),Z5336,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R Z5998 u68 68),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3305,Z7085,Z3305,Z3305⟩⟩,⟨⟨(R Z483 u12 12),Z4769,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1837,Z5459,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z6352,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3613,Z7531,Z3613,Z3613⟩⟩,⟨⟨Z988,(R Z4858 u127 127),Z988,Z988⟩,⟨Z2046,Z5589,Z2046,Z2046⟩,⟨Z2783,Z6616,Z2783,Z2783⟩,⟨Z3868,(R Z7796 u64 64),Z3868,Z3868⟩⟩,⟨⟨(R u88 Z1246 88),Z5243,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5735,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2991,(R (R (R Z6838 u64 64) u68 68) u92 92),Z2991,Z2991⟩,Z4273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4328,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1330 u25 25) u30 30),Z5270,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨(R u109 Z2324 109),(R Z5782 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3046 u127 127),(R Z6876 u68 68),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z283,Z4543,Z283,Z283⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5362 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),Z6072,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3351,(R Z7257 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4794,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1934,(R Z5502 u127 127),Z1934,Z1934⟩,⟨Z2665,Z6440,Z2665,Z2665⟩,⟨Z3708,(R Z7626 u64 64),Z3708,Z3708⟩⟩,⟨⟨(R u93 Z1082 93),Z4901,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2110 109),Z5644,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6686 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z4014⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4380,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1409 u75 75) u92 92) u95 95),Z5298,(R (R (R Z1409 u75 75) u92 92) u95 95),(R (R (R Z1409 u75 75) u92 92) u95 95)⟩,⟨(R u109 Z2360 109),Z5845,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3080,(R Z6970 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R u103 Z341 103),Z4602,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1755,(R Z5389 u127 127),Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z6152,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3424,(R Z7356 u75 75),Z3424,Z3424⟩⟩,⟨⟨Z921,Z4816,Z921,Z921⟩,⟨Z1971,Z5532,Z1971,Z1971⟩,⟨(R u113 Z2713 113),(R (R Z6532 u64 64) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3767,(R (R Z7732 u64 64) u92 92),Z3767,Z3767⟩⟩,⟨⟨Z1148,Z5210,Z1148,Z1148⟩,⟨(R u108 Z2176 108),Z5675,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u88 Z2881 88),(R Z6728 u68 68),(R u88 Z2881 88),(R u88 Z2881 88)⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4428,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1486 93),Z5317,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z5964 u68 68) u74 74),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3196,(R Z7036 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u88 Z382 88),Z4702,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u103 Z1809 103),Z5432,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2589 49),(R Z6244 u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3500,(R Z7490 u92 92),Z3500,Z3500⟩⟩,⟨⟨Z962,Z4838,Z962,Z962⟩,⟨(R u103 Z2024 103),Z5567,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2771,Z6578,Z2771,Z2771⟩,⟨Z3830,(R Z7767 u64 64),Z3830,Z3830⟩⟩,⟨⟨(R u88 Z1234 88),Z5228,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u108 Z2271 108),Z5710,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2959,(R (R Z6795 u68 68) u92 92),Z2959,Z2959⟩,Z4246⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4514,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u31 (R u29 Z1554 29) 31),Z5342,(R u31 (R u29 Z1554 29) 31),(R u31 (R u29 Z1554 29) 31)⟩,⟨(R u49 Z2498 49),(R Z6010 u68 68),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3312 u127 127),(R (R Z7127 u64 64) u92 92),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩,⟨⟨(R Z534 u12 12),Z4773,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u108 Z1846 108),(R Z5463 u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2642,Z6378,Z2642,Z2642⟩,⟨Z3620,Z7543,Z3620,Z3620⟩⟩,⟨⟨Z993,Z4866,Z993,Z993⟩,⟨Z2050,Z5598,Z2050,Z2050⟩,⟨Z2796,(R Z6626 u64 64),Z2796,Z2796⟩,⟨Z3877,(R Z7807 u64 64),Z3877,Z3877⟩⟩,⟨⟨(R u88 Z1250 88),Z5247,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u108 Z2289 108),Z5741,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z2996,(R Z6845 u68 68),Z2996,Z2996⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4344,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1356 u74 74) u92 92),Z5275,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨Z2329,Z5797,Z2329,Z2329⟩,⟨(R Z3050 u127 127),(R (R Z6883 u64 64) u68 68),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z296,(R Z4550 u127 127),Z296,Z296⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5373,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z6084,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,(R (R Z7271 u64 64) u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4800,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1943,Z5510,Z1943,Z1943⟩,⟨Z2671,(R Z6494 u92 92),Z2671,Z2671⟩,⟨Z3733,(R Z7689 u92 92),Z3733,Z3733⟩⟩,⟨⟨Z1114,Z5194,Z1114,Z1114⟩,⟨(R u109 Z2122 109),(R Z5652 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2868,(R Z6700 u64 64),Z2868,Z2868⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4388,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1417,(R Z5302 u127 127),Z1417,Z1417⟩,⟨Z2382,Z5857,Z2382,Z2382⟩,⟨Z3089,Z6999,Z3089,Z3089⟩⟩,⟨⟨(R u103 Z346 103),Z4616,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1760,Z5405,Z1760,Z1760⟩,⟨(R u113 Z2555 113),(R Z6184 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3452,(R Z7365 u75 75),Z3452,Z3452⟩⟩,⟨⟨Z926,Z4821,Z926,Z926⟩,⟨Z1975,Z5537,Z1975,Z1975⟩,⟨Z2742,Z6540,Z2742,Z2742⟩,⟨Z3797,Z7739,Z3797,Z3797⟩⟩,⟨⟨(R u88 Z1180 88),Z5215,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2205,Z5690,Z2205,Z2205⟩,⟨(R u88 Z2885 88),(R Z6745 u68 68),(R u88 Z2885 88),(R u88 Z2885 88)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4444,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1494 93),Z5324,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5978 u68 68),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3206,(R Z7058 u75 75),Z3206,Z3206⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z4712,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨Z1821,Z5443,Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R Z6272 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3506,(R Z7500 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z972,Z4846,Z972,Z972⟩,⟨(R u103 Z2028 103),(R Z5576 u127 127),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2775,Z6588,Z2775,Z2775⟩,⟨Z3852,Z7773,Z3852,Z3852⟩⟩,⟨⟨(R u88 Z1238 88),Z5232,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u108 Z2276 108),Z5715,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2973,(R (R Z6807 u68 68) u92 92),Z2973,Z2973⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4526,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u31 (R u29 Z1564 29) 31),Z5348,(R u31 (R u29 Z1564 29) 31),(R u31 (R u29 Z1564 29) 31)⟩,⟨(R u113 Z2506 113),(R Z6022 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3316,(R Z7151 u64 64),Z3316,Z3316⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4778,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u108 Z1852 108),(R Z5472 u127 127),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2647,(R Z6398 u64 64),Z2647,Z2647⟩,⟨Z3637,Z7559,Z3637,Z3637⟩⟩,⟨⟨Z1003,Z4873,Z1003,Z1003⟩,⟨(R u103 Z2059 103),Z5605,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2819 103),Z6658,(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3982,(R Z7817 u64 64),Z3982,Z3982⟩⟩,⟨⟨(R u93 Z1281 93),Z5255,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5745,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3005,(R Z6850 u68 68),Z3005,Z3005⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4306,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1304,Z5262,Z1304,Z1304⟩,⟨(R u109 Z2317 109),(R Z5752 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3023,(R Z6858 u68 68),Z3023,Z3023⟩⟩,⟨⟨(R u14 Z249 14),Z4532,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u31 (R u29 Z1569 29) 31),Z5354,(R u31 (R u29 Z1569 29) 31),(R u31 (R u29 Z1569 29) 31)⟩,⟨(R u113 Z2511 113),(R Z6036 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,(R Z7172 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z724,(R Z4783 u127 127),Z724,Z724⟩,⟨(R Z1867 u68 68),Z5489,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2652,Z6416,Z2652,Z2652⟩,⟨Z3645,(R Z7582 u92 92),Z3645,Z3645⟩⟩,⟨⟨Z1019,(R Z4888 u127 127),Z1019,Z1019⟩,⟨(R u103 Z2066 103),Z5613,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2835 u127 127),(R Z6670 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨Z3996,Z7844,Z3996,Z3996⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4362,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1368,Z5282,Z1368,Z1368⟩,⟨(R u45 Z2335 45),(R Z5810 u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3061,(R (R Z6916 u64 64) u74 74),Z3061,Z3061⟩⟩,⟨⟨Z302,Z4568,Z302,Z302⟩,⟨Z1723,Z5380,Z1723,Z1723⟩,⟨(R u49 Z2528 49),(R Z6108 u75 75),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3393,(R Z7323 u75 75),Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4809,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1961,Z5523,Z1961,Z1961⟩,⟨Z2676,(R Z6512 u92 92),Z2676,Z2676⟩,⟨Z3759,(R Z7706 u92 92),Z3759,Z3759⟩⟩,⟨⟨(R u88 Z1124 88),Z5203,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z2157 u44 44),Z5660,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2874,(R Z6712 u64 64),Z2874,Z2874⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4414,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1426,Z5307,Z1426,Z1426⟩,⟨(R u45 Z2395 45),(R Z5867 u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7013,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z360,Z4660,Z360,Z360⟩,⟨(R Z1787 u39 39),(R Z5414 u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2576 49),(R Z6212 u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3488,(R Z7373 u75 75),Z3488,Z3488⟩⟩,⟨⟨Z933,Z4828,Z933,Z933⟩,⟨(R u103 Z2010 103),Z5542,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2754,Z6556,Z2754,Z2754⟩,⟨Z3813,Z7746,Z3813,Z3813⟩⟩,⟨⟨(R Z1200 u95 95),Z5220,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u108 Z2218 108),Z5700,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u113 Z2921 113),(R (R Z6766 u68 68) u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4472,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u93 Z1499 93) u95 95),Z5330,(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨(R u80 Z2476 80),(R Z5992 u68 68),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3302,(R Z7064 u75 75),Z3302,Z3302⟩⟩,⟨⟨(R u14 Z465 14),(R Z4730 u127 127),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1830,Z5454,Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R Z6288 u75 75),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3582,Z7523,Z3582,Z3582⟩⟩,⟨⟨Z984,Z4853,Z984,Z984⟩,⟨Z2043,(R Z5585 u127 127),Z2043,Z2043⟩,⟨Z2780,Z6608,Z2780,Z2780⟩,⟨Z3860,(R Z7786 u64 64),Z3860,Z3860⟩⟩,⟨⟨(R u88 Z1243 88),Z5238,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5722,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2987,(R (R Z6830 u68 68) u92 92),Z2987,Z2987⟩,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4312 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1323,Z5266,Z1323,Z1323⟩,⟨(R u109 Z2321 109),Z5769,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3035,(R Z6871 u68 68),Z3035,Z3035⟩⟩,⟨⟨Z263,Z4538,Z263,Z263⟩,⟨(R u88 Z1647 88),Z5359,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2515 113),Z6064,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3335,(R (R Z7226 u64 64) u74 74),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4788,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u109 Z1906 109),(R Z5498 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2660,Z6430,Z2660,Z2660⟩,⟨Z3656,(R Z7611 u64 64),Z3656,Z3656⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4897 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2076,Z5633,Z2076,Z2076⟩,⟨Z2846,Z6680,Z2846,Z2846⟩,⟨Z4006,(R Z7852 u64 64),Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z35,Z4372,Z35,Z35⟩,⟨Z1401,Z5295,Z1401,Z1401⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5815 u127 127),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6958 u64 64),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4588 u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1749,Z5386,Z1749,Z1749⟩,⟨(R u49 Z2532 49),Z6146,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3417,(R (R Z7345 u75 75) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z906,Z4813,Z906,Z906⟩,⟨Z1966,Z5528,Z1966,Z1966⟩,⟨Z2680,(R Z6524 u92 92),Z2680,Z2680⟩,⟨Z3763,(R Z7725 u92 92),Z3763,Z3763⟩⟩,⟨⟨(R u88 Z1137 88),(R Z5207 u127 127),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2170,Z5668,Z2170,Z2170⟩,⟨Z2878,(R Z6722 u68 68),Z2878,Z2878⟩,(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4420 u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1437 u12 12),(R Z5311 u127 127),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5956 u68 68),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),Z7029,(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4694,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u103 Z1796 103),Z5420,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2586 49),(R Z6224 u74 74),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3495,(R (R Z7387 u64 64) u75 75),Z3495,Z3495⟩⟩,⟨⟨Z957,Z4835,Z957,Z957⟩,⟨(R u103 Z2016 103),Z5555,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2764,(R Z6566 u64 64),Z2764,Z2764⟩,⟨Z3825,Z7761,Z3825,Z3825⟩⟩,⟨⟨(R u88 Z1231 88),Z5224,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z2241 u75 75),(R Z5706 u127 127),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2946,(R (R Z6773 u68 68) u75 75),Z2946,Z2946⟩,Z4238⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4496,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1531 93),Z5337,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),(R Z6000 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3306,Z7087,Z3306,Z3306⟩⟩,⟨⟨Z525,Z4770,Z525,Z525⟩,⟨(R Z1839 u44 44),Z5460,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2626,(R Z6358 u92 92),Z2626,Z2626⟩,⟨Z3615,Z7540,Z3615,Z3615⟩⟩,⟨⟨Z989,Z4859,Z989,Z989⟩,⟨Z2047,Z5592,Z2047,Z2047⟩,⟨Z2785,Z6620,Z2785,Z2785⟩,⟨Z3874,Z7803,Z3874,Z3874⟩⟩,⟨⟨(R u88 Z1247 88),Z5244,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5736,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2993,(R Z6839 u68 68),Z2993,Z2993⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4332,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1342,Z5272,Z1342,Z1342⟩,⟨(R u109 Z2325 109),Z5783,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3047 u127 127),(R (R Z6877 u64 64) u68 68),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z292,Z4544,Z292,Z292⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5363,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6078,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3352,(R Z7259 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4796,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1936,(R Z5505 u127 127),Z1936,Z1936⟩,⟨Z2667,Z6444,Z2667,Z2667⟩,⟨Z3715,(R Z7629 u64 64),Z3715,Z3715⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4902 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2115 109),Z5645,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6688 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z4016⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4382,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1411 u75 75) u92 92) u95 95),Z5299,(R (R (R Z1411 u75 75) u92 92) u95 95),(R (R (R Z1411 u75 75) u92 92) u95 95)⟩,⟨(R u109 Z2361 109),(R Z5846 u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u108 Z3081 108),(R Z6984 u92 92),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R u103 Z342 103),Z4604,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1756,Z5399,Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R Z6166 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3427,(R (R Z7361 u64 64) u75 75),Z3427,Z3427⟩⟩,⟨⟨Z922,Z4817,Z922,Z922⟩,⟨Z1972,Z5533,Z1972,Z1972⟩,⟨Z2731,Z6534,Z2731,Z2731⟩,⟨Z3774,Z7733,Z3774,Z3774⟩⟩,⟨⟨(R u31 Z1165 31),Z5211,(R u31 Z1165 31),(R u31 Z1165 31)⟩,⟨Z2179,Z5677,Z2179,Z2179⟩,⟨(R u88 Z2882 88),(R (R Z6730 u64 64) u68 68),(R u88 Z2882 88),(R u88 Z2882 88)⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4432,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1487 93),Z5318,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5968 u68 68) u75 75),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3199,(R Z7054 u75 75),Z3199,Z3199⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z4704,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨Z1815,Z5438,Z1815,Z1815⟩,⟨(R u49 Z2590 49),(R (R Z6252 u75 75) u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3501,Z7491,Z3501,Z3501⟩⟩,⟨⟨Z967,Z4840,Z967,Z967⟩,⟨(R u103 Z2025 103),Z5568,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2772,Z6580,Z2772,Z2772⟩,⟨Z3842,(R Z7768 u64 64),Z3842,Z3842⟩⟩,⟨⟨(R u88 Z1235 88),Z5229,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5712,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2962,(R Z6798 u68 68),Z2962,Z2962⟩,Z4248⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4516,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u31 (R u29 Z1555 29) 31),Z5343,(R u31 (R u29 Z1555 29) 31),(R u31 (R u29 Z1555 29) 31)⟩,⟨(R u49 Z2500 49),(R Z6012 u68 68),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3313 u127 127),(R Z7136 u64 64),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨(R Z535 u12 12),Z4774,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1847,Z5464,Z1847,Z1847⟩,⟨Z2644,Z6380,Z2644,Z2644⟩,⟨Z3632,Z7544,Z3632,Z3632⟩⟩,⟨⟨Z997,(R Z4867 u127 127),Z997,Z997⟩,⟨(R Z2053 u39 39),Z5599,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2810 u39 39),(R Z6628 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3878,Z7810,Z3878,Z3878⟩⟩,⟨⟨(R u88 Z1251 88),Z5249,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u45 Z2297 45),(R Z5742 u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2998,(R Z6846 u68 68),Z2998,Z2998⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4350,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z5276 u127 127),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 Z2330 45),Z5798,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3051 u127 127),(R Z6890 u92 92),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4551 u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5375,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6092,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,(R Z7285 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4801,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1945,Z5516,Z1945,Z1945⟩,⟨Z2672,(R Z6496 u92 92),Z2672,Z2672⟩,⟨Z3735,(R Z7691 u92 92),Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z1116 u21 21) u24 24) u30 30),Z5196,(R (R (R Z1116 u21 21) u24 24) u30 30),(R (R (R Z1116 u21 21) u24 24) u30 30)⟩,⟨Z2133,Z5653,Z2133,Z2133⟩,⟨(R u88 Z2870 88),Z6704,(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4396,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1418,Z5303,Z1418,Z1418⟩,⟨(R u45 Z2383 45),(R Z5859 u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u108 Z3090 108),(R Z7000 u64 64),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z347,(R Z4618 u127 127),Z347,Z347⟩,⟨Z1761,(R Z5407 u127 127),Z1761,Z1761⟩,⟨(R u113 Z2556 113),(R (R Z6192 u74 74) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3454,(R Z7366 u75 75),Z3454,Z3454⟩⟩,⟨⟨Z927,Z4822,Z927,Z927⟩,⟨Z1976,Z5538,Z1976,Z1976⟩,⟨Z2743,Z6546,Z2743,Z2743⟩,⟨Z3799,(R Z7740 u64 64),Z3799,Z3799⟩⟩,⟨⟨(R u88 Z1181 88),Z5216,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2208,Z5694,Z2208,Z2208⟩,⟨(R u88 Z2886 88),(R (R Z6747 u64 64) u68 68),(R u88 Z2886 88),(R u88 Z2886 88)⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4450,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1495 93),Z5325,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z5980 u68 68),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3207,(R Z7059 u75 75),Z3207,Z3207⟩⟩,⟨⟨(R u88 Z395 88),Z4714,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1822,Z5444,Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R Z6274 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3531,(R Z7514 u92 92),Z3531,Z3531⟩⟩,⟨⟨Z979,(R Z4848 u127 127),Z979,Z979⟩,⟨(R u103 Z2029 103),Z5577,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2776,Z6592,Z2776,Z2776⟩,⟨Z3854,Z7774,Z3854,Z3854⟩⟩,⟨⟨(R u88 Z1239 88),Z5233,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5716 u127 127),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2979,(R Z6809 u68 68),Z2979,Z2979⟩,Z4253⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4527,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u31 (R u29 Z1565 29) 31),Z5349,(R u31 (R u29 Z1565 29) 31),(R u31 (R u29 Z1565 29) 31)⟩,⟨(R u113 Z2507 113),(R Z6024 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,(R Z7162 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4779,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u108 Z1855 108),Z5476,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2648,(R Z6400 u64 64),Z2648,Z2648⟩,⟨Z3639,(R Z7560 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z1004,Z4874,Z1004,Z1004⟩,⟨(R u103 Z2060 103),Z5606,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2820,Z6660,Z2820,Z2820⟩,⟨Z3984,Z7835,Z3984,Z3984⟩⟩,⟨⟨(R u93 Z1286 93),(R Z5257 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2313 109),(R Z5746 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3006,(R Z6853 u68 68),Z3006,Z3006⟩,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4308,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1307,Z5263,Z1307,Z1307⟩,⟨(R u109 Z2318 109),Z5757,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3029,(R Z6860 u68 68),Z3029,Z3029⟩⟩,⟨⟨(R u14 Z255 14),Z4534,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1606,Z5356,Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z6052,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,(R (R Z7180 u74 74) u75 75),Z3328,Z3328⟩⟩,⟨⟨(R (R Z776 u75 75) u95 95),Z4784,(R (R Z776 u75 75) u95 95),(R (R Z776 u75 75) u95 95)⟩,⟨Z1871,(R Z5493 u127 127),Z1871,Z1871⟩,⟨Z2653,Z6420,Z2653,Z2653⟩,⟨Z3647,(R (R Z7587 u64 64) u92 92),Z3647,Z3647⟩⟩,⟨⟨(R u88 Z1022 88),(R Z4893 u127 127),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2068,Z5614,Z2068,Z2068⟩,⟨Z2840,(R Z6672 u64 64),Z2840,Z2840⟩,⟨Z3998,Z7846,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4364,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1369,(R Z5284 u127 127),Z1369,Z1369⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5811,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3067,Z6946,Z3067,Z3067⟩⟩,⟨⟨Z308,Z4572,Z308,Z308⟩,⟨Z1735,(R Z5381 u127 127),Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z6120,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3395,(R Z7324 u75 75),Z3395,Z3395⟩⟩,⟨⟨Z883,Z4810,Z883,Z883⟩,⟨Z1962,Z5525,Z1962,Z1962⟩,⟨Z2677,(R Z6514 u92 92),Z2677,Z2677⟩,⟨Z3760,(R Z7709 u92 92),Z3760,Z3760⟩⟩,⟨⟨(R u88 Z1133 88),Z5204,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z2159 u44 44),Z5661,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u88 Z2875 88),(R Z6718 u68 68),(R u88 Z2875 88),(R u88 Z2875 88)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4416,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1428,Z5308,Z1428,Z1428⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5868 u127 127),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7014,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z366,(R Z4672 u127 127),Z366,Z366⟩,⟨(R Z1788 u39 39),Z5415,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2577 49),(R Z6214 u74 74),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3489,(R Z7374 u75 75),Z3489,Z3489⟩⟩,⟨⟨Z934,Z4829,Z934,Z934⟩,⟨(R u103 Z2011 103),Z5548,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2757,Z6558,Z2757,Z2757⟩,⟨Z3820,(R Z7747 u64 64),Z3820,Z3820⟩⟩,⟨⟨(R u88 Z1228 88),(R Z5221 u127 127),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z2220 108),(R Z5701 u127 127),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u113 Z2927 113),(R (R Z6769 u68 68) u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4228⟩⟩,⟨⟨⟨Z147,Z4476,Z147,Z147⟩,⟨(R u93 Z1527 93),Z5331,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u108 Z2478 108),(R Z5994 u68 68),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3303,(R Z7065 u75 75),Z3303,Z3303⟩⟩,⟨⟨(R u14 Z476 14),(R Z4732 u127 127),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1831,Z5455,Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R (R Z6292 u64 64) u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3585,Z7527,Z3585,Z3585⟩⟩,⟨⟨Z985,Z4854,Z985,Z985⟩,⟨Z2044,(R Z5586 u127 127),Z2044,Z2044⟩,⟨Z2781,Z6610,Z2781,Z2781⟩,⟨Z3861,Z7789,Z3861,Z3861⟩⟩,⟨⟨(R u88 Z1244 88),Z5240,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u108 Z2282 108),(R Z5724 u127 127),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2988,(R (R Z6831 u68 68) u92 92),Z2988,Z2988⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4314,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1327,(R Z5267 u127 127),Z1327,Z1327⟩,⟨(R u109 Z2322 109),(R Z5773 u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3041,(R Z6872 u68 68),Z3041,Z3041⟩⟩,⟨⟨(R u14 Z267 14),Z4540,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5360,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2516 113),Z6068,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3337,(R (R Z7240 u74 74) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z812 80),Z4789,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5499,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2662,Z6432,Z2662,Z2662⟩,⟨Z3677,(R Z7622 u64 64),Z3677,Z3677⟩⟩,⟨⟨(R u93 Z1076 93),Z4899,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2082,(R Z5637 u127 127),Z2082,Z2082⟩,⟨Z2852,Z6682,Z2852,Z2852⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4375,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1407 u75 75) u92 92) u95 95),Z5296,(R (R (R Z1407 u75 75) u92 92) u95 95),(R (R (R Z1407 u75 75) u92 92) u95 95)⟩,⟨(R u109 Z2357 109),Z5843,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z6960 u92 92),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u103 Z335 103),Z4596,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1751,Z5387,Z1751,Z1751⟩,⟨(R u113 Z2549 113),Z6148,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3420,(R Z7353 u75 75),Z3420,Z3420⟩⟩,⟨⟨Z907,Z4814,Z907,Z907⟩,⟨Z1967,Z5529,Z1967,Z1967⟩,⟨(R u49 Z2682 49),(R Z6528 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3764,(R (R Z7729 u64 64) u92 92),Z3764,Z3764⟩⟩,⟨⟨Z1140,Z5208,Z1140,Z1140⟩,⟨(R u108 Z2173 108),Z5669,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u88 Z2879 88),(R Z6723 u68 68),(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4422,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1438 u12 12),(R Z5312 u127 127),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2435,(R Z5958 u68 68),Z2435,Z2435⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),(R Z7030 u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4696,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u103 Z1797 103),Z5428,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2587 49),(R Z6228 u74 74),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3496,(R Z7390 u75 75),Z3496,Z3496⟩⟩,⟨⟨Z959,Z4836,Z959,Z959⟩,⟨(R u103 Z2021 103),Z5556,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2768,(R Z6568 u64 64),Z2768,Z2768⟩,⟨Z3827,(R Z7762 u64 64),Z3827,Z3827⟩⟩,⟨⟨(R u88 Z1232 88),Z5225,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u108 Z2269 108),(R Z5707 u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2953,(R (R (R Z6778 u64 64) u68 68) u75 75),Z2953,Z2953⟩,Z4240⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4510 u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1533 93),(R Z5339 u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2492 49),(R Z6006 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3308,(R Z7094 u64 64),Z3308,Z3308⟩⟩,⟨⟨Z531,Z4771,Z531,Z531⟩,⟨(R Z1844 u44 44),Z5461,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2628,(R Z6360 u92 92),Z2628,Z2628⟩,⟨Z3618,Z7541,Z3618,Z3618⟩⟩,⟨⟨Z991,Z4861,Z991,Z991⟩,⟨Z2048,Z5593,Z2048,Z2048⟩,⟨Z2787,Z6622,Z2787,Z2787⟩,⟨Z3875,Z7805,Z3875,Z3875⟩⟩,⟨⟨(R u88 Z1248 88),Z5245,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5737 u127 127),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2994,(R Z6840 u68 68),Z2994,Z2994⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4334,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5273,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2326 109),Z5784,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3048 u127 127),(R (R Z6880 u64 64) u68 68),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R Z294 u78 78),Z4546,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5368,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6080,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3355,(R Z7266 u74 74),Z3355,Z3355⟩⟩,⟨⟨(R u80 Z823 80),Z4797,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1937,(R Z5507 u127 127),Z1937,Z1937⟩,⟨Z2669,(R Z6446 u64 64),Z2669,Z2669⟩,⟨Z3718,(R Z7632 u64 64),Z3718,Z3718⟩⟩,⟨⟨Z1091,(R Z4903 u127 127),Z1091,Z1091⟩,⟨(R u109 Z2116 109),(R Z5646 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6692,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4384,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1414,Z5300,Z1414,Z1414⟩,⟨(R u109 Z2363 109),(R Z5851 u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u108 Z3084 108),(R (R Z6991 u64 64) u92 92),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨(R u103 Z344 103),Z4608,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1757,Z5400,Z1757,Z1757⟩,⟨(R u113 Z2553 113),(R Z6168 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3428,(R Z7362 u75 75),Z3428,Z3428⟩⟩,⟨⟨Z923,Z4819,Z923,Z923⟩,⟨Z1973,Z5535,Z1973,Z1973⟩,⟨Z2734,Z6536,Z2734,Z2734⟩,⟨Z3793,Z7735,Z3793,Z3793⟩⟩,⟨⟨Z1167,Z5212,Z1167,Z1167⟩,⟨(R Z2187 u74 74),(R Z5679 u127 127),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2883,(R Z6734 u68 68),Z2883,Z2883⟩,Z4198⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4434,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1488 93),Z5320,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5974 u68 68),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3202,(R Z7055 u75 75),Z3202,Z3202⟩⟩,⟨⟨(R u80 Z388 80),(R Z4707 u127 127),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1818,Z5441,Z1818,Z1818⟩,⟨(R u49 Z2591 49),(R Z6256 u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3503,Z7493,Z3503,Z3503⟩⟩,⟨⟨Z970,Z4844,Z970,Z970⟩,⟨(R u103 Z2026 103),(R Z5571 u127 127),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2773,Z6582,Z2773,Z2773⟩,⟨Z3845,Z7770,Z3845,Z3845⟩⟩,⟨⟨(R u88 Z1236 88),Z5230,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u108 Z2273 108),Z5713,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2965,(R Z6800 u68 68),Z2965,Z2965⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4518,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u31 (R u29 Z1556 29) 31),Z5345,(R u31 (R u29 Z1556 29) 31),(R u31 (R u29 Z1556 29) 31)⟩,⟨(R u49 Z2502 49),(R Z6016 u68 68),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3314 u127 127),Z7149,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R Z536 u12 12),Z4775,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u108 Z1849 108),Z5467,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2645,Z6382,Z2645,Z2645⟩,⟨Z3633,(R Z7545 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z998,Z4871,Z998,Z998⟩,⟨(R u103 Z2057 103),Z5601,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2816 103),Z6654,(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3879,(R Z7811 u64 64),Z3879,Z3879⟩⟩,⟨⟨(R u88 Z1252 88),Z5253,(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R u45 Z2302 45),Z5743,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,(R (R Z6847 u64 64) u68 68),Z2999,Z2999⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1358 u74 74),Z5278,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2331 45),Z5799,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3052,Z6898,Z3052,Z3052⟩⟩,⟨⟨(R Z298 u78 78),(R Z4552 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5377,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6098 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3375,(R (R Z7292 u64 64) u74 74),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4802,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1948,(R Z5520 u127 127),Z1948,Z1948⟩,⟨Z2673,(R Z6500 u92 92),Z2673,Z2673⟩,⟨Z3737,(R (R Z7696 u64 64) u92 92),Z3737,Z3737⟩⟩,⟨⟨(R (R (R Z1119 u21 21) u24 24) u30 30),Z5197,(R (R (R Z1119 u21 21) u24 24) u30 30),(R (R (R Z1119 u21 21) u24 24) u30 30)⟩,⟨Z2136,Z5654,Z2136,Z2136⟩,⟨Z2871,(R Z6706 u64 64),Z2871,Z2871⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4402,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1420,Z5304,Z1420,Z1420⟩,⟨(R u45 Z2385 45),(R Z5862 u127 127),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u108 Z3092 108),Z7001,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z353,(R Z4620 u127 127),Z353,Z353⟩,⟨Z1762,Z5409,Z1762,Z1762⟩,⟨(R u113 Z2557 113),(R Z6196 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3455,(R Z7368 u75 75),Z3455,Z3455⟩⟩,⟨⟨Z930,Z4824,Z930,Z930⟩,⟨(R u103 Z2004 103),Z5539,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2748,Z6548,Z2748,Z2748⟩,⟨Z3800,Z7742,Z3800,Z3800⟩⟩,⟨⟨(R u88 Z1184 88),Z5217,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2209,Z5696,Z2209,Z2209⟩,⟨Z2887,(R (R Z6755 u68 68) u74 74),Z2887,Z2887⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4452,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1496 93),(R Z5326 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2470 80),(R (R Z5986 u68 68) u92 92),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3208,(R Z7060 u75 75),Z3208,Z3208⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z4716,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨Z1824,Z5445,Z1824,Z1824⟩,⟨(R u113 Z2605 113),(R Z6276 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3533,(R Z7516 u92 92),Z3533,Z3533⟩⟩,⟨⟨Z980,Z4849,Z980,Z980⟩,⟨Z2030,Z5578,Z2030,Z2030⟩,⟨Z2777,Z6596,Z2777,Z2777⟩,⟨Z3855,(R Z7775 u64 64),Z3855,Z3855⟩⟩,⟨⟨(R u88 Z1240 88),(R Z5234 u127 127),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5718,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2983,(R Z6812 u68 68),Z2983,Z2983⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4528,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u31 (R u29 Z1566 29) 31),Z5350,(R u31 (R u29 Z1566 29) 31),(R u31 (R u29 Z1566 29) 31)⟩,⟨(R u113 Z2508 113),(R (R Z6026 u64 64) u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,Z7165,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4780,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1856,Z5478,Z1856,Z1856⟩,⟨Z2649,(R Z6406 u92 92),Z2649,Z2649⟩,⟨Z3641,(R Z7563 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z1005,(R Z4875 u127 127),Z1005,Z1005⟩,⟨(R u103 Z2062 103),(R Z5607 u127 127),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2823 103),Z6664,(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3986,(R Z7839 u64 64),Z3986,Z3986⟩⟩,⟨⟨(R u93 Z1287 93),Z5258,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2314 109),(R Z5749 u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3009,(R Z6854 u68 68),Z3009,Z3009⟩,Z4298⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27752 ok27752)
