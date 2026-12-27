import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s26975 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 90117) (lf 90117)) (node (lf 91277957880799342247591950) (lf 918829986595848222) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 48933972254741) (lf 963886874932985940) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124957392) (lf 7231952421693516349462) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1122437) (lf 819750800632234030) (lf 1122437) (lf 1122437)) (node (lf 93696104730989123407855638) (lf 963864884029161516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967398977738) (lf 1130494775867523092) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 15638143161) (lf 1062940778772693030) (lf 15638143161) (lf 15638143161))) (node (node (lf 30238650343447) (lf 6443089987) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523358271) (lf 9298239972726016966702) (lf 8523358271) (lf 8523358271)) (node (lf 15906709733) (lf 1130531062973005892) (lf 15906709733) (lf 15906709733)) (lf 3244303)) (node (node (lf 1035927981531652258) (lf 918829986595848216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5302231115) (lf 1144014369366736950) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091621) (lf 8781388846397831544844) (lf 139104396091621) (lf 139104396091621)) (lf 3211601))) (node (node (node (lf 1597579) (lf 112163272884248) (lf 1597579) (lf 1597579)) (node (lf 62125695688749) (lf 112155286831134) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 1135039055815114848) (lf 1761367) (lf 1761367)) (node (lf 13724904574675183108148) (lf 8781397866791225835556) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1417357) (lf 100066497396790) (lf 1417357) (lf 1417357)) (node (lf 1515577) (lf 9298122878036193493036) (lf 1515577) (lf 1515577)) (node (lf 8523620447) (lf 1130522263792844822) (lf 8523620447) (lf 8523620447)) (node (lf 8389566557) (lf 1062963868517138480) (lf 8389566557) (lf 8389566557))) (node (node (lf 48929945346057) (lf 1144030862041055299) (lf 48929945346057) (lf 48929945346057)) (node (lf 680003) (lf 1144013269854847028) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 1130537660848177232) (lf 7449927751) (lf 7449927751)) (lf 3326247)) (node (node (lf 7046832165) (lf 100059853537304) (lf 7046832165) (lf 7046832165)) (node (lf 114912724033677) (lf 139646433083456) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 7305649321597894688782) (lf 1957999) (lf 1957999)) (lf 3342681))) (node (node (node (lf 13221568645) (lf 95662008287262) (lf 13221568645) (lf 13221568645)) (node (lf 16308920467) (lf 131948912164894) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061472918) (lf 1130533257969762312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975031351) (lf 8781478931584518651940) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 95667109314694) (lf 116561319460928) (lf 95667109314694) (lf 95667109314694)) (node (lf 1007679) (lf 8855256906177794457646) (lf 1007679) (lf 1007679)) (node (lf 876645) (lf 1130512369261789222) (lf 876645) (lf 876645)) (node (lf 8523849841) (lf 8707908152260916215888) (lf 8523849841) (lf 8523849841))) (node (node (lf 1810573) (lf 138551552344160) (lf 1810573) (lf 1810573)) (node (lf 1630279) (lf 1135006070466150452) (lf 1630279) (lf 1630279)) (node (lf 1621357445551800420) (lf 1130538762775740532) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3424567)) (node (node (lf 15772016811) (lf 112155421147160) (lf 15772016811) (lf 15772016811)) (node (lf 100948774286038799349235726) (lf 112156629123148) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788374758) (lf 7305649324896429572116) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3309923))) (node (node (node (lf 4765048839) (lf 6442999838) (lf 4765048839) (lf 4765048839)) (node (lf 134702859493557) (lf 1144052852273938462) (lf 134702859493557) (lf 134702859493557)) (node (lf 761939) (lf 1130537656284774412) (lf 761939) (lf 761939)) (node (lf 140204310421719) (lf 8781587017975575740452) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14161207443) (lf 139651063988288) (lf 14161207443) (lf 14161207443)) (node (lf 4362575925) (lf 954858784151945262) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 138004682096688) (lf 1892515) (lf 1892515)) (lf 3260675)) (node (node (lf 99517413499013) (lf 5234737176) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564335813) (lf 8855355989767643299894) (lf 14564335813) (lf 14564335813)) (node (lf 68726792478797) (lf 8707745983091911983112) (lf 68726792478797) (lf 68726792478797)) (lf 3293509)) (node (node (lf 130304812884133) (lf 1135024762163740696) (lf 130304812884133) (lf 130304812884133)) (node (lf 1974481) (lf 9372026965513663807564) (lf 1974481) (lf 1974481)) (node (lf 7584194665) (lf 738672805482364950) (lf 7584194665) (lf 7584194665)) (lf 3277173)))) (node (node (node (node (lf 286727) (lf 3211649) (lf 286727) (lf 286727)) (node (lf 96218744414351) (lf 1144009971319816222) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762089264516544363790356) (lf 1080980466318442580) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679251) (lf 8781478923887937257494) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476770955) (lf 107214061436974) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669479) (lf 1144008871808335916) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820749) (lf 1130517865612050452) (lf 6241820749) (lf 6241820749)) (node (lf 1108019664322756792) (lf 8560262118987189125158) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 47832447049751) (lf 138546787237923) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 7527091336166825705524) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 1130538759554515012) (lf 16443613413) (lf 16443613413)) (lf 3277079)) (node (node (lf 3288653861) (lf 95663954444312) (lf 3288653861) (lf 3288653861)) (node (lf 1053954476615417994) (lf 112155421147200) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091565) (lf 8707836057283482812428) (lf 139104396091565) (lf 139104396091565)) (lf 3424597))) (node (node (node (lf 1089541) (lf 117653515821080) (lf 1089541) (lf 1089541)) (node (lf 4362477613) (lf 6442975262) (lf 4362477613) (lf 4362477613)) (node (lf 65426781003847) (lf 1130480481410842632) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576213) (lf 936838887815643172) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13758472325) (lf 963877534855512118) (lf 13758472325) (lf 13758472325)) (node (lf 4362543159) (lf 1144008871808598060) (lf 4362543159) (lf 4362543159)) (node (lf 6376054815) (lf 1130537656955863062) (lf 6376054815) (lf 6376054815)) (node (lf 1139548161054572732) (lf 1062977062656868400) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 48932092846101) (lf 117660831187030) (lf 48932092846101) (lf 48932092846101)) (node (lf 1728707) (lf 9298077846437966217268) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 1130534362850115672) (lf 16040927463) (lf 16040927463)) (lf 3408175)) (node (node (lf 3825606665) (lf 963870381587218456) (lf 3825606665) (lf 3825606665)) (node (lf 8117504253868195217548) (lf 1135023662652096576) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856700463) (lf 8781388847497343172622) (lf 62129856700463) (lf 62129856700463)) (lf 3473755))) (node (node (node (lf 13221666949) (lf 10939269150) (lf 13221666949) (lf 13221666949)) (node (lf 93089501971846011145191444) (lf 1080980466318344222) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106603545) (lf 1130481581190922252) (lf 48934106603545) (lf 48934106603545)) (node (lf 13798732086116386258998) (lf 8560172045895129923620) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1712271) (lf 6442975267) (lf 1712271) (lf 1712271)) (node (lf 1564861) (lf 954858784151830574) (lf 1564861) (lf 1564861)) (node (lf 843811) (lf 1130533259983028262) (lf 843811) (lf 843811)) (node (lf 8523751489) (lf 9003074076237361938520) (lf 8523751489) (lf 8523751489))) (node (node (lf 10551960982613777399830) (lf 1135039058432458864) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12027736550504384708614) (lf 9372080995515052818484) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145189) (lf 7674584199774221926408) (lf 16175145189) (lf 16175145189)) (lf 3522875)) (node (node (lf 24741897609229) (lf 1135019264605519896) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 7896161338824648720460) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144045712696983726) (lf 9076536755975767752724) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3260777))) (node (node (node (lf 13355786375) (lf 138549404860446) (lf 13355786375) (lf 13355786375)) (node (lf 103915996881045) (lf 810742497369554988) (lf 103915996881045) (lf 103915996881045)) (node (lf 679963) (lf 1130493675953225742) (lf 679963) (lf 679963)) (node (lf 140204310323383) (lf 8707836070477622345764) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 46730922074117) (lf 963882476215304259) (lf 46730922074117) (lf 46730922074117)) (node (lf 8389107765) (lf 7896161322331974303790) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 1130512370469748792) (lf 1990851) (lf 1990851)) (lf 3449251)) (node (node (lf 1026919682631049378) (lf 131948911771672) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564237449) (lf 1080963973643878454) (lf 14564237449) (lf 14564237449)) (node (lf 62129722466349) (lf 6051171644292049518604) (lf 62129722466349) (lf 62129722466349)) (lf 3227975)) (node (node (lf 1062944631225090188) (lf 139646433230872) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309199059) (lf 1080980466318344270) (lf 16309199059) (lf 16309199059)) (node (lf 7584194609) (lf 7969732112650693017622) (lf 7584194609) (lf 7584194609)) (lf 3228023)))) (node (node (node (node (lf 1138821) (lf 4496539672) (lf 1138821) (lf 1138821)) (node (lf 855780147877691534) (lf 1080962874132037662) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400518164) (lf 9372026969911710318676) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662515) (lf 9076861016248450646038) (lf 16443662515) (lf 16443662515))) (node (node (lf 1207006482449645572) (lf 107214463828020) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015642742935) (lf 9298077842039919706156) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980353237) (lf 1130534358286712852) (lf 16980353237) (lf 16980353237)) (node (lf 1040507) (lf 972878680487821360) (lf 1040507) (lf 1040507))) (node (node (lf 118209782145159) (lf 963886874261880899) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325175) (lf 9371765743541136310324) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 1130533262130511942) (lf 16443547813) (lf 16443547813)) (lf 3490073)) (node (node (lf 3825606695) (lf 98960341893144) (lf 3825606695) (lf 3825606695)) (node (lf 44535388872717) (lf 1080976068271767616) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 6051207674188580175886) (lf 130307497500845) (lf 130307497500845)) (lf 3359063))) (node (node (node (lf 4630585349) (lf 13087014936) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 112155421147166) (lf 1466419) (lf 1466419)) (node (lf 103366625961301253300994070) (lf 1130494775062216712) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443547861) (lf 1071946878650023972) (lf 16443547861) (lf 16443547861))) (node (node (lf 25840603750407) (lf 112161125400640) (lf 25840603750407) (lf 25840603750407)) (node (lf 35737953542169) (lf 810743594733699118) (lf 35737953542169) (lf 35737953542169)) (node (lf 17114587351) (lf 1130511269615927332) (lf 17114587351) (lf 17114587351)) (node (lf 8523800687) (lf 8707836081472738623544) (lf 8523800687) (lf 8523800687))) (node (node (lf 10330573028832560988180) (lf 1135024762163740739) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11953940565911115702338) (lf 1135006070466002996) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577847527) (lf 1130534363923857512) (lf 16577847527) (lf 16577847527)) (lf 3375413)) (node (node (lf 1400875) (lf 112155286831128) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 1135024762163740736) (lf 44535523139655) (lf 44535523139655)) (node (lf 110620845065368920025317422) (lf 828740400520232974) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408225))) (node (node (node (lf 1006706695) (lf 112163272884254) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025196665124454420) (lf 1080981565829988382) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1549287205854937112) (lf 1130504670935449612) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 16577880279) (lf 7969885242734605287460) (lf 16577880279) (lf 16577880279))) (node (node (lf 1712265) (lf 131952334995520) (lf 1712265) (lf 1712265)) (node (lf 1564851) (lf 1135002771931004974) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 101158828245019) (lf 1892581) (lf 1892581)) (node (lf 8389402689) (lf 9076870070726705397868) (lf 8389402689) (lf 8389402689))) (node (node (lf 417827) (lf 1144046257687216240) (lf 417827) (lf 417827)) (node (lf 15637995717) (lf 963870381587300406) (lf 15637995717) (lf 15637995717)) (node (lf 7449976939) (lf 8560036922513145774088) (lf 7449976939) (lf 7449976939)) (lf 3440961)) (node (node (lf 59926403915789) (lf 131948912164888) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396716473473078771788) (lf 963882476886474828) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856946257) (lf 1044916484390125588) (lf 62129856946257) (lf 62129856946257)) (lf 3244397))) (node (node (node (lf 11208417415) (lf 783720904101576748) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424759956) (lf 7527091331768779194412) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 1130511268139532302) (lf 1810635) (lf 1810635)) (node (lf 16577896665) (lf 9076843009546522525732) (lf 16577896665) (lf 16577896665))) (node (node (lf 12147925125) (lf 112163273048140) (lf 12147925125) (lf 12147925125)) (node (lf 16980091061) (lf 9371900848231422787630) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 1130533261190987832) (lf 7315726437) (lf 7315726437)) (lf 3211529)) (node (node (lf 1368103) (lf 918828887084204056) (lf 1368103) (lf 1368103)) (node (lf 15638143113) (lf 9298113876334496874550) (lf 15638143113) (lf 15638143113)) (node (lf 110016824881924623630434348) (lf 6125057699778824273932) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3375437)) (node (node (lf 26941189349415) (lf 783720896249823262) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929188018558074372242) (lf 1080981565829988430) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129454063665) (lf 828744798566744086) (lf 62129454063665) (lf 62129454063665)) (lf 3342711)))) (node (node (node (node (lf 1204359) (lf 10939269144) (lf 1204359) (lf 1204359)) (node (lf 1071961176664227982) (lf 918834384642424862) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002018649834406036) (lf 1144031961552781398) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329415253) (lf 7305658340891777351716) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13758472331) (lf 98962489499700) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651925142) (lf 954857685445673004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2072797) (lf 1130511268676403222) (lf 2072797) (lf 2072797)) (node (lf 2056435) (lf 1098979471933243440) (lf 2056435) (lf 2056435))) (node (node (lf 963870385950048390) (lf 1080980466318344259) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11806208975238779568176) (lf 963869282075672628) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986815079) (lf 1130522267685158992) (lf 7986815079) (lf 7986815079)) (lf 3473695)) (node (node (lf 7046897703) (lf 963869282075574296) (lf 7046897703) (lf 7046897703)) (node (lf 100344827939109294114947084) (lf 117653516173376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855504637150434525356) (lf 6125057700878335901710) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3178841))) (node (node (node (lf 4630814725) (lf 138546787147800) (lf 4630814725) (lf 4630814725)) (node (lf 12148170899) (lf 1080976068271767582) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 1130512367248523272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298262528114529304756) (lf 7305739405685070168100) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9961593105863866925062) (lf 5235040320) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12416630964) (lf 9297969756748374245422) (lf 12416630964) (lf 12416630964)) (node (lf 6510321745) (lf 1130531060825522212) (lf 6510321745) (lf 6510321745)) (node (lf 1148555360443678910) (lf 8560181070686570725444) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1220749) (lf 131948912312387) (lf 1220749) (lf 1220749)) (node (lf 14295867589) (lf 8855401024664405458996) (lf 14295867589) (lf 14295867589)) (node (lf 16577781927) (lf 1130537662727225452) (lf 16577781927) (lf 16577781927)) (lf 3506485)) (node (node (lf 11745468587) (lf 6442975256) (lf 11745468587) (lf 11745468587)) (node (lf 43435743043599) (lf 139646433230912) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192058031) (lf 7674521155976508391444) (lf 132507192058031) (lf 132507192058031)) (lf 3514795))) (node (node (node (lf 1543626759) (lf 116561319460894) (lf 1543626759) (lf 1543626759)) (node (lf 99517816152213) (lf 138546787385374) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384981) (lf 1130522263121756172) (lf 14564384981) (lf 14564384981)) (node (lf 17114783927) (lf 9076689887159191650340) (lf 17114783927) (lf 17114783927))) (node (node (lf 5570224147) (lf 138546787147840) (lf 5570224147) (lf 5570224147)) (node (lf 2056371) (lf 918829987938271278) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 138002668585008) (lf 1876131) (lf 1876131)) (lf 3162371)) (node (node (lf 1466531) (lf 1144052852273938499) (lf 1466531) (lf 1466531)) (node (lf 14027382921) (lf 1144014369366474806) (lf 14027382921) (lf 14027382921)) (node (lf 15906726059) (lf 7231952413996934955016) (lf 15906726059) (lf 15906726059)) (lf 3178821)) (node (node (lf 90673421238057828838834188) (lf 1135023662652096536) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1513271053890756684) (lf 1080976068271931468) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856913457) (lf 8560117993903508357140) (lf 62129856913457) (lf 62129856913457)) (lf 3285391))) (node (node (node (lf 1122313) (lf 94564442988588) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 9371765739143089799212) (lf 1499191) (lf 1499191)) (node (lf 2056415) (lf 1130533258372415502) (lf 2056415) (lf 2056415)) (node (lf 16577667257) (lf 882796790993518630) (lf 16577667257) (lf 16577667257))) (node (node (lf 954862087049461892) (lf 1144026468625399884) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 9371909855430677545006) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 891820486613844036) (lf 7315693637) (lf 7315693637)) (lf 3195149)) (node (node (lf 88859811120685952352403462) (lf 1135001672419213336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044953874094915720) (lf 9298122883533751631926) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 132507057873069) (lf 7305649320498383061004) (lf 132507057873069) (lf 132507057873069)) (lf 3408207)) (node (node (lf 61026184060943) (lf 1080958476085461022) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327135158341) (lf 139646433230926) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507057856721) (lf 1044917583901753366) (lf 132507057856721) (lf 132507057856721)) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 91277957943850287122169870) (lf 95663954444318) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327403610133) (lf 8855401042256591503444) (lf 64327403610133) (lf 64327403610133)) (node (lf 132506990739664) (lf 7674674279463350894614) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1138699) (lf 95668450885678) (lf 1138699) (lf 1138699)) (node (lf 101717107957927) (lf 94564442964012) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 137998641790996) (lf 6510321749) (lf 6510321749)) (node (lf 135256306680024) (lf 1098969576328527910) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 47830836387863) (lf 13087014990) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309039) (lf 9372026949020989390894) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 1130533261996294212) (lf 16443580645) (lf 16443580645)) (lf 3260687)) (node (node (lf 1035923583015338118) (lf 95662746484760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167996939) (lf 9298239977124063477814) (lf 5167996939) (lf 5167996939)) (node (lf 132507057823949) (lf 9002749775282748817420) (lf 132507057823949) (lf 132507057823949)) (lf 3244369))) (node (node (node (lf 1335443) (lf 5235040280) (lf 1335443) (lf 1335443)) (node (lf 4362477615) (lf 5235015710) (lf 4362477615) (lf 4362477615)) (node (lf 65426915254343) (lf 1144046255204073568) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549875) (lf 828752495148138532) (lf 16980549875) (lf 16980549875))) (node (node (lf 1679501) (lf 100060054945846) (lf 1679501) (lf 1679501)) (node (lf 35737953558581) (lf 9371909854331165917228) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338079) (lf 1044917585177280534) (lf 6510338079) (lf 6510338079)) (node (lf 114852565098911132447113276) (lf 1071971067906097200) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 48932092846103) (lf 1144030866671910996) (lf 48932092846103) (lf 48932092846103)) (node (lf 1614019) (lf 7896125296833490157620) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 1130538760359821392) (lf 7986798663) (lf 7986798663)) (lf 3391789)) (node (node (lf 3825508361) (lf 918834384642424856) (lf 3825508361) (lf 3825508361)) (node (lf 130306960629957) (lf 963886874261880896) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574827) (lf 7674584203072756809742) (lf 69826572574827) (lf 69826572574827)) (lf 3359067))) (node (node (node (lf 11074117765) (lf 107214463729694) (lf 11074117765) (lf 11074117765)) (node (lf 8929043885775664726162) (lf 138546787237918) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 1130534357481406472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 65427854778423) (lf 7305793448880598712356) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 9597722761) (lf 117658683621440) (lf 9597722761) (lf 9597722761)) (node (lf 417835) (lf 9297978763947629002798) (lf 417835) (lf 417835)) (node (lf 942181) (lf 1130517866820010022) (lf 942181) (lf 942181)) (node (lf 8523849825) (lf 8781695128555888640080) (lf 8523849825) (lf 8523849825))) (node (node (lf 120958896734348) (lf 139648916504672) (lf 120958896734348) (lf 120958896734348)) (node (lf 12027736550504854511682) (lf 1144013269855109172) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145191) (lf 675614714117668872) (lf 16175145191) (lf 16175145191)) (lf 3359035)) (node (node (lf 8633859947400709554314) (lf 954875276826345496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364644900102929465358) (lf 1080976068271784012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317913796782) (lf 7674584206371291693076) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3178857))) (node (node (node (lf 9597689991) (lf 13087014942) (lf 9597689991) (lf 9597689991)) (node (lf 101716973625493) (lf 783720899605282860) (lf 101716973625493) (lf 101716973625493)) (node (lf 761931) (lf 1130538755796418572) (lf 761931) (lf 761931)) (node (lf 140204310421687) (lf 9002947946860493013028) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 945853788350218387) (lf 112163272900684) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362575917) (lf 95663954706478) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 138005084799024) (lf 1990891) (lf 1990891)) (lf 3293443)) (node (node (lf 125906229502117) (lf 116553869934616) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638077637) (lf 9298077847537477845046) (lf 15638077637) (lf 15638077637)) (node (lf 68726792478765) (lf 8707836055084459556872) (lf 68726792478765) (lf 68726792478765)) (lf 3342661)) (node (node (lf 130303739076749) (lf 1144031961552699416) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 9372081008709192351820) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 7231862349700968775702) (lf 62129722695761) (lf 62129722695761)) (lf 3309941)))) (node (node (node (node (lf 155659) (lf 3244417) (lf 155659) (lf 155659)) (node (lf 131403384971431) (lf 98960341893150) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762974726248130400632852) (lf 1135023662652194900) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896979) (lf 7969930271034297679894) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476787339) (lf 1135002771931029550) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669463) (lf 7822338316140471222316) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369941) (lf 1130522263658627092) (lf 8389369941) (lf 8389369941)) (node (lf 135255501242552) (lf 9076861025044543668262) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 84023517546404981246148614) (lf 138546787237955) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341871) (lf 819754094670823476) (lf 8523341871) (lf 8523341871)) (node (lf 15906676933) (lf 1130517868967493702) (lf 15906676933) (lf 15906676933)) (lf 3326231)) (node (node (lf 3825524773) (lf 1080959575597105176) (lf 3825524773) (lf 3825524773)) (node (lf 1679437) (lf 954875276826345536) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 9076861010750892507148) (lf 132507057627309) (lf 132507057627309)) (lf 3473749))) (node (node (node (lf 872488965) (lf 117653516083224) (lf 872488965) (lf 872488965)) (node (lf 7583703085) (lf 131948912050206) (lf 7583703085) (lf 7583703085)) (node (lf 65426781003799) (lf 1130481580922486792) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549861) (lf 972867685371478052) (lf 16980549861) (lf 16980549861))) (node (node (lf 13758734477) (lf 100062001127478) (lf 13758734477) (lf 13758734477)) (node (lf 35737953558553) (lf 9298239971626505338924) (lf 35737953558553) (lf 35737953558553)) (node (lf 8523604047) (lf 1130538756467507222) (lf 8523604047) (lf 8523604047)) (node (lf 1139548160517701820) (lf 1099005860212703280) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 48932092846089) (lf 1080981565829988419) (lf 48932092846089) (lf 48932092846089)) (node (lf 1613893) (lf 9371864822732938641460) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1130537661385048152) (lf 16577798375) (lf 16577798375)) (lf 3457327)) (node (node (lf 7046897713) (lf 100062001020952) (lf 7046897713) (lf 7046897713)) (node (lf 8707800064226900869260) (lf 1144030862041055296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324271) (lf 9002749776382260445198) (lf 69826438324271) (lf 69826438324271)) (lf 3539291))) (node (node (node (lf 13221798021) (lf 4496818206) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593337380) (lf 1135023662652096542) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348761) (lf 1130484879725854732) (lf 53332287348761) (lf 53332287348761)) (node (lf 13798700558169410289718) (lf 8781532974780047196196) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1155209) (lf 10939531328) (lf 1155209) (lf 1155209)) (node (lf 1548467) (lf 963865983540789294) (lf 1548467) (lf 1548467)) (node (lf 942187) (lf 1130534359494672422) (lf 942187) (lf 942187)) (node (lf 8523620417) (lf 9076861052532334362712) (lf 8523620417) (lf 8523620417))) (node (node (lf 10551960982613777399822) (lf 1135039055815114819) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503909063) (lf 918834384642506806) (lf 15503909063) (lf 15503909063)) (node (lf 16175145189) (lf 747672308155727880) (lf 16175145189) (lf 16175145189)) (lf 3350935)) (node (node (lf 26941055082509) (lf 1144026463994478616) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434573) (lf 8855392030659290234956) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 747678905225494548) (lf 1974385) (lf 1974385)) (lf 3309929))) (node (node (node (lf 10134610055) (lf 138546787147806) (lf 10134610055) (lf 10134610055)) (node (lf 134702322458773) (lf 9297969755648862617644) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 1130494775464869902) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310192311) (lf 8781623046772594769956) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46732801155093) (lf 963882483530252364) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107757) (lf 954858784957300782) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 1130517868027969592) (lf 1990819) (lf 1990819)) (lf 3482023)) (node (node (lf 1026915284114751620) (lf 138546786844696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15637979273) (lf 1135007169977630774) (lf 15637979273) (lf 15637979273)) (node (lf 68726792233005) (lf 6051198665889813790732) (lf 68726792233005) (lf 68726792233005)) (lf 3260743)) (node (node (lf 1062952877763674252) (lf 1135039055815114776) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309215443) (lf 1135023662652096590) (lf 16309215443) (lf 16309215443)) (node (lf 62129722499121) (lf 8560027923010472411158) (lf 62129722499121) (lf 62129722499121)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 13086474264) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260774) (lf 1135006070465789982) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 9372081013107238862932) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 747687701318516772) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887797121270128132100) (lf 918841538447507508) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135801968320663) (lf 94564443078700) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810645) (lf 1130538756333289492) (lf 1810645) (lf 1810645)) (node (lf 1007723) (lf 1044936275599491120) (lf 1007723) (lf 1007723))) (node (node (lf 100065692762246) (lf 116559172075604) (lf 100065692762246) (lf 100065692762246)) (node (lf 17114325167) (lf 918833285130879028) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 1130534361642156102) (lf 15369543845) (lf 15369543845)) (lf 3359007)) (node (node (lf 3288653833) (lf 918833285130780696) (lf 3288653833) (lf 3288653833)) (node (lf 59928820162573) (lf 1135019264605519936) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 675618012652552206) (lf 139104127393965) (lf 139104127393965)) (lf 3408215))) (node (node (node (lf 1409392645) (lf 131948912074776) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 954875276826345502) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 137997836484616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 1098968476816900132) (lf 16443547829) (lf 16443547829))) (node (node (lf 43433863667727) (lf 112163272884288) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639449) (lf 7527082325669036064814) (lf 3825639449) (lf 3825639449)) (node (lf 17047478486) (lf 1130512369127571492) (lf 17047478486) (lf 17047478486)) (node (lf 115457101795695841518534718) (lf 9076861034940148318264) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10330573028832560988168) (lf 1135024766928781398) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11953868503918561476612) (lf 1144013269854961716) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911047) (lf 1130537662458789992) (lf 16040911047) (lf 16040911047)) (lf 3391797)) (node (node (lf 3154485291) (lf 5235015704) (lf 3154485291) (lf 3154485291)) (node (lf 61028331806791) (lf 1144031961552699456) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203907735787) (lf 1107963581577953294) (lf 140203907735787) (lf 140203907735787)) (lf 3440993))) (node (node (node (lf 1543577607) (lf 5235040286) (lf 1543577607) (lf 1543577607)) (node (lf 93091568025198314593222676) (lf 1135024762163740702) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1549291054346977304) (lf 1130511268005314572) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16577880247) (lf 8560181053094384680996) (lf 16577880247) (lf 16577880247))) (node (node (lf 114358739894408) (lf 131948912074816) (lf 114358739894408) (lf 114358739894408)) (node (lf 1564843) (lf 1144009971319963694) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 138001057775664) (lf 1925349) (lf 1925349)) (node (lf 7584096321) (lf 9076897092324469669996) (lf 7584096321) (lf 7584096321))) (node (node (lf 1351843) (lf 1144046255204073539) (lf 1351843) (lf 1351843)) (node (lf 13356277897) (lf 100062001102902) (lf 13356277897) (lf 13356277897)) (node (lf 109412288176133265261412394) (lf 828737101985349640) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3506497)) (node (node (lf 90673421238059478307651620) (lf 138546787237912) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1513262256791076940) (lf 8855401037858544992332) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 62129856946225) (lf 1062930883168043028) (lf 62129856946225) (lf 62129856946225)) (lf 3309933))) (node (node (node (lf 13355901063) (lf 94568939257900) (lf 13355901063) (lf 13355901063)) (node (lf 9002839869819446395028) (lf 819749696624312364) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056413) (lf 1130512367651176462) (lf 2056413) (lf 2056413)) (node (lf 16577896633) (lf 9076861023945032040484) (lf 16577896633) (lf 16577896633))) (node (node (lf 14295408773) (lf 1080976073842098252) (lf 14295408773) (lf 14295408773)) (node (lf 1548461) (lf 963865984212058158) (lf 1548461) (lf 1548461)) (node (lf 7852597349) (lf 1130534360702631992) (lf 7852597349) (lf 7852597349)) (lf 3260681)) (node (node (lf 3691372583) (lf 963864884028997656) (lf 3691372583) (lf 3691372583)) (node (lf 1044953874766020804) (lf 9371900852629469298742) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 110016824881924623227781164) (lf 738667307924226060) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3391821)) (node (node (lf 26941189349391) (lf 94562295316510) (lf 26941189349391) (lf 26941189349391)) (node (lf 1744981) (lf 1135024762163740750) (lf 1744981) (lf 1744981)) (node (lf 7583965233) (lf 891795194289455126) (lf 7583965233) (lf 7583965233)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 4496818200) (lf 1335431) (lf 1335431)) (node (lf 8781505959233624260750) (lf 100062001020958) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9002984002601856041108) (lf 9298239994716249522262) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329300565) (lf 7674593222366639472676) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1155205) (lf 107214464090164) (lf 1155205) (lf 1155205)) (node (lf 9076626847213796245654) (lf 9298113870836938735660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 1130512368188047382) (lf 1826911) (lf 1826911)) (node (lf 2056427) (lf 1107986671322202160) (lf 2056427) (lf 2056427))) (node (node (lf 117659959222406) (lf 1080980471888609364) (lf 117659959222406) (lf 117659959222406)) (node (lf 565315) (lf 98962489475124) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1130531063778312272) (lf 7047274567) (lf 7047274567)) (lf 3490079)) (node (node (lf 7046750217) (lf 98962489376792) (lf 7046750217) (lf 7046750217)) (node (lf 100344827939107644646129676) (lf 6443089984) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368015970476) (lf 738668407435853838) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3211609))) (node (node (node (lf 9463472261) (lf 138551552344088) (lf 9463472261) (lf 9463472261)) (node (lf 16308936883) (lf 1135019264605519902) (lf 16308936883) (lf 16308936883)) (node (lf 8191327264458147414166) (lf 1130517864806744072) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 7674674287159932289060) (lf 2023543) (lf 2023543))) (node (node (lf 9961593105864873598982) (lf 13086867520) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 499763) (lf 9371756733043346669614) (lf 499763) (lf 499763)) (node (lf 6510288977) (lf 137999849750566) (lf 6510288977) (lf 6510288977)) (node (lf 1148555360443547838) (lf 8707836088069808390212) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1548437) (lf 131954482479200) (lf 1548437) (lf 1548437)) (node (lf 15369609413) (lf 9298122882434240004148) (lf 15369609413) (lf 15369609413)) (node (lf 15503777959) (lf 1130538762238869612) (lf 15503777959) (lf 15503777959)) (lf 3522869)) (node (node (lf 11611234443) (lf 131948912050200) (lf 11611234443) (lf 11611234443)) (node (lf 61028197556239) (lf 1135039055815114816) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735727) (lf 6125057704176870785044) (lf 140203907735727) (lf 140203907735727)) (lf 3539297))) (node (node (node (lf 2617368583) (lf 117653516083230) (lf 2617368583) (lf 2617368583)) (node (lf 134702322573461) (lf 139646433230878) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777879) (lf 1130531059214909452) (lf 1777879) (lf 1777879)) (node (lf 16577781975) (lf 7969930278730879074340) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 138551552344128) (lf 10134659219) (lf 10134659219)) (node (lf 2056363) (lf 8855355985369596788782) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 138003205521456) (lf 1925351) (lf 1925351)) (lf 3187075)) (node (node (lf 1351717) (lf 1144052856904466556) (lf 1351717) (lf 1351717)) (node (lf 15638143175) (lf 7822338321638029361206) (lf 15638143175) (lf 15638143175)) (node (lf 16040943787) (lf 8560117987306438590472) (lf 16040943787) (lf 16040943787)) (lf 3195205)) (node (node (lf 90673421238059478307602444) (lf 1144030862041055256) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16174948557) (lf 1135019264605683788) (lf 16174948557) (lf 16174948557)) (node (lf 7584211025) (lf 8707836061681529323540) (lf 7584211025) (lf 7584211025)) (lf 3309935))) (node (node (node (lf 1677795333) (lf 107213927219244) (lf 1677795333) (lf 1677795333)) (node (lf 65424767508531) (lf 918828887084367916) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728715) (lf 1130534357884059662) (lf 1728715) (lf 1728715)) (node (lf 16443580633) (lf 936839987327270950) (lf 16443580633) (lf 16443580633))) (node (node (lf 1237015) (lf 116561319460942) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 1080959575597514798) (lf 4362592311) (lf 4362592311)) (node (lf 7852564549) (lf 1130512371275055172) (lf 7852564549) (lf 7852564549)) (lf 3244301)) (node (node (lf 100617059360903) (lf 810743593928343576) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044953874766020744) (lf 9371909859828724056118) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 139104127639757) (lf 7674584201973245181964) (lf 139104127639757) (lf 139104127639757)) (lf 3457359)) (node (node (lf 25841409253391) (lf 1135001672419213342) (lf 25841409253391) (lf 25841409253391)) (node (lf 46734814781461) (lf 1135039055815114830) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919587536) (lf 1062931982679670806) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3391869))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 286725) (lf 286725)) (node (lf 91277957943850287122137102) (lf 1080959575597105182) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135043605) (lf 9298122900026426048596) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 7969822184643240591382) (lf 1990771) (lf 1990771))) (node (node (lf 1006739467) (lf 95662008434734) (lf 1006739467) (lf 1006739467)) (node (lf 105015777091751) (lf 1080958476085624876) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321741) (lf 882786895388696596) (lf 6510321741) (lf 6510321741)) (node (lf 135256306679992) (lf 8560118003799113007142) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 47832447000599) (lf 131948912164899) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309023) (lf 9372080992216517935150) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 1130534361507938372) (lf 15638241477) (lf 15638241477)) (lf 3162391)) (node (node (lf 1035927981061849222) (lf 954858784151683096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772262603) (lf 9372026953419035902006) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 9076536751577721241612) (lf 132507057823917) (lf 132507057823917)) (lf 3375445))) (node (node (node (lf 1597587) (lf 13086867480) (lf 1597587) (lf 1597587)) (node (lf 7583703087) (lf 116553870213150) (lf 7583703087) (lf 7583703087)) (node (lf 48934106488855) (lf 1144052852273938528) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662549) (lf 882795691481890852) (lf 16443662549) (lf 16443662549))) (node (node (lf 13758734477) (lf 107214598045750) (lf 13758734477) (lf 13758734477)) (node (lf 3825655861) (lf 1080958476085887020) (lf 3825655861) (lf 3825655861)) (node (lf 6376054863) (lf 1130531059885998102) (lf 6376054863) (lf 6376054863)) (node (lf 1139548161054703836) (lf 1044953867785797680) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 31337759285257) (lf 117658683703382) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 918833286473154612) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 1130531064315183192) (lf 7986798631) (lf 7986798631)) (lf 3457325)) (node (node (lf 7046897701) (lf 100060793061400) (lf 7046897701) (lf 7046897701)) (node (lf 130305886822541) (lf 116554675683392) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574799) (lf 7969732108252646506510) (lf 69826572574799) (lf 69826572574799)) (lf 3391835))) (node (node (node (lf 13221601413) (lf 107214597963806) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 139646433083422) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1130537656016338952) (lf 1777753) (lf 1777753)) (node (lf 13798732086116386390102) (lf 7674728330355460833316) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1171597) (lf 117653516083264) (lf 1171597) (lf 1171597)) (node (lf 1007659) (lf 918829986595995694) (lf 1007659) (lf 1007659)) (node (lf 827427) (lf 1130522264866586662) (lf 827427) (lf 827427)) (node (lf 8523849793) (lf 8781713142954398154832) (lf 8523849793) (lf 8523849793))) (node (node (lf 10551816850382935736334) (lf 139646433230915) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12027664488512300269574) (lf 9298239976024551850036) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145191) (lf 738665108900970504) (lf 16175145191) (lf 16175145191)) (lf 3391803)) (node (node (lf 1417261) (lf 112156629106712) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 1135019264605536332) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144046262788374702) (lf 7969732111551181389844) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3211625))) (node (node (node (lf 10134560903) (lf 131948912074782) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025317) (lf 810742495222071340) (lf 134702591025317) (lf 134702591025317)) (node (lf 1007711) (lf 675618017685717006) (lf 1007711) (lf 1007711)) (node (lf 135805995245751) (lf 9076734923155465437220) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1220629) (lf 954875276826345539) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 1080959575597367342) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 138005219033136) (lf 1925315) (lf 1925315)) (lf 3318163)) (node (node (lf 125906229436549) (lf 117653515780120) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027366537) (lf 9371864823832450269238) (lf 14027366537) (lf 14027366537)) (node (lf 68727060930637) (lf 9003056017858387312648) (lf 68727060930637) (lf 68727060930637)) (lf 3162439)) (node (node (lf 846771849111306380) (lf 131948912312344) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839167571) (lf 963886874261880910) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695729) (lf 7305649325995941199894) (lf 62129722695729) (lf 62129722695729)) (lf 3162487)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13086867491) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131404458746023) (lf 918833285130780702) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974708232082422267924) (lf 1144030862041153620) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577896691) (lf 8707836062781040951318) (lf 16577896691) (lf 16577896691))) (node (node (lf 909820592747806859) (lf 98966985769012) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 100617327796375) (lf 918828888426643500) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369933) (lf 1130531059751780372) (lf 8389369933) (lf 8389369933)) (node (lf 134155989614776) (lf 891813885987192880) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 84023517546408279781031942) (lf 138551552344142) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8523341855) (lf 8855256909476329340980) (lf 8523341855) (lf 8523341855)) (node (lf 15906676901) (lf 1130522267014070342) (lf 15906676901) (lf 15906676901)) (lf 3408153)) (node (node (lf 2617548809) (lf 1135002771930857496) (lf 2617548809) (lf 2617548809)) (node (lf 44535388921925) (lf 963882476215304256) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127590605) (lf 6051198666989325418510) (lf 139104127590605) (lf 139104127590605)) (lf 3490133))) (node (node (node (lf 1409359877) (lf 10939531288) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446957) (lf 138546787123230) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426780905495) (lf 1130484879457419272) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549845) (lf 1044925280483147812) (lf 16980549845) (lf 16980549845))) (node (node (lf 1171471) (lf 1080963977066709046) (lf 1171471) (lf 1171471)) (node (lf 3825655833) (lf 9372026947921477763116) (lf 3825655833) (lf 3825655833)) (node (lf 6375989279) (lf 1130494776941264932) (lf 6375989279) (lf 6375989279)) (node (lf 9335178535360133824700) (lf 1108015258624950320) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10330428896601853558792) (lf 1080981571400237142) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 55531042086981) (lf 98962489589812) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257863) (lf 1130538760896692312) (lf 15638257863) (lf 15638257863)) (lf 3506479)) (node (node (lf 7046832137) (lf 1080963973643681816) (lf 7046832137) (lf 7046832137)) (node (lf 8707854109071898132620) (lf 117654187327552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438094895) (lf 9076536752677232869390) (lf 69826438094895) (lf 69826438094895)) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 13086752798) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 93091568025198314593337364) (lf 1144030862041055262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332377) (lf 1130494775330652172) (lf 53332287332377) (lf 53332287332377)) (node (lf 13798732086115580952630) (lf 9076680879959936892964) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14026907785) (lf 6442999872) (lf 14026907785) (lf 14026907785)) (node (lf 1548459) (lf 95663954591790) (lf 1548459) (lf 1548459)) (node (lf 942115) (lf 1130537658029604902) (lf 942115) (lf 942115)) (node (lf 8389533793) (lf 8781713156148537688168) (lf 8389533793) (lf 8389533793))) (node (node (lf 86441664369572064459407374) (lf 1135039060579942512) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1035945575395639430) (lf 100060793143350) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908965) (lf 6789149491433807593480) (lf 1908965) (lf 1908965)) (lf 3375425)) (node (node (lf 59926672416805) (lf 117653516173336) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192783) (lf 9298113888429124780108) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 828743699055116308) (lf 62129856946281) (lf 62129856946281)) (lf 3391851))) (node (node (node (lf 11208351879) (lf 138551552344094) (lf 11208351879) (lf 11208351879)) (node (lf 6936804533563976614036) (lf 9371756731943835041836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827037) (lf 137998239137806) (lf 1827037) (lf 1827037)) (node (lf 135805189939383) (lf 9076770951952484466724) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12147925139) (lf 112161125564492) (lf 12147925139) (lf 12147925139)) (node (lf 12685058221) (lf 8855392014166615818286) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 1130522266074546232) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567)) (node (node (lf 1026919682161262724) (lf 139646432690200) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638143185) (lf 1144014369366589494) (lf 15638143185) (lf 15638143185)) (node (lf 110016824881924623630630988) (lf 6051207673089068548108) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3293511)) (node (node (lf 1062952877763625100) (lf 1144046255204073496) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 1144030862041055310) (lf 14430134419) (lf 14430134419)) (node (lf 7584161873) (lf 8781388851895389683734) (lf 7584161873) (lf 7584161873)) (lf 3277175)))) (node (node (node (node (lf 1335429) (lf 100066497314840) (lf 1335429) (lf 1335429)) (node (lf 1071952929991475342) (lf 1144013269854748702) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002018649834406084) (lf 1080981565830070358) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056519836713138) (lf 6789149506826970382372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155211) (lf 107214463942708) (lf 1155211) (lf 1155211)) (node (lf 7010591510958326464662) (lf 1135001672419491884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353229) (lf 747680004065943574) (lf 16980353229) (lf 16980353229)) (node (lf 2072827) (lf 1062950674377408560) (lf 2072827) (lf 2072827))) (node (node (lf 117657878806662) (lf 116554675683395) (lf 117657878806662) (lf 117657878806662)) (node (lf 139650796011694) (lf 98961281515572) (lf 139650796011694) (lf 139650796011694)) (node (lf 1892455) (lf 1130537660177088582) (lf 1892455) (lf 1892455)) (lf 3408159)) (node (node (lf 7046832167) (lf 98961281417240) (lf 7046832167) (lf 7046832167)) (node (lf 59928551661581) (lf 1144026463994478656) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 6789077437138304417806) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 131954482479128) (lf 4630618117) (lf 4630618117)) (node (lf 7717953587) (lf 963882476215304222) (lf 7717953587) (lf 7717953587)) (node (lf 135804250415303) (lf 1130504670667014152) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443416757) (lf 1107975676205858852) (lf 16443416757) (lf 16443416757))) (node (node (lf 9961448981879698046982) (lf 5235015715) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362543129) (lf 810743596881182766) (lf 4362543129) (lf 4362543129)) (node (lf 6510338129) (lf 1130517866685792292) (lf 6510338129) (lf 6510338129)) (node (lf 140204310388927) (lf 7674737355146901635140) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10330573028832560971784) (lf 1144031966183538774) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11953940561512599404548) (lf 954862083492184116) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911015) (lf 1130538761970434152) (lf 16040911015) (lf 16040911015)) (lf 3424565)) (node (node (lf 3154468875) (lf 116553870213144) (lf 3154468875) (lf 3154468875)) (node (lf 44535523106831) (lf 131948912312384) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192090799) (lf 9076861011850404134926) (lf 132507192090799) (lf 132507192090799)) (lf 3473761))) (node (node (node (lf 2617319431) (lf 13086867486) (lf 2617319431) (lf 2617319431)) (node (lf 101716973740197) (lf 1144031961552699422) (lf 101716973740197) (lf 101716973740197)) (node (lf 1549291054346960920) (lf 1130512367516958732) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 17114783975) (lf 8707755005684329529380) (lf 17114783975) (lf 17114783975))) (node (node (lf 1204243) (lf 131954482479168) (lf 1204243) (lf 1204243)) (node (lf 2056383) (lf 7822338317239982850094) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 138001863180336) (lf 1990885) (lf 1990885)) (lf 1729451534465237088)) (node (node (lf 1368227) (lf 1144046259834699888) (lf 1368227) (lf 1368227)) (node (lf 14564335815) (lf 1080963973643763766) (lf 14564335815) (lf 14564335815)) (node (lf 16040960235) (lf 936823494652854280) (lf 16040960235) (lf 16040960235)) (lf 3522881)) (node (node (lf 90673421184014633310388236) (lf 139646433083416) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1513271052884099148) (lf 9298122895628379537484) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 7584211049) (lf 7305739396888977145876) (lf 7584211049) (lf 7584211049)) (lf 3162479))) (node (node (node (lf 13356032135) (lf 107213927071788) (lf 13356032135) (lf 13356032135)) (node (lf 9002857884217955877012) (lf 8855256905078282829868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827027) (lf 1130517865209397262) (lf 1827027) (lf 1827027)) (node (lf 16577798361) (lf 9076870031144286797860) (lf 16577798361) (lf 16577798361))) (node (node (lf 14295670933) (lf 1135019269370642508) (lf 14295670933) (lf 14295670933)) (node (lf 16980091053) (lf 8855401021365870575662) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 1130537659237564472) (lf 7047258181) (lf 7047258181)) (lf 3326217)) (node (node (lf 3154436103) (lf 94564442800152) (lf 3154436103) (lf 3154436103)) (node (lf 972891882010476680) (lf 963870382258569270) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 139104396091627) (lf 6789140486433576091660) (lf 139104396091627) (lf 139104396091627)) (lf 3457357)) (node (node (lf 26941189316623) (lf 918828887084204062) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327403610195) (lf 131948912312398) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192107241) (lf 936831191234248726) (lf 132507192107241) (lf 132507192107241)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 13086752792) (lf 1597575) (lf 1597575)) (node (lf 3288719405) (lf 1080963973643681822) (lf 3288719405) (lf 3288719405)) (node (lf 9003002017000365523092) (lf 9372026971011221946454) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 7969741127546529169444) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11610988677) (lf 1080971125033140276) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651826838) (lf 963864884700430380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338135) (lf 936831191234076694) (lf 6510338135) (lf 6510338135)) (node (lf 2072701) (lf 972885277557686320) (lf 2072701) (lf 2072701))) (node (node (lf 13745439023113) (lf 1135023662652096579) (lf 13745439023113) (lf 13745439023113)) (node (lf 581699) (lf 1080962874132135988) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1130533262801600592) (lf 7047274535) (lf 7047274535)) (lf 3522847)) (node (node (lf 3825606693) (lf 1080962874132037656) (lf 3825606693) (lf 3825606693)) (node (lf 130305886871749) (lf 131948912164928) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 6789140487533087719438) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3277145))) (node (node (node (lf 10000343173) (lf 139646432993304) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 1144026463994478622) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 1130522262853320712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260759) (lf 7969822192339821985828) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11745222795) (lf 116559171977280) (lf 11745222795) (lf 11745222795)) (node (lf 499755) (lf 819750793988456494) (lf 499755) (lf 499755)) (node (lf 12986944728738600517712) (lf 1130504672680280102) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555359906676926) (lf 9076861041537218084932) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1810581) (lf 138549404860512) (lf 1810581) (lf 1810581)) (node (lf 13758931077) (lf 9371909858729212428340) (lf 13758931077) (lf 13758931077)) (node (lf 9076870068535266164902) (lf 1130537662861443182) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359031)) (node (node (lf 15772000427) (lf 138546787123224) (lf 15772000427) (lf 15772000427)) (node (lf 61028197523471) (lf 1144046255204073536) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773485231) (lf 738671705970737172) (lf 140203773485231) (lf 140203773485231)) (lf 3162467))) (node (node (node (lf 4764852231) (lf 117660831105054) (lf 4764852231) (lf 4764852231)) (node (lf 103916265447589) (lf 1135039055815114782) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777877) (lf 1130533258238197772) (lf 1777877) (lf 1777877)) (node (lf 16577781943) (lf 8560226089090658467876) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 139648916504640) (lf 12013707411) (lf 12013707411)) (node (lf 1126004373065187498) (lf 9298077843139431333934) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1990887) (lf 138004279394352) (lf 1990887) (lf 1990887)) (lf 3195139)) (node (node (lf 3557138469) (lf 4295213080) (lf 3557138469) (lf 3557138469)) (node (lf 14564253833) (lf 7896125297933001785398) (lf 14564253833) (lf 14564253833)) (node (lf 9224444023324234301610) (lf 9002839845076273135624) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227973)) (node (node (lf 130303739125925) (lf 117654187327512) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712333) (lf 1144026463994642508) (lf 1712333) (lf 1712333)) (node (lf 7584210993) (lf 9076861015148939018260) (lf 7584210993) (lf 7584210993)) (lf 3482023))) (node (node (node (lf 1188963496369373188) (lf 1135001675037114412) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 65424633159703) (lf 94563235004460) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 1130537656418992142) (lf 2056403) (lf 2056403)) (node (lf 16443580601) (lf 972868784883105830) (lf 16443580601) (lf 16443580601))) (node (node (lf 17044108140563) (lf 117653516173379) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362592303) (lf 1135002771931267118) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 1130517868833275972) (lf 7852564517) (lf 7852564517)) (lf 3162383)) (node (node (lf 127005875364007) (lf 819750793317302296) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874766004360) (lf 1080963973644025910) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 139104127639725) (lf 7969732107153134878732) (lf 139104127639725) (lf 139104127639725)) (lf 3539279)) (node (node (lf 91276186993368266130636814) (lf 1144008871808172062) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327135158293) (lf 1144046255204073550) (lf 64327135158293) (lf 64327135158293)) (node (lf 1085498367919587536) (lf 1071939182068629526) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3506559) (lf 90119) (lf 90119)) (node (lf 91277957943849737030778894) (lf 1135002771930857502) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726248130400632900) (lf 9371909876321398472788) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913395) (lf 8560117995003019984918) (lf 7986913395) (lf 7986913395))) (node (node (lf 9597722763) (lf 95663954616366) (lf 9597722763) (lf 9597722763)) (node (lf 101717107859607) (lf 1135001672419377196) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389402717) (lf 1130512368053829652) (lf 8389402717) (lf 8389402717)) (node (lf 135256306548920) (lf 7305793449980110340134) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 30238650327059) (lf 131954482479182) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523341879) (lf 819754092523339828) (lf 8523341879) (lf 8523341879)) (node (lf 15638241445) (lf 1130537660042870852) (lf 15638241445) (lf 15638241445)) (lf 3227927)) (node (node (lf 8486322024707295297670) (lf 963865983540641816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980235) (lf 9372080996614564446262) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091597) (lf 972854491231944716) (lf 139104396091597) (lf 139104396091597)) (lf 3391829))) (node (node (node (lf 7158066364012550996100) (lf 116553870237720) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62126769446959) (lf 117653516058654) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426915254295) (lf 9372081028500401651824) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662517) (lf 891802890870849572) (lf 16443662517) (lf 16443662517))) (node (node (lf 11610988677) (lf 100060793167926) (lf 11610988677) (lf 11610988677)) (node (lf 31339772813337) (lf 1135001672419639340) (lf 31339772813337) (lf 31339772813337)) (node (lf 8523604055) (lf 1130534358420930582) (lf 8523604055) (lf 8523604055)) (node (lf 1139548161054703804) (lf 1062968266563715120) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 48929945329673) (lf 117654187327555) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663171) (lf 8855355988668131672116) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1130533263338471512) (lf 6912794663) (lf 6912794663)) (lf 3359023)) (node (node (lf 7046733833) (lf 954863182198259736) (lf 7046733833) (lf 7046733833)) (node (lf 8707854109071898132676) (lf 1080980466318344256) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574767) (lf 8560027918612425900046) (lf 69826572574767) (lf 69826572574767)) (lf 3440987))) (node (node (node (lf 11074183301) (lf 4295254046) (lf 11074183301) (lf 11074183301)) (node (lf 31339638579237) (lf 116554675683358) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348821) (lf 1130538755527983112) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798732086116386390070) (lf 7969876235535350530084) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1171593) (lf 117660831105088) (lf 1171593) (lf 1171593)) (node (lf 94905178124558540946620442) (lf 95662746632238) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942183) (lf 1130531060959739942) (lf 942183) (lf 942183)) (node (lf 8523751521) (lf 9076861048134287851600) (lf 8523751521) (lf 8523751521))) (node (node (lf 10551960965571011592206) (lf 139651063988320) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12027736546106338197510) (lf 9372026952319524274228) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908967) (lf 6789140484234552836104) (lf 1908967) (lf 1908967)) (lf 3506491)) (node (node (lf 26941055131685) (lf 1080976068271767576) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1144026463994495052) (lf 1712209) (lf 1712209)) (node (lf 1144046262788341934) (lf 8560027921910960783380) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3228009))) (node (node (node (lf 11208302727) (lf 131954482479134) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025301) (lf 7527082324569524437036) (lf 134702591025301) (lf 134702591025301)) (node (lf 680011) (lf 1130485979371716622) (lf 680011) (lf 680011)) (node (lf 140204310323415) (lf 8560262117887677497380) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 46730922074131) (lf 954875284275494988) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094074925) (lf 1135002771931119662) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 1130511270958104632) (lf 1925283) (lf 1925283)) (lf 3326211)) (node (node (lf 810742502000967812) (lf 6442696728) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15638143173) (lf 100062001217590) (lf 15638143173) (lf 15638143173)) (node (lf 68727060930605) (lf 9076861008551869251592) (lf 68727060930605) (lf 68727060930605)) (lf 3211591)) (node (node (lf 1062952877763674276) (lf 138546787385368) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430150867) (lf 116554675683406) (lf 14430150867) (lf 14430150867)) (node (lf 7584194641) (lf 7674584207470803320854) (lf 7584194641) (lf 7584194641)) (lf 3211639)))) (node (node (node (node (lf 1106053) (lf 131954482479139) (lf 1106053) (lf 1106053)) (node (lf 131403384938639) (lf 98962489376798) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726246480931749908) (lf 9298239993616737894484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662547) (lf 8781695096670051434518) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 98960543318068) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 8855355984270085161004) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832804045) (lf 1130533258775068692) (lf 14832804045) (lf 14832804045)) (node (lf 1024123) (lf 936849882931986480) (lf 1024123) (lf 1024123))) (node (node (lf 118209782145171) (lf 139651063988302) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292335) (lf 9297978767246163886132) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 1130531063107223622) (lf 16443547845) (lf 16443547845)) (lf 3424537)) (node (node (lf 7046750245) (lf 1144009971319816216) (lf 7046750245) (lf 7046750245)) (node (lf 59928820162629) (lf 112156629106752) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 6789068429939049660430) (lf 139104127590573) (lf 139104127590573)) (lf 3539285))) (node (node (node (lf 2483101701) (lf 6442999832) (lf 2483101701) (lf 2483101701)) (node (lf 7583834161) (lf 139646432968734) (lf 7583834161) (lf 7583834161)) (node (lf 103367511432038939215151174) (lf 675614719150833672) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549813) (lf 1062939679261065252) (lf 16980549813) (lf 16980549813))) (node (node (lf 25840603750411) (lf 1080971125167358006) (lf 25840603750411) (lf 25840603750411)) (node (lf 4362543157) (lf 9372080991117006307372) (lf 4362543157) (lf 4362543157)) (node (lf 8523603999) (lf 137999715532836) (lf 8523603999) (lf 8523603999)) (node (lf 2089087) (lf 7305793459875714990136) (lf 2089087) (lf 2089087))) (node (node (lf 10330573011789929414664) (lf 1135024764781297750) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 46734412128261) (lf 1080962874132250676) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 1130533264412213352) (lf 15638257831) (lf 15638257831)) (lf 3522863)) (node (node (lf 7046897673) (lf 1135007169977434136) (lf 7046897673) (lf 7046897673)) (node (lf 8707854109071898083468) (lf 1080981565829988416) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110621361578709332567834670) (lf 747675606690611214) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3375457))) (node (node (node (lf 1105927) (lf 112155286855710) (lf 1105927) (lf 1105927)) (node (lf 93091568007182266614972436) (lf 117654187327518) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1549291054346977364) (lf 137998104920076) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 17114783987) (lf 7674737337554715590692) (lf 17114783987) (lf 17114783987))) (node (node (lf 1712269) (lf 13087014976) (lf 1712269) (lf 1712269)) (node (lf 2056381) (lf 1080959575597252654) (lf 2056381) (lf 2056381)) (node (lf 106994141370981130044981282) (lf 1130538757541249062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389533761) (lf 9076861061328427384936) (lf 8389533761) (lf 8389533761))) (node (node (lf 319523) (lf 1144046255204073507) (lf 319523) (lf 319523)) (node (lf 14564253893) (lf 954863182198341686) (lf 14564253893) (lf 14564253893)) (node (lf 1974505) (lf 7674593206973476683784) (lf 1974505) (lf 1974505)) (lf 3408193)) (node (node (lf 59926672416781) (lf 6443089944) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192781) (lf 9371900864724097204300) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211053) (lf 936830091722620948) (lf 7584211053) (lf 7584211053)) (lf 3195245))) (node (node (node (lf 13355835527) (lf 139651063988254) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424759972) (lf 819749694476828716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 1130504671069667342) (lf 1810643) (lf 1810643)) (node (lf 16577896681) (lf 8781695104366632828964) (lf 16577896681) (lf 16577896681))) (node (node (lf 14295408787) (lf 112156629106755) (lf 14295408787) (lf 14295408787)) (node (lf 1548469) (lf 9298113871936450363438) (lf 1548469) (lf 1548469)) (node (lf 1876069) (lf 1130531062167699512) (lf 1876069) (lf 1876069)) (lf 3178761)) (node (node (lf 8412526040113556504708) (lf 94562295316504) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564335753) (lf 8855392018564662329398) (lf 14564335753) (lf 14564335753)) (node (lf 110016382146554406048989228) (lf 6789077436038792790028) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3342663)) (node (node (lf 1433647) (lf 1144052852273938456) (lf 1433647) (lf 1433647)) (node (lf 16309182611) (lf 117654187327566) (lf 16309182611) (lf 16309182611)) (node (lf 7584161841) (lf 747680004737122326) (lf 7584161841) (lf 7584161841)) (lf 3309943)))) (node (node (node (node (lf 1597573) (lf 100060054863896) (lf 1597573) (lf 1597573)) (node (lf 1071961176664260750) (lf 100059853537310) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8117540287063797563540) (lf 1135024762163822678) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 7231871364596804927524) (lf 2007157) (lf 2007157))) (node (node (lf 11610988683) (lf 98966986031156) (lf 11610988683) (lf 11610988683)) (node (lf 9076653869361651925158) (lf 1144008871808450604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810637) (lf 82466593529878) (lf 1810637) (lf 1810637)) (node (lf 2089211) (lf 1071957873766367280) (lf 2089211) (lf 2089211))) (node (node (lf 117659959222418) (lf 116561319559252) (lf 117659959222418) (lf 117659959222418)) (node (lf 4362543153) (lf 954862082686713908) (lf 4362543153) (lf 4362543153)) (node (lf 7449944167) (lf 1130538759688732742) (lf 7449944167) (lf 7449944167)) (lf 3440927)) (node (node (lf 3825524745) (lf 954862082686615576) (lf 3825524745) (lf 3825524745)) (node (lf 100344827939109294114947140) (lf 116553870327872) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167084) (lf 7969669057857863204878) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539287))) (node (node (node (lf 4630683653) (lf 138549404860440) (lf 4630683653) (lf 4630683653)) (node (lf 12282405043) (lf 112156629106718) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 1130511267736879112) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461525) (lf 7231952429390097743908) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9961593097067773902854) (lf 10939383872) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12416639157) (lf 8855247898978539700270) (lf 12416639157) (lf 12416639157)) (node (lf 6510321753) (lf 1130522264732368932) (lf 6510321753) (lf 6510321753)) (node (lf 1148555360443678942) (lf 7969885260326791331908) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 253979) (lf 131952334995552) (lf 253979) (lf 253979)) (node (lf 11953940565910645915652) (lf 963869282746941492) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 1130534364192292972) (lf 16577781959) (lf 16577781959)) (lf 3473717)) (node (node (lf 7181033515) (lf 117653516058648) (lf 7181033515) (lf 7181033515)) (node (lf 61028331806735) (lf 138546787385408) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735783) (lf 675621311187435540) (lf 140203907735783) (lf 140203907735783)) (lf 3490145))) (node (node (node (lf 4764803079) (lf 116553870237726) (lf 4764803079) (lf 4764803079)) (node (lf 101716973740181) (lf 131948912312350) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384981) (lf 1130517865075179532) (lf 14564384981) (lf 14564384981)) (node (lf 17114783959) (lf 8781541981979301953572) (lf 17114783959) (lf 17114783959))) (node (node (lf 1543675923) (lf 138549404860480) (lf 1543675923) (lf 1543675923)) (node (lf 1466539) (lf 7896125293534955274286) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 138001997414448) (lf 1876163) (lf 1876163)) (lf 1729451534465237056)) (node (node (lf 1400995) (lf 1144052854756982908) (lf 1400995) (lf 1400995)) (node (lf 15638077639) (lf 1135007169977516086) (lf 15638077639) (lf 15638077639)) (node (lf 15906726091) (lf 1044909887320358920) (lf 15906726091) (lf 15906726091)) (lf 3547567)) (node (node (lf 90673421238059478307651596) (lf 116554675683352) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1513271053890756686) (lf 9371909871923351961676) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856913489) (lf 7674674278363839266836) (lf 62129856913489) (lf 62129856913489)) (lf 3244399))) (node (node (node (lf 7305658333200028598407) (lf 94568939520044) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857885867424645268) (lf 9297978762848117375020) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827019) (lf 1130531059349127182) (lf 1827019) (lf 1827019)) (node (lf 16577798329) (lf 828753594659766310) (lf 16577798329) (lf 16577798329))) (node (node (lf 117110136283269) (lf 1144026463994478659) (lf 117110136283269) (lf 117110136283269)) (node (lf 2072765) (lf 9298122879135705120814) (lf 2072765) (lf 2072765)) (node (lf 7852630117) (lf 1130538758749208632) (lf 7852630117) (lf 7852630117)) (lf 3178765)) (node (node (lf 6912598055) (lf 1080958476085461016) (lf 6912598055) (lf 6912598055)) (node (lf 1044949476048404616) (lf 8855401025763917086774) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 132507057873101) (lf 7231862344203410636812) (lf 132507057873101) (lf 132507057873101)) (lf 3359055)) (node (node (lf 61026184060967) (lf 94564442800158) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933972369429) (lf 138546787385422) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192107217) (lf 972859988790083606) (lf 132507192107217) (lf 132507192107217)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 112155286855704) (lf 1204363) (lf 1204363)) (node (lf 35737416622125) (lf 1135007169977434142) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834291348) (lf 9372081014206750490710) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13724936101522781798484) (lf 8560036937906308562980) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13758472325) (lf 1144013272338382900) (lf 13758472325) (lf 13758472325)) (node (lf 9076653868811560468630) (lf 8855401020266358947884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338127) (lf 1130517865746268182) (lf 6510338127) (lf 6510338127)) (node (lf 8389566573) (lf 1044949469739221040) (lf 8389566573) (lf 8389566573))) (node (node (lf 48929945346069) (lf 1135023667417153620) (lf 48929945346069) (lf 48929945346069)) (node (lf 614467) (lf 1135006070465888308) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 1130534362313244752) (lf 7986864231) (lf 7986864231)) (lf 3162407)) (node (node (lf 3288637449) (lf 1135006070465789976) (lf 3288637449) (lf 3288637449)) (node (lf 130306155323589) (lf 138546787237952) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007367613317292) (lf 7231862345302922264590) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3293529))) (node (node (node (lf 11074084997) (lf 139651063988248) (lf 11074084997) (lf 11074084997)) (node (lf 16308953267) (lf 6443089950) (lf 16308953267) (lf 16308953267)) (node (lf 9076770979996205891734) (lf 1130531058946473992) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 65428660084791) (lf 8560118002699601379364) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 11745222791) (lf 116553870237760) (lf 11745222791) (lf 11745222791)) (node (lf 516139) (lf 819750796135940142) (lf 516139) (lf 516139)) (node (lf 843877) (lf 1130511269750145062) (lf 843877) (lf 843877)) (node (lf 9408965512754617893054) (lf 9076861042636729712710) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1548429) (lf 138546787385411) (lf 1548429) (lf 1548429)) (node (lf 8412670172895966150788) (lf 1080962874132398132) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 1130538762373087342) (lf 1908841) (lf 1908841)) (lf 3408183)) (node (node (lf 11745452171) (lf 139646432968728) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465414) (lf 1144052852273938496) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773452463) (lf 7231862348601457147924) (lf 140203773452463) (lf 140203773452463)) (lf 3195235))) (node (node (node (lf 4764917767) (lf 10939531294) (lf 4764917767) (lf 4764917767)) (node (lf 103916265447573) (lf 1144046255204073502) (lf 103916265447573) (lf 103916265447573)) (node (lf 778333) (lf 1130534357749841932) (lf 778333) (lf 778333)) (node (lf 16577650871) (lf 8707800041680603316260) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 139646432993344) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 9371864819434403758126) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 138004547862576) (lf 1892547) (lf 1892547)) (lf 3219847)) (node (node (lf 29140078338053) (lf 112155286552600) (lf 29140078338053) (lf 29140078338053)) (node (lf 15637995657) (lf 918834385984782390) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 8560172030501967134728) (lf 1941613) (lf 1941613)) (lf 3260741)) (node (node (lf 103915460010125) (lf 1080981565829988376) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948557) (lf 9298239989218691383372) (lf 16174948557) (lf 16174948557)) (node (lf 62129856716849) (lf 6125057705276382412822) (lf 62129856716849) (lf 62129856716849)) (lf 3195253))) (node (node (node (lf 1122439) (lf 1144008874291871788) (lf 1122439) (lf 1122439)) (node (lf 93694038668630720082395158) (lf 954857684640202796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056395) (lf 1130538755930636302) (lf 2056395) (lf 2056395)) (node (lf 16443449529) (lf 1044926379994775590) (lf 16443449529) (lf 16443449529))) (node (node (lf 17044108140551) (lf 117660831105102) (lf 17044108140551) (lf 17044108140551)) (node (lf 4362592287) (lf 1144009971320225838) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 1130522266879852612) (lf 6778560549) (lf 6778560549)) (lf 3211535)) (node (node (lf 819750800901554310) (lf 95661806960664) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 1135007169977778230) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 8560027917512914272268) (lf 130307900154029) (lf 130307900154029)) (lf 3178833)) (node (node (lf 91277957943850287122169894) (lf 95661806960670) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327403610181) (lf 1144052852273938510) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507124990160) (lf 1098960780235505686) (lf 132507124990160) (lf 132507124990160)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p26975 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35240d680029f1f05547c74fa9884a0d227cdc15505121e427c7c2870f213de67bc87869f0f14e47c34f1184f2061272ec5ef00051fc603a8f008faf035c08f810a8f9f1fdc3e7479f89f6101431046fd8fea1bf23a1c7eb0fad1c2e0e784f9072a3e62292c1bf04210cd64018743058d000e72e8335009e1e7c03a807300d2386c6f38d491e221a0433b867d1cb63994731812104fa149421386070c961fb43f887d90e961bcc38580029e2301a403a8f111a911e7e19a804f1cba393c3cf8f8f00ca019c6f38e1b0a4e1a0433b867d1cb6399473184251eee181c13e825e9f270da47224f8f9cba0cd46a48f8f1a921e7c72780711bce3e4c72d8121084a19dc33e8e65087e398c38485230c0e1db43b2854f0f5a1fd44ef87ef0f32191436384529f271a043cfce3b0f3e019c7d54f238a420ef41a34f119c36065c71d4e5f89c6170a3cfcf931a91193618d81290f3d0cd63268d491cba0d7c19a47df82aa1e4220fc65f05350cd63268d491cba393c19a86810cee19f472d8e651cc6148c2118607083e379c7bd8e1b00c23ddc3b3876d0eca1fdc3d687f50fbe1fbc3cc864506d6391427d83ff0c3e1b0c227441f8a460c7402f829d0eda1eb43f7864b04f209f470d81551e450cd67278fa90a8e0dc41b58e5b1c8a0cd470d8f9b1c75106e20d846f083d0cd618e8155030a09e41498e650a46108c0658d7b006a031c6d1805d1eee1d9c3b687f70f5a1d6c3f786490c96130c19a83951e22397a3cfc401006e11443cd879f0fee1eb43ad87ef066e130c3254fa99c763ea47d5cf9b1c353ea67278de706e2396c2128e3b0246151c2a78155030a3e944ef8e29045e26da7d3c0d70802042c228870b0e961e827d2c65f087d3e8e1a38fa181723e7e7b387689f3b134c2e14f9b832238a27cbc0c71b451c163fa870484bf1db47cb864a84af097c12b82dc9f3315442b74f8d81ae042a7a3c64f09d91c2602b8f768c9b39747cc8f8d1c763e3c33e8e630d02396c73281550a5e061479382791bce1c247278f470242014c32647098242148c3844f998cee3e4a3dfc7f70f7e133a7cbc7ad0fdd1d860aa81848dcb1b943b04f958fea1f92326c0310882193403e4f939f1a38ea7c8c76d0b621eb43ed4f8f9c36064c714470980ae0c7421283490eca1dac3fa87d90dde1c24001c07d0006042a7c6c1a91c513e2e2aa85989f1307dc2d84f87851206127c2c31b00620cda7c1c5550b853e062fa85290b853c4635786b11cc217d47884f7f83820b727a3c3511c8919367a3875a8c93193426386489efb00c42204f7b8a5e3c9a7bcc7fd0f6212f27bbc31d0a46108c1a44f759dfa1d9a7b9c26701f13dbe3b68f6f0a813dc627185c89edf1eb43e54441863613ec1ff8336887f10fc23a84409edb0f9c21e4f6b8c1a143c2764f6988020cda14ec523085a0d2214dc29b05a20a727b3c7eb0e013d96009800f02253d8e007811484ef1f64384427384ee0b2c139479180ea1e427b0cf5f163e0bac5324f5f85ca0b841718a6a823711cc23683110d75045e08d8019022d3d7632c8f248b3f054c02181668b37167c269859a8e4b1f743924f5b8366080a7acc51302dd0a5618782949eaf036c08a4ea381b603e2750cea11d46173474f4749858e1d5c3a447418fe61d021f4c3e90c293d563b38f538fee1f7a0ddc1570376009a7a8c01b09d93d3e2938347863a0d1a3f0c7d90fc13d3611b82dc9e97055429a84ec9e9314d403381829e8f1fdc3784f459e7a1dfa7a1c4071e831ffc3c4c7f30f113cfe18d833486870c741a14f3d8fea1d9279dc31b09ea0cd279cc48f06720ea2335c697096219ac35d4f37826e0c1408081489e6b04dc18480b3029518de2a783db0c0518a631b862909d93cce2198f318dd21c5a360cf3117722ed43608bb69e633cc461186c518413cc636486cf18493cbe4f289e70d9e26e2355c4950d553cb634a86a90d56183428484ec9e57054c01f851104ca05b236fc00d0dbe1b72794c6970c9e1aec23a86148e1f1fcc38746bf86261afa793c155050e0612792c3110d713c8e29781849e4308fc16e4f1f8c6a1a2278ec237052d3c6e02480f88fc7036c08c46bf8d2e1afa3eac7f50fa91b9637287e29e331eb43b04f1781ba0b723cec04704d603e23cac7d90f391c4e3ca87129e2b128c2568a929e133c243894f138dd61c6235ec6970d793c462aa85c09e1f1b345164f0d8a7206120c3c155030d3c2e06d81129e13200c3d74f0781e603bc0134f058372085a781c48f082d0d36192834c9e030c9429d834c8fa31d7437dc7eb0df51dde40187768e771fac3e846ed8dda1cea405c7eb10153bfe34a86aa9dfb1fdc3ad47918a7606123bdc8030f211bae375877a8e471ff4391479590061fe2374c6e90f293bee2288ef98eb61fdc3cd46b98d2e1ae277bc75b0fee1f1277ac5550b2d3bce39a87f30ffd3bc60dc82129ddf134426985c09ddb055c0ac82dc9dd706e40f54ee9815a086a773c24d1dcb1d3c399c7fd0e653b8e193832909013b86119824c9dbf0f9421947bd846e1c7e0dc82ed05b9171e3fa871e8b8b171426d85c68eab1bb43aa472f8dda1cba36dc6db0f7a133a395c7dd0e551c9e40187269dbb036c0134edb87ce10623fdc7fd0ff53b663a68ed790061c4a38dc7b90e35200640188009dab04dc25182ff0291) (q (ReplayFast.packedGroup 6 0x1fda083c4f9010a00d40e780b581261f4479f405b800601fc37f8da306d6390c18d83711ca2389c0fa805b029e032c6bc8085006a0e447b98de50be612ec1ec87810efe3bf436f86fd0b8e3cfc05a84bf020e05e27b9cd79072200d4042831b1eae37042008f7a8dff0d7c1a980cb00d23eec0ca81f500b63dcc7248d7f010a00d41c880b90dfe1bf437c877f012608ac1ea4fbb80d238b47128d730a3a38b43fb8efd0f8a13d42a085d71f4e38c23d4c7a902f136fe77e805d063a36fc6bb80d7010a3eec36f4fcd871e3cea7bacfcd06ba3dd27e6ce5106a6391a7e5c4551f933be41994de78eb63d141e9479b806e100422a879b0f323bf479e8de71f553f1e20083329f8b0c4416e4fbb8fee00cc6df4fb19eee108c7d84fb989e2178c7b74fb787e60cfa7dac4f10bc615027d9c4bb08a53ec63b5879508a53e9e299834c9f2f0c6c04283911ef73dec3ac83329ef71b6406a81149eeb0da47214e21876e0d342998e209ee70edc1a685331cdd0cde05c833706653dae6f28de31ada0ed402e8085072238a671480b89cc738b47128e631ae51fde01a87f69eb319dc71a4f4f89f63eaa7a4c0cb1ad93cd671584271c693c8e6ef8deb032a378271fc1550a6a1d84013823d01c51ee63dc8e3f1c2a06547114f11806a146c3fb8f7506913c3624784171ccb11ec1d44e63806a1fdc28d87bc9cc335b46f58de51bc6146c1da805d006a1ef43fb4e5d884a109c72c4e5b8f061d72727cd6d084a35f2722c7c30a8138ee1db83b51cad02361c3808c801b09dc0064e298dfe3d9c77e87691c373cfc6f3c4bf068d370e3ae878307aa17c46cd47dd8fba38e26d1ce531c3206547134d7b9ae20e4470b48038a360d1a3fec51b0be20d1c7a283d68fef0e4479d47f59ca204a46e047f385562c2a3f6c2a10d091fae01986de8f831f0471547dd9c4e06ac72947d9835638aa04ac095004d1f361da83b31b511f062118e348f731edc71681911c3d1ede0cc81ab1c251eb629a81828f57389c2f88e528f5309e408b470b8ba61c2a3abc3231ed50a7618e829c828b04dc0a2414b826e052a351c68f0d450cc618d833086670c6c199414d826e05320a4c1370291051e09b814682f3053c0bc4349863a0d22359c6910d650d1618e83448e3b1d5c38e478d8f721eda3a5c7b90f191c463dc87108dcf1d2c37346f58e961bd2371c7ad0dc51db63d6876c8eeb1f743ba47358fe61cd22a9c7fd0aa51d163fe87448dc31ff437047738ffa1dca3a3c8030e8d1cf6401873c8f4f1f643f647838fd61e0a37cc7f70df11b663fa86d88aa71f342a944cf8f82133a235c7ab08d51e963d3846a8f471ea423547478f4611aa3a2c7a508d50b1e3a382c68dc31d14163400d8dc2003236cc6d900191b8e371800c8dcf1b9c0064d498a4e01841da8346996b017479147e582a63d623c8c1551e910fa634c83e88eb701847a746ab8d2a1aaa383c4ad1e69185634c86148387055c0e146b78d2e1ada35dc6970d75060e0aa8182830305540c04389864e0e220b7c15302dd05b60a9816c82d3054c0b4416b82a605aa0bfc15502fd0cfe191833e8abb1a6c2ae46a98d2a1aa2353c6950d4d1a9634a86a48487056412143f186520fc20b3c15302cd1ab634a86ac8e0301c4786466b80e23dea106c3110cd507b602e80611b3100f616b82d3052d000e0018e4f041a01740f64003807a000c7dd8f8f1c751b762e585c0866f1bf43ac41ed9f66368a01ec03d1f6907a60f482cd03d9043632f8688807b352401e8e5b1c36352401e8e5b1bce017c1ae8e4e807b35246f3803d00b23e5a01ecd491f76083401e8353021900f67dd8d4902aa019c106853b03061e44142828304f20c947e08e651bce109c0018519196a0d4c722831b09ea3e9c6e1803d0dba368c71480cb027635ec0c282dd010a00d473081bf0bb2009c2a080d5066d1b7610683251a923eec03381551bce000c10780bd1c52398401385d901aa15047d8810a899b17342a0410d8006391427a831b041a05546a48fb50f2209e47888e5b1bce3f0473284270a32032c6bd80c7006a368c042810d01fa397419bc7c50f861fdc3fa86dd0fca0034266864a821b3c4472d8de71a9208340348fb5023e370c0658d7b007a031c6d18085006a000c27a831b02aa14ec0c181ef0f2209e47e08e65084e02d437f87010fee1fac3ad8707066e110408683f31cc603547b94e3b9f6e38ea7c9c08501713da601b8f689e23352470dc35d04191fbe2aa85948f7b3dd41a3420d9f720832322c30f0f79083670d8fb51f8a1db43d687cb0fde08347148d490006393c7e08e651cb6108c28d8d4900ce055400185ef0c8a150473084c30a6a3c44325420d9f8a1db43d687cb0006393c28d8f92830b019c0aa8f490a6a082c10681849f273e4c72e4fc59a923f0473280031c9e146c18e8349053a10846f38fc3850e045a7e0c0671f0d1c863a587209f7f0e1c1d64e5d8a8239747144185830a3ef614182dc9f27352400184f51f253eee70d8fb99c52065400146458baa1ac42a084c30c891afe25886be9f6f06ac7144f0d82aa0a4c7864fb59c7638a40d580029f67031c6a44fb18e0a1f0a7d7c64b098615023b2c7650fea1bbc03e4f8782aa3e1a7d6c7b10f0f1ff43c34f69863613d47b44fa9863a3ea26a4cd491c513eae18d83369a93) (ReplayFast.packedGroup 6 0x370c3fb400180b6003403380cb0a5e060c0f7836b06be0dc40018059076a017419b80b7000235f40428391006a38a2000c0670a5e060c0f780cb076a02dc02e876104f213147278d6d068a1d9c3b4876b1dfa3d9c13b80b90002002c220810b0986360a262c05d076a021401a80b91ed63d9c2128769068902de02e80b71bce3e7c1a244c3824619f46ba433780b2017400183b500b6003403380cb0a5e060c0f7836b06e219ac38083371afa39b404285231f450cde1da84c31eae01741da83371aea35ac09484bb0f350cde02e83b5010a00d405c83371ece10043b48f771b91130e02e8d771c9a02147d08f768527019c7ab405980b6003403380cb0a5e1d8413c818306d60d7c1b8853f000613247218d79010a0e4401a80591b56082c71381071caa17d42aa85c10d5e196472c82931bca397432487e70df20242149c067019635e4659852f03061d8418784c280b30dac1af8e4300ce032c6bc800307220214297818303de0a4c1058e27098a379402c80b90dfa1dfc2f983d4898b019c065835f1af20dac7218cb30a7e132429781830ec20c3c1b88003098719ac1468e3905ba04ec01a83911b821fd420084bb1f950a4e03380cb1af2000c1c880850a5e060c0f78e570526379402c80b90dfa1dfc1ea85df1c4d0a4e0658d79006a0e443808e590a3e389c2ef83d50f021dfc77e87d50f563cfa05bce47084a378a006c05b000600341da805d05263f0406580b71ce235fc2918085068e1da47b380b903de1e4473781f91c5902de001800d076a017428d83471e7a1f0c3b487431ece1d9c149805b01960d047e180b706d239842618e630a82146c06583b50982131427a8d71196236fc725813b0309130e06585c6816f000c1da805d0a360d1c3b487831ece032c7e0834106e6171c1ea838b0dbe010402e851b068e3cf43e1876b0f4e1da43a18f671f82019c2a084c1098613bc6b8833f07e602dc29a87910ec207bc13c80b9010a3614727864a816f01741a3876b0f4e1e543b48f671cea36047358ded084602143258451020202da36fc05d0a360d1c79e87c30ed61e9c3b48f6700ce1f0471a8d730a82021426180b90c9607bc13c817e8b8f17c43818d730f2202140f780b8866f02141c883368527000c006829306d2171c724805d076a1f7436f8deb806a0e44414c3d50f021dfc77e8f3d1c351f76001800d05260da42e385f31c59171e02e83b50b8d1eae2608d708b8f146c1a38f3d0f86171c2f8854109ea06ac71b4293801a017400183b500b6019c3d58e671c5a032c6bf80850fb239bc29a81830ec207bc05c8f670ed20d147bb84251ce20a4c6f547d980ba32d40fc8fa08f93036c78d47ab801a017400183b500b6019c28d83470ed23d9c3d587c90a6a032c0c181ef017202146b981ab1ae91f2600183b500ba146c1a387690f061c0c06a47ab8fb238f2381c5f10bae38c237fc23704d9003602d8003001a11141ae8f75099213d437f8fc1019639646bc85190fee3bf43e287ab0a811bfe006835d0fb9003602d80670006385c7e080cb0f7a32cc7298e510f5635e404286ff1b5614d40c2876104f20a1c6f280591cba003409d8dc08067150432587a70f91003601980d7023e1f5c414882b00191bfe02d80cb1af2021471380030e06395c0fc86ff01a91c0e7e08e590a32019c29a87910ec207bc13c82871bca016472e80b90e061bf43d387c31f5d386611f83e89c2f1ef43ee4de79bc635dc02c8f92838307042764ddf8dfe0f526d5cf011c75368e3e285409b333d141a34d7b9ede0d1a6b8c1f90b61104e209833e8f7b016c0338f008dff145c3bf87830faa1f1c2d884c10a8102262ad8089038513262648e5306e23942264c35d06be399a199cf6903db3bdc2a0405b80b636646cd81ed1b4a0dc419941ed80b6366400184c91b4207b46cd85f3032a369c25d836b1b3e032c6b4803507220f643c0877f1dfa3cf42208f771b5619bc6d644c99b360d7c199c1951b4d02ee0658d6880b7000c02d83b500ba02ec70983331c3a0dc41b48e1f0a360d1c3b387690df23d9c3c186fe8667000c05d8e1300b601741da83331bbe10941a287670ed21be47b3878309920dac37fc0cb0dfd1ea631a84148dff385c6b88d7b010a00d41ea8093044202e2264c05b000602ec70983331bbe109470983b500ba0d143b487831c3e17c406a433380ca032c199836b0dfe387a199cd7100ba0ed470b8d7b006a3d5c6dd84011f2e0ccc26487bc8dff01741da851b0be20d1c3b4878301ab12ec1eb40bb80b601740018d490ede1c8429380d503ea05e41da87691ece02ec37f81090202273237fc05b00ba000c6a4876f0e42149c06a81f5076a1da47b380b9010a1ea47a444bf819635ca06ac05b000603546f084bf06e238ac212836b1c4a35243b587950dfe032c6a487671dfa35cc01a84410fd719f471946ff9bc2388c0918fb2897f016c0018d490ed23d9c02e83b5097e07d405c8195010a1b7e0658d7e897f016c001805d076a12fc71583690b8f032c73144bf80b6000c716834101aa3c8c2228373008210946a48f3d0f861dac3ca8527076a3ed4717850b0976379c227838b1f6d03566a48767029e017418e8065019635cc0428f57022a36f406a87ea80b7000c02d8e131c320d7c03483531c42387c0658e170be235ec6b883d51cb6))) (q (q (ReplayFast.packedGroup 6 0x12641254ded89c618e26f3c3130433195c25886ba842b086416982149bcb161c1d34de38b7637226eec03d0425372618986bc840702cc2d682029b871dd438c4dc18a7206026dfc3ed01c536d6036817e9b5b06cc05982029b5714340b54da981661f3610187cd0785184e14380711e15090e30982429b4f1cb41014da580e205fa0b4c50d02d1368632c86ba9b3f1b8439f827e8e5b1c6c3964d9d82e607f26c8c5110a1a1ab2234c24d0e621ce419a874b08d2102a6c6c56b091a1a8a125c2f71dfd075e391873303ad071e16181c70495362e2dd8f5c9b0b0e041cc41d783ae0b0c1264d838c5e1aa26c0c5091f1535fe0b8863b05350a560bd82949af316142bc84ec812f027404b80269aef08dc1384d7588ee0eb26b8c32b07511bb6376878e9adb0e041cb4d6b8e821c5a6b4c5350301359e2dd8313042601b410b4d498f7e1d9a69dc18d1cfd32ce0bd80bf042132c63c786ed04a531a625680b3029920a6286816c900b0e041e147fd80da009a3fac5891dfd1f9e2c587dd814a07aa3eccf13078510ae05984ad0d2216b41e187790efa1bac3a2871d100a053421586b28faf3bcc12642518f12101a0e4c1c904a11f4629781808f9b1cbc3be47c18a2205a23dec04702cd1eae283816884370c3c7de821a8f4704a420080371df63eaa378c5070dbf00fc0b5451f80d63b72261c0df004d090e06e8242830b1b7c16e404f880a3d3a01cc6eb0f4500a6014804f00b200e4745405980da016201cc039030a359a228c4dd1cbd016e021816a80533ab40148e8b0072064c6b340298072359c6da805109863b3c02d8eb3005219ac33e8e111da61eac6ee811d0d0201f476586f10de6100c77e879508a21104212851e8f57130c767805b1d663ab401c8d670f561936023864c8f57067c73946118c22090a28fc51f1d791e6e0388f268f23011c288826b02d91dfe4e883c913c91d96289804b067d1bf602180d28dbf156c0e143f181be0fc2085c0db04c603e2017c10b08420d32014c0391ace00a4017802d1ce63774326c5070b8f098c0b6451f86a23afa141c3850ab902e611b8298809f3b4401c8d67009e02e46c58043050502e62618ecf0052003c01c8d671d5a064c0d4819f1d163acc739852f0cd6012c02387611c223af46ee827900a6047406b807d0de21bbc77e8705021602e476383571d7e10943408eca817300e46b383ab1d7e0d5c763835b072202e476544c38072130c6b344c58a76060a261c1ad1d590eae290805700560ecc3b28346809f00e46b3804f050739cc0cf8eac809f00e46b3805b1d66013c745818583263ab202dc0391ace06a4756404f9da23ab401c8d671a7606b47678507075619ac0b6804f00ea01b470882631d7e36d46ee802d023a1d9465a40398196130c01c83691b16016c7088ebd006a0e4401c8ead06ba0dc475f8ecf00be17c40ca88291d160ecc1da80671da201646da405b9b16061475980391d5a01941b48ebd06ba0dbc1b88ebf1d8e3b3c1c887f70be21d743c1819507aa3a2c1d983b5050e3b4402d8db4830b3ab40c281ab1d9d077e3c487a4830f14440b6418586e200e206ac237061e0a6201ccd3b007239cc01f84c500d2171c0c38e8b0fbe035429d81830c8a05ac2888689098a03540c38e8b056e1f7a06ac1871d163ab42e38ecf098a0d6476383531d7a01a401c8e73007e34ec0b381c5050617f402c8db503563acc0c281df01aa362a141c5c7007239cc01f816d0a22061c74582830d11061e2e381871d9d0a0e2628069007239cc01f816d09a20d341a98ebd1d96144476983ff06b2059c28f8ead0b8e3b3c76385f11a763e3c3ef818305060a140dc82dd03be362c1c88bcb07ce10542f9c46d0879171e1af84c48a3f029405d44ff8c6a0fa2264c50702d513162618ebf098a01fc01c8e73007e3ab469d83c706e60eac2838e8b02da13240c88eb28993131475e80391ce63b2c79582631da6377427d8037075e1d6479e8d49018e36d2262c0391ce600fc7568d3b0a260dac1b2816d02d63b3c76382ed018e36d41da80cb1b1606ac0ca80851d663a2c3ec81851da102d61da87fc80733ab401c836b03423b3a01ccebd007213fc75680c701a2032c6da8ec71b16072c1c880850169130e0688ec6875f10047d543ab8a5e141c3b0818302da19140b543378a2605b2149c2d303d509de289816a841f00fc0b34187832a3ab206ac035010a0e443fb87d1012502ee1d58471075d02e601b8fc6816f162c2fe405b841e14d40c34059841e1eb2006c05f1f51002e31184ec8003000402d80030f7a36840058d9100be00346d2842500b23f046d6829d0ed21dac3c18277016e36a43e68d9b0bbe035205bcc6900ce14d40c2876104f21f5c09d8d8c80b300043de8da1001636440068da5084a000c6ce81231b3a366c0d58da70a9e277c2f98d9a801b000c02d80010f7a36840058d9100be0dc41b48da71b3e00346ce8fc11b5a10b478880ba801b00041b88da70356366a005c0010f7a368402d806700061c046d6852300163694211800d0a5e0dac33587611b3e367413c864d05263632006c00100b61c046d687bd1b42000c0058da50846019c6d38d9b0be200343e6860117e100366d38535001a1d82005c06706e20da46d38d9f00161f3429a87611b36003614381ab1b39002e0658d690722) (ReplayFast.packedGroup 6 0x52283dc7350e2d0a961528b0b055e2d4a152c2a505522c6a83cc63109d941de0f581e7030f010c0c3507586520c8c20a507385c6074a7c6c5bd1f1941c629a85c080b704e402d4fe59fca1a9a837c4af061a0522765c30d1d95406e80d8b53055a26e2836cc450d3e3102835c34b06f502660df808d81320232834c2fb06313c0e0828101149d165e19c8f0282cb14242cb40f181e20594139506791961b144a14947919e1b144a3506582ae05541094eef9dde05aa831c6410d65418611b86330c4e3dd27bfc69b1efd115e1f38457091e0ce420a505f8a6a1d826c1c2f11b0538de24b82ef1c6d417636289e8a0b71c5c387813091db23b44788026a0a73b8c24b88f084db18d4249905280b7416402d826c9b430c446d0505984da14441385057954e1b14554505583664102819c4a9089240ca829c0f51db5414624685650d45413e38d82c69fcb09bc2868fe4a09b1c5c387812ca097201c3594fcf9f9e0b72824c50d1de93b6e22c8edaa08f196414c5045894a1ddc3bd83c308ce10ca821c079025d41062d48da6a07f069473f503d8b6e1ae281dc47d08e6105a81cc3e51e6712a47994d3ba07238b469d8d56a07340e40cd81a71c251f1e39d87c6a07335140c78d4aa06f137c27285c0a06b06a40d681931d093f9e1f586510c4e3f9a819c3e51e6537fe6ff869f1bf540c68178c35035630fa817cc3319a606bc66e502d80ca044a815ccd31976065c619502985ae079212cc25905b9409e11b8659052d40963c3870ca047111409a4f6b8b0a3daa810c2b510613b7e2248edea03f04041404f9789263e5a80ec4af1e6d391636d8e44a0370ad415489aaa017402c5bf457385e240322b8c5890ff913062b984c10ae140663588e96a02f196408d86a8a02b18bc70b50138b1607a2808c5890495403e3838bf8a01b161c355500b82e62bf2804c1591fb5401e0dc83130b763bec7e885391de140160be8ef09aeb11b46ba50038d3606f416e416385da058c319826ea003159c0d981d29fab02ac7ea423984721c7a71bc0f11c6d3ffe6d88db51ced3ff61ed80b69ff7181c3724ff980e2060a7fbc0ed01e2009a7ecc311046e153c7ef8f5d0cb23f6410685b30b6e0a5c14c8ecf1e96009408a4ff5895a3cda7cfc48f1f3d3fce19c80ba9fe315540f34fef8e9a3b5c3838bf49f3b13447ce4fed85ae0b340e04feb93ba04244b34fe993562dd40818a1a9fcf08ec30a46e58dca013a7f2c26f04e2011c0b54fe390ee21ec2764fe18e221d4a49bc937127613b27eecfd71fba13b27efc23b0c4e3ca27eec6cf126d1afe32b86be9fb708e40134fd98c661a127ebc6cf1275369e38383091b4d3f5624b81428cd316ec30046638cd2198a7e9cfa1001e01041a6837a9fa3084c7e382169f9f0e141c381c283833bb40e082dc9f970bfc17d8a1a9f770bf47dd4fc780da1d827ddc2fb157d3ede191832506e53ece08481449f5f058c0f44fa99db20c627d1c045067d3e861be837300d20d320bfc06702fd3e7e19c83a684ab095416e4f9781ea050a7c9c2ed092e02ac0a1826303d13e362df84ec8cc7198c2764f8b85fe052a3eec2f30fb93c8e38e8f229f03042425481489ef709dc0b5803f06f93dd62768f7302fa0a5a30cc6190f7d3dce329865d09d93dae17681630372079a2dac5b50b7213b20e3c2e7038d398e31a8e629ea3124c7a84f27893a3c9a266c5170999392602b83469bd70ba46f54693879239220a3c4a9028d0ebe01b83ae8aa71a4c2a947b7834a1eda3fec2f10ff9013e01b804e9b1b01947ab461185d6363214ec50702d9017e02f829c8b630ef42e9852103f215442d8425b84b61842209c50f082509de02582769c2f126470b47e580961f927b4c0f30285398e11b80f51cc53d9e329865d0aed3d4607a8f4f8c6a10627a4c2ed0142191423981429dab040476a4f4798b21202799cf3302913d06254810302913c9e2238ede9e470e04244846a8ffb18bc35340878426085c04387fc9e03164c3554efb862616ec35c4ef7895a1aec35b82f90b421f640a543a38caa3d1a1cec39d07461202779c5091cb116be2a885ae8c23037430844138092104a266c4f109993b7622d868a9da70e7c2ca4ed1862e2352767c01d1ea11e7e15b811683c7010c0f146e58dca1e7a0f1c50d03c605aa570c40515c13b2e257814a9d8f396c79f4ebf8a823bdc3fb4ebd8a9e1802262c07509893ace3a783189d5b3e1c21e4e8b8cfe1aa273ac39f03d5386e32b843881270e440494deb81d6386a377c5551f01035e1da805d1bd5024e01a83d51bd61e0400386f9012500be02980d7023a01f43778705005d39ce31186149ce3188c3544e6f87ba166a731c2b704e1398629485c09cbf0f742ca44e389c6167272ec057069139662aa8f4a82c305840f24e578c5a1aa272ac0850125041e1ca81069ca7014c08e8f8c9ca30e5479f47d38a5e060a385c70b0fa63c6479f41478206051a727c0f5057115de2bb858309d9393628585090829392e17b84991c2e3bfc3118e4681ef03dc31a841a9c9312146c24e478b0215d42764e4386fa0dd4296834c9c77151471cc34b06e538de054814283b711ec23b843c83ab076c15e81d49c5312842518a2e9c43124c3168e169c3f072c1294e1b891618743518f411c21385e17b86a89c230f94224840a8497)) (q (ReplayFast.packedGroup 6 0x1a6434d850709da00847678473002e0a7407b86970b82015c34a83af088230b44918521063a1a543f085a50b460d1c48688fb101a1d9c30d8618985b1a546828d3707fe239c48d8565123d11062208d3f0cde34f2220c1530d321a6c28384ed0d2a1a5c220866f1a72173c491c94d12aa1b0c49b4441805235046848791192610042e7891a875f0d0423c869708fa18ec2118439075e24b449a85a511fd0ebe6828d291a6e34fc01884f90e121d9c77e8441075e34f43c88c908fc31a5434b88f912b6248c2b28d031a4e10041ff8c8f0f2234e21cacd0900520e5463146758a0e19d43d1c3dd0bf119d63af867518811d7e37880cd85b60b3c0664675986e13e43d18c45186e141c34d869908e61a5423e81530ebe311c295867509da105461e906d07fe247a3afcc45186e181c3af8c2d0c9a1f8261ac54709d91f8631d836d0d0d1d7e622804f080a1d7c3f0906d0c3d1e8e61b87910cf630b461e867d0cde30d462384230f4517e634d86950bf216521d3c47f08e60ea40f183a6a2530d8468d40cd819a07aa893c2db059e059c0b6850d03d5449684981530a263e8c891ccc703263372890cfa3197515be2a885cd0add447e61881951865424e0a98507212544760188fcc9f471a6c34c83251f4515b63e786190ad915862b080050f7d446e2f885d719c1042e023810a9da71a6c34a85cb0be2179461d8ed31881446627a8f84a22f33943038ce2a1271a6c34c8325212544560638c72a227330c0308d0aa2231a6c34c81530646144c276510f89ee0ffc1c78330a21b172c2e24ec789ea13cc6834d7d871e13e476383d8839b07346be510b8846148c3254e65891e399420e510985fe0b84119831903f61d32825c4af06161c1c2d6871b209541560599054a007040479b82a720b5061e13281868e3f0bb438f90030b85441e05180ba8e170e5401a870aa20b08a418c51038d962d1a880c15d0566388a23dc47b08e2105287fc06703053de6241849d1ef2384283ac3130d7141960ae8002a08302cc3ec502781664102036c06d0fa53f6615b90269f670adc7ec40b580ba02d22c7c2f50b1d398e1828fb287df0bbc731424184820fba017c02d005d021e832808683af0b9c0eb442b861a10aa804c06b1ead1ea61778ff7201209d2261c65f087103de31a907501ee1ea4261841a9aab35540c68e7aa1fb1284251849d14a943ee287833ea1f30bfc7a04fa38a7613b21d2c3a51f4543de3808438a06318d420e4d4f8312067c6a741e782a6079a12acd3b04aa3374619902f833632ea6a5cd4b205d3e5e1778f9689ff08ec27f443b822610ea6a5d031035206b467744e389c6352a0f3c15703cd43d62428483171543ce286859c8a07140c283826ea1e3121c2418ba8a06b40d44da844b174540d62268447136d301681a89d90896301281ac44d088e27826a8c44d1755138e81a84e3032a06ac6a644e3a06a35440c88d5a89ab135427150ef892e0e9a876c50d0dbd3936726859ca1bf0c245624fa38a163e8a6c3d0df1b0d0976784814884ab097412a4fc58d2e08dc7e24d4ba1da39dc73f81af1a9543b68768d570332354a876c19b032e3a4a875c487090a28ea874c2e305ca21f2873c487090a2e4a872ced71e6d3f6e7768fdb05b9438e18483051579361e4ff821d13e507466c381d11c554386243848509062f3286fc223045227c2217c49d085d07ee184813703f541e63129078a12312448484d7f895e3b5c400872702921acc0ff80fb1afd437618082ff14b5436e7c08b368c5308743144d819c2e360412550d98a12166286bc72303a518a60d981fe8b3f09dc0b4859f01750cd624886290d5107ee76b873d066a05140fd827ea1ab08cc85a4fe98a0214243424f039e063fa285cc30521713fae2808ef49e073c0c7f54185803e08f40c250a1a1422d0220bc493082d006e0ac80230036045414f458f8b1e18ac35350d3966a266c2248b36a1a308cc6b5c3051ad53aae2f0869f1d55433e1f287449fab142431c4f6985e63f52053c49305e6029c7b450cd82861e440f25063860e418a865c307095e0404826d04d02914326170824ca18f03ac80050c5808e07923ebc7d7216542f632890bca17f42fc5d250c38ca20fac21c50c18ca2196c6bc50bf81d6093285ec65b0aed07c60f8827ea17703ac70850b98e2e1d0480f50b7860a0c345c050b583660b9c37047dd8b161f7280fc233054e407a859c2e90d453dc626e8f708e231c4412650018e2a1ccc126424783660bac34787230dc2091c8004e7185ea39c2858c2a31f5142be17a82dca15b07942aa90ab8a1a165284ec657213942a61538280a14f03941244297847e0a5a852c6c514b10fbe1f78614a0c7129c83150a38abe185c35150a185462dfa780c2f51e01427e32f868aa0cf419c49e4e578922395a84ec4591ed9426e17d8301170142660818130a12f1b245ee458d892a163284ac4a9183116362c686ab8c561a92005c4950d561aa42bd858d0015424e29684eca12318b4352508f967e42363648b428e231c4439c502380f2408a845c2ff0631422611e82dca10f08fc15fc62507d108162af86028403081415f8200a10b141c0f44ff387b63fca841c59708f63ce2840c6310c4a3e3283fc6310d193e061828f80a0fb2df419bc6c91701012e02583369ad7042425482811ad6) (ReplayFast.packedGroup 6 0x1f46798ccb0c9a19ac648811d194d186e698851b1f6916c6031838f0abe130401b80cd074e17f42e5869b05b61a6416781530a0e1bc43f083b50b6231ea260c037019a018c1d3869b0d32054c0498d37071e1304698850719c217ac4798c348983018c01b80cd074e024c69b838f068214fc2f18bc3076a0ddc63d803f098213440b582db059e16c606181ea898314fc0668341074e0ddc23c847d19c206ac0ca8cf319961e6c7e08443194e34fc2168bd2806f033403183a707661f6c01b8673012634bc2eb8bc3019a0e9c03183410fb60ecc01b8673012634bc2eb83770722317426084d105b60b542d880670306030c10b44c180c60e4406683a701263174239847d19be06ac6788441030e10742608d39080a2fa2049c69b0d2a42aa01bc0cd074e018c1a087db07661a6c34c84730d2a11f40a985cb101a078c286859d038a024c01b8d7911c60ddc1c88c4f035631442208f2b083a1304630840511f500de03183b303c603341d3869b0d2a14342ce81c50126137c01b8391189e06ac0d6819518a230a462684411e5600fc29c84c118c205b463183d5848a3fea01bc0630766078c06683a70d361a54286859d038a024c27a80371e7e3bf41ea40938126316a01bc50d03c600dc01a8c4b0c36313c22081ab18a10f561d9878107a9203606683a700c617ec3edc3b30d361a640a985070fb613b4471838f0a9e1a6c34a8595120e177c66f47db8a0e0ecc34d86950a5e150c2ca86730b630b6c16a82130b6119ce1c785d1178516c66648cdf0bbe07dc5724063819a0e9c34d869500c63404283867300c634040668cfd0d361a5c2d885cb0ba2398468245b1819a33f44918d050766248c6828521019a16c40318d010a0e33f41d3869b0d32054c3f0880d07261f6c629876d068e015c40749238b62157c0318d010a0e1a6c16d8699059e054c29484ed002e05ac0f58059197e33540c9880f818630da406c0631a02141c0a98cd5101a1454294852f1a0a32fc2a88f88901b1a6c34c84ed0a9e241a3f0cbc311c6151427645b180c6340428380cd19fa054c63883b50fc21da42d88cd48fc3017434d8697068e32d428a8d050e87153c2e045b1876a1a6c34c86950d2e1e0c3a183d70b62341429484ed0fab2434361890e80c7033467e851b00c631c433a876d0f9633540d581ad0be2339c61b8f2b1d8e1502031c7d50a36033467e8cd5035606b40ca85f119ce30dc65f80631e563e1c7638d090a821f0c79e834300be10847e18c988fab033467e83b3076a341463880590f7b32fc0ca8cd48ceb01741da88028ce718f4681466f819a180a31ec54f0b29186e34d86990d2a054c0f1850d18b613b42a285948c3313d427d8d328bf3032c0f545cf806a39422d1c0cb18b913061c78391191e078c62540f78a9e3eda066c0cd088a03dc1a0839581a20de21b7c265207618e20f6cc41035a337a085c423199d033607b80cd021607b430b868c83db0dbc06680f71a95042e0f680f70216349469986711a69042e066810b0b4633b2085c0cd021603340f683950ce233da1cac1af06de19c4623410b99ea06ac67140cd83da033433f810b0cf23502085c0cd0cfe07b407b85cf1a6a342428d8ec701a2311c26085410f8a3bf40278f8519260fcc0858394898317bc672439581ee34d428d8cab01a2311c684867f08e61a5434b847d072a324c20e8405023a276c4ec86c313ad0e5633f8ec70882098c3de850d038a00a42f080290d3e15043e287cf098204e41ca45cf8cf203360f680f706823494696851b0ce634ac67f8d2509ea0334645804f1dfa1f142a085ef19b5033622082630f7a1434066837883db0f840f6456189ea181c2a087c51dfa3d4c88c8fab0662187c2b08c408b8f3dbc02f45a38356336a0f6c1ed01ee168c6928d3119ba03dc34d86970b8e41c466345c781ee171a2e6c69f1a65171e0c9836f187d168e0f685a31a520dbc62181ad19c116be63c8d0300ba13d46bd45a38d361a5c2e085350b4606540cd8c3306de336a2d1ccc506de30c40d68cba83db07b42ea86950d2e1ac46138c230da22ef2220c0470b8d0ebe795868a83db03dc0f684d11a4a1a6c34a83af1a66110472f8d2e88831ac42e78440875f1ac433f8cef0d2e33742ee8317177907b607b81ed075e168c33f85cc8b47054c34c869b09da005c0b680f70b4616bc2e6c36f1a9516be34b824504c616bc2ec8c8319aa3fec67145af8d6225522d1c01702da091431d8d011a66181c3728c8d04c61a121d7c50d075e173c07b85d51a5d0ebe07b850d09de148c1d78d2f0a821f0c79e8cb5019231e21d7c51109de07b407b83af1a661ac4220c6950d2e1a7c61343af8aa2148c18e86970a821f0c79e87d500be32d41d786db0c0e32a463e806b088218f42d7836f03de31140c1819b1999110672e836f18890ebe358894e83db148c31d80f706820c7423c847d1a4a33fc21c84f503da14342888d271a5617342a886070a821f143e187bf1e7a053c02f8cc50d121e6c65041ed89ea1a6c23f869908f211cc34a869708fa054c27683af1a4e078c2ca8f4719b60e2c01a85d903da3cfa1d7c5cd0aa2203c4aa892d0c7a391207bc69b0d321a5c0a985070cea0db41f083dd0bf2151c27685c101ee349c69483af1a5a1ac42e78954875f1a543378d2b0b9e1a7c4a640f782a6)))) (q (q (ReplayFast.packedGroup 6 0x13b428881ed199a0d74662841507fe180c5e541ed8a3a065467181ed06ba336a0f6d10f1dfa0d52066cccb032a3382002c04f064a00dc34d869902a630fc6218c3709e2178c299831b071e13b42888c45019a3ed43e287c31dfa3e547e6910f0662001461e856d0996447c29987df00ea09e41a68421086a192c62340cd987e147428c8c31188e01d47c38d4a809f013c6198037009e30dc1c7831b187e145c27885d10b42157c19283c7074e0b6c16a869505b211f40f6870b0bfa2b6c6148bdf03f2084c0218d4b00de3e3c7c3808706de038c6238c4504c6158430e8b26809f00dc2e885a10abe0f1c1d3804f09e203342fe8393071e1c2c1ae81f901860d6462c85110ade31820fcc5a105b60b5410b84c515b607e426043938ba2168416d82d50726030c10b84c5032a32fa1c9c55f05b60b3c0f58c530726073c54740cd806e0f1c1d384cd0a2203322b7c5af221d03362e885a10abe0f1c239847d19aa17f4671838f06ba033466d44cd807e00dc2e885a10abe0f1c1d382d50d2e054c7d1816b19aa17f4778838f17c22b6c2d68bc286b300fc0b581c509e200dc1ac8c53072613343e3856e86b300fc0b581c50a2e13c401b838f0ade1f3c1aac7c51f69013e01b85d10abe34041c78cdd1a02168401b83c7074e11cc23e85fd06ba349402785111a66033620a83ff1795013e01b83c7074e168416a81531f463dec6638ef103ee2b6a01bc009019a00dc2af8359009e0d540688c3e86ab424c3af8c38809f0d64066803700121a6c34c84730d2a11f40a9835519f6343c18d84f90a0e173c326836f190e107468a804f080a1d640a785b109d9053e28a85290a5614bc6898d1719821544303814f0db5173e0048ce9001206a466b4355819a0d648498cdd00f2352c0c98355198d0f560d68cd486b303341ac853f07aa03446a543d58b9e0344619835507a9173e00480d118710d6600484c7019a0d641aa85cd835a40ba1acc07906b10dbe34c86950a221e441b745af9dfa1f14266435588f211f429d87df00ea3e3c144834d06aa10f21acc53f1a9507b60f781f7098a30c201bc00903da33ec688850d19ae0d6468785af187200fc0b682450b9a344c2ec81ab19d23cac1318d15006e321a2e6c5af187243b40e281e318aa00d41ac8d0f19ae17dc049838b1e761d7437d8e5518e601642e3c195198116be1ac8d0f098f06b466b43598a1a1e8a0f6c153212607b4697850d1f463374663819306b230fa0f6c153098e3e8c286835903d9131e1ea8cbb0336034461943d5832a06b40688c30819b00240a98d0b2126346c0668d1d0a1a3e8c1deccd9032a330a066c0091a16424c68d85c70012342c8498d1b019a348467e84f5077a330c3ef8f8f04f20a2464f8d230c0e146466c85e50a821f0c7ca864b084e34641ae81ad18750ef60048d0b2126346c0ca8cd8819b002468590931a361a6434a81530a221e447d180cd06df19fc1b740cd9986066467540638d361a54879403789ea013c3728efd098e368a004c0cd00c600dc1de8d1b0b5e34841ea80088b8f33ac0d58cd887ab078c2868cd9035a06ac0ca8c3b19d6330c01f8fc10882449c69183d51911002601b80cd1a3a0ef468d85c71a3e154403185af1a4213d428d831d19b206b40d58195187633ac6618fc11a46181c26687c50f863bf43df8f3d009e00241a4805f196a32242108c9f201231d22e3c037019a347403183bd1a3613d428d8cd9035a06ac0ca85e5187633ac6618fc10a6a348c3cd85c7193d16be2d78cd88b8306bc61d45af835a06ac61d8f2b19d50ef606683a70a0e0ef434d86950c790ef6283803700c603341a0869b05b61a6416a847308fa054c68e85af1a3e14842a885c109da14ac2978d231986444c2e68c5719b2084c0fb8193032230ec67580c31e56193463a8d21191210741de8ae08b9b053c27c831d0b9e1d6479e86db1eee181c68c867b1a41170601b80cd1a3a16bc68f8cd90ba6005c26482db059e07ac2e085ff1da233aa2d7c54f0b5d170601b8063019a11cc34a847d0c9a061c644841d1a4210142d8c69f123d16be34d85290d2e170201bc69b0d2e00dc2d785290e8516be03185b1071e0e442d78d2f03c6316a2d7c03700c616c41c8869b0d321a5434b86750b5e078c2868c4f0c3631247a580b5076a1f522d7c03700c616c41c886750a360e3c2e685cb0ec60ed42d745cd819a0e9c0498d2f0cea18622d8c037019a0e9c1a086950b62024c3378d2f0c32337402c85eb198e2f7c0c8837719de3cac2e6466f819a0e9c2d88093006e0d0416d82cf0d2e186433a808f03d60ddc01f8eee8c331a6c16d82d50d2e17042e28535042116c601b80630b9616c433781e318b6186433a8c488ec7146c63c84c118da14d40d681ab185631bc7e0879b18fe319c7dc805e8ceb016430d8675197606b40618c308ceb066c0ca80c31865186e62781951899186627a851b1ede19d22d8c0cd0c06018c2e580d7006a00dc286861b19ba16c463b8059198d16c603180cd074e11cc34a869708fa064c0c88c3f19de3cac22086191a6610746468f3f080a1d745e78bcd0f061b0c1ec44c198ee31b40ca8c6a806f018c01b84c10b9616c469b81e318be153c698861b8a3613d475f45b1806e018c27c838f0b62310c02b80311e7e1d8c77e86f50f8a186c67081a90326) (q (ReplayFast.packedGroup 6 0x332085c195035632f2083cc83032a3202066cce3032a3332031c0cd1a72338c2c58062819b13cc06685f100c615042c587c31a2233240148f3d00c23dda066ccd71976339403080938c0e3ddc7aa862080c717c4601819502163302027c03700120014888851304ee0c8c239847d009e0dac1b48d2f1a4a018c79584411a66106464687650806162c04980cd018e1862066ccc719ba0b6c16a82131a62177c0fb8aec81273494687869b0d3211e423e8f4b0a7234c469a84390766108c5f24063806e00141b58cdd06d234940278d0f078e4444025851304ee0c8c34d869908f211f46778191198e3d2c29c8d311a6a10e42ef83b308462fc405b8f1f0ec9013e1a98004806f001401b804f00c6449400291111a1e14bc66b81931981018e0278037098e054c00285131f4614fc083804f800a00dc28981531872424c0664037809e0f1c34d800506461a6428980371e96444429c852f0d2e180403181ad1a6234d42ef814e80c70f1c300869719ba3384672911b029d013e1e3869b000a0c8c34c8513006e3d2c88885390a5e30fc6218c4722360ecc3008697021900de00291110a26018c01b8c331da6177c61f8529188500de03180370be2177c0498005009e444201bc063000a44440258187006e33720c3c5290bb63382031c009000a444403181870352337c66e81e30a52313c67083ab20561934641812706ce336a0d4c0052222018c0c381a9009f14a402741a9801200140c98cc71992332c0f181a9189a32f41d5864d1902049c1b38cc4830f0b6c16a8c33186230fc294821318860ecc0fb854515c9041e01b804a80c714fc002804b006e447a004c0050a26054c0048063020e03340c38c38819b30cc61f8fa30199061e0048063020e30fc61980cd00c600240838c3f0bc600142af83c72222144c191869b0d321a5c7a585390bfa310c623814f876604363588bfc820f001413b855f05b60b3c2fc407588062fa2031c0050012444428a853f212614a4297807506d630e46198c43186215441d981f71f221d6a017c6350d1900262af8009000a44442a2802e8013002403c83c7000a4444031912500ea0dec23c847d0a5214ac29784390126041c0c98cdb19ae33941d9842317e1041e23c847d0872330466283b302162fc2049cce10326332a03ac5eb0ba233742948ce080c714fc0048079078e0014025851302a60dec7d180368067110420c4009800a002401982770abe0b6c16781eb018a186201bc07905b60b546a581ad04a900ce00283670abe00be1e38602801300141a783c706ce01e42af91110a2a09dc16d82cf03d617f400485eb035a064c66385391a96061c6878d331a6234d418e805709ee0ecc2a88607068e24146a44009800a0d9c1e3855f0bfa09dc16d82cf03d60d3c03c91110a2a012c16a8cd719c2337418e8057076615442e884f1068e24146a582550ece061c29c91170f7d001600480630fbe09e403a853b2126001403c8037078e0b5416c8033069a0df421b8435194a0a640178c8d008e098c09c91268067054c00480631f4613bc3ef80332126001403c80370bc6024c88e8efd0f8a06b46a5828919ca14642a0409387aa0012031c0050012424c2e69122809f064c663403380660024849800502a6337466f819b0a1a4482019c00921260c940028037078e0e9c34c8153035a064c6978cc70126018c29d8d788013001403c8037078e0ddc002800919f600c401b83c7074e054c283804f1a2213e41c78f3f0eba1cec01981c5021a344c2f38106821b17447cc4033801233ec01b804f1a220e3c002803109f23cfc3ac850706361a6c34c81530f56132400b84ed0a5e053c6608d15032e09946744005806e0f1c1d380090d360b6c34c82cf02a60014283909319f630e43788033009e34440f5838f020e344c3f080c30219041e34d86990a5213b42a788f2809f00dc1e383a70a9e024a019c009000a424c66b8037078e0e9c2e585eb01263442002c009000a30e40048d0f19ae171c004803719f6343c0198d1119ae013c62a83c7074e041c68985fd018619cc086c3b718e5041e00480371a1e00cc1e380590c061862027c4f50e16041c2e38d1300b231ca019c00919f613d401b83c7074e078c049806318aa335c2e581c5006a0e443fb875d1dfa1bec3e28e5518e6171c02c8d130a2e1502002c153000a00cc0278c410a1a3e8c88f40cd832a30c2027c04f019a168c02781ed06ba033434d8d370a6613d401b86970fee3bf43e286dd00d2150428e810d19910336192869b0d32054c2868fa309da14cc06641ed864a1a6c34c81531a063414286853309d9013e0a9804f1a0614347d187bc809f145c01b85d709ea15043e28efd0fee054c2d181e30a1a3e8c30d4033800a0c9401b83c7074e1a6c16d869905aa11cc23e81531a5e340461f81e30a1a316c7d184ed19ba0e4466385331a62084c0fb835d069606446928ad7130233bc224836f082a2b52002c04f000a00cc68080c718ee032c66e810718b500ce0f68d0506ba1ef40a986990d360c9429984ed0a2233fc68380370bc613c403487df04f207e47c78f871932342428c8607084e00ca0fcccd50356339a0f6c35d03da01a4086c1531f4614443ef853b069a043423c847d1f1e3ab20f6c037071e178c2af8325078e0e9c34d869908e611f40a980cd0a66) (ReplayFast.packedGroup 6 0x395c421841510b1024e1898092850b0f84142884c875f1bac3da84bc850b03dc20e8365118e111414288bb093e0ebc7d984bd114a1ebc76b8f80850b121c24288db050a22ca20ec3af0839109e1db8706883b03dc22e8365082f231c4608891004a007400b881d022a03e407581031b7110560758f78880b121c24288f487ab127c2518854877b03ac80143b79e1212f21d7c2d5038b071445943ab8e0e0e0405983c90fb10e9e249845908290e862c3824a86b30bd42c486a6816b0bd43fa402f85fa0c62010c359113620c446782b10042385c17b8499005e0c941d081250286031406583a70cfe19ec6eb8dcd1baa363c05a8dd8874f0c94191837487430d64010801705ee00941c9ce5701f10e3e0ae82291c450d6680a8020850b0f7c0c8c495032100864a088cf05ca00841ac828510620e4c387875106320e3c4a34393804200bc192832307c2153c1bb902306e50e3e27284df09ae13a411482231fc622241b7cd8b200d0d961928025003a0ca410684b10cae044c2214361a1f2040c82d435985fe218a1aac21f066706cc193c0b31b4d0b561938323092e0f7c05183a880430b5417b88cf202a395c01042d585aa24ea198c3cb1b09008617b8499127600bc27284d7004a007400b802101f203340a188ed014221ec2cc822d0ad2374a08cc0a31f2d024e2dd8216805f233c41880930926245c24c89410d1e11cc2369053005e14fc192832312063f5c1f0837308b624a41a68862812700bc29f883101ca0c941918093122e03ac44d82ef0286033c065837681270394467883109ca137c26b8025003a13a4191832900420cc420e80931282046422c867f0ce2226c49482b1128e1b3c49b8863022a3bec08188890182240c0598d948127039419483230c5a1072017c02f10620394199891701d6226c17780cd11e2032c0a188cf10c611b424c890312821a3c1a68929064a009400e832908b6024c21d434d895a04dc1f28f2321f10cce072845d066104661918329092640c2066c4970146050a017c83101ca0c94191811906ea0de41ee83e10662245c075889b05de00bc09284e509ae0c8c2ca80cd1ac210046b1433186460ca420b402f9062049c1f083dd01ca0ca41778f51122e00bc09284e509ae0c8c2ca80cd1d92101475d402f9062049c07284e509ae19f43178595019a00ba16cc499019e099617b8142824b12640678142823320c407284d7004a007400b8323024a19ec340828504ca047422e845b06da245c075889b05de09cc138816b046e3da4050811911e235bc70083911c050996340867b064635741328d58824b0c8c0928d5f050a356c33f82651ac9049641884e509be135c1928025003a13a41918125023a116c1bb83e1126e0b6408a8e0685b319fc70b82d5919e1b3c4a04285a042233a132c40508ba245a12ac4951b0507e611b8311208d07de34a84991dc507b62a7860283c70c447ec41cb878e43ba0e2c3c9117506ae03c83788353153c1f0837283230c9c1918de4830f2354157889c829f06840c48e88821b1b0c46d410b8396362205bc0b711aa1b2c4aa40b78da602da083c101020a2172066c4e509be135c274893711e215944a040b78d8e2382049c3250652130a03ac775072d018e28c84f50665013e1428fbc806f15542ac82168067134426d8598805f376c0928eb080130e942098142800b0024019800519d6336401b81ab1a350016017800900663464002804b048a4444289827708e611f413284411a42106464487650806336401b8d1b09e6013c68f85d9016e1a5434b8c11181e1b145d3404f8a6614d42988d0b2226024c6914037800a151c8884033800a09dc16d82cf00661d941d08e74806700140258635005e0014289847308fa00cc220841907ba1d92019c00506c60d946a5402f800a0d840198009005e346a019c367000900be017800919d600141b485c0805f00240028033005e0da461d81ad19b100ce1b08004805f0014888802f0a5e0024894402f801200141b0802f0d02346a017c009000a0d841de4009800a00dc1b4800500660024027853f005e012a019c009006e0014289847308fa3cac019400988f20014289803706a60da423e9111001214e421c8277009e14fc3b2869b06461a647a58ffd223601d40318c03019a338469481ab19e63cac2208d3d08063242066c005006e0d4c03a83b3076e4452031c47908fa10e403181ab019a0ecc6748d0d1a2e109c7e18c9a80eb11e40028513006e0d4c1b4847d2222002429c843904ee013c29f87650d360c8c34c8f4b1ffa446c5f88075019b344c69f84231a5101d602780050a2600dc1a983690eca444400485390d360c8c34c8f4b08f211f421c911b04ee14fc7fe8bf100c60e2c03a81ef1bbd01d657282231739018e66b8ce50846336a004c0050eca144c01b836906a6013c29f82770012446c7fe806319ae32ec6708cdb03320ecc6698be91e56110467184031905018e0028277009e14fc3b280091ffa446c289803706a60da40ca810b198233146658f2b08820ecc666807519010026002803706d2013c0048cdb032a3312004c0050a2600dc1b491110a62013c29f8009019a041c3c884410d11002623c8005006e0d4c1b4847d222214c421c8765009e14fc00485150096091413b83af00c50336002803706d2013c29f8403075e))) (q (q (ReplayFast.packedGroup 6 0x38740ca8e668c3305540a98dbd1b7606546e3418d9aa6063473b45938b260bd40f345db89ce138435d85db0d6d17e63208d6a8bef0bec17e88808b8319042e045db8626170a2ebc1030a7117463708eb28b9f12c484e45cd8d2a0bdc77645c7894612bc2568bf88b8308cc854455d8caa193c202909088e30a8c86842cd8aea11c435e846d08ee3bfc166855c88e30b241698eff08e215722dac4731e4916c61e588048aa315443bf89c68aa30f341e789c0842f085c220821087e30754278852906e50506347848b0e8904fe5b4813f16fa2d5436586d1170a2e0c50e901505ee0bfc5868e5705c22dbc24183f107922d842d88f01135a2b0453a82b10e0e087c7d4413f96aa2df409f80a316c21b445c189ad019e04e40a08e170c5a360c5b78b0d01d62da41e48dce827f04fc5be8b550d961b445c28b831c2e395c125850916de028c5b080a114ea166410f8555158215446e445b196fa2d5445686d11706002c2d7c6550b7e41d22d1c6670cc207522b6c2b10a71147670885131e810fc628e8a750d962e1445686d11706287425182f71cae2dbc70b86230496142430b84990d2a050c07283f116c2002c32a855716ee15b42d085bf06aa2b022abc44707ca12f47d6840a87e32dbc1c585510b3215542ab86b70902195c1f8451d8d962e1445686d11706287417b8e5716de092c70b85090afa147478083a306262d8456083810166154477b456f837215ba2bbc1b91e0a15be1088eeb004207922b6c4b10d6d158624c824b1c2e13d486c4551943a2df45b483c9026e0e04244849b0aa22e142588b7707ca111c25e87af1dae1d1c1608f411359154635784b309622e145be86cb16a914e617f852ba0b6052228fced70e0d147617a8f0116c2163c28e857d0495147634b88ad0a0e08641d1862316ee1ae425485a109822da45be83ab1581146682087068a2f040c81945138f121c5a288c66b1f1e0dca0f0c28702fd07760ee81e105b9141e354846d0d763bb41d143d187a23d1440144f785e218bc7f2443589b60adc11b84dd09a210d227ac2f51ce2163c77f857d03a90c8e2988eff0aaa0c8a278c5550a660752277c54f0d0513b672b909105960b2479486b90b6e1012054c33d01520ea2274c49f1489097e1f2849d08610976251825d0979017e02f842d04bd011602283a5067e143c3564017802e147a272c0170f51137e00b8fda866b005c19a44d7802e3fda266c01720f1132e00b90bc898f005c860400b802e002a261c01720c1130600b8f8c88fb005c84041c1802e070223cc0171fd911ce00b8662810f005c04343a3802e0e8a221c0171ecd110600b8e588877005c7794437802e35e221ac0171ee9107600b85b4882f005c7b94415802e392a202c0171c8d0f5600b857686cb005c7834097802e025a194c0171c7d06ee00b81ba864b005c7a54323802e3cb20eac01709d9009e00b8026838b12c432b86b683530adc78e41a180ae3ec20cec00503420654656406780ce13440c1418b8342062466340b782ba075204ac0170136025200ed0350039008600b850d1cb1004e0098f62803b2e945d684491371005e0108017004202dc00e816a830f02840f2416b87c23af2092c30d1e8103de3dc80f7033a06840c48e8481ef03dc0c5903e821b000c6a78d54803b007401041079c2a388c0c98d4681ef39dc0c78e92803b04340c38125003a1b2c0b5810705ee405472b884d01ee105a086c1870d9604340e240f788b603da0c3c125003a07b400e816b021a23e409285f5030e05ac437816b11c212140d442d5893218b4142c0f9028506a6251832506460dcc22d883f076e24d20c8cfa921f1061e00e816b021a23e41e4890e824b0f8400e410d803a0f7c00e816b0322041e083895b0da22382083c6cb0219007600e9036804b128c25e401d8042005e00e8025002e044c194840502d606a41b283d5020e20d4457889d125a112c20a9002820f0f54369881d114a231c44888bb020e0b54153844b079a107200bc40502d60c4410c81a9050a061c36988bb079a009400b82f71cae03e40928416883b1c5c76b870f0f5e04c425e80e5090a0bdc06688b2830f20d446a889d030e24b4225810321f21c5c3878131082b03ac17b8e57123506a60d48866880b009400e841d0622044c2028329864a0ca4258865708850a161428414820f041c45481031089107610c840582d640541b2c365080a105646a86d1129910161e686d311750d961ea8365050b1b3414242d59e6e0b5417f88a486cb20d443388d5125a253424383b685ab3cdc7a088a8850b1b4c46d41f7821240e20d4c6d3109905ae16a828506ca05ac17b81a882d70b54142816b03ee06a620e828509461014368890c82d70b5414284d7064a005c191849b0352238c42a88ff104a12141db83c70da224342a7901520220ddc0b5889510ea031c0ae80008353126c16a82850352185c70b841d080b10141428435082a1b4441d441587920a141db86d112650ede22583b721f106a616a8415035223ac41090f90e2a1e1c21a90151cae224c47380eb0906384221ac6d111e906a624d846d064a0c8c24283c9086a12f422281a8886b009400b87af0f623b5c3b986d1086a405472b824b01f2157c0a1808f0d2510d641d90f912651056428885d10260f2420a841d8da221b220ac44b202a) (ReplayFast.packedGroup 6 0xc6c70b8617080e395c41343af89e220e441783af107a1b2c40d43af905e1274190831d10220ebc18884d9102d0ebe17b882f0d72168441183af105e0f341e48833201a207a1d7c31d063e0ebc1df44f1905e1b4440d44e78da61b4448c83a11239135e26b85d109ce040c27844e789ae174427384f189e20bdc72b885689e3173443544e7863a0c8424e84310f2e1c7409b84f102920b042738487117e388446c45d190c213c4466404585ee126402282650092104c19f850b0d4d16d636588d889af135c2da886b10c21736368884a8b6b2184241849d06360c8470b8617080e1e1c3d884bd10a60f341e488650742213a26bc321063e04dc27884a90206135c3cb86e90e3a052416087a50b47120c4664593841a228a273c321063a139a2b0c5ff0c46062227bc2fd05fe210227ac4af0e8d077e0ef840889e312a426b8f3121f113b630b840689cf131c3c9843089cb3d0c351446b826e0c8418f846b0e3a0522270c8fd041a229a26cc10908621e5c38e8f8084a309443d244d786420c740818430881b10342308410832b04e486280f8829f053c0ca44cd86021a440d982e30ba110ae1c0842a899706e483b44c7863e0c843a244c38a9e0f6c1be449185e602847754015802a1242260c01509d9084600a821088fb00542da4473802a13c2221c0150b450fc600a83f0864700541914437802a13d221ac0150ac1107600a8434812b005404a4017802a005a20bc01509c90cd600a8334882b005426b4405802a13321eac01509950e8e00a84c6801700540054365802a130a16ac0150981095e00a847c83cf005423941d5802a0e8a0c6c0150885062e00a84368313005420e4159802a105a0abc0150829055600a840482a700541ea410d802a0d9204bc015012d041e00a8756804f00540ea401b804e00560c4810d002a138400d818d05ee385c80a81530572032c083410d821a032c0c482f71c2e054e31782d4821b055c00a88d1031205540a9810d10e608ac2738d3a82af20640ac810d831200540aa815702a60bd42c981e50c96033c08640238b5a0cca00ac0150312079c0c588730a9e173440c888d02ba18640758e21117900560c480150046173471080f8831705540a9819d0312079c12b84d90b9a0ae400d818a84af08a412b418b83ce153c1f084f7031620b227bc4f702a61b2c25d889f10fe031c0ae80010bb7116c715418b9c42225c00a802301f2244c075818a8b9b40540c444f782aa054c74f8003031e39ea26cc18903ce13642fb881902b2176c10e8883202a0ae418785cc82b306240ac84f7020e0acc44645f78312079c26c815502a608a413045db82a6055469d818909cf19f470b44d982aa054c12b82618a9e34ea12bc87310ee088c36588710cce21fa0c5c15502a636f46e5818f1ba106260c581890cce18820c5c18b02ae054c12b82290446061c43842578316055c0a98883043a061c439418b84ae062c13081890036195c310854f08b60ae4133868284af05540a980f704ae153c2704257831612c432b861b0bb506762a780f683171364150826101ca05540ab81530f7a34ec0c58d8d03121884330801b0cce05ac06380cb057217dc09d81e504ce095c35a8683088a139c33988b71142220c059819c8ce743a41b086ad0ce5139e492892f0da2230a26cc15502a61ef407b426182a605543de8d3b01ee1b6c310818900360ae40aa815301ee139c26c815704c20f8430180cb03ca03342ce46db82a605543de80f70312006c15c815302b21b6a3dec54f0c411b6e17782748d5b1b4441645f78bee1ab200dc3110035198e7d487068cc3212443486d110bd006e1068659003513ae17086da89c3139c27084d909d6198446589430d9224da310c4e709c21364275862111963f7449e464b91a2232c1e788b08c43192c36886208c97235c3698948831b0aa415a88148313419c325866311b9041e0aa8153020e06240c6441b84ee011c20d47b98fbe43da3dacd691b821ada148c6010aaa180a146c291051a0b723d4c23d1b7d0a66329823f05311246248862d212216042ba86a90d060b2c2a183e903a91e8e2a6907e8f2312341c0846a8d4f0bdc35345778d961b0c4de455d809602ea108c30f037208440bd869505ea157484480968abb0bd434a830f03723c842bb44ed8aba18b4276478987be441a261c2b70985097e223825e83bb00140ee40a9892e02a23c0c22120a91dfe2fa8fea83f30adc0fc447985a611e23b2c1551f451d8e0028cb68ebf0014657475d861635fa123c221048d1d4617990cc80b70bbc02d44c3861e130a215c13708551d0e2f48eaa8e770c1480f447985b611e2385c23f0c291bee0dc87dc8de30bbc066401b82aa006a0f3c2f503cd1b9605290128dbb1a54857419f86260b720c3c2f3030d06260aa8153020e06240cf8d4c8db70bfc8588f808d7b0a8c11990c883cf16240f3466782aa055c33346618cc2237436388d08d5b228418188828ccf0c4c33346758b420c9a339c83710fa21a411481908ce3128c79b466f843e0c62333c5bb0425198e36188d68cc31b4c36589508c971b44365895684cb1264132463d8d623a6a16ac01500460b52310c6cd11a109f62fa8e30833b36bc6d9827d1b25062e0aa815303163374657818f1975062e0aa8153033a062c65c461b8a9e05540a980f6832b)) (q (ReplayFast.packedGroup 6 0x15d600486d8899f0024267456f80121b8a2a5c48b0c3a42ca29bc3730a6e3e8227bc4b71731130e19c845d098513d636889b689cf1b343688bae89c31b0c3688bb289b32ec43658c1e89af12b45f741dd9dd607942b7823f03b9131e080825c83e31c5438b86e10e8207c225bc4ad094316a405987071e2616c20ecc15b03b111ae25083c907021c1c05985ad0fb1117e85c8f3688af059c3e0841a881f18d422b439b8a96180a1cbc43b05350c8620286850a92421c013431f8cb2368423a831f02363d742db85b302aa1aac013431f847e39ca178c6951b061ff4178862f08de11b42c085750a0e075416886150d6e16dc0aa4015a122116400a85810aea0c7632d8651004d0c6e2d982cc807316a41848dac801300e40048397122a0c6c4938449105d0c6e01c831b127e0c744a286c511990c7601c8397122a0c6c49f848b0d1e21842d185d111990c6e01c8397122a0024222849905ee0c6c4178449124e03341ee8d830016151c32d834b06e61f2421f431b8072218409b8397122a0c6c190831d063e23bc26b804508be249c254840f128a385c125839b0c4618ac76b874719f211cc7ae8f811155103e01c8397122a218426b88ef081e0e6a22fc39709ae00e44778861122a092c1cd8777081e251410c80cf038a0c4c48084f10b42221c2568939016616c2207c13706420c7c34884f48737092c2af8e170c2e0c6c190831f0ee21e141cd840f011e10be0728264875f1bb435e439780720e5c430439f85e602840a14397807220bc01c8e21127e0e5c26c88cd05fe1b3c1d74397872e002422280a307ba420a1cbc039119a00e41cb82ff10c10e5e01c88610072388449f85d1007220bc1cf88ef01ea22641588e21127e0ba407286c5072e251422f86a1085e221c23587151dae1ccc3a682530632056c10f86e510f111ae87c8f370e0e1382217cde30b763bec2588f5d0c76249c23888aa875f24e41cbc68f0d8a251443085a3124e12a41cb439f8072388449f848d0d1e0e7c49388610d9e1b1449c85a312890e7e01c8e21127e1234417868f120212944308397820611aa03ac54f0d160f5431b403980720ebc00486cb117e113440d4039875e002401c8921089a20f201cc00900ea0ebc2638039072a0e5c488844b104d0e5e226844710550e56125834b019f0bdc0e2800b02ae155421a403985ee126422283951b06092c01c80cf008a0e7c1d2800b0a8e099432a868b06f6363478d80dd05720c447ae8535053d033e25181370496157c70b861706360c8418e831f19f212dc25d87471d6a1dc43c28397019e0994072840f085e23921cac4f70962111427380452186385c1258219038a18ac189855507e21bbc1ca44f7896211141f68e1a89cf126425882f7088a360c32b800b1b4210fc2a381131eca019407c82d906f5131e4ac891d088e131a1d7c07500120ebc71089591072112c263c93111b213dc369894a875f01d471085b483bf0ce41ee847b075101d636180090b9a1b44251868f090e04dc26387151036237c2258f370b26231201cc85b088e215a004c00900721b0c00480390b6a002401c86cb00ea0394004803909421a4471088bf03be04dc4254075801200e41d780750d8e234a1d7c00900721284348831b1c4240541d080450d96206c45f888f01d632140ef407580721b2c00440398012233401c8e2100e90946067860080eb233443084af026e1a4418d8321063e2454362893f0d92385c49c86170742135c12840398d8a24fa004c3af001201d427388d9119a2314243868f06420c7418f84b10d9a234c6f181c5117222142d0884b093e02cc09b80390789139e273893109ee17dc4a544f7896224fc18e831f1bc60714485888b09ee1684435849f01660f14789814a8bef1b4c49f44e78d1e1b44493886109ce13642d185d18d9e24e22d1c13709620c7418f8de3038a240444385a1095a02cc26387790789139e43084b10d9e24e46f18219038a240444382c905a616843f3835510f101d61d789450012256436888de804b039406640098012092c01288f70b0e254c46f86d31289009617b8009004a01d449388e9201a186a03ace1704960bdc72b84991b061a542fb84b1008a0e941ce826507da3c6a012c2f71cae22fc2e885a305ee395c45f8e170c2e0c6c19084070f0a1ddc01281c511721684466849f09cd009670b861706420c6c17b8e57117e101c3c387b1124e01d401245d18012174449583a111d1174617b8e571c2e092c24c85f7008a40344694075879a22e2012c02510b5002617b849906360c8418f838b0ba2092c70b8e570abe185c00484d70c3217dc493891100ea24aa30dc6d3125518661c584d706360c8418f89451242254c03ac407079e01d43c545f78c46142418d831d04320714189847308761bbc75b8e871d723a2c0cc8eae8ba30e2c18d8321063e092c7108e1702ae157c02284d70c2e17dc203878b0eea0e5c2e8892709e225122fbc91109e224822e8c3c7079223f422d8e3a89e316dc0e244e7863a0c7c1e683be89b3121c24688ee89af135c48a848911dd135e241848511c910be27388be83bf0c6c190831f0906077a1d7c4d7105e0ebc2418827090e388441c43af905e1274190831d063e0ebc31d842f0f26136441c868f0e8a04dc40844d985ee20bc18e8321075e18ec21787930f0e) (ReplayFast.packedGroup 6 0x97407d8101157a055c22d834b1f4908d61068abd060a040412e844d1592395c1648218815f02bc36586d1046a0f045f18a6117fe1e5c38380b30e321bac3ed83c38b4205aa1e0c23505fa1b4c36884b1041a0f041e18657038a13a427885b30eae43842a9810104ba11345e687a517d5154e5b187a516d513a632b84b117be1e945fd43c3841a43ac52e8a1f038a13c415585a10b66290c3ab849f1496113425e87af0f761c9c3aa81ff85fa088c0b981ff06310f06258896b1392195c3d289d2846b1b4c365823509d216ac1e186cb0da6154c2d580150a9e11345e7844507822fb21e1c23509d2154c00a86b5094612f43d787bb1dae1d5438382fd202a404459983c3152d16ae36586d30aa6005435a85ab0a9e11144e589d507831c1c05987190dd60f041a08e1707c21f622d5c4a3097a1ebc76b870713a9154e4f68be11c42121425182fd1822113424c84bd1b061eec5a387550a2b0ac4170881089d328f44b68a5f090a0054526844d0a2a13a425e451585fa1eec3aa9015202228544fe83c385620b843374235846a0f0c40f82190592395c32b820d09620bf42a98515089a2f2c3d28be88aa712142418bca8a2b0974080813e8787207c32b84b1138e1e944e84235846a195c10c82c91cae0f0c222844d1492110e2a786830c5620621e1c2190592395c35f881f04320b2472b820d143a29241e187b1104212f21e1c7331c2e405430b8651142108d640f8968815f02bc11a8e290d4e102c3e2870701660e0438c86eb078616840b5879688231b0c5ab440b97421b0c5cf4235815e439c22184b10cae071411a84a308161c1c3d28ed717261ebc36684bd1722113427885b30eae2e2a205c21905f208345a6810104ba11341bcc1c5173e2e5c3668b9d065b13c42d98756846b086416881c50cae08348738a2d142e1b3451584f10b66205c3ab8a25089a12f43d88733046a1b6401385490fe908d630b816f14160ba407582a71dc102be22183790946209405787e1002a43d45c5844d097a1ebc76b8707171102be1bc8825088620b4363849905ee385c1258d831cae185c2af846b090a1a4418484a3026e2e7445a8b15172e055c80880eb089a145453e825d097a06cc17380ff01fa1ebc3d887bb0e923b5c3c382351d96104420580af065a119c2d58552905b2e545d0848509461c1c25b8ed7177a1ebc00a882b9aa212f2412c3790612110c10682190592395c87a88251696131c5c548258cae12c418487a51049209e226825c904b08641648e57041a20942268b96904b09740808b4c86f3110c51084850f7a38a451786c714560054512844d097a1ecc3879015141603ac022815708b6153c1a5865b087e0de407d90428f7b12c4106865704320b2470b824b072a40543158623019e1ef401980a11047116c1424443936225742218577137e12c432b8822888725744d88443137e11ac4d9444392ba385c1258509088626ec25b89b2888712c418d844310471e944d9432f81423e5a196c32f065a15ba410c49f1481207e2788156903b26c479b8b4a9037028406948198c461ef240bc49f0946288a40ac4850906270a409c21f12ed20461118318901f2b443618ad2901b1b345c8480597561b0c5d4420587c2153c10248038d8e2eaa0f6c3e103d911a6347861d054e08cc07584688feb116c34147e197221b1c5ca45a78b4e2e720b7cfe70c66009a023c41504c9010e0b78047008609923eec4b1041a1ed2263c44d098d170e020833e8a8f0d2c2a387dc887310e42e147dd8cb614f23edc49f100910e60de8ff0850b10fc21c8f6507ce0a12336c17d0cd91ea628090848ddb3e0c376466d8cda0a6a376c6ed0b85063e1f5818e8ccb043c3d4418f8cca1c2a0a7c14f1c5639f40c78ea48747180c14883a3080a1a0a3ecc37306f6179602090fa8bb33a842e98ec10bb23b122e9c5d30bca3b0a3eac487090a27223e7c6010522172220fc1eb0a1a0792088c17b0222107a3e4c487090a2b723e3c75506311f165c986c317291efe59086c3163d1ef6278831b004d1d5e20287568f4b0e040598ef68f2f1e5c36986cb0da2309a3cbc7970d861b1c5dd4797977a1b345df4785974e11344dd47758c0217fc2a1818a864b0c9401e477187ce10e40398f6c8eaf116432b84ee8783127c1c083c90781017e291805e8c7318e434146ed837a07aa0cfc6970372067a373c06b1e151b8e08085388be70444087801a8b231b445ef457f894628c2237c46f0be50e1e2c8857f004d04361c3810c87db1a0c133868a84b3001412c428588de0fb4142454d8a8e153401346db85560ac458846d987d6185207cc01101f2099235ac4830d691afe241848514651ad62428bce8d5b28148088a068d5705cc13f41ff857a07fa353ca2f0d8628b2350c5bb0d7d013e02785930312084a00cc019001e03e206ec1b9032a037436e467393c6113460346678c2e1af2330c5a10665194607586bc8b130bd472b44cb85ea16242658358859b16ec1668de308da3bec32a864f0c6e0554355464b8b1e075231bc1d520e9188611e801a8c330bdc70b858d0016188c30c461b8b1e10dc738861985aa195483a439385ee40541c945f781d604c22e8c5d10da61b2c60e45d1975e1b1c5d945cd8f4607522dac707173115be2b784ce8b470cf402645938d323c82004c0090dcd))))) (q (q (q (ReplayFast.packedGroup 6 0x6e417680931ace02f404b816109bd079e0de81e6905b0b8c1708a6c90570b84114815d20e60b0c12446ab855a1aaa413c0eb076d03ce2259098816f0b9c11582b302ba02dc0e9808f058603ca05bc22b016d017e02f83be8aff06cc10e87a488d701fc06940af959611ac5cc405f88521d1a00ac0af00be00544d886cb1bce272a00ac05f015e379c00a86cb0da21b4c5f18be109320bdc72b8d83179e2cac0648b650fb228f200ac0af00be379c3f087c5002a40545c58b130afe2d2c3ec8a208aff017c0578de70f8a03243f04259893e15fa088c2b1104d03c632f830f05de0adc20e82371fce03540888f7f004e043c1b2905901e2006c13781bf04b1209e1558b08901b20345c9480182ba08ac2b38e2e8ba72a4471085d28f4b05740e947498e921b4c36389be8e9327b436589ba8c17182c54486d1155d182e36586c3150d17de15385f680bf02bc6f3805f0c161d244f686d3137d1d2605789bf0da20fe44f7460b80be1b2c36389bb00be15dc1fc80ae87cf152423c43c187822a243698aac87831b2c3638a8487470c3c7a6405f815e379c242805f07461e1426584a305ee395c1e086cb0da6155c3a484bc878312141e043a380be02bc30580af09460f9c36586d107f212143d28445089a0e8c60943e7815e0fe4251848507ce154c25e43e7888a113440283a389260f9c1f0854f02d620042dc83a290030f842a781ed052239320e4c5b90a89017e05787af0f621eec76b875500be1e1426584a31e6e12646c181c905fe1b2c3698b47027e0ac417080dd063208a455641c989463cdc0e486db827e1b1c5ac41c98996092c70b86230c56185c17b8e570932360c34a8733015e0c3c06e8033038208c436d82310abe072236dca8917562c8407582e7056609320e4c1370ee61ccc348830d0d8e2c745d38a85173a0b9c075869303921b8202fc0af00be182e1fc86a680bf1eec3aa87b10ee61ccc3d78ed7015e128c79b805f05fe1b2c368860b170e12d471090151c2e092c53c8b7316221b6c30b855f05c603ac18c8b6d1c3e1a4a305c64501922abc17182b52209017e3d78ed709463cdc057805f16b21b0c5ab83f982ae0e9e2dc816a80bf032420583c9019219143d78ed709463cdc09b877710021ec42428381074e1a44186906f0e8a05ac2d083bf0d66182c02f43a78702128c09b87fb0ee612145df8a890d1e15ac30887451ada185c1f1832b07f20e9c402482585e60284775859510430bcc0dc80a1083d1e461e487908dbb06e40c340c982ae16e42a1817d042a03243004645861e0bcc0dc80a11dd6107c2c9818b03124012079d0a704c903be07980ef0c4302f405f801a83bb0c3c17981b90142077478240dd84220bdc34a830f0142191406e826484230c3c0dc82110dba029c05e80bf0c4120667a48259030d1e163c286cb0da6297a3c2ca2b0d8e28ba353c6a70d961b4453043c187820f3c363882a878312143c283c10979035615b80d48fb71ccc12947d9894617023dec7af1dae3cdc09f47a58bd612f23c8c3cf148118a618181730c511d5e11081b306120e042d48da88a3314645e2474987920f3c5fe46c1872212f235fc3c30757128c1d545eb87922ffa2e9c97114e22a2c53385c1889a0ef2267cf19099d16462c28fae8ae314d47fc455793da113460845458a8a1802247c6d30b21077e24781de8aa31a3c3c84435893a10d2274c3c90fb50de62f585d284d313c43ab425984d20962183c30706f1132e3cb86c0896b15c4265441d861e1072221c2a3221110d6241855687e315541f843b788963de21bcc1050b810d2e0ab8434846b12a41db413585fa0bfc50240af846a04d405786cb0da21b4c5ef844317c502be11a8135015e12d425d86cb0da60d2c4e08379178d0d2e09a86cb015e12ec25a823508b615442a7801509d21afc22189cb179e2cac15880eb200614e41a58b648d7f08d42218a3c8aa31b4c365855114722b6c5f08707038a083438c8ed70b422d84395874d0b570aac0ff4235826a02bc1e483cf046a1b2c3688bfb17fe110e2a7845b0962195c35b86830d16083427885b302de0ae211ac0af079e0f2409a845b096a12ec365823506f229145fe80150a9e2fb42748b33056203ac801853916da0d2e07d8fa50696055a1bcc45b0cae083410c82c91cae110c5208b6917d20aac080853901d6405459742358aa2207c4ea4135846a02bc09a81ab08b6153c1bc8ac514422e2438387170e1e12ec3e2820d0cae07142788b4b0d161a0c2d9810105421d5c0b78131171603ac589432d865a07121bcc1ab0a9e116c40b83c9144612ec2058379041a195c0e284f1169a1a0c2d9816f077a2c522a9c3c908150026004876e846b02bc11a83c7002a116c2a78157008a38e2274c62f1fce1ff4341865b02a90f061e483cf173908d605781ab83562e441e48b9c83570f341e78b88826b26c41e489b2815f02bc11a86cb0da21b4c09a87c9131a281c5828b0105fe071410684f10b662b0c3ab8101104e2bba09ac2350da61b2c05787bd14122b7c4c78b030946121400a8af1089a12f43d9870f02ae4054022854315760ac4075813508b60d2c0d54235815e2b144bf89ff090a08d456886c30d9a2b4c567820d038a08642788abd0b660be4080875704ba11345644235890a08d456986c7061a2b3c00a8ac9089a) (q (ReplayFast.packedGroup 6 0x112c25e87bb0eaa1ecc38787af0ef61c9c11a8089143e0aac41880e5020a0bcc050814308da124c5258f270c761adc2d081fe81130bf4242849d089612f43dd8755046a3ecc28a8a1280bf017c52940098052005436586d1183e298436886cb090a17ac11a4007868e1d6c00380b100120c5c100405f87c20dbc57b8ebd17e616841d54029811200a470b861705ee121400a805f1456289c1e7849d089612f480a8e570f62282c19a8a2480bf02240aa80290496385c284855f05ee1a5c24280150946017c2cc85590aaa08441e7828f0896040c25e825d0f5e1ec417c877b0ee61ae416e863b0866119c1cc808f04ca3d7412d428f85ee405472b8f5d16322e8c3ec8b5084232ebc0d581030896128c34b8485097a09743d787bd05f20c2476b8f2505ba2b3c0a3828f1dd1017e25181550052385c30b8499090a005402f83cf0b12405430d90350c8212f408187b104ba1e1c1848ac921762ac202fc089005200545d78e170c2e12140d580a104ca0394081844b04ba0edc1848305174e2b3c1088b54805305540448485002a139c277849d0896040c01483cf0d9a12f412e87af06120c143bd8ad116ae19647ae8b9f0b4216f42df805f1e4e2ea43bb82571c321532014c08902aa13bc00a84e70206112c24e84851776154c2cd8a850ad600a43de81ab097900a632c8f5d173a0e0c014455381120554277801509ce040c22584850aa62d5418281ab04b9154e24e84851eba06ac5ce85a1097a017c1d587af159e411405681dc89df3c3c51544e789ce2ec2260c5a10c510e367ae81e30ae207e21c1c5a100bd055604480150996126417b8e170c2e17441c18bbd1cae360c1e781548707005404484cb0ba2385c30b82f7093212143638785024a395c6c18715174e2c7419ac7872175070e075851c82ab2eac4138b2081f328444138a4881cf0404057c2ad0a550226057808905e202bc3c58015015e022407c8fb3022e20d4225849d090a039c5168a230d1e0e041e484bd0f5e0f8464e8e0b0e8e11741f28a2481cf112c2428155060a09741e480e70c7640e47998b9707c60c1a073c48508960c1412e854f07922e7c45a8f810e2e1ba438787150f0e04dc24e81c30b6616dc3bb8b9707ca40e412f81410c860e0c1c684070012185c3f64009826204cc01680e700ae00241a341c3878e3af20aac485157a20cc5a640f981f20bc45d840f98afe2d443c58a270ce21c7451384a3026e2e643208551088a00741f18f508113005405785530112045c0aa878b01f1055641a844b090a0c6c1258e170b02185c260815703aa20e42db86b905f23d0412e871507921e1c58a90bb172d03e641a844b093a121407c8a231416285c4ff83c9046612f43d7873d0c5d03e6225848501f20f24871825c81f304dc2258ac7162a2d345cf83091f021f6415382330d1e0ba440b8b968113154c6c583110d2e13bc808831b05ee092c2c0847d0b6e061419a81550b26022407c81c289df112c24e84850cb23d742d085b30b6e1f045118a0b145a0f2425e87b10f0e20fc2778a248f83112c24e848502061f041e483ab00be12f43d7877b1dbe2b24277c40508ba13ba3e0c485158e2c545cf83091e821c543c3854f107e2e5c3bbc4050f81017e09b849d090a0e041e484bd04ba1ebc160877700bd154e5138b19094615fc5a8845f0c763bec1e18552906b04140818a16902f07c422e8df68f831174341478b8b7605aa320c817090a289c5cc8acb084f0f24213457f8cb23d7477d85a10aa7289c5cc83ab159513b608286411dbd02e60d9823305ce0574317821d21ae1cfa057c835002a02bc80a883d0d4e040c225860b090a02e43e0810308961b0c1868b570c823ccc28b83e3100a0c1e22e8f508173405441e86a705de43f41f782b7100a0c1c5df85530206112c87e8485097a09743d787b105f20c243bd87fb15a63b7c308863b0c2e02e478e8d7702f63d5a183c3e5020604dc22584850d220c34092825d0a2e1c5431d87870e8a153c342838d09d902be00a90fd090a02bc225857f0f16385c710861710720c1c5908b590fb22eaa41cca17144a282c08285f7204a42ea183c44b090a040c186812504ba1c5c1e48741060d1e2e22584850d4e1efc081878b0f832d6418288388f171b0c4208b568aff005441a80af090a1f041258e171c4203242af86170f1615fc5908bab15a620ee07587a5861214723c5ca2513e6282c4ff82e7217606cc3c587251b0e1e922bfc44b090a040c186812504ba1c541e487230f0e20ec58a82e7217615fc564483b94ca42ec53f47c1802a20d4057860b0d4e1efc41d8bbf0ad637ac402810308960574159854f08ba1f044228013050e059c0a748459c1a05a46f4483b8206112c242883a815f43f45d9883d144e2c64710903517460ef45a880c9015d1f0671e87c10d1920c622580f3106204c2421c1690f56180a183cb4d060e2c522e0d0fd14aa301c5bd85c116792106320845e907f187485d483d89c22ec241ad011002a121441a8bb108961a9c5df810310770c3441cc55304b920de38d880720c520d600a86c317661a9c2058103089612141e4825d06120c14569864516b120ce18483c904b920c60828a1e905f281411689f08ffb188c35b86ab8b6e009a317c3030d55141e17686970c5e1ff42c7857d0a0d137e34b83130472) (ReplayFast.packedGroup 6 0x286c5078a47091203ac1d790ba8137026c76b874d0632050c3f9409b9e82026a10bc38b040336047ae41b78d92296a04dcb751fea2fba043c09b010d010e17b84991b22010a0dac227043e2a920bbc2d70476085a02fc05f0e0d05d656680d9896e2e6a01ac2250b520f2c1c08565091a1a3c09b84ad061216c43e687790efa0af40da81b70ee61fec3a2871d0e5e0cc46b69051029a080401a84fb0c1203640ba81770add10fe21f846f08e63bfa233cf5d0cea295a231c3130c3611b46e486bb0b7a192a230c461102626ea230c227044225ba219c5bb1df619547e84419879612b43ab42c38586081a1f3c8371f010efe2a485850c05044617e811085530aa44d743998eaa15421a3c71d0aa10cd611985f885ab26e41a389e90d8a279c19a83f905a90d1e19a878b05a90cd64e282d513120cd44f389b905ca259c1a38989139e1c1c76b874d13720bf480d8810868f259c246868f1372262482e81371eba083432c8da10b6e16cc4ee89cf09360e0438387150e8a0f942a7877713ad0cd616a89b912ce0cd44d58347202225d21a3c137068e27a41cc901513350e6610f82a3046613321a3c2f1139e266c38382a300bd0cd616a89671372404418f89e912ea087c01189ce86433b9412942d5938a279479782d51372259c24c89cf096e262430d828e85ab3cbc4f289c5137225d411689670932092c6c1803313360d2c2aa89cf096e1b244c489e91bce3d744ee84eb13550a3e36489e884b7087c2754259843e008a11ac341077d07fe1be852d06e9070e00780c082230aa440840f9800e0d64049c02901260bc4003802901260c7c00a80f90386112c12c901105ee395c166811103fe28345898a6715660cd4155805e83ff001c014809304b20c7c00a80f90896070c17b8e5702220b3480882a703fe288450089f5146605547f085f683ff001c014809304b20c7c00a80f90896070c17b8e5702220a9c16690110d3a0cd42e987d91dae2e2c56a874d02a904465a58b0914322d6c08880eb0a7103e617b8a3516ba405472b8b230fb22f22049c00706420b5407c801504b6127414783351dae1d3438b86e9038608d422580290126118424390e121ce10cc7cb82ab0c76028477d8a9102aa1f22049c00706420b5407c801504b6127414783351dae1ebc3a687170dd21c6439587150386045c11a844b005212f4182813708961274049839907ca145c12f863b1df60d1c5c98bc515ba0aac1d981fe868f1b440a083b11711024e1e384931f2e03d41cf80c5068e0c4c2dd8efb01263f7c300865507cd0f3e2a48026868f0f3c36882ab068d0f3e5c48ac5016611746cb4321800e0a3c07c8235060a005412d849d066a3b5c3a687170e821c3c38a81370386112c01485f70e76400c11982a70c76039477d832107320ede249839e86430c845c9834795ba055454843218d1e1b4417486e1158a06cc53d4235868e2d2a07cc015000e096c24e80291b423ecc7ae8659051e11d423682d50b4216ec2db85b301f2118c24384b90a321f2207cc0f90e2e1c3c38a8787064203cc07280eb046a0e665c586d117990c8615082b106422e4c41f8b8a87072e343698bd286b3123c40643478da22d8a19ad0f910390b5659486d116250a3e51d86d11441096e5ea86d1171908d6202845d0831070e082810314310226268808881f343e486f8f40811316dc23e4029800e00a4044848717c6388435a40298052022471086cb21e9022607c849905ee1aa430b8015000e02245eb8a3d172a43e46c18e210e2a2cac19a8bce81f3001c0448be30da22e52044c029202a00a424c82f70d52185c3658007011238845898a2117160c340e140898d96001c00a8b8c80531b2c3e28007802a00a400380890da61b44242828f04b60bdc1258e17202a395c30b85090c4603e411a813f07921e4459787d917d108d624280f907923d7416a81350f222cbc0e18be881f308d407c425b8052001c00a80890da21b4c147848514ba096c11a428f9836294417b824b1c2e405472b85090c462ce460187d916ee3d745f885a105aa0eac57a425b87922fea108c2ab0dc5022636986cb0ba2132c225849905ee360c72b8b4718220ac407583610f09001e003808902ae16dc0b5414385620b8418c40b585620b843e340b1863602d41ac858f0c9611b43fe4089800e00a43658485002a43f424c824b1c2e02d42af8617202a388404480b10792291430b90f90e2a1e1c59990bb17d902c622584bd046a1ec450a833514990226710901521fa12145518b3d180e1704158844d01d6032457c821f02aa1d3c3a9878703ae1e34360840c80130aac0aa4007801200a436986d1002a02241e48a43002a00a436880090da602241e4800717e643e476b874d01621e2c57340b1952a055415882ab16623ecc5b5405f9db20552003c3c90da2017c52184bb07920f1c36886cb05fe43e408187190e2e3b5c395870f0dd21d341b78ae71212153c0b58603052216842db858503160754302877717d6145c12f8523000e1dac3d385ab0c8d02262428089016212742258235097a27ec3dd82e30eaa050c0aa8a070b763d7450f82fb2209055617182fd0cdd050e15882ab14263ecc50f40b195421e2c5298af717e6087c17182ff0e0e0ccc76b85a10e9a3d7418c82ab16f10226242805f046a0dbc3568485093a))) (q (q (ReplayFast.packedGroup 6 0x404398821703f502165be8b5f096e2d9a023c0332022011c5148047010a1b2452b4047808e0214064830d0d922cfc57d8bf50e0e3b5c3a68514810b021451480c900660bd452d8e57041a405c5238a57146e283c5018a4f0c2e122411382fd217602d43c74085819200cc17a808517722b3458d8b8f1cae083480b8309174a2eb404c8b9b0c2e122408180b32176144c0a640858296196408d80c900660284042826482972bfc6118bf9096e2f72042c0e505ea395c1888659041a405c21b80191eba052c30b8f570a6a43e4042829f0e2a0a84118873306c243248694047808e2ed20a8c4b71659052e5f7809915e630542508bd081ff02cc16140c980663c0416a40b9894e13b2019d0150065021e157838e808b12542c386a50c464034164858d0636075481e802680870e940694033808a00cc1d081571c2e388416a861700862a0c5348a73151a2a6417082b1046603ac244824d0e621ce476b874b21762a7427889f7203a2aa2021c03307f200cc1d082d502ae01140218b1b16162ad450782ab02aa04043a68ed7010e41bc2788b42808700cc1d082d50086011405c82b901fd02e61d082d50496157c15882b90172032207fcacd043a4402064c0ff145102e61c78b53159a040405c4063892a161c1ef858d0ac21a92022c033019201145418acd00660c7c5dc821d1452008c5cd404580660e8416a82b500660c7c86e8e170c2e055c32e854309ba092c2848e210742011402182f709320544745806314d2298c4fb8a9305c2088c3314063a1ba052c0318ab5141e0964596406385c6150c2e5822902ba0c647158e251c6a38b43a780630fb5052e114814a82a305445318aa9044603dc74d84412031054686e80ff02be087c0a8814a82bf0e3c55a415182aa06cc10f874d0c7a1d720a5c82d15522d0c606831902ba03ac19040ff871e283a05bc30b040500ce05b8033176902de05b80331505033e71680d10bda000a05bd0150066033c5dc8a2913722c6c17380b716a6407438a873304660a9c17b8e171cae185c85f40b78066033c5dc8a29016e00cc58d82e7177226e434a82f70086197c5cd87810b4a2b341258e171cae157c30b85090c462e94075822b0566057412987310e6e3b5c3928ecb20de074c05680fb0362116c21f821b1c8102de51489b9175a049438a87330e462c6c125855f016d033e80a8033150600cc51480cf17361e0430c8acc819f00cc54182d5006628a41008b1b171e2d4c6c08b9b083212b4566845f0c7641d2023c175171d00ce023803317b212546c1804713ca033c6118301154a0b8c59f82b1220a011c4f282b100662f6417b80cd01ca2a943a787230e6603fc12540cf808e00cc5ec8619008e033c5be8aa515f600cc5ec8a57092a052c1518150819f011c0678a5681ff157c41540cf808e2a9457d81b501fe033c61141519b062cfa0a5cfef02a903fe0238afb036a2a940d9846717e903f625790948137398c3968f5a813312a426b4087a1b62c2a042c3110cb2405c14c8f5d072e3bfa023c047075e011c17b8033151a27dc06680e50146021c0428a9d09623c5404c8a730556040429c8445202a195c1ca82848133011c0198a8d13ee021c042820d1539021617f8f411dae1d3430c901514c629a40da8142808f021c019809b05ba06dc24c90dd07961d3476b80470b8e3cdc19b404789320bdc86e83cb0e9e1d3476b80cd0146171c0a58149015a03ec07f80fd08fa11bc04c80e5045a092c70b855f0c2e02148468237008e099c14a408585621ccc171823b04a6075c0a8815f010a15d437b809088fb1e043648bf888df1b2457f43cb845a050c3648d8316850b7604d8033212d026e11682e3010e0bdc16e8fcb07960334072809b14360aac18c874f0e66405470b8667141d026e17b83cb019a039416e8fcb045a0b8c0438619202a385c04d8617047608cc55f878116cd0f2e16e8fcb045a0b8c0438033146e2d7c15583190e9a3b5c79b84ad17810b7604382010796083417b80cd01ca0c4411682e30c32405472b8659202e280c1258f5d0b1a283c00c86170c460bf422082dc87970bdc10080cd01ca0c4411682e3010e0bfc30c90151cae1964106901704963d7404d80190c2e188c21d82dd9eae08ec118829e851f0b74105829e81372ad43c08b2c810f0b54147896712ea18644c48781139d00ce0438a5705ee1264043838b05aa0bfc04d8c2300662df480e87151c2e360c72b87330c2e2cfc3288c0880670e2c16a808705fe0bdc24c8aa505c6092c70b8d831cae00cc30b8b3f18120d2c07583cb15f60c3c7bf8465846208a411d43cb810e0e2c16a82ff0136308c55281b5019f008c5fa409b85ee0e2c80a8e570496385c59f8c090066033c30b848901d6147460a4087810e026c1d7c6c91551026e17b838b05aa405472b8e171b0229a44fb8a990c2e071407582ff0912147454e40878932026c043838b05aa360c2b486c9213608b45a181430e9e0cc63918733016d08f63a6821788ca4392043c09b21ba1264116838b05aa092c70b8d811b0600cc30b85090c460d2c2ac8087042e06da043c2f7045a0b8c34a830f038208c411e808704ca0394846823b85623b9c0a1421787160b5484681430e9a3b5c364900f15fd026e11682e3042e0e2c16a901505ee385c6c08e571f96185c0e2809b149e) (ReplayFast.packedGroup 6 0xa144028fb3055a2d3a142d0f104f73d0438b870f0e2a1e1c28b863b01e63844150861701d3153c34240258126009408c8a24804b024c012839713e500961f280930ae61a9c7d98a17106a28b4243844b093a009425e80e90e521e4c2188a23076618a2074c3c70126125c17783e50ae61a9c7d98a17106a108408b8a2d090e1a3c225849d0f0e028c06680e508120cac1d4837f08ee05cc3a287b5192900961778573145a121c423838b08961ebc3d887b30ef61e1c3fd870f1e4e18ec31f86430a9e03a430b86850542009409840e985d60f9470884070d4603a427c8f3f0ac6133a055c0af03a609ec80a81df01f20cec18480ab0da21b4c19d83090f2e0cbc1c683b881570cec7a087150206112c07c8787067604dc24e832f0156125c7b490f101ca097414283c717762e9c1f2814108120dfc6b8429992ba3e044d0427b815e074c80a81df04f61e5a0efc1df053109ee19d830905de03e408c838d04f61b4c21b427b81f2040c225830921e209747a0871b026e127406680e50a560a145dd813f174e2a1434782eb0a2e06cc13d82c6850b0f34142433b88321b4c2774315843a0cca0f4c5ff0c02150c0a940af83a602bc0f4831506760eb400390150da227821d6c1d3015e07a418a833b075a1b445ea43ad85e21b2c5eb433b944e2e3435f8b98862b00540f4c0af03a60f2c0f48255062a1b443658c1f17e61c1c76b874d04aa0e5c4f08fb3154200245bc431584aa2ec42708309173202cc38387190e560e5c7d98a81044a2d420f4c3cb015e07a40e94225836608746ce41e983d2089436586d11fce15cc184816f0c162ffc0d9821f01661c1c19987190b421cac0fe81710a9e0f6c2a381530bf5093624184c6844b09b42b9833b100a0894226824d0d8626fa126c573137908962b9826d0676102c3838ed70f5e1c6439587150ff6182c0d990f1092e0bbc18484a3026e12f41e380cd01460fb434786c305d61b8422d854f0462089415b909e844b0bac18a8b59044a093485183ac87db2efc825845b0a9e18ec1f643cb815e15cc1e58a270da2294a1e5c5730d4e05be22d816e84d70b4c16487e683d3028c17780cd0b161f9c2c881e9037a3e4c22d854f04d60c7434440af83a60f2c0578baf0da2405460d40af815e0052207c3ab17f502be0fa8255041a086417c840f083202bc21bc6d107732e0c25189eb07720aac0808ed50a563b5c072874d1ed2055455540af84aa10644dd81f50432103c5d3820d16aa128c17c82c9089a040406680e5015d106627786d114b90f2e36983cb09ce289c12a84f707050f2e00a86cd0da607d412a820d043213bc5ab82f9081e2ea487889bd098e0f345cf43b9981e11344f543af8e0e2e721cdc4870906292a1c4c5030d1100d60598034844f0e24113821f13f10e26515822113e50cde51583cd144507ee22381fa85830ec412f4259860a07ee084825c83e31b1c569414787ca040c2268483094604dc1e684bd04ba1ebc3d882c11dae1dec3a28259028d074e0e9897b15621b4c36586d1156e2aec55c80450125074e0e981fb12fd074e0e9802904aa07cc40741d383a60cdc36882f1140e0cdc7d98ac305560404251809305de04640f880250a710cde4ff8fb3157a19c438b86e90e2a0c1408082f115a2121c34784a3026e0cdc08c8ac903e2097419d8acb07ca097c3a283b1158d0cee7f384f1038a054c2d987890676009a0e9c389202a074a1c4c389066d07c622281f102df195c27881c50a9e16cc0b78682872f162c0f6439586723fcc8518e64871f2b443668ace87132b3c12a86cd15a10cde4bf800715890c864ce8007164d0c6e58e86c716410bd607b820f09c501d622d807485bb0f6c1cd42c38d9a2d5a14cc9bd0d9a26ea14acb9d050b1b345cf42598772097a127c5ad0b4d07d63cb849503e9093634183d5098217ea116c635081e117419c85370d05081e0b88206844b11fc7e7421b8896111c4ed42178da6440a101cb29000e267a100c3a1169107ee365898f03f61b4c4c541fb85e21b444c641d38da6074a0facd830f2d07c60f8844b089a2ba20f9c6cb0da22c120f8c985088e261a0efc6d30da227aa0ebc21f044e2aaa0e9c6d11601070e3299086836f1b2c3688b48836b1b445a24145826e04040f8814503ea07cc6cf41b187be02942c5855d0dc906467f48ef482eb0bfc0c84165861231a20afc479042505461ef859e8297117419c814b1e7105362af8d7482970e1405d816503bd037e7e990fa81bb27dc0ae8a0e81b300440e140c9810201fc00d40338a1237b42ce401f80663c0480a801e816b14c40134047808e0216117822315f5011e56682251769007e023801f163600cc0dc80c90142099406e8187145203945a9815b054e08cc2318bb9203a1c5470b87330c2e093a00fc033008e12d402380c90066037400f82ab05622c2a00fc03308c60374042908f0066118c17a80a11dd615f40dc818702b60994072849901921a54170823304921cc476b85891c2e1e7400f80df0712120424d8f37036e295a042c46320f9011e0199011008e2e3c5668bb501b228a2023c033008e2c948088ab5167e054450740478066404417080471f76032401980a104ca039470b8617010a295c5018a1b044e08cc11d4085810a2afc57186bd095a4394398408585620b8404282330d7a)) (q (ReplayFast.packedGroup 6 0x117415c8e0483eb074c55e900312fd074632a903c829b12142134147806e024c10d81470da226344e4816b0b420eac4e941478126086c0e8803712fe26f44d8868f1366153c09b849d01660e040a389a11eba196404485a10b6613a43bb8779219e26d20a3c0b31cc61c6437583c309d103e61e48093136103ce4d98007171100de07980f90c320b341258e170a120bdc1898697202a16bc2318623069607046c090751eba090c13280c5006d03e607981470da61b440a6833b0b5e077c073844b01f22d1405182b106c203ac1a38c0e829b051c0798efb0c761b440f48d8b012626bc10d847101ce080a0a3c0f303ea13bc2d7829503be001c1ac80e7014608c41ee834703d6051c3ec8bbb027e37ac0a68da0868f0d1c19c845d070a101423d4231963e1b3458e41f58f1603ce07982a907f203cc3a4412590062e9a079c41901e600a409283a1031b063436180e7164106360738b1e824b07d418d40f3883200a4051844b093a03cc3538797024a0f7c361823116b2153c0f683a70522157c0c687771bd60462118c2e9090e00a479b9003077a1c540728bab0ff60e52079c245083200a4051844b093a108417b83a11e02385c12582650f0a0f0430b862d0c5615ec072800b05ce00648018f570db60c3c0ac817d05360a7c15082310e2203ca092c4190052112c3538797177e040c09287170e1e0acc079813301d601e42618ba8883300a4073841904031b443658201042d106601480a305621064014844b093a0e84132878501ca175a20cc2b10da21b2c014844b093a1a9c3cb810321f214e438b80eb0e1e304c09980790985105619c83f11f3d10467ae8da10cb202242d98d75080a38640a9440b93020f244c14409861e3772203c1df1e5d0896181822485bb160c16e4151836205421bfc48b107d058617f837e813b02740b043ed902a0b5207ec4a301f9026625180988113136c04441d18faa0b520e7c1d3156900961228024815f091405740078716001a027c30f009d073617484688217042c0e881cf0399042e734810b1d4d0f6e3498dc302c90f2e3ef8d3a875f16841aa437f861a0c2456941eb83d62ea20f4c3df0b763bec32781e8858f2e7c3c08ad0855b0ebc56742758b6a2b2a0fbc5bb0cd207dc2808636844f089c417425586220a7a108c21d02ba38aa0fbc5bb0bfd07ae3668ba6833f0c3c0dc881882ef0c4c28341318d2e0c4c11c82ed033e0bb40dc80a5011a05840f5841f02ee006a073c245004a0f2c0738015012608446f18475059a3ecc3ea821b076208b409882550da227244e981f7135d095609880e7002a0f2c0498245004a0844166822d1f66086c1d887d51bc611d44d889a1136607de08483c904ba11147a8413181ce00541e58093048a009410882cd045a3ecc10d83b11df618ec09886d1180a27640fb89ae845b13d44f0421b92d61b444ae42118796039c04990150551072e4f186cb136d06fe4b686cb12b9050610d867281cf0f2c12a8245004a039c1f682a881cf0f2c122802501ce112c22681410a9e0f6c11641418ae6046435785bb038a1044368801c8233201436882ac81cf0f2c2b98245004a046437880e507da1a9c07381410da21b2c17f8c13058e10420a0c245004a046437880e507da15cc35380e7094604dc402883d21e20f9413d830d060a06fc2038b590f261ba40a082b704ea1e1c3d9837f01d2102425e818d0656072a073c4a30ae6108407880e70da21b2c1088b8681cf128c2b9840b060a039a208c57307da307a205c41116b21a845a841bf85de2d645d582b701e209d41878005176606fc08184151e4e05ec31d81a8880f09545df43ed862616ec7ef83df03d10f2e80a82f1202a09140128e370676077c3cb81190de2379c07280ed07961b4436684e7173a2e9c046801b058204fc0bd81e285830f9408184a3026e19c412687150e2e050437482c08797077c60283b91776306c15a836087731b4c2738ba9028e2e7a1d8c2ff060a26821d6c3dd08d50dce04680c907ba034c05f85a3003502360df80bd01190d1e1ee8f3882ef02fc0bb409f87ba027c04080bb08e60dda126c30504990bc607c81de858b00a43a44005846e0e8c002826e855b1b2c60942a98aee26fc36889ee8507102c36886cb17fd09d620e86330c4e0d9423c815303120a0a0ecc33907ba0dca0d6c03f0df905860dc82ed02c103d61a3816481570aec3174025815e10840e980ab004a03d417e86d10d9640544b589ef1f66045c4d78f8102121c5438b86e9035a0764197897883b33ecc4d78f811dae1d341548154835b04dc24e8421180a276424183e504be09744e980b307660ec43a2854f058a31946518327018e06b461740f5804a02ac05781d312ba0c2480a89bd0aee26fc7d9813105321c5419787230c6a1a3c4ae8309026e25bc0d982eb0dc208c417582ef02323e5c07a89b1011e09d42b581d8826326d41f28483084200744ae8137093a0bc47d989bd13420a6434781090e2a1c5c3a2825d0dd2097c1d889b2804b02ac05781d30126009408c82fd02621b2c368809308961bc407283610556024c2b982ad058f120c13d42ad98263ecc5b841318da2024c2b9844b0d4e3ecc50f8105055615cc378839701ca27ec09882859fc20552012c0250232024a012c02506123d0438b870f01261bc407280f30ae6) (ReplayFast.packedGroup 6 0x1dc0ae821d05520acc353811901d604345df802305050436173861d04a6043439841358742203a086ced701631c1c14140298012011404983a10012011401481ca8127138426c40458f160024057810d0162011418f881f025e024c4e689a912e6261c09a82a3133104d60aa874d1dae1c1c4b2412f936e001c5c6410d801202bc097810d002a086416481c50b6609a41ef820d09e2195c258808f019a0fac22d80191e1610f2097c009015e04bc00a820d038a08640d885a10b660be413481350da2050425181d90562052c0a38ac30fb22bba0a5ca9b0fb229da0a3c21f02aa0ccc3a690e516d505063688009015e00540d8821b13f6281c50f82b102aa1d343938628826b04d40a08147062a25fc55e87d91591051e4b78a6f0fb229fa0a0c9b3169a1f645cb4135a1e225744ff8a2d13e6289450b81b3089a0732097c009015e08b4003812f0da20ac457b8bd503622a845f981550e9a3b5c3838a52825f001c0578bb1171a06c454083df0d1e2b2c0518a27026e0c2413a87150ff642d41198b511b4210446ba8ba30abe152a086cb190da22cea082c1b5163903e6159852a81e72e8425b87810fc23c041e0409b8612026a071c13f0da60b0a04fc54f05e9023e0a985ff0c0616cc1e74077836e1efa01bc457042100961ef815120c9002607c80091c2e185c17b8037093a009403b82c50e92395c066844b0f0a03940b081030a56023c09282b10401023e241851c80ef002417b8077019a039401b802501f2385c30b808f0da60254071809f027d038e086899d08960aac1b04095826a0bdc06680e51e02009470b86171422089c4b4809f05c208ec119813e811f388417b80cd01ca3c040128e170c2e1274210801d011e027c04a81f4813f0bdc0668e210496385c28486231e021a541888f5d030a1bbc1c98f1b013d025604a89b3162a400c5a640958e0e1c64395809501c6400c53287811639038e09f878114dd025623089bb007225ba047ca25066e10d203bc009006e009407c824b1c2e142430b82f709321084710862301e61b4c190810500ee3604191844101420e7c0728019021a3d5c09f825505ae1d4203bc105004a0c8409a8e210496157c70b861708423d7408b813f054608cc084810d1f0211c407287170c7609943a086e90d721adc04780c5019609fc168847502e2038c04a80770682097c5f48bcb07b62bb2079c0f9035603cc00480f91c2e185c24c8037093a108471090f5003a12f43d78ed7025e3d746c0839f01ca10d45d38a25171612dc564412f8532001c41a8a2102ca2b1207cc009074200dc24e8421025e00a40a380f90d96263c4e58e21028205344ea40f9801200dc0a383a1025e00a44df897f136226cc24280f90855051e00483a1025e00a40df412f8012388400483a1006e127418f80250126051c1d8814b03a6055c4cb8995025e264a0e9c3ed081625f40fd898482af0c7c1d080931c2e185c0e9810d01ca0b640ab85430b6e18020e9c49d1346269409789a68297024c21083ed01e600744d080f904b1051e00483a10126385c30b896312be25841e481570a8616dc128842f086904be223814c821b1af483d8f80801300dc24e8009004a043405181df0896051c19d81030296074c3698ad106123d0438b870f03ae3da4072812f07ba07ca0ebc2c7150d074e0818b0117762d140e982b105c203940ba8f6903ad052e004810d03be051c19d81030896028c01b86cd090e1b4456783091e82097438b83c70e1e052c7b480e5025e07ce1a3833908ba01e40ff414b801204340ef81470676040c243844b0d9a00dc3688acf061209741e380a30295051e00481df089600dc012849d08420cec08181470772303c5a280eb03a72eec2b68b44828f1b3424386d1159e2c745d380eb0c3a1e92086c00905e104164b48007147100260048037004a04140d882a90c1604341008f5f03e60ac410f81750d4d04360048105055200dc01287bf00d2046487880eb0d4e058413d4105801200a41544009828e0f7c0518037093a108401281b1021a1b440348c0500123d746d086590112168423a8d7502a61c2c30b810503b243e40818ed70e9a080c0e98b3106aa29aa0ecc98d13a60d544bc41058da2009410d8a071496284c4fd839b21760ac43c7875502a900263688421180a009424e810505fe07647a081031dae1d341018b0f03a600245354203856214e40758aef02aa2a6a082c6d108423014012821b140e292c50f8a1313f604142fb82ab050907664d7898d133e096c4bc410d828e00dc01281b107be125c051842100d243c400e810d1b421964044847508ee35d41d4855f02a60cac385861703b2080c5cf89b3162a37ac5cb42038406090c5688b1f10762ea2121c243162e3d841f284e4848742cc6f587f90a3e2b22101c97f137a26444da87070e26152a0ecc21b145a282c6f58a24821b10840a38069003a00dc012849d0406090c4d98b4d162a0ef45cb40698a9e0f7c05184c30672117479c81d900d204347864243806e051c10180250362127421090f1003a0b0412189bd163e0ef45d442c1804a26845a78abd160e03ac184827a84871a3c09b8025060a3e0438a824305822b2458b90d514fd090e4bf899121aa25ba101c421022e00940d8821b145a282c4ff89f3142e112c41a848703660c0c15381cd144a)))) (q (q (q (ReplayFast.packedGroup 6 0x91636782a2806b072c11d8245024a06ac01a824e872b05c40b981e304a50c8e19181ab0612093a01ac03504850e4e05981ca828b007c1784015828a00521c7c01f03e908f6224838e802b040400a823d08850e3e15880eb06c10e1615382330c3a1f5a07cc2f901660c6a060c1ab01f20a92031c3130372018c05082f301823f421c1c3b505e90de6282850b0c050d660d5817305490d2e1bc85d90bbe17c476642cb859640a205dc1ab0e0e072a031c13100c50216052858b07be02ea003c0070109011e0038046803f001c00f42d5800e0b521a3c00707a1068600381a08677001c6be4339800e3c0a19bc00721b90cd600390b68663001c80d4323800e3f2a190c00720150c7e0038b748637001c4b34315800e25d2186c00714c50c0e0038a0285f3001c4c442f7800e2bf217ac00707a50bc60038c2085cf001c5ed42d9800e1b52166c00708a50b1e00383d8858b001c1eb42c3800e113a160c00708a90ab60038c008553001c55f42a5800e2d4a151c00716fd0a660038b80852b001c5234293800e2e92147c00715d50a160038c0a8507001c606427b800e2a7213ac00717dd09a60038a4e84cb001c5d6425f800e305212ec007182d096e0038c1884b3001c51b4253800e286a128c007141d093e0038a28849b001c52b424b800e26e2122c0071191090e0038b8e8477001c5da4231800e29a2116c0071335089e0038b348443001c59b421b800e2c6a10bc007168108460038b42840f001c4ee4203800e26aa100c00713d107fe00389e483f7001c4f341f5800e2a9a0f9c00713ed07c60038a9283d7001c54141e5800e2a920efc007153107760038bf683b3001c5fa41d7800e2f9a0e9c00716cd072e0038b9a837f001c56c41bb800e2bca0dbc00715f506d60038ae28357001c5664195800e30220c6c007139d06160038a3e82c3001c5964157800e29620a8c0071771053e0038a5a829b001c5ee414b800e30920a3c00715fd05060038aa8826b001c59f412f80e601941bb40c1837242b477540118022003c04e80c0824b001c5db41198a021fba086c6990d36009a085c2e504460ad4845410582e604246f740f982e63a0207ac2c9052503be00380ee81e7001c15240ef957e2d9c02f8a72814f001c5a080a7066a2dfa073ce770fbe3a32049c0070125038e003905681bb171c7c540cd800e2a0c0ae8b1a8163001c06e40af85e6025e0dd809703c9029e00390a0812b001c5668a291736412c5dc4093a14a296a03bc6530e1501d609b82e90d1e08cc8278e6280d3001c5fc406386261a5c24b806301460bcc05386dd10523baa031c2f3073e06e478b8194808b0e7c07781dc806f04dc07a401585460052017c5bd04ae1734343402980ca0452012c2e1055e00ba00ac2e120d1002e063800080130b9c0ae82b304a5001e0128029008a00240039015042d001e00480450d961b4c0128bfd093e011401280090e920ac401480151e020f0417086cb0da6001c17b8e17019a1e1472b800b0c2e039417f8c110aae196c29587d901f62e1402f8b03061e05f4232829e801300a40038015038a0864164800b0a6600246f380af0cae12c41068036802b00540034045804a018c0148045202a0c6a031c045000e00a401280091bce02bc58e8b1504320b2472b8b171416083458383cd049a2642022c0451c52009401482c51e020f042c68749000e0bdc70b824b019a1e1472b800b0abe03940928483089a1f6436d806300d21b1c5d083cd097a0cc43d8406982fa0c3c32d86231c522ef418680f901f619b414f867f05ae10fc10940638b8a05840318bbd159e2e74156824f036602cc38c872b040e151a031c6c701e607c2022c245000e00a40e2820d0962195c10c82c9002a002c29980378146208a003c029004a002400380370da6405459c4007801200942e88029006e1b4c00383830c323c0457a8bf1153e0bf410f89df02861d3476b87070129001e00389de806f002401285d100522ebc01b86191e022b2c54081b304422e6430c8acb204e289a01bc009025d00a60128009099600a46f38037015e04143698230806f009400480290676132c10c82c9041a038c32b84b1006e1b4c368806303be1f640228c0e80c7009426580090052379c01b86d30da22c0419d81c50b42103c1ac4037804a0024014833b09960864164820d01c6195c258803703be1f640f580458b9e11643b88f0b019900de01284cb001200a46f3838f067607142d0835907560a52014c4e70da61b4460d4025806e009403180150051009602280090126005403480e70362182c03b802502a208a40ae84bb0bb501a601b8045001201d4034818c80eb018c00a812e80d3011401b8009107a005412281b10c160b9c35382a90146172c0a880250566057425d845b0a9e01a40f68075029e04641ea82b9050e03ac3ec8e6d021602c4086410b861e042c6e287631c7a39b42c1813b0d62013c73582d7051d02c630e82530e721cd43a587ff081a152c195855f0f1100de0228029002a00dc36586d101620e8458240b1806e0bf40228009015e00a400a81b107420804154860b043e050c3a68ed701621a9a01bc029002a011401b8134821b192436b880b0fd100de0228029002a0e8400480af0362182c03b80250976043422c8036821b011400480af005200540d883a10c16) (ReplayFast.packedGroup 6 0x7c0098407033e1b3c15b80350efe07ac2b3822b005d00d62e5801f008a01dc203819f0d9e050c01a85e1007100d600980f50b96007c0228077080e067c36781430f3e04241278101099600bc01c85ed1bea39bc1ee809d0069050e2e5801f0996379c3ee83590b96007c73f85ed1cf60f7401a40f5827e01de02285cb0026007c265820d1b42196415b847508ee101c0cf86cf043603d422e80770d06095c318803507ba105207ac6cf04ca172c00f840700260a4c00e8deb0bc21d0c33f8ea4808b172c00f84cb0bd208bc023822b03d6027410d80f50526050c32c811b0089050e2e5801f0996011c117822b03d6027409fc2b9002503d62e5801f0996379c13281251bd6092a052c6cf0ace15940f58243014a03d2084c01f048a0a9201cc117067237e2017c117067237ea009c1c70d9e00bc0f585670b96093c09b801f099608ac09f81090cb2072c0c8801303560e3418480391d2a086c12387288027172c00f813f005e132c08486590322071c367820d04ca07ac1158567049e16f40a181fd1d2a37ec11a824b00263d5c0aa819906ca132434241438206092a084c13f038e1b3c01781eb0b9608ac2b3824f003e132c15281b91bce050c084826483730d646b48e810efe412407b4143838e1b3c01781eb0456159c0a183311d29050e2e5801f0996379c09f802f0b361dfc1ee8331022e380c2f68e06827f172c0e386cf049e007c26581c504ca3d7415281090662050a017c1c70d9e172c00f84cb027e06ac18985af037200bc7ae8fd0805f071c36785cb003e132c09f81ab1bce099404e821b049605540e4802f052600746f585e91d2107262e581c70d9e04fc0d5801f0996379c04e824b02aa099410d845d052637ac30e85e10bd23a6433d8e928287071408b8df10bba382209fc1c70d9e172c12781ef027e0bcc050801f099607247ae8659023611443768f9d0a52050c3a88684839307bc02380f306b20e4c7ff413f803e132c1c682a50496040419880471be20d6409f8e76838f172c00f81b7833e101a0ccc2b706ca09ca03bc62500ed065612586c50401064e0aa82af0495005611982ff05620b8400a40098ffe03ac39a800882ef15e42d985fe82ab0ad4159821a81bf037c7d041438ab60c92089c28700e21d840898fc30cd641aa089cfc30cd60a1c0388fc103c2417c3cd84d102261ee42368f651e1614440a18f4f0de20cfa0a1c01f09b613440a181c9000e16540a2c5d9069617b42f38ea88287007c26884dd0b2e18e2089c28700e20384089413f80e2417c38090751b4904d63008006826306643db82771cf104b6367800680df01bc7d3409d813a1a5c18982390c4205dc09884df1e0a16f441240ff85ca0bac0f54063803e018c0fd40b7877e06243ba4063803e018a047cfdf011d018e031815681570f843e740a781fe18ba031c007003e04941518063016e0aac17d801f014e09747a087171dae1d043a680ab044608a417b836f03e902ae08082ab05f6007c0a1831901560bda053c01f0d420bdc05381dc816f007c1518101024a0aac17d814b203a1c5c76b87410e9a02dc18c82bb04fe0c840f381dc816f007c09280b7045207d205bc01f024a0a8c0a5801f04460bdc7b5816b0b4206241f38fe704b9029e11180b680c7007c09282170546001c03186af025a029c16c412d8556007c07280eb050a124c196839f04ba07d427590d1043e18ec77d82f6814f20247a9801f042e0b84119810105560bec053870d0e7e1d3c096827f0326422a053c01f042e0b84119810105561ccc35e824902b613f409a825d0d42029c17b81dd0e9a3b5c0b24135855608f4868863f0c3d029e00f86a104320bdc1698155030e07d2031c01f024a085c17082a30466040415582fb026e052c1cd84af203a029c38a87171dae097439986e10e821d3413f908b00c6064c8264063803e0394075828509263b6c1cf8617038e07d2003c01f00c6097c265823b049a04d4003874c826b05140ff810b1bce06da003c007027e07fc1268ed703f23cda031c14504760b94003813f03fe0aac00f84cb049a05d402382290b5e018c0f24007803e132c106823b03fe19641268195026a0ac40034195832a08dc00f823b09963d7434b831103c619640ec824d0b4214d438f81e506aa06dc0fe82a185de0e8a0cac195003e132a0cac23b054209340ca828b03fe0adc09a820d000d07e625681d8800f05141728006832b07fc0fc8135049a051417282a1041a1964003c25f023605d411e80070452065402281e485c7177470742df821a0702140c6d90482045211ac30f196507f6105803c83cf12b417f82bb05c60b840fa82170df61914410849105ce0a8c2bc8381203a04042fc87190e2e097437587411fce0c74140827f031606243ba86b102e2150c29e83c70469050e17f8de30d423bec236825d0c7605d428b82bb05c60a146b581f5008a0a8a05bc2ff05ee02cc383805f0e323b5c0fa872b0e9a050c8458217057a0b7c05b832703fa052c2d0832101423c947e2859103cd067e09282b505e208bc0ee81570996067c17b90270e0e0af476b874d2115067e2d78de704ba05d417182e103ea085c0cf806286030e443fb8e5b058d0bf617e81ab0616054217ec30105fa051a1cdc6910d1e052a071c0e303d50abe157822c870701441da8d990705)) (q (ReplayFast.packedGroup 6 0x1cc0188041002e01f2020c75f001635140288d9b003638b429680551c263f1c03987d304120a340068041017a1fc42f9813b009901060068e250082002c6a2803100fa01440628d9a808300bc715800d1c4a1bcc3ca81090581005e3798795059a1084721400d803638b4282800b1a8a00bc715800d06a2389c16a8127025636f47118049067e0fcc33b8e350e12108c3b58795058500361c5801b1c5a002c6a2835106c60cf47138003001a384c0cb85271c463d640058d45005e38ac0d08709024e01ec3b38dbd07061be409c8d9b1ae6005c0418090801b006c71683511c4e002c6a2802f1c56003438081348037002c6a2802f1c5614fc69d81af0e0200347118e351f1e0684713400d801635140178e2b024e04ac6de86131c45002e0178e2b01a2002c065836b06a638b4713851b0036010413c805d001a3784089828b1c2638d403083490ed61e543d382c322160fcc30385e51c65003602e819901960d4c713836b1c5a146c00580d1000600bc715800d023e1dac3b68dbd0f2a1f2c20982c31c660fcc27985c30a82142c2f18e2e80bb0e2c02e80cb07160d4c713836b1c5a146c0688003005e38ac6f0800d0ed21e0c16380cb06d6033a02ec04104f2006c06583531c4e0dac716851b00160344001802f02260a2c7098e3500c20d2406187690ed61dbc3c187a70e4219240bc82c70d5e07bc886404181960d4c713836b1c5a146c020800b01a2000c0178e2b00ba36f406387690ed61e0c3ca82c307e6100c71990fb071617b4163405d80ba0ae400d405d8036032c1a98e2706d638b428d80d1000600bc71582671c6613cc02e8de1001a1db43e585ed0a8101760328f0a803706640178e2b1c46048c0948de11b7a01947858e2300ba00bc7158199025236f40918de101b6032c1b58e2d00160d4c713851b018e1dac3ca82c307e604f409d8065008202bc75181390f4e006c19580d1000609e411b826f0a1e104c1c58fbf018615540838e3522161814220813080bb00bc7158199025236f40918de101b6032c1a98e2702760104032801b0ebe018402e8e131b36022c1468f0a8333032c1a98e2706d638b428d800b005e38ac16687991e7a031e00580d100060d0c1da80c71b35042620081391b79032e0658e2481af3f2416140cb8016034400180c70196366c6b9839101ae0664713835f0211066602e83b503320d1206bc0d10006035c1808e2706be38b2005c4210015067e0178e2b084610940cf8e34838b3e6c69d41c187fe3df477c82c083731bd403e419f8516378209ac1a11c6900be017811d87c200d2084c5ed1c59030e3818e3107660d1a017c0c31c4e0d746a2819f021238b469d81af005e388c3cd8de1026a034c0518139023a0b5209ac00300b21c0c09a40c3833e04241a083770016067c084834106ee108471280031c5a030c6cd805d1e2212fa061c421021238b428d80c31ae61fdc788875900c23cf4709834300b20ecc718419f821238b41b48d45033e06bc711419f86d235141a78e2700ae0424716851b000619e422d867f1c6a38cc27985ed0a821f0c79e8349085a37847e18d3a821304241b88d44821304241b6800283333d1417a4109806a0d6c71383671c4a172c08481991c5e148413e411d823a36f20ccc5cb021238bc2fa8e3107660b147a28e4883230af419340eb85d6057415980eb0c3a32c41bf41818e321c6c38e86eb100e046435940b58d1a1a2c05a860082df0d041bd413f85260a540ba82ac8137129409b8165016604fc04d415582ea0c7a0a1c30302ea06ea09fc7150e321d1439583bb0449046e14186c5052500de1f28037039504661c0855108520f1205ac60d0169041e298810680eb0c1403a4037895a00da084c0310675002e068800a804b088c01240c1862610ca052c48b039902766f3809c813f1884292409d8962027401a85cb1b42018a04ec20d013e094c052831b05ca00d404e8251065a0a5424580eb040a0e1204fc0a505ca027404f81cf05f206d415884ad006a083419682a9051e08cc79b861d218d027e04f80a50d1e027401a820d03620b5406080f58e0e3b5c3a6810a8183058400a81d2814b06ac0528034817702ec12740a5813a086c174824f0962368419682a503960a4c30e824b04660a9c08080eb2002059204fc20d013a0ae401a809d09e2060404f409d82de00d203bc04706321d3476b872700ee07cc1298629060501de077807705f23fd40da40778e0e18a40f840478452088c18640458c660e2201ac013000d00be29d852f06ed004e00985cb003e00bc265803520ea19dc7ae81c5022e0ce402240358b96007c20385cb003e132c0178f5d038a045c19c8035008b01142f782e2808b37f42ea8df8806b172c00f84cb005e3d740e28339022e011c3e8819f1bde1b3c1ac402f8026172c00f84cb006a19f433b8529005e379c10682190fba011c16886d9008a101c0cf86cf06b23a0c34f8e81070e0462022c5cb003e06dc2e5801f099600bc6f380350efe011c3ee8219041a1b3c05280c0805f004c2e5801f006a19dc33e84cb005e01dc1888da1023611d4203870b033e1b3c10d80450d2e14a41cf80a105e6193416587a9038210e203bc02f027d01163bf87ab100207aa017c5cb0026007c26582b70f3e101c19c819f0d9e00bc04e80471ad20d646f7402f8b96) (ReplayFast.packedGroup 6 0xa92008c013032a00443ef833100aa0a940e5824f0046040401a80711be637d41d983b51bfa01646c9407180e219ac82f8600804705c4747802301cd00be017801280470ecc1da8e9700b236c2008c3310026008c73b8055054a0544125824f06b204046f88f650022021436e882102d900460e5824f04960a9480e80350e2a1fec38e81011be2045c2558cd104da0a4c0448dcd0de2004412181eb0aa20ff4308408981da04e4373902d01a502160b380cd00050156198801305ca0212011c33100ea004c15c80350046022417280548113004c15281510496093c00880e504c6432c03c826080230cbc149824f203a1c5c37480b904ca1c3c38e81370202072c25580a10b223da412185510022372c865819b0a9e3742008c3f707f604cc03c80d308b6004419f8e9c804700d415c833100ea004c04482a503960544125824f03d6008c255901d026e06ac38a871d0ff6022c12186110ad615441f1808f01220ff4183811a812304046e98db721963d9403c854f1b5634ea047c24f054a04040728e4f0a560fd4149408b814638dc378808d01da099c13184170c420eb2044c01301fe021603a805586321d3476b80498026007c01586c5012608047fa8068804b0adc329862701d1004e012801f03ba052c092839b0026018c0fd82b5003e0fbc14281fb02ae015412e80f105ee16b43838ed70e9a01240c8908a80ab007c0ab8449069a0d8417380e50de1010632f8edc804b010400f821703ba055c092805505ee1c1c76b874d0049015600f81fb003e085c09282b102ae06dc1f08645071e08a40ae805500060974025820f0f56116c1be40839faa1a0a03ec829053a180a002c69b05b60b3c15b8365000901ee14880b480bb038c114800302ba017203bc22901c500f60de8159007901d619a8337049d01860a881cb0b5a06aa02fc101049d002e111800a80bb085c023c2110d8a086a00cc3e1002b07b400a8fb30662006401dc0c10ab207da00cc01900c203fc357803f013a00ec0d58047028500ee191801900c203fc04e833900760f0c03b403b8d1e093c149826503d6072c152848b07ca087404d40158032018404e86af002a00fc6c58f5d0b4201d401d829503be089c0eb828f0562017a01dc03b03e609a4075825080770174158823d007609ec02f827480bb08c40b081cf00ba0cca03ac24f0526099410d81cb0356040c245861d2176144c0b2401d8526099410d80eb03d50056357803f01e60064030809d0f160c8c00e801500ea073a00ec01d049e0a4c10d82a501320ef203ac01504a208c402f8160802b1a3c01d801503e609a412981b3052a11240524015802a03ba01dc1bb051e08f4181401980320cc404e80610d1e0dbc01d86af007e01cc00c8323022e0ce403a829305ca088c09f4075806e093c0c2826904b2094c172822307ca12940888c97073100de04c81491dae1d34085803680e701cc0d5403784ca00dc121407383760a3c18181bf069a06d2037c17700cb1aac3ba4019813a19140448da10cb20e34236839f00323d5c0f6818b030608fc12a4061813a018400f806502ae0a1412e85cb00c6191400f838d042e08f40fd406180c2019600f812480c3007c0ab838f0b96018c1148d8b1eba077433082f680bb073c10f8230805700ac15240078bfa051400340578c0201bc1bb405585c205d2029c65f0d05014632f81a8809b011c0d5821d03d5012611182f6807709ac01d40418026018a01fc201007e0c54020824b009208b417c801f03f606cc18d809d040e063407c807504060ebc7ae404985f2087c18d809d040e004c0038fb3031a045c101833901f2364c6da810480830b540f48034807f080416a8f0103f600fc16482d304961f9c096403f85aa00ec78084068077021437281d107be023c0254031843a0574001402f8d8a01a2016c0e5209900ae3628298803714d43004017807600fc165400b8d8a051a001c00b1a8a000c711800d035e38b2006c54f0069000e0018de1003636f40058d45005a00347138053005e38ac090802b06a238942008017058100ae005800d1c4e000c6f0802f0056071479a402b8016351400d8dbd001a389c0018de1005e38ac09082cd0f321c140188e528037002c0068e27003607140058d45005e38ac0018de100a6048479a82cd0f421bd409c8d73005601f2018c2790795006e0068e27001635140018de1005e38ac09083511c4a07043f5401783721e82006c00b1a8a000c6f08053005e38ac090842503420b3471a87991e7a0d2428d86771c59000e0058d45005e38ac0018127025636f400b8e228007002c001802f001a0dd41ee82d4802f006c01880168037000c713801b1c5a00bc71584231eb100c60018e27003638b43358e130a4e002c6a28057005e38ac0068e2506921d9c3b58efd0f2a3df41618e3307e6099c00c4017805e38ac0058d450006389c00d8e2d0cd6384c2938057001a389401887e30842005a018c0031c4e006c716866b1c26149c0058d4500ae00bc715800d1c4a067c00bc34900821d9a001c02f1c56002c6a2800d1c4a006c71683570006005c0938dbd027235cc1c8800b005e003400d8e2d06ae01cc721800b1a8a00bc71580170256388c0068e25003638b4018842101ae0ffc3f540419dfa3df43f54017805e38ac0058d45001a389400d8e2d06ae))) (q (q (ReplayFast.packedGroup 5 0x153c01c400987c209dc6d590ed035a106c3408056800b000402683e1003e0044357809d032600fc0048f5f028600143f28167041e06b43d58056800b007c7af8003016205d40024011801a002600083e1035607ac10d88430061001613d8031044100060f683e1000200ec0054001802205f418783e1000208dc0128009000a1802004c54905de0b7a002c0110002001410582a08003362c00f80010c8a038c009855f07c2011c0b480870012070c2a78601031211743d140018a9e0002004c24b03d6086c149854b0c3a0022000c2b7002205f46c583e10c020a4402c80230fe200740e1818b004e00841bc800106ed007600883e10c02008c3f8820b00b20adc144817d1b16004c3228169005200ac16a800d003900ae2c1815301460434027824102760dca014c16907c219fc1bd800180020034066402380220f84300820b05220a1c15b828902f605f400f845b0d063e940ed8509080a10ec3b2804f07d60bcc019808d015204ec19440118052004401185550bea00ac2dc82b7061e0f8400f845b0eee020c11f829f021e00bc1be8081013e0322017c2b7003e3c6c1d2804b06e6191426a40299b16004401185550bea00ac2dc82b7061e0f842598777005e009c086823f053e00a4307867f01be0e747d0402984820a04014806b008604ba017c01307c2007c1df82dd0a1a0b5402e801c80570f8432f867902b20de429b402380220f8401186770c01008e011830f04260b5c00883e1053e00bc300830f0cfa063c015402f842a02fc10982d7022a0384017867d0c2a00aa017c3e10c01008e1f085448023004432e85b9081100461878023002200ae2a485f502bd0046187802307c2004430040238ca60a5a008c1890a1a03da006c00d006a0f8400f820100d200440a3814f0b8e004c172833700160ad40118141045205d4845825b0e9a197c76b80dd029202b407d80d500ba06b403e4023840200d40348011028e19140054011829e03d4009400d8d8a004a003c6df21da134426985c9000d002e01a83e1005e002c0a884ab049e092c15280750026407438d8807001a180c30080110b42142483186b304ca18ec3fa40118e36201c38b87410e321cac38a87fb07c2092c011824f054a180c300855f0b42418c13280110526152c10d8fe7031206ac1ac80a6802309b422c82b900f5002e01a81ed0022007c03b855f006a00442c5802b0016004a015c2d5014200d41f0801305ca004401786dd02b6012438a87330ff600ac18b86c5016e053402a82110466152c124811b01ca0eda02ac01f0126004c362839b1fce3e5c12d834d0235004608e8010805f00bc0e5402380be) (ReplayFast.packedGroup 4 0x25c2098664801f000c00281b105aa0f8400587750b42000400382fd0026003412781510356099412181cb026e03f408180b303020592005c16b0012070c00c80011ee10026002800307c2002c00a8177077e075400382bf05ae005c03e8186800f0efc037400580060f84002800b002a05dc1df81d509fe0192002c001071a00142a7807f000e0024000838d00060bb415b823702c600f43f382d505fa004c00f839b0cba0a6c07d8f5704e218d4039800d023600dc1274009800202aa003c07f0002000c1f090ff0f5a13743ba4005856e153c020400380020f8400280090016000c003801d098a003c00d845b06f5003e15b823707c2150c03690ff00b6034a003c65f056e08dc007854f00a2138c16486df08b60112001c0050002002400582b707c2000c007854f000e138a007c277098a00441bb84c9001e1f4a008c0670dbd000e000804d07c2000c00881a5034600842a78d570037006c87f4021800a0024005801d856e0672008c0050002002400582b7009a000c0088d53034e153c749401180f20014000800900160adc17e800d05de093c125815104ca1bfc2578103005900260028001009a0f842e586af002a02741c6863500c60ce408b8331007e03fc6f88dff0012000c0088d4302fe37bc1ac8143072a05cc0aa4011834e)) (q (ReplayFast.packedGroup 2 0x3640028015000e193c197862500120fa2002c00d0026002c0568005000600041f0824f00c2072c05d8095026e171c38c871d0dd60e5c121838102320f14132845b0a9e05ba005c00500060f8440d400980fa0b2a002c003000a06c41f0800b001e1dd41df800905e6116c2a7808100fe07b41f8805300fa) (ReplayFast.packedGroup 0 0x3500160314001800107c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26975 : (runProg 6 (evenMask 217) (s26975,get4 s26975 0) p26975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h64 h72 h78 h80 h88 h100 h103 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s26975 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1171,(R Z5226 u79 79),Z1171,Z1171⟩,⟨Z2151,(R Z5838 u112 112),Z2151,Z2151⟩,⟨(R (R Z2891 u88 88) u128 128),Z7343,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z4374,(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1383,(R Z5458 u96 96),Z1383,Z1383⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6184,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u124 Z3098 124),(R Z7573 u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z518,(R (R Z4631 u103 103) u112 112),Z518,Z518⟩,⟨(R u29 Z1557 29),Z5582,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2549 113),Z6548,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3385⟩,⟨⟨(R Z984 u84 84),(R Z4970 u76 76),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u45 Z1873 45),(R Z5701 u112 112),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2771,Z6955,Z2771,Z2771⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4088 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1205,(R (R Z5259 u79 79) u96 96),Z1205,Z1205⟩,⟨Z2189,(R Z5864 u112 112),Z2189,Z2189⟩,⟨(R Z2970 u60 60),Z7497,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4470 u96 96),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1413,Z5497,Z1413,Z1413⟩,⟨(R u45 Z2385 45),Z6268,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3170 64),(R Z7662 u88 88),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z574,Z4671,Z574,Z574⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5607 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),Z6620,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3506⟩,⟨⟨(R u20 Z1002 20),(R (R Z4991 u76 76) u96 96),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1963,(R (R Z5731 u96 96) u103 103),Z1963,Z1963⟩,⟨Z2787,Z7086,Z2787,Z2787⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4199 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1299 93),(R (R Z5288 u79 79) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2240,Z6012,Z2240,Z2240⟩,⟨Z3018,Z7518,Z3018,Z3018⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4528 u96 96),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1476 29),Z5528,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2491 49),Z6416,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3266 64),Z7803,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4704 u112 112),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1765,(R Z5645 u112 112),Z1765,Z1765⟩,⟨(R (R Z2649 u36 36) u60 60),Z6704,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,Z3575⟩,⟨⟨(R u93 Z1083 93),(R (R Z5021 u76 76) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1999,(R (R Z5791 u103 103) u112 112),Z1999,Z1999⟩,⟨(R Z2834 u103 103),Z7206,(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4235 u79 79) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1346,(R Z5312 u79 79),Z1346,Z1346⟩,⟨(R u45 Z2298 45),Z6092,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3037,Z7542,Z3037,Z3037⟩⟩,⟨⟨(R u65 Z447 65),(R Z4552 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1501 29),(R Z5559 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),(R Z6480 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3323⟩,⟨⟨Z926,(R (R (R Z4929 u76 76) u79 79) u103 103),Z926,Z926⟩,⟨(R u100 Z1855 100),Z5676,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2742,Z6843,Z2742,Z2742⟩,Z3639⟩,⟨⟨Z1139,(R Z5045 u76 76),Z1139,Z1139⟩,⟨(R u100 (R u72 Z2075 72) 100),Z5813,(R u100 (R u72 Z2075 72) 100),(R u100 (R u72 Z2075 72) 100)⟩,⟨(R u64 Z2851 64),(R Z7308 u88 88),(R u64 Z2851 64),(R u64 Z2851 64)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3888,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1186,(R Z5234 u79 79),Z1186,Z1186⟩,⟨Z2158,(R Z5843 u112 112),Z2158,Z2158⟩,⟨(R u49 Z2901 49),Z7349,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4404 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1395,(R Z5463 u96 96),Z1395,Z1395⟩,⟨(R u45 Z2334 45),Z6204,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3102 124),Z7612,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z531,(R Z4641 u103 103),Z531,Z531⟩,⟨(R u29 Z1567 29),Z5589,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2553 113),Z6564,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3427⟩,⟨⟨(R u20 Z990 20),(R (R Z4974 u76 76) u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1920 u103 103),(R (R Z5717 u96 96) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2775,Z7017,Z2775,Z2775⟩,Z3710⟩⟩,⟨⟨⟨Z35,(R Z4097 u76 76),Z35,Z35⟩,⟨(R u20 Z1212 20),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2203,Z5956,Z2203,Z2203⟩,⟨Z2978,(R Z7504 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u78 Z291 78),Z4492,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u20 Z1418 20),(R Z5502 u112 112),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2395 45),Z6284,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3207 u128 128),(R Z7673 u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z581,(R Z4676 u112 112),Z581,Z581⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5623,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),Z6640,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3538⟩,⟨⟨(R u20 Z1006 20),(R Z4996 u76 76),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1972,(R Z5736 u96 96),Z1972,Z1972⟩,⟨Z2797,Z7091,Z2797,Z2797⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4210 u79 79) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1328,(R Z5294 u79 79),Z1328,Z1328⟩,⟨Z2246,Z6032,Z2246,Z2246⟩,⟨(R Z3022 u60 60),Z7525,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4533 u96 96) u112 112),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1484 93),(R Z5535 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2498 49),Z6432,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 Z3273 64),Z7824,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4714,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1789 u36 36),Z5652,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u124 Z2665 124),Z6798,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3596⟩,⟨⟨Z1101,(R Z5027 u76 76),Z1101,Z1101⟩,⟨Z2032,Z5796,Z2032,Z2032⟩,⟨(R Z2839 u103 103),Z7213,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4246 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1350,(R Z5438 u112 112),Z1350,Z1350⟩,⟨(R u45 Z2308 45),Z6116,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3043,Z7547,Z3043,Z3043⟩⟩,⟨⟨Z474,Z4599,Z474,Z474⟩,⟨(R u29 Z1507 29),Z5566,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),Z6500,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3333⟩,⟨⟨(R Z931 u84 84),(R (R Z4933 u76 76) u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1859 100),(R Z5683 u103 103),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2750,Z6887,Z2750,Z2750⟩,Z3645⟩,⟨⟨(R Z1144 u88 88),(R (R Z5050 u76 76) u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2115 109),(R Z5819 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2855 64),Z7313,(R u64 Z2855 64),(R u64 Z2855 64)⟩,Z3853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4055 u76 76) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1195 u88 88),(R Z5243 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2162,Z5849,Z2162,Z2162⟩,⟨(R u113 Z2928 113),Z7390,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4428 u96 96),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1403,Z5479,Z1403,Z1403⟩,⟨(R u109 Z2361 109),Z6220,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7636 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z558,Z4651,Z558,Z558⟩,⟨(R u93 Z1592 93),Z5597,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),Z6584,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3437⟩,⟨⟨(R u20 Z994 20),(R (R Z4980 u76 76) u96 96),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1937,(R Z5721 u96 96),Z1937,Z1937⟩,⟨Z2779,Z7054,Z2779,Z2779⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4104 u76 76) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1254,(R (R Z5277 u79 79) u103 103),Z1254,Z1254⟩,⟨Z2211,Z5980,Z2211,Z2211⟩,⟨(R u124 Z2986 124),(R Z7508 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z317,(R Z4518 u96 96),Z317,Z317⟩,⟨Z1425,(R Z5510 u96 96),Z1425,Z1425⟩,⟨(R u109 Z2420 109),Z6364,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3216 64),Z7713,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4687,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1733 u36 36),(R Z5630 u103 103),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2612 113),Z6660,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3563⟩,⟨⟨Z1042,(R (R Z5003 u76 76) u96 96),Z1042,Z1042⟩,⟨Z1978,(R Z5741 u96 96),Z1978,Z1978⟩,⟨Z2810,(R Z7107 u88 88),Z2810,Z2810⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4220 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1332,(R Z5299 u79 79),Z1332,Z1332⟩,⟨(R (R Z2266 u36 36) u60 60),Z6060,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u124 Z3028 124),Z7532,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4538 u96 96),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1489 93),(R Z5540 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),(R Z6449 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3280 64),Z7844,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4718,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1847 100),(R Z5657 u96 96),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2682 49),Z6812,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3616⟩,⟨⟨Z1114,(R (R Z5032 u76 76) u103 103),Z1114,Z1114⟩,⟨(R Z2051 u36 36),(R Z5802 u112 112),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2843,(R Z7232 u88 88),Z2843,Z2843⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4314,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1356,Z5445,Z1356,Z1356⟩,⟨(R u109 Z2315 109),Z6132,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3081 124),Z7555,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4604 u112 112),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1533 93),Z5571,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),Z6516,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3352⟩,⟨⟨Z936,(R Z4957 u76 76),Z936,Z936⟩,⟨(R u100 Z1864 100),Z5691,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2758,Z6946,Z2758,Z2758⟩,Z3671⟩,⟨⟨Z1149,(R Z5208 u79 79),Z1149,Z1149⟩,⟨Z2133,(R Z5824 u103 103),Z2133,Z2133⟩,⟨Z2859,(R Z7332 u88 88),Z2859,Z2859⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4078 u76 76) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1199 u88 88),(R Z5249 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2185,(R Z5856 u112 112),Z2185,Z2185⟩,⟨Z2952,Z7492,Z2952,Z2952⟩⟩,⟨⟨(R u78 Z282 78),(R Z4451 u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1409,(R Z5489 u112 112),Z1409,Z1409⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6256,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7640 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z562 u76 76),Z4659,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1627 u16 16),(R Z5602 u96 96),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2577 49),Z6604,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3464⟩,⟨⟨(R u20 Z998 20),(R Z4985 u76 76),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1948,(R (R Z5726 u96 96) u103 103),Z1948,Z1948⟩,⟨Z2783,Z7082,Z2783,Z2783⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4115 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1286 93),(R Z5281 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2236,Z5996,Z2236,Z2236⟩,⟨Z2997,Z7513,Z2997,Z2997⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4523 u96 96) u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),Z5519,(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u64 Z2449 64),Z6380,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R Z3259 u128 128),Z7735,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4695 u112 112),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u100 Z1749 100),Z5639,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2616 113),Z6680,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3569⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5007 u76 76) u96 96) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1990,(R (R Z5746 u96 96) u112 112),Z1990,Z1990⟩,⟨Z2820,Z7180,Z2820,Z2820⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4228 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1341,(R (R Z5305 u79 79) u112 112),Z1341,Z1341⟩,⟨(R u124 Z2271 124),Z6076,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3032 124),Z7537,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4547 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1495 93),(R Z5554 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),(R Z6464 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3317⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4731,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1851 100),(R Z5662 u96 96),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2714 113),Z6829,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3632⟩,⟨⟨Z1120,(R Z5040 u76 76),Z1120,Z1120⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z5807 u112 112),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2847,Z7242,Z2847,Z2847⟩,Z3823⟩⟩,⟨⟨⟨Z141,(R Z4351 u112 112),Z141,Z141⟩,⟨Z1360,Z5453,Z1360,Z1360⟩,⟨(R u109 Z2320 109),Z6152,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3088 124),(R Z7568 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4620,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1553,Z5576,Z1553,Z1553⟩,⟨(R u49 Z2528 49),Z6535,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3373⟩,⟨⟨Z962,(R Z4964 u76 76),Z962,Z962⟩,⟨(R u100 Z1868 100),Z5696,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2764,Z6950,Z2764,Z2764⟩,Z3682⟩,⟨⟨Z1158,(R Z5218 u79 79),Z1158,Z1158⟩,⟨Z2144,(R (R Z5831 u103 103) u112 112),Z2144,Z2144⟩,⟨Z2878,(R Z7337 u88 88),Z2878,Z2878⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1172,(R (R Z5230 u79 79) u112 112),Z1172,Z1172⟩,⟨Z2152,Z5839,Z2152,Z2152⟩,⟨(R (R Z2892 u88 88) u128 128),Z7345,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z194,(R Z4378 u96 96),Z194,Z194⟩,⟨Z1388,(R (R Z5459 u96 96) u112 112),Z1388,Z1388⟩,⟨(R u45 Z2330 45),(R Z6188 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7575 u88 88),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z519,(R (R Z4632 u103 103) u112 112),Z519,Z519⟩,⟨(R u29 Z1564 29),Z5583,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),Z6552,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3386⟩,⟨⟨(R Z985 u84 84),(R (R Z4971 u76 76) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u45 Z1880 45),Z5703,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2772,Z6956,Z2772,Z2772⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4091 u76 76) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1206 20),(R (R (R Z5260 u79 79) u96 96) u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2197,(R Z5865 u112 112),Z2197,Z2197⟩,⟨(R u124 Z2973 124),(R Z7501 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z4471 u96 96),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1414,Z5498,Z1414,Z1414⟩,⟨(R u45 Z2386 45),Z6271,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3183,(R Z7663 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z575,Z4672,Z575,Z575⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5619,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),Z6624,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3528⟩,⟨⟨(R u20 Z1003 20),(R Z4993 u76 76),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1967,(R Z5732 u96 96),Z1967,Z1967⟩,⟨Z2789,Z7087,Z2789,Z2789⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4204 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1304,(R (R Z5290 u79 79) u103 103),Z1304,Z1304⟩,⟨Z2241,Z6016,Z2241,Z2241⟩,⟨Z3019,Z7522,Z3019,Z3019⟩⟩,⟨⟨(R u72 Z380 72),(R Z4530 u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1477 29),Z5530,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2492 49),Z6420,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3267 64),Z7804,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4706 u112 112),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R Z1786 u36 36),(R Z5646 u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u124 Z2659 124),(R Z6767 u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3589⟩,⟨⟨Z1091,(R Z5022 u76 76),Z1091,Z1091⟩,⟨Z2001,(R Z5792 u103 103),Z2001,Z2001⟩,⟨(R Z2836 u103 103),Z7207,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4236 u79 79) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1347,(R Z5426 u112 112),Z1347,Z1347⟩,⟨(R u45 Z2299 45),Z6096,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3038,Z7543,Z3038,Z3038⟩⟩,⟨⟨(R Z455 u77 77),(R Z4592 u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1502 29),(R (R Z5561 u103 103) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),(R Z6484 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3325⟩,⟨⟨Z927,(R (R Z4930 u76 76) u79 79),Z927,Z927⟩,⟨(R u100 Z1856 100),Z5678,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2743,Z6864,Z2743,Z2743⟩,Z3641⟩,⟨⟨Z1140,(R Z5046 u76 76),Z1140,Z1140⟩,⟨Z2083,Z5816,Z2083,Z2083⟩,⟨Z2852,Z7310,Z2852,Z2852⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3889,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1187,(R (R Z5236 u79 79) u96 96),Z1187,Z1187⟩,⟨Z2159,(R Z5845 u112 112),Z2159,Z2159⟩,⟨(R u49 Z2907 49),Z7370,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4415,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1396,Z5474,Z1396,Z1396⟩,⟨(R u45 Z2335 45),Z6208,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7625,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z536,(R Z4643 u103 103),Z536,Z536⟩,⟨(R u29 Z1568 29),(R Z5593 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2554 113),Z6572,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3430⟩,⟨⟨(R u20 Z991 20),(R Z4975 u76 76),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1924,(R Z5718 u96 96),Z1924,Z1924⟩,⟨Z2776,Z7029,Z2776,Z2776⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4099 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1214 20),(R (R Z5264 u79 79) u96 96),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2205,Z5960,Z2205,Z2205⟩,⟨(R u124 Z2983 124),(R Z7505 u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4495 u112 112),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1419,Z5504,Z1419,Z1419⟩,⟨(R u45 Z2396 45),Z6288,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3208 u128 128),(R Z7675 u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z585,Z4679,Z585,Z585⟩,⟨Z1712,Z5624,Z1712,Z1712⟩,⟨(R u113 Z2603 113),Z6644,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3540⟩,⟨⟨(R u20 Z1007 20),(R (R Z4997 u76 76) u112 112),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1973,(R Z5737 u96 96),Z1973,Z1973⟩,⟨Z2802,Z7092,Z2802,Z2802⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4211 u79 79) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1329,(R Z5296 u79 79),Z1329,Z1329⟩,⟨Z2249,Z6036,Z2249,Z2249⟩,⟨(R Z3023 u60 60),Z7527,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4534 u96 96) u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1485 93),(R Z5536 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2499 49),Z6436,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 Z3274 64),Z7825,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4715,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u100 Z1799 100),(R Z5654 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2666 100),(R Z6806 u88 88),(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3613⟩,⟨⟨Z1107,(R Z5028 u76 76),Z1107,Z1107⟩,⟨Z2033,Z5798,Z2033,Z2033⟩,⟨Z2840,(R Z7215 u88 88),Z2840,Z2840⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4247 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1353,Z5441,Z1353,Z1353⟩,⟨(R u45 Z2312 45),Z6120,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3044,Z7548,Z3044,Z3044⟩⟩,⟨⟨Z475,Z4600,Z475,Z475⟩,⟨(R u29 Z1509 29),(R Z5567 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2519 113),Z6504,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3335⟩,⟨⟨(R Z932 u84 84),(R (R Z4935 u76 76) u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1860 100),(R Z5685 u103 103),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2754,Z6903,Z2754,Z2754⟩,Z3647⟩,⟨⟨(R Z1145 u88 88),(R Z5052 u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5821 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2856,Z7314,Z2856,Z2856⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4056 u76 76) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1196 u88 88),(R Z5245 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2182,Z5852,Z2182,Z2182⟩,⟨(R u113 Z2934 113),(R Z7489 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4436,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1406,(R (R Z5483 u103 103) u112 112),Z1406,Z1406⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6228,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7637 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4654 u112 112),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1594 93),(R Z5599 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),Z6588,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3460⟩,⟨⟨(R u20 Z995 20),(R Z4982 u76 76),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1940,(R Z5723 u96 96),Z1940,Z1940⟩,⟨Z2780,(R Z7056 u88 88),Z2780,Z2780⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4107 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1255 29),(R Z5278 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2212,(R Z5984 u88 88),Z2212,Z2212⟩,⟨(R u124 Z2987 124),(R Z7509 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z320,(R Z4520 u96 96),Z320,Z320⟩,⟨(R u20 Z1427 20),Z5512,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z6368,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3237,Z7725,Z3237,Z3237⟩⟩,⟨⟨(R Z590 u16 16),Z4688,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1734 u36 36),(R Z5631 u103 103),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2613 113),Z6664,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3564⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5004 u76 76) u96 96) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1983,(R Z5742 u96 96),Z1983,Z1983⟩,⟨Z2815,(R Z7116 u88 88),Z2815,Z2815⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4223 u79 79) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1333,(R Z5301 u79 79),Z1333,Z1333⟩,⟨(R (R Z2267 u36 36) u60 60),Z6064,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R u124 Z3029 124),Z7533,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4539 u96 96),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1490 93),(R Z5541 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),(R Z6452 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3284 64),Z7846,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4719,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1848 100),(R (R Z5658 u96 96) u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2705,(R Z6818 u88 88),Z2705,Z2705⟩,Z3618⟩,⟨⟨Z1117,(R (R Z5034 u76 76) u103 103),Z1117,Z1117⟩,⟨(R (R Z2052 u8 8) u36 36),Z5803,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2844,(R Z7233 u88 88),Z2844,Z2844⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4326 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1357,(R Z5449 u112 112),Z1357,Z1357⟩,⟨(R u109 Z2316 109),Z6136,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3082 124),Z7559,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u78 Z503 78),Z4608,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5572 u112 112),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2524 49),Z6520,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3355⟩,⟨⟨(R u20 Z941 20),(R Z4960 u76 76),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u100 Z1865 100),Z5692,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2760,(R Z6947 u88 88),Z2760,Z2760⟩,Z3672⟩,⟨⟨Z1151,(R (R Z5211 u79 79) u96 96),Z1151,Z1151⟩,⟨Z2136,(R Z5826 u103 103),Z2136,Z2136⟩,⟨(R u64 Z2860 64),(R Z7334 u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4079 u76 76) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1200,(R (R Z5253 u79 79) u112 112),Z1200,Z1200⟩,⟨Z2186,Z5858,Z2186,Z2186⟩,⟨Z2963,Z7493,Z2963,Z2963⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z4452 u112 112),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1410,Z5492,Z1410,Z1410⟩,⟨Z2382,Z6260,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7641 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4660,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5603 u96 96) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),Z6608,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3465⟩,⟨⟨(R u20 Z999 20),(R (R Z4986 u76 76) u112 112),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1949,(R (R (R Z5727 u96 96) u103 103) u112 112),Z1949,Z1949⟩,⟨Z2784,(R Z7083 u88 88),Z2784,Z2784⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4116 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1287 93),(R Z5283 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2237,Z6000,Z2237,Z2237⟩,⟨Z2999,Z7514,Z2999,Z2999⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4524 u96 96) u103 103),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u29 Z1469 29),Z5520,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u64 Z2452 64),(R Z6404 u88 88),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R Z3260 u128 128),Z7749,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4696 u112 112),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u100 Z1750 100),Z5641,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2617 113),Z6684,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3570⟩,⟨⟨(R u93 Z1076 93),(R (R Z5008 u76 76) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1993,(R Z5748 u96 96),Z1993,Z1993⟩,⟨Z2822,Z7202,Z2822,Z2822⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4231 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1343,(R (R Z5306 u79 79) u112 112),Z1343,Z1343⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6080,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u124 Z3033 124),Z7539,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4548 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1497 93),Z5555,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),(R Z6468 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3318⟩,⟨⟨Z883,Z4732,Z883,Z883⟩,⟨(R u100 Z1852 100),Z5673,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2720 113),Z6833,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3633⟩,⟨⟨Z1121,(R Z5041 u76 76),Z1121,Z1121⟩,⟨(R u100 Z2068 100),(R Z5809 u112 112),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u64 Z2848 64),Z7273,(R u64 Z2848 64),(R u64 Z2848 64)⟩,Z3824⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4352 u112 112),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1364,(R Z5455 u96 96),Z1364,Z1364⟩,⟨(R u109 Z2322 109),Z6156,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3092 124),(R Z7570 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z512,(R Z4624 u103 103),Z512,Z512⟩,⟨(R u29 Z1554 29),(R Z5577 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2530 49),Z6536,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3375⟩,⟨⟨Z979,(R Z4966 u76 76),Z979,Z979⟩,⟨(R u100 Z1869 100),Z5697,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2768,Z6951,Z2768,Z2768⟩,Z3684⟩,⟨⟨Z1160,(R Z5220 u79 79),Z1160,Z1160⟩,⟨Z2145,(R Z5833 u103 103),Z2145,Z2145⟩,⟨(R Z2887 u128 128),(R Z7338 u88 88),(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1173,(R Z5231 u79 79),Z1173,Z1173⟩,⟨Z2156,Z5841,Z2156,Z2156⟩,⟨Z2893,Z7346,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z195 1),(R Z4379 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1391,(R Z5460 u96 96),Z1391,Z1391⟩,⟨(R u45 Z2331 45),Z6193,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7582,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z522,(R Z4633 u103 103),Z522,Z522⟩,⟨(R u29 Z1565 29),Z5586,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2551 113),Z6556,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3422⟩,⟨⟨(R Z986 u84 84),(R Z4972 u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 Z1905 109),Z5704,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2773,Z6957,Z2773,Z2773⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4092 u76 76) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1208 20),(R (R Z5261 u79 79) u96 96),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2198,(R Z5868 u112 112),Z2198,Z2198⟩,⟨(R u124 Z2975 124),(R Z7502 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4472 u96 96),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u20 Z1415 20),(R Z5499 u112 112),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2393 45),Z6272,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3205 u128 128),(R Z7667 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z579,(R Z4674 u112 112),Z579,Z579⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5620 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),Z6632,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3531⟩,⟨⟨(R u20 Z1004 20),(R (R Z4994 u76 76) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1969,(R (R Z5733 u96 96) u112 112),Z1969,Z1969⟩,⟨Z2795,Z7088,Z2795,Z2795⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4208 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,(R (R Z5291 u79 79) u103 103),Z1307,Z1307⟩,⟨Z2242,Z6020,Z2242,Z2242⟩,⟨(R Z3020 u60 60),Z7523,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4531 u96 96),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1481 29),(R Z5533 u96 96),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u49 Z2494 49),Z6424,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 Z3268 64),Z7808,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4707 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1787 u36 36),Z5648,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2660 100),(R Z6794 u88 88),(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3591⟩,⟨⟨Z1095,(R (R Z5024 u76 76) u112 112),Z1095,Z1095⟩,⟨Z2003,(R Z5794 u103 103),Z2003,Z2003⟩,⟨(R Z2837 u103 103),Z7208,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4239 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1348,(R Z5432 u96 96),Z1348,Z1348⟩,⟨(R u45 Z2304 45),Z6107,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3041,Z7544,Z3041,Z3041⟩⟩,⟨⟨Z459,Z4595,Z459,Z459⟩,⟨(R u29 Z1504 29),(R Z5562 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2516 113),(R Z6488 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3326⟩,⟨⟨Z929,(R (R Z4931 u76 76) u79 79),Z929,Z929⟩,⟨(R u100 Z1857 100),Z5679,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2748,Z6871,Z2748,Z2748⟩,Z3642⟩,⟨⟨(R Z1142 u88 88),(R (R Z5047 u76 76) u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5817 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2853,Z7311,Z2853,Z2853⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3942 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1192,(R Z5238 u79 79),Z1192,Z1192⟩,⟨Z2160,(R Z5846 u112 112),Z2160,Z2160⟩,⟨(R u113 Z2921 113),Z7378,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4426 u96 96),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1400,(R Z5476 u112 112),Z1400,Z1400⟩,⟨(R u45 Z2337 45),Z6212,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7634 u88 88),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z538,(R Z4644 u103 103),Z538,Z538⟩,⟨(R u29 Z1569 29),Z5594,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2555 113),Z6576,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3433⟩,⟨⟨(R u20 Z992 20),(R Z4977 u76 76),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1925,(R Z5719 u96 96),Z1925,Z1925⟩,⟨Z2777,Z7039,Z2777,Z2777⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4102 u76 76) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1216,(R (R Z5266 u79 79) u96 96),Z1216,Z1216⟩,⟨Z2209,Z5964,Z2209,Z2209⟩,⟨(R u124 Z2984 124),(R Z7506 u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z300,Z4498,Z300,Z300⟩,⟨(R u20 Z1421 20),Z5505,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2397 45),Z6352,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3209,(R Z7680 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z586 u16 16),Z4680,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1729,(R (R Z5627 u103 103) u112 112),Z1729,Z1729⟩,⟨(R u113 Z2604 113),Z6648,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3542⟩,⟨⟨(R u20 Z1008 20),(R Z4998 u76 76),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1974,(R (R Z5738 u96 96) u112 112),Z1974,Z1974⟩,⟨Z2807,Z7093,Z2807,Z2807⟩,Z3756⟩⟩,⟨⟨⟨Z87,(R (R Z4212 u79 79) u96 96),Z87,Z87⟩,⟨Z1330,(R Z5297 u79 79),Z1330,Z1330⟩,⟨Z2255,Z6052,Z2255,Z2255⟩,⟨(R Z3024 u60 60),Z7529,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4535 u96 96) u112 112),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1486 93),(R (R Z5537 u96 96) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2503 49),Z6440,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R u64 Z3278 64),Z7833,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z750,Z4716,Z750,Z750⟩,⟨(R Z1817 u103 103),(R (R Z5655 u96 96) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 (R u100 Z2668 100) 124),Z6807,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩,Z3614⟩,⟨⟨Z1108,(R (R Z5030 u76 76) u103 103),Z1108,Z1108⟩,⟨Z2038,Z5800,Z2038,Z2038⟩,⟨Z2841,(R Z7227 u88 88),Z2841,Z2841⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4248 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1354,Z5442,Z1354,Z1354⟩,⟨(R u109 Z2313 109),(R Z6124 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3045,Z7550,Z3045,Z3045⟩⟩,⟨⟨(R u78 Z491 78),(R Z4602 u112 112),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1531 93),Z5568,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),Z6508,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3339⟩,⟨⟨(R Z933 u84 84),(R (R Z4936 u76 76) u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1861 100),(R Z5686 u103 103),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2755,Z6918,Z2755,Z2755⟩,Z3649⟩,⟨⟨(R Z1147 u88 88),(R Z5053 u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5822 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2857 64),Z7316,(R u64 Z2857 64),(R u64 Z2857 64)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4074 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1197 u88 88),(R Z5246 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2183,(R Z5853 u112 112),Z2183,Z2183⟩,⟨Z2942,Z7490,Z2942,Z2942⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4440 u103 103),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1407,(R Z5486 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2363 109),Z6241,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7638 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4655 u112 112),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5600 u96 96) u103 103),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2575,Z6592,Z2575,Z2575⟩,Z3462⟩,⟨⟨(R u20 Z996 20),(R (R Z4983 u76 76) u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1943,(R Z5724 u96 96),Z1943,Z1943⟩,⟨Z2781,Z7057,Z2781,Z2781⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4108 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1261 29),(R Z5279 u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2223,Z5988,Z2223,Z2223⟩,⟨(R u124 Z2988 124),(R Z7510 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4521 u96 96) u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u20 Z1430 20),(R Z5516 u112 112),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u64 Z2443 64),Z6372,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3255,Z7733,Z3255,Z3255⟩⟩,⟨⟨(R Z591 u16 16),Z4692,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1735 u36 36),(R Z5633 u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2614 113),Z6668,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3566⟩,⟨⟨(R u29 Z1056 29),(R (R Z5005 u76 76) u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1984,(R (R Z5743 u96 96) u112 112),Z1984,Z1984⟩,⟨Z2817,Z7165,Z2817,Z2817⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4224 u79 79) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1335,(R Z5302 u79 79),Z1335,Z1335⟩,⟨(R (R Z2268 u36 36) u60 60),Z6068,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨(R u124 Z3030 124),Z7534,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z406,(R Z4540 u96 96),Z406,Z406⟩,⟨(R u93 Z1492 93),Z5552,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),(R Z6456 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u64 (R Z3285 u60 60) 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4720,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1849 100),(R Z5659 u96 96),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2708 113),(R Z6821 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3619⟩,⟨⟨Z1118,(R (R Z5035 u76 76) u103 103),Z1118,Z1118⟩,⟨(R (R Z2053 u8 8) u36 36),Z5805,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u64 Z2845 64),Z7239,(R u64 Z2845 64),(R u64 Z2845 64)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4340 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1358,Z5450,Z1358,Z1358⟩,⟨(R u109 Z2318 109),Z6140,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3086 124),Z7562,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z504 78),Z4616,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1535 93),Z5573,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),Z6524,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3359⟩,⟨⟨(R u20 Z942 20),(R (R Z4961 u76 76) u112 112),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u100 Z1866 100),(R Z5693 u112 112),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2762,Z6948,Z2762,Z2762⟩,Z3675⟩,⟨⟨Z1154,(R Z5213 u79 79),Z1154,Z1154⟩,⟨Z2139,(R (R Z5828 u103 103) u112 112),Z2139,Z2139⟩,⟨Z2867,(R Z7335 u88 88),Z2867,Z2867⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4080 u76 76) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1202 20),(R Z5254 u79 79),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2187,Z5859,Z2187,Z2187⟩,⟨Z2965,Z7494,Z2965,Z2965⟩⟩,⟨⟨(R u72 Z285 72),Z4456,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1411,(R Z5494 u112 112),Z1411,Z1411⟩,⟨(R u45 Z2383 45),Z6261,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3158,(R Z7645 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z567,Z4667,Z567,Z567⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5604 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z6612,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3467⟩,⟨⟨(R u20 Z1000 20),(R Z4987 u76 76),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1956,(R (R Z5728 u96 96) u103 103),Z1956,Z1956⟩,⟨Z2785,Z7084,Z2785,Z2785⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4119 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1292 93),(R Z5284 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2238,Z6004,Z2238,Z2238⟩,⟨Z3011,Z7515,Z3011,Z3011⟩⟩,⟨⟨(R u72 Z329 72),(R Z4526 u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1470 29),(R Z5521 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2457 u16 16),Z6408,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3261 u128 128),Z7761,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4702 u112 112),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u100 Z1751 100),Z5642,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2626,Z6692,Z2626,Z2626⟩,Z3572⟩,⟨⟨(R u93 Z1077 93),(R (R Z5010 u76 76) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1996,(R Z5749 u96 96),Z1996,Z1996⟩,⟨Z2828,(R Z7203 u88 88),Z2828,Z2828⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4232 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1344,(R Z5308 u79 79),Z1344,Z1344⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6084,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨(R u124 Z3034 124),Z7540,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4550 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5557,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2512 113),(R Z6472 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3319⟩,⟨⟨(R u20 Z894 20),(R (R (R Z4926 u76 76) u79 79) u96 96),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u100 Z1853 100),Z5674,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2731,Z6836,Z2731,Z2731⟩,Z3635⟩,⟨⟨Z1128,(R (R Z5042 u76 76) u112 112),Z1128,Z1128⟩,⟨(R u100 (R u72 Z2069 72) 100),(R Z5810 u112 112),(R u100 (R u72 Z2069 72) 100),(R u100 (R u72 Z2069 72) 100)⟩,⟨(R u64 Z2849 64),Z7285,(R u64 Z2849 64),(R u64 Z2849 64)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4362,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1380,(R (R Z5456 u96 96) u103 103),Z1380,Z1380⟩,⟨(R u109 Z2323 109),Z6160,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3093 124),(R Z7571 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z513,(R Z4627 u103 103),Z513,Z513⟩,⟨(R u29 Z1555 29),(R Z5579 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2531 49),Z6540,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3382⟩,⟨⟨Z980,(R Z4967 u76 76),Z980,Z980⟩,⟨(R u100 Z1870 100),(R Z5698 u112 112),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2769,Z6952,Z2769,Z2769⟩,Z3688⟩,⟨⟨Z1169,(R Z5221 u79 79),Z1169,Z1169⟩,⟨Z2146,(R Z5834 u103 103),Z2146,Z2146⟩,⟨(R Z2889 u88 88),(R Z7339 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1174,(R Z5233 u79 79),Z1174,Z1174⟩,⟨Z2157,Z5842,Z2157,Z2157⟩,⟨(R u49 Z2895 49),Z7347,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4403 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1394,(R Z5462 u96 96),Z1394,Z1394⟩,⟨(R u45 Z2332 45),Z6200,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7588,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z524,(R Z4636 u103 103),Z524,Z524⟩,⟨(R u29 Z1566 29),(R Z5587 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2552 113),Z6560,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3425⟩,⟨⟨Z988,(R Z4973 u76 76),Z988,Z988⟩,⟨(R u109 Z1906 109),Z5707,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2774,(R Z6975 u88 88),Z2774,Z2774⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4095 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1210,(R (R Z5262 u79 79) u96 96),Z1210,Z1210⟩,⟨Z2199,Z5871,Z2199,Z2199⟩,⟨(R u124 Z2976 124),(R Z7503 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4483 u103 103),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1416,(R Z5501 u112 112),Z1416,Z1416⟩,⟨(R u45 Z2394 45),Z6280,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3206 u128 128),(R Z7668 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z580,(R Z4675 u112 112),Z580,Z580⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5621,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),Z6636,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3536⟩,⟨⟨(R u20 Z1005 20),(R Z4995 u76 76),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1971,(R Z5734 u96 96),Z1971,Z1971⟩,⟨Z2796,Z7089,Z2796,Z2796⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4209 u79 79) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1309,(R (R Z5293 u79 79) u112 112),Z1309,Z1309⟩,⟨Z2243,Z6024,Z2243,Z2243⟩,⟨(R Z3021 u60 60),Z7524,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4532 u96 96),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1483 29),(R (R Z5534 u96 96) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2496 49),Z6428,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 Z3272 64),Z7810,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4708 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1788 u36 36),Z5649,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6795,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩,Z3595⟩,⟨⟨Z1096,(R Z5025 u76 76),Z1096,Z1096⟩,⟨Z2030,(R Z5795 u103 103),Z2030,Z2030⟩,⟨(R Z2838 u103 103),Z7209,(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4240 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1349,Z5434,Z1349,Z1349⟩,⟨(R u45 Z2306 45),Z6108,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3042,Z7546,Z3042,Z3042⟩⟩,⟨⟨Z463,Z4596,Z463,Z463⟩,⟨(R u29 Z1505 29),(R Z5564 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),Z6496,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3327⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4932 u76 76) u79 79) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1858 100),(R (R Z5682 u103 103) u112 112),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2749,Z6876,Z2749,Z2749⟩,Z3644⟩,⟨⟨(R Z1143 u88 88),(R (R Z5049 u76 76) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z5818 u103 103) u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2854 64),Z7312,(R u64 Z2854 64),(R u64 Z2854 64)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3958,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1193,(R (R Z5242 u79 79) u112 112),Z1193,Z1193⟩,⟨Z2161,Z5848,Z2161,Z2161⟩,⟨(R u113 Z2927 113),Z7384,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z247,(R Z4427 u96 96),Z247,Z247⟩,⟨Z1401,Z5477,Z1401,Z1401⟩,⟨(R u109 Z2360 109),Z6216,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7635 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z554,(R Z4648 u103 103),Z554,Z554⟩,⟨(R u93 Z1590 93),Z5596,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),Z6580,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3434⟩,⟨⟨(R u20 Z993 20),(R Z4978 u76 76),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1936,(R (R Z5720 u96 96) u112 112),Z1936,Z1936⟩,⟨Z2778,Z7042,Z2778,Z2778⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4103 u76 76) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1219 20),(R (R Z5267 u79 79) u96 96),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2210,Z5967,Z2210,Z2210⟩,⟨(R u124 Z2985 124),(R Z7507 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z314,Z4500,Z314,Z314⟩,⟨(R u20 Z1424 20),Z5508,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2398 45),(R Z6356 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3211,Z7688,Z3211,Z3211⟩⟩,⟨⟨(R Z587 u16 16),Z4686,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1730,(R Z5628 u103 103),Z1730,Z1730⟩,⟨(R u113 Z2605 113),Z6656,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3543⟩,⟨⟨(R u20 Z1009 20),(R Z5000 u76 76),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1976,(R Z5739 u96 96),Z1976,Z1976⟩,⟨Z2809,(R Z7095 u88 88),Z2809,Z2809⟩,Z3758⟩⟩,⟨⟨⟨Z88,(R Z4219 u79 79),Z88,Z88⟩,⟨Z1331,(R (R Z5298 u79 79) u112 112),Z1331,Z1331⟩,⟨(R (R Z2263 u36 36) u60 60),(R Z6056 u88 88),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 Z3026 124),Z7531,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4536 u96 96) u112 112),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1488 93),(R Z5538 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2505 49),Z6444,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3279 64),Z7835,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4717,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1846 100),(R Z5656 u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u124 (R u100 Z2671 100) 124),Z6810,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩,Z3615⟩,⟨⟨Z1111,(R (R (R Z5031 u76 76) u103 103) u112 112),Z1111,Z1111⟩,⟨Z2044,Z5801,Z2044,Z2044⟩,⟨(R u64 Z2842 64),(R Z7230 u88 88),(R u64 Z2842 64),(R u64 Z2842 64)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4252 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1355,(R Z5443 u96 96),Z1355,Z1355⟩,⟨(R u109 Z2314 109),Z6128,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3080 124),Z7553,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4603 u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5570,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2522,Z6512,Z2522,Z2522⟩,Z3351⟩,⟨⟨Z934,(R (R Z4955 u76 76) u96 96),Z934,Z934⟩,⟨(R u100 Z1862 100),Z5689,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2757,Z6921,Z2757,Z2757⟩,Z3651⟩,⟨⟨Z1148,(R Z5056 u76 76),Z1148,Z1148⟩,⟨(R u109 Z2128 109),(R (R Z5823 u103 103) u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2858 64),(R Z7320 u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4075 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1198 u88 88),(R (R Z5247 u79 79) u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2184,(R Z5855 u112 112),Z2184,Z2184⟩,⟨Z2946,Z7491,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z276 72),(R Z4450 u112 112),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1408,(R Z5487 u103 103),Z1408,Z1408⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6245 u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7639 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4656 u112 112),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u64 Z1624 64),(R Z5601 u96 96),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2576 49),Z6596,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3463⟩,⟨⟨(R u20 Z997 20),(R Z4984 u76 76),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1945,(R (R Z5725 u96 96) u103 103),Z1945,Z1945⟩,⟨Z2782,Z7061,Z2782,Z2782⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4114 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1281 93),(R (R Z5280 u79 79) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2224,Z5992,Z2224,Z2224⟩,⟨Z2989,Z7512,Z2989,Z2989⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4522 u96 96) u103 103),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u124 Z1443 124),Z5517,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u64 Z2447 64),Z6376,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨(R Z3258 u128 128),Z7734,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4694 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1736 u36 36),(R Z5638 u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2615 113),Z6676,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3568⟩,⟨⟨(R u29 Z1057 29),(R (R Z5006 u76 76) u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1987,(R (R Z5745 u96 96) u112 112),Z1987,Z1987⟩,⟨Z2818,(R Z7176 u88 88),Z2818,Z2818⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4227 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1336,(R (R Z5303 u79 79) u112 112),Z1336,Z1336⟩,⟨(R u100 Z2270 100),Z6072,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u124 Z3031 124),Z7535,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4546 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),Z5553,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),(R Z6460 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u64 (R Z3286 u60 60) 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4730,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1850 100),(R Z5661 u96 96),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2713 113),(R Z6823 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3620⟩,⟨⟨Z1119,(R (R Z5037 u76 76) u112 112),Z1119,Z1119⟩,⟨(R (R Z2055 u8 8) u36 36),Z5806,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2846,Z7240,Z2846,Z2846⟩,Z3821⟩⟩,⟨⟨⟨Z139,(R Z4350 u112 112),Z139,Z139⟩,⟨Z1359,Z5452,Z1359,Z1359⟩,⟨(R u109 Z2319 109),Z6148,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3087 124),(R Z7567 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z505,Z4619,Z505,Z505⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5575,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2527 49),Z6528,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3372⟩,⟨⟨(R u20 Z943 20),(R Z4962 u76 76),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u100 Z1867 100),Z5694,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2763,Z6949,Z2763,Z2763⟩,Z3680⟩,⟨⟨Z1155,(R (R Z5217 u79 79) u112 112),Z1155,Z1155⟩,⟨Z2140,(R (R Z5830 u103 103) u112 112),Z2140,Z2140⟩,⟨Z2869,(R Z7336 u88 88),Z2869,Z2869⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4087 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1203,(R Z5256 u79 79),Z1203,Z1203⟩,⟨Z2188,Z5862,Z2188,Z2188⟩,⟨(R Z2967 u60 60),Z7495,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u72 Z286 72),Z4466,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1412,Z5495,Z1412,Z1412⟩,⟨(R u45 Z2384 45),Z6264,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3169 64),(R Z7661 u88 88),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z569,Z4668,Z569,Z569⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5606 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z6616,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3498⟩,⟨⟨(R u20 Z1001 20),(R Z4989 u76 76),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1962,(R (R Z5730 u96 96) u103 103),Z1962,Z1962⟩,⟨Z2786,Z7085,Z2786,Z2786⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4120 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5287 u79 79) u103 103) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2239,Z6008,Z2239,Z2239⟩,⟨Z3015,Z7516,Z3015,Z3015⟩⟩,⟨⟨(R u72 Z332 72),(R Z4527 u96 96),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1474 29),(R Z5527 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2490 49),Z6412,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3263,Z7789,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4703 u112 112),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1763,(R Z5643 u112 112),Z1763,Z1763⟩,⟨Z2628,Z6696,Z2628,Z2628⟩,Z3574⟩,⟨⟨(R u93 Z1082 93),(R (R Z5011 u76 76) u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1998,(R Z5752 u96 96),Z1998,Z1998⟩,⟨Z2831,Z7205,Z2831,Z2831⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4234 u79 79) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1345,(R Z5309 u79 79),Z1345,Z1345⟩,⟨(R u45 Z2297 45),Z6088,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3035 124),Z7541,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4551 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,Z5558,Z1500,Z1500⟩,⟨(R u113 Z2513 113),(R Z6476 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3320⟩,⟨⟨Z900,(R (R Z4928 u76 76) u79 79),Z900,Z900⟩,⟨(R u100 Z1854 100),(R Z5675 u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2734,Z6842,Z2734,Z2734⟩,Z3637⟩,⟨⟨Z1138,(R Z5043 u76 76),Z1138,Z1138⟩,⟨(R u72 Z2072 72),Z5812,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2850,Z7307,Z2850,Z2850⟩,Z3843⟩⟩,⟨⟨⟨(R u100 (R u72 Z174 72) 100),Z4366,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1381,(R Z5457 u96 96),Z1381,Z1381⟩,⟨(R u109 Z2325 109),Z6164,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3094 124),(R Z7572 u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z517,(R Z4628 u103 103),Z517,Z517⟩,⟨(R u29 Z1556 29),(R Z5580 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),Z6544,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3384⟩,⟨⟨(R Z983 u84 84),(R (R Z4968 u76 76) u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1871,(R Z5700 u112 112),Z1871,Z1871⟩,⟨Z2770,Z6953,Z2770,Z2770⟩,Z3689⟩,⟨⟨Z1170,(R (R Z5224 u79 79) u96 96),Z1170,Z1170⟩,⟨Z2150,(R Z5837 u103 103),Z2150,Z2150⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7340 u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26975 ok26975)
