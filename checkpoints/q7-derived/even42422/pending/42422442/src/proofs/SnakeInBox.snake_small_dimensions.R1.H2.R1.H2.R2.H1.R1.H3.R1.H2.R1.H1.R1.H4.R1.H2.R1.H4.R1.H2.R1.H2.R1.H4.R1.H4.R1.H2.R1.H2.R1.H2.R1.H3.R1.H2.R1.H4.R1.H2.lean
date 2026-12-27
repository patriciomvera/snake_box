import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s33460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023743041) (lf 9445831934216913190948) (lf 57349)) (node (lf 4362330137) (lf 7084261376612771282968) (lf 4362330137) (lf 4362330137)) (node (lf 12953559197) (lf 139652339056726) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 6789068426640514777096) (lf 15101321431) (lf 15101321431))) (node (node (lf 13490004101) (lf 3440943) (lf 1107986671322464312) (lf 13490004101)) (node (lf 15637880969) (lf 8264925057125391384604) (lf 15637880969) (lf 15637880969)) (node (lf 14430052551) (lf 1153006726154289164) (lf 14430052551) (lf 14430052551)) (node (lf 7986864231) (lf 9445804897225986129928) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 6641611587432091074604) (lf 1450033) (lf 1450033)) (node (lf 1071978771065159878) (lf 1062939682415673380) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 140203907735727) (lf 6494001589552452780046) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1253401) (lf 783720897659125804) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 9371846808334429126708) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 1044943975603830854) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662549) (lf 9445471638550141501462) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1335443) (lf 3260675) (lf 1071947978161979430) (lf 1335443)) (node (lf 1351843) (lf 8264925054926368129048) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 1130504670667014152) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490641) (lf 7305649318299359805448) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81000834017453136196747268) (lf 3350935) (lf 1153030364848652358) (lf 81000834017453136196747268)) (node (lf 8633859947400709554314) (lf 7527172387765978988572) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101460473106039095304) (lf 1130534357884059662) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9076870068535266164902) (lf 738667310608580620) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321931657349) (lf 3416479) (lf 86321931657349) (lf 86321931657349)) (node (lf 132504104607919) (lf 105564659515436) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716473473078755400) (lf 1130533259983028262) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856913489) (lf 9445624756539425865742) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48932092846101) (lf 900818892459933748) (lf 48932092846101) (lf 48932092846101)) (node (lf 1405158271937331224) (lf 8265042165009354391606) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 53332287234073) (lf 1130534362313244752) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577880279) (lf 9445669796933746163734) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11074183301) (lf 3277077) (lf 8707755012281399296048) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 7822284261949826400280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 1152996279987691528) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 828737104132898824) (lf 1892581) (lf 1892581))) (node (node (lf 10671480971) (lf 3539277) (lf 9076861048134287851600) (lf 10671480971)) (node (lf 130303739076749) (lf 8264916051025648255006) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 1130534358286712852) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 8781478918390379118604) (lf 7449976939) (lf 7449976939))) (node (node (lf 17044108140563) (lf 864780748853870616) (lf 17044108140563) (lf 17044108140563)) (node (lf 29140480991253) (lf 8855256906177794457646) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 1044931880975925296) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363565) (lf 6493992585651732906004) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 253979) (lf 1080969471201927232) (lf 253979) (lf 253979)) (node (lf 12953526425) (lf 112163071557696) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 1130534363923857512) (lf 1810635) (lf 1810635)) (node (lf 17248985321) (lf 8560081973902582349860) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 8707908134668730171440) (lf 11208302727)) (node (lf 15637733541) (lf 8855446045267516456984) (lf 15637733541) (lf 15637733541)) (node (lf 13758963845) (lf 1130504670935449612) (lf 13758963845) (lf 13758963845)) (node (lf 7315693605) (lf 9445669789237164769288) (lf 7315693605) (lf 7315693605))) (node (node (lf 106505) (lf 3318163) (lf 9445795942803289505896) (lf 106505)) (node (lf 91277957943850287122169870) (lf 8265006123018195828766) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906480269) (lf 1130533258909286422) (lf 15906480269) (lf 15906480269)) (node (lf 132507057627309) (lf 9076861010750892507148) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 100615985504407) (lf 900805692213452828) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 9372026949020989390894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 138001058037816) (lf 1761367) (lf 1761367)) (node (lf 8892402629997261095088) (lf 8560226080294565445652) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8117414155484147122316) (lf 15033172035) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056383) (lf 123158724870216) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 1153059509691744372) (lf 6510321693) (lf 6510321693)) (node (lf 70927023792239) (lf 8560226089090658467876) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 548871) (lf 17249067233) (lf 9076590809066900946982) (lf 548871)) (node (lf 6510092319) (lf 8264852997332330070040) (lf 6510092319) (lf 6510092319)) (node (lf 864795044384964764) (lf 138004682096667) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1827031) (lf 8559955857719852957704) (lf 1827031) (lf 1827031))) (node (node (lf 9597722763) (lf 3359031) (lf 9445804923614265196600) (lf 9597722763)) (node (lf 1044936279761125512) (lf 8264952078723155656732) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1035945575462789254) (lf 1130493675953225742) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7986798631) (lf 8707502790911056789516) (lf 7986798631) (lf 7986798631))) (node (node (lf 29139004497941) (lf 3457393) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362477615) (lf 95669054717996) (lf 4362477615) (lf 4362477615)) (node (lf 1071978771065127054) (lf 1130538757407031332) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040943791) (lf 6789194530728616263694) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945346069) (lf 918828892922937388) (lf 48929945346069) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 8265105214304626065460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 1130534361642156102) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443416757) (lf 7305703369191469744150) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 9445795906519405789222) (lf 1409359877)) (node (lf 1351717) (lf 7084360455804573614104) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 1130517864806744072) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668572) (lf 8707601867903835865096) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 95118293049477) (lf 3547567) (lf 9076861042636729712710) (lf 95118293049477)) (node (lf 59926672416805) (lf 8265060165114212745244) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035271) (lf 1153059502846640142) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960349040712) (lf 747674509863337996) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108257235077) (lf 3441023) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174817457) (lf 8265060173910305767468) (lf 16174817457) (lf 16174817457)) (node (lf 15101206729) (lf 1130538757541249062) (lf 15101206729) (lf 15101206729)) (node (lf 70926084186217) (lf 8781587005880947834894) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 48932092846089) (lf 864791194952532022) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953526455) (lf 8265060179407863906358) (lf 12953526455) (lf 12953526455)) (node (lf 12691792317210304249880) (lf 1153059507275825232) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17114783927) (lf 9076861016248450646038) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1006706695) (lf 3326231) (lf 8560226095687728234544) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 105563317338136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197695665) (lf 698136016963354636) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925351) (lf 891787498916200456) (lf 1925351) (lf 1925351))) (node (node (lf 11745222791) (lf 3424597) (lf 1062977062656868440) (lf 11745222791)) (node (lf 8707709976289488486540) (lf 8264925058224903012382) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124497688531386380) (lf 1153006726691160084) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040943819) (lf 8707754992490189996044) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447000599) (lf 1008895936929988632) (lf 47832447000599) (lf 47832447000599)) (node (lf 64324987297813) (lf 8265006131814288850990) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089988771796639890) (lf 1062946277337956400) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507192074449) (lf 7674638249566820237332) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269899) (lf 1008916278633300040) (lf 1269899) (lf 1269899)) (node (lf 499755) (lf 8855446067257749012544) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 1071986464089030764) (lf 1827019) (lf 1827019)) (node (lf 140753999134952) (lf 9076590807967389319204) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 13355835527) (lf 3227943) (lf 8781713125362212110384) (lf 13355835527)) (node (lf 12416508041) (lf 139648178307096) (lf 12416508041) (lf 12416508041)) (node (lf 15369609349) (lf 1130517865075179532) (lf 15369609349) (lf 15369609349)) (node (lf 1908965) (lf 1098953083654438920) (lf 1908965) (lf 1908965))) (node (node (lf 663565) (lf 3162467) (lf 9076897092324469669996) (lf 663565)) (node (lf 105015240155279) (lf 8265042151815214858270) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027415695) (lf 1153006726825377814) (lf 14027415695) (lf 14027415695)) (node (lf 1080994218401956012) (lf 6493929531958414721038) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 118209782161559) (lf 1144000075715338268) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772698647) (lf 8264961099116549947444) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 1130533261190987832) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 1062930883168370708) (lf 7986913395) (lf 7986913395))) (node (node (lf 86441664369572064459407374) (lf 17046683715) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1400987) (lf 139651399532616) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 6051162634893771505672) (lf 15101305045) (lf 15101305045)) (node (lf 115457138711704186097745982) (lf 9076734923155465437220) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1138821) (lf 17248952545) (lf 9445624769733565399078) (lf 1138821)) (node (lf 794653) (lf 6641602569237720039448) (lf 794653) (lf 794653)) (node (lf 8523358271) (lf 1130481580922486792) (lf 8523358271) (lf 8523358271)) (node (lf 1826975) (lf 6124994647185017716744) (lf 1826975) (lf 1826975))) (node (node (lf 13624270987) (lf 3211577) (lf 8707800060372300988486) (lf 13624270987)) (node (lf 3154485291) (lf 100066027552796) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 1130500273023090702) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 7674512144379207122956) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980840616371656237074) (lf 3162487) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 62126769446957) (lf 8855247897879028072492) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436448841) (lf 1130500274633703462) (lf 5436448841) (lf 5436448841)) (node (lf 17114718383) (lf 8707655914397899292686) (lf 17114718383) (lf 17114718383))) (node (node (lf 31337759301641) (lf 819750800632234030) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 131953475846196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 1153030366660919366) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975260727) (lf 9445525681745670045718) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2483200005) (lf 3211529) (lf 828759094365454384) (lf 2483200005)) (node (lf 12148121765) (lf 8264952076524132401176) (lf 12148121765) (lf 12148121765)) (node (lf 17114325151) (lf 1130531058946473992) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 9445480638052814864392) (lf 843877) (lf 843877))) (node (node (lf 918820095354028164) (lf 3293511) (lf 1062963868517204048) (lf 918820095354028164)) (node (lf 90673421238059478307651596) (lf 8855392004271011168284) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399305) (lf 1130500273425743892) (lf 14027399305) (lf 14027399305)) (node (lf 15638257865) (lf 8560081960708442816524) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136348821) (lf 109962102112323) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405331) (lf 123156845821996) (lf 3691405331) (lf 3691405331)) (node (lf 132505178579145) (lf 828759096714264624) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084186161) (lf 1062927584633487374) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 101715094446217) (lf 1080963973643788342) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515703) (lf 123157516910646) (lf 1515703) (lf 1515703)) (node (lf 778315) (lf 138004547862616) (lf 778315) (lf 778315)) (node (lf 140204310421687) (lf 7674593222366639472676) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1543626759) (lf 3522845) (lf 9076734929752535203888) (lf 1543626759)) (node (lf 12282290311) (lf 8855337958876459368472) (lf 12282290311) (lf 12282290311)) (node (lf 1153027620231151792) (lf 738675560435449868) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925283) (lf 9002902895471056437256) (lf 1925283) (lf 1925283))) (node (node (lf 122893) (lf 3424599) (lf 1153049056546455640) (lf 122893)) (node (lf 26941189316623) (lf 7084360459103108497438) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 792718756635082774) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722466349) (lf 8707800028486463782924) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84023517438318590189256710) (lf 1143997876692082712) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702591025317) (lf 7896107279136445759534) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200349672429731860) (lf 1130537658700693552) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132507191877809) (lf 828743701202665492) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 103914386137229) (lf 1144024264971190339) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564861) (lf 9372026958916594040896) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1108015261108060268) (lf 2056403) (lf 2056403)) (node (lf 140753999036600) (lf 8560118002699601379364) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 1122313) (lf 3162411) (lf 9445804919216218685488) (lf 1122313)) (node (lf 11879620745) (lf 8855148809891132719132) (lf 11879620745) (lf 11879620745)) (node (lf 125358017413252) (lf 1130531059214909452) (lf 125358017413252) (lf 125358017413252)) (node (lf 2007269) (lf 8781695088973470040072) (lf 2007269) (lf 2007269))) (node (node (lf 5436219401) (lf 3211625) (lf 5436219401) (lf 5436219401)) (node (lf 131403384971407) (lf 8855392005370522796062) (lf 131403384971407) (lf 131403384971407)) (node (lf 14966988943) (lf 1130500274499485732) (lf 14966988943) (lf 14966988943)) (node (lf 69826572574767) (lf 6789140487533087719438) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171532423) (lf 864777994370547742) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424633159703) (lf 7822284277342989189172) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511405016791359471638) (lf 1130538758749208632) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577880275) (lf 9076861015148939018260) (lf 16577880275) (lf 16577880275))) (node (node (lf 999886538786652302) (lf 7379400274593406222360) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548349) (lf 131955086458956) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 8559919828922833928200) (lf 14832803997) (lf 14832803997)) (node (lf 141304358887615) (lf 1071946878650351652) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1204359) (lf 1157564758318907584) (lf 9002947947960004640806) (lf 1204359)) (node (lf 794689) (lf 8855211858086892765208) (lf 794689) (lf 794689)) (node (lf 4228243487) (lf 1130493675550572552) (lf 4228243487) (lf 4228243487)) (node (lf 6510288977) (lf 8707538817509052563464) (lf 6510288977) (lf 6510288977))) (node (node (lf 24740957888523) (lf 3391803) (lf 1062958370959065158) (lf 24740957888523)) (node (lf 11611234443) (lf 8265006121918684200988) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 1130531059349127182) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 675616915825278988) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190675) (lf 3342711) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 8855256905078282829868) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 1130517866820010022) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084202605) (lf 828740402667782158) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 3825410069) (lf 1008901984982138926) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813337) (lf 8855301946572114755638) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106505241) (lf 1044949473161969744) (lf 48934106505241) (lf 48934106505241)) (node (lf 13798732086116386258998) (lf 8560181045397803286550) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1122437) (lf 3244301) (lf 9445561724836340236336) (lf 1122437)) (node (lf 15369412773) (lf 8264961083723387158552) (lf 15369412773) (lf 15369412773)) (node (lf 4362543153) (lf 1130534357481406472) (lf 4362543153) (lf 4362543153)) (node (lf 827427) (lf 8560081958509419560968) (lf 827427) (lf 827427))) (node (node (lf 1171471) (lf 3391821) (lf 8707908152260916215888) (lf 1171471)) (node (lf 130304007577765) (lf 123155772080156) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 137998642118676) (lf 15772262603) (lf 15772262603)) (node (lf 16175145161) (lf 7305739392490930634764) (lf 16175145161) (lf 16175145161))) (node (node (lf 7822230218758660702340) (lf 783715955561054232) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388627) (lf 7084369475098456277038) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 936845489918836784) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184944) (lf 9076861011850404134926) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 828746454143238280) (lf 900825483422752832) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 7896107289032050409536) (lf 12953526453) (lf 12953526453)) (node (lf 614427) (lf 140747891277912) (lf 614427) (lf 614427)) (node (lf 16577896633) (lf 6789194542823244169252) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4764917767) (lf 3178789) (lf 1071953475720118320) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 8265096191712208519192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 792718755963994124) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 8560226073697495678984) (lf 7315726437) (lf 7315726437))) (node (node (lf 5435940873) (lf 3277145) (lf 1153055653616320600) (lf 5435940873)) (node (lf 61026049810471) (lf 7379517371482252951582) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906513101) (lf 1130517865746268182) (lf 15906513101) (lf 15906513101)) (node (lf 132507057873101) (lf 1062926485121859596) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 87421443301523) (lf 810737553593761820) (lf 87421443301523) (lf 87421443301523)) (node (lf 6936804533563976614036) (lf 117659421818926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443482325) (lf 1130512370469748792) (lf 16443482325) (lf 16443482325)) (node (lf 141303419314385) (lf 891794095985967124) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 846763051944411276) (lf 14362632278) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056381) (lf 116561655005256) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 1130538762373087342) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 8560181053094384680996) (lf 2089211) (lf 2089211)))) (node (node (node (lf 110511187370119) (lf 3506477) (lf 936849883469054008) (lf 110511187370119)) (node (lf 15637717129) (lf 8264916049926136627228) (lf 15637717129) (lf 15637717129)) (node (lf 12027736550504451858498) (lf 1130534357749841932) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449944167) (lf 8781713103371979554824) (lf 7449944167) (lf 7449944167))) (node (node (lf 1543675923) (lf 3195245) (lf 1543675923) (lf 1543675923)) (node (lf 8781442908838841073806) (lf 123155906297886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040845511) (lf 936838892849070116) (lf 16040845511) (lf 16040845511)) (node (lf 13503521126143666995246) (lf 8560027918612425900046) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7896026205551489900690) (lf 10940039198) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104730988573316399126) (lf 7896107282434980642868) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164759) (lf 936857584546742342) (lf 135804116164759) (lf 135804116164759)) (node (lf 1675403390463148084) (lf 7305649325995941199894) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 2080612377) (lf 85772107743256) (lf 2080612377) (lf 2080612377)) (node (lf 4094074909) (lf 131955623329876) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 8707502788712033533960) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099197104318) (lf 8781695104366632828964) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 155653) (lf 70927023611969) (lf 6789194543922755797030) (lf 155653)) (node (lf 6509813785) (lf 7379409281792660979736) (lf 6509813785) (lf 6509813785)) (node (lf 12685058221) (lf 131956428636256) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 7305577260705321746440) (lf 1843423) (lf 1843423))) (node (node (lf 13490135177) (lf 3457327) (lf 1153022668267257912) (lf 13490135177)) (node (lf 828759099600830600) (lf 95667980976156) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 118210990497927) (lf 1153059502712422412) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 9445831918823750402056) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161207443) (lf 3342703) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622125) (lf 7084333445201925619756) (lf 35737416622125) (lf 35737416622125)) (node (lf 999913480043151502) (lf 1130533259848810532) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175194287) (lf 7674593210272011567118) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910037) (lf 810742495423397932) (lf 1677910037) (lf 1677910037)) (node (lf 135801968418967) (lf 7822338320538517733428) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553951430) (lf 1130531063107223622) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662517) (lf 6494001593950499291158) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 729663413244969092) (lf 3285391) (lf 1153012772662607910) (lf 729663413244969092)) (node (lf 1368227) (lf 8855220865286147522584) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 891797947497889800) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474257) (lf 7674584199774221926408) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95118293049483) (lf 3375425) (lf 8707908146763358076998) (lf 95118293049483)) (node (lf 1417261) (lf 8265042150715703230492) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 1130537656418992142) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 9445471633052583362572) (lf 1908841) (lf 1908841))) (node (node (lf 99516339658901) (lf 3359103) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460909) (lf 7527172396562072010796) (lf 12953460909) (lf 12953460909)) (node (lf 14027432137) (lf 1071947981182058534) (lf 14027432137) (lf 14027432137)) (node (lf 62129856913457) (lf 936826793724870670) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3825410057) (lf 1008905283517022260) (lf 3825410057) (lf 3825410057)) (node (lf 1405158271937314840) (lf 8855337975369133785142) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 12691792317210438565912) (lf 1130537660848177232) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577880247) (lf 1107967979624792086) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1220741) (lf 3162391) (lf 9076689893756261417008) (lf 1220741)) (node (lf 1368103) (lf 7896071238244798824472) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 1153006725885853704) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925349) (lf 8707691939896383438856) (lf 1925349) (lf 1925349))) (node (node (lf 11745222795) (lf 3293521) (lf 9445795929609149972560) (lf 11745222795)) (node (lf 6936768500368374268044) (lf 8855211861385427648542) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 1130537656821645332) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 9445561705045130936332) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830433718291) (lf 864774695835664408) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339638464533) (lf 100067235512366) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 1130531061630828592) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107217) (lf 7674584206371291693076) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1286299) (lf 12886237248) (lf 1286299) (lf 1286299)) (node (lf 1581241) (lf 8265096213702441074752) (lf 1581241) (lf 1581241)) (node (lf 2056413) (lf 1130537662458789992) (lf 2056413) (lf 2056413)) (node (lf 17248985273) (lf 8707655926492527198244) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 8781695110963702595632) (lf 13355786375)) (node (lf 12416589991) (lf 123155503644696) (lf 12416589991) (lf 12416589991)) (node (lf 14295834757) (lf 891797947766325260) (lf 14295834757) (lf 14295834757)) (node (lf 7852564517) (lf 1044909887320686600) (lf 7852564517) (lf 7852564517))) (node (node (lf 3288440841) (lf 3375457) (lf 9445804950002544263272) (lf 3288440841)) (node (lf 97318524510351) (lf 8855301933377975222302) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 1130534358420930582) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994218402152652) (lf 9445795892225754628108) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 118208171548823) (lf 1008895937198424092) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 139649654702126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 1044936275599491099) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445818464106941382832) (lf 9076734914359372414996) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1302559) (lf 16107462768) (lf 1302559) (lf 1302559)) (node (lf 1466539) (lf 9371954905720602493000) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 1153059509825962102) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634747998) (lf 8707800041680603316260) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 155659) (lf 17249067201) (lf 9445525690541763067942) (lf 155659)) (node (lf 237593) (lf 8855148807692109463576) (lf 237593) (lf 237593)) (node (lf 1564735) (lf 138005219033115) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 8707529810309797806088) (lf 17114587351) (lf 17114587351))) (node (node (lf 11476770955) (lf 3408183) (lf 9445831945212029468728) (lf 11476770955)) (node (lf 1044936280432230536) (lf 98966515908636) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1646665) (lf 747682759824424974) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 9445372553860781031436) (lf 6912794663) (lf 6912794663))) (node (node (lf 46731190542357) (lf 3482023) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446959) (lf 7084360466799689891884) (lf 62126769446959) (lf 62126769446959)) (node (lf 1071978770662473870) (lf 1153011674963247140) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718439) (lf 7674638246268285353998) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910025) (lf 1080958479508570156) (lf 1677910025) (lf 1677910025)) (node (lf 9076653869361651925158) (lf 117659824472116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 1130537660177088582) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1103514964915290292) (lf 7674638250666331865110) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 9445831935316424818726) (lf 2483101701)) (node (lf 10773348927599370608674) (lf 7379508360984463310872) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 17114325175) (lf 85221278679048) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942032) (lf 9445471630853560107016) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112710479093893) (lf 3162439) (lf 9445795924111591833670) (lf 112710479093893)) (node (lf 59926672416781) (lf 8855355975473992138780) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614601) (lf 1130485979774369812) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621353597059760200) (lf 8707610877302113878028) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117110136316053) (lf 3473791) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080969475564880044) (lf 8855392013067104190508) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16174948553) (lf 1153012774474874918) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695761) (lf 9076734911060837531662) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84122774184073) (lf 900819991971561526) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 112162400469046) (lf 106115288719513) (lf 106115288719513)) (node (lf 778333) (lf 127553751547992) (lf 778333) (lf 778333)) (node (lf 16577781975) (lf 6494001601647080685604) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1543577607) (lf 3375389) (lf 8707800048277673082928) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 9371810764144247308312) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 869299194305118384) (lf 698139315498287116) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990887) (lf 8560181037701221892104) (lf 1990887) (lf 1990887))) (node (node (lf 11745353871) (lf 3473749) (lf 1071984262045827160) (lf 11745353871)) (node (lf 8707709974640019669132) (lf 8855220868584682405918) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 1153059503249293332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 9445624755439914237964) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830836371475) (lf 1080953530968047640) (lf 47830836371475) (lf 47830836371475)) (node (lf 93091568025198314593337364) (lf 8855301942174068244526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 1130533260654116912) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 792714904183635988) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1286173) (lf 1080973872671359048) (lf 1286173) (lf 1286173)) (node (lf 516147) (lf 123158187999296) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 1130534364192292972) (lf 2056415) (lf 2056415)) (node (lf 1153056760913526968) (lf 9445525689442251440164) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 11208417415) (lf 3260711) (lf 9003074054247129382960) (lf 11208417415)) (node (lf 15637880999) (lf 7084261378811794538524) (lf 15637880999) (lf 15637880999)) (node (lf 15369674885) (lf 85221547114508) (lf 15369674885) (lf 15369674885)) (node (lf 16443613413) (lf 1107960283043397640) (lf 16443613413) (lf 16443613413))) (node (node (lf 5436219405) (lf 3195235) (lf 5436219405) (lf 5436219405)) (node (lf 131404458762415) (lf 109961766567966) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966988999) (lf 1153059503383511062) (lf 14966988999) (lf 14966988999)) (node (lf 1067481769849749676) (lf 7674521152677973508110) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615985488019) (lf 774708756708950046) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508519) (lf 8855256909476329340980) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151174) (lf 1130534360702631992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896691) (lf 1107966880113164308) (lf 16577896691) (lf 16577896691))) (node (node (lf 105014031999119) (lf 5829873772398985314328) (lf 105014031999119) (lf 105014031999119)) (node (lf 2056363) (lf 116561923440716) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 6493884492663606050824) (lf 15101305037) (lf 15101305037)) (node (lf 115457101795695841518534718) (lf 9445669804630327558180) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204357) (lf 17248952513) (lf 936839987864404006) (lf 1204357)) (node (lf 532505) (lf 7084324427007554584600) (lf 532505) (lf 532505)) (node (lf 4228309039) (lf 1130484879457419272) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 7305586267904576503816) (lf 17114587295) (lf 17114587295))) (node (node (lf 7453250302387237781643) (lf 3277113) (lf 9002947965552190685254) (lf 7453250302387237781643)) (node (lf 7181033515) (lf 7379562406379015110684) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745223) (lf 1130504671069667342) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 666609716570521612) (lf 15638257831) (lf 15638257831))) (node (node (lf 83418980840614172431630340) (lf 3252619) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7583703085) (lf 98967589650476) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192781) (lf 1130504672680280102) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762366017710) (lf 8781442890692871716878) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 48929945346057) (lf 819750794189783086) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653868811560468630) (lf 139650057355316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 1153059506604736582) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826975031351) (lf 828744800714293270) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 9463472261) (lf 3260681) (lf 8707691961886615994416) (lf 9463472261)) (node (lf 11611185285) (lf 8855247886883911794712) (lf 11611185285) (lf 11611185285)) (node (lf 9371810785588483047582) (lf 1062934733338279944) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 876645) (lf 7305703361494888349704) (lf 876645) (lf 876645))) (node (node (lf 918828891447050372) (lf 3342663) (lf 1098992666073038928) (lf 918828891447050372)) (node (lf 97318390292621) (lf 116558702215196) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012041) (lf 1130504671472320532) (lf 15638012041) (lf 15638012041)) (node (lf 1908967) (lf 8707655913298387664908) (lf 1908967) (lf 1908967))) (node (node (lf 6641530511650192507012) (lf 734172511369134104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 131952938975276) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353741) (lf 1130504673351368752) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722499121) (lf 1071934784022446094) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 828746454143238280) (lf 12215148598) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 131953610063926) (lf 12416639129) (lf 12416639129)) (node (lf 778267) (lf 138004682096728) (lf 778267) (lf 778267)) (node (lf 9372058511608756486326) (lf 747687704002871332) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617368583) (lf 3408159) (lf 9445669811227397324848) (lf 2617368583)) (node (lf 15503646887) (lf 109961363914776) (lf 15503646887) (lf 15503646887)) (node (lf 1153027620231119024) (lf 1130493675819008012) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990819) (lf 9076689871766028861448) (lf 1990819) (lf 1990819))) (node (node (lf 3288457229) (lf 3490135) (lf 1071986461069115480) (lf 3288457229)) (node (lf 61026184060967) (lf 8264952079822667284510) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906480331) (lf 1130500273559961622) (lf 15906480331) (lf 15906480331)) (node (lf 13429734148749317144652) (lf 9002947933666353479692) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 84023517546408279848181778) (lf 734173611149213724) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 134702591025301) (lf 109962840309806) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416787) (lf 1130538758212337712) (lf 16443416787) (lf 16443416787)) (node (lf 132507057856721) (lf 8707691946493453205524) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 121506572181645) (lf 13690830915) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548467) (lf 139650862661696) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 1130538762238869612) (lf 1728667) (lf 1728667)) (node (lf 140753864818872) (lf 9445561718239270469668) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 4899151881) (lf 3375405) (lf 9445831940813982957616) (lf 4899151881)) (node (lf 15637815461) (lf 86871887822876) (lf 15637815461) (lf 15637815461)) (node (lf 125358554284164) (lf 1062934733606715404) (lf 125358554284164) (lf 125358554284164)) (node (lf 16443547813) (lf 9003056017858387312648) (lf 16443547813) (lf 16443547813))) (node (node (lf 663601) (lf 3260777) (lf 663601) (lf 663601)) (node (lf 131403384938639) (lf 116558836432926) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730767) (lf 1130504672546062372) (lf 16040730767) (lf 16040730767)) (node (lf 69826438324271) (lf 7305649321597894688782) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 118209782210711) (lf 900809546275553310) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 8265006135112823734324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 1153022670079524920) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880243) (lf 9445831925420820168724) (lf 16577880243) (lf 16577880243))) (node (node (lf 999903581552459926) (lf 7526974227183351070744) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575925) (lf 139651667968076) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 8707493781512778776584) (lf 14832738461) (lf 14832738461)) (node (lf 140204310388927) (lf 1107975676206186532) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 9445669805729839185958) (lf 1335431)) (node (lf 303139) (lf 94568200896536) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 1130494775062216712) (lf 8523341871) (lf 8523341871)) (node (lf 8657838169) (lf 9076473698983914684424) (lf 8657838169) (lf 8657838169))) (node (node (lf 3020136461) (lf 3473723) (lf 1071965570348023878) (lf 3020136461)) (node (lf 15772000427) (lf 8855301932278463594524) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 1062934733740933134) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 9445408582657800060940) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108257235091) (lf 3449251) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 100067101294636) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510223433) (lf 137999850078246) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946257) (lf 9445561706144642564110) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5972893717) (lf 11678277678) (lf 5972893717) (lf 5972893717)) (node (lf 11511056563710617616408) (lf 105565330604086) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 53332287332425) (lf 1130531063778312272) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798700558169410289718) (lf 9445624760937472376854) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10000375941) (lf 3375377) (lf 7674737344151785357360) (lf 10000375941)) (node (lf 15369281669) (lf 100065759117336) (lf 15369281669) (lf 15369281669)) (node (lf 70922862534705) (lf 1130537656016338952) (lf 70922862534705) (lf 70922862534705)) (node (lf 942183) (lf 8707655911099364409352) (lf 942183) (lf 942183))) (node (node (lf 2080497675) (lf 3440973) (lf 9003056057440805912656) (lf 2080497675)) (node (lf 103915728511117) (lf 9371954881531346681884) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 1130531059751780372) (lf 13758980235) (lf 13758980235)) (node (lf 1974505) (lf 7674674273965792755724) (lf 1974505) (lf 1974505))) (node (node (lf 7822230220957683957892) (lf 810737553325326360) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16308953267) (lf 7379517380278345973806) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 1130517867491098672) (lf 5839167571) (lf 5839167571)) (node (lf 111225898279995991998988336) (lf 7674521155976508391444) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 101165338640520) (lf 918839882200670272) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416622745) (lf 8265042170506912530496) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608356753915930) (lf 140754333728856) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249001705) (lf 7305703376888051138596) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 4765048839) (lf 3195173) (lf 1098975073886994480) (lf 4765048839)) (node (lf 11879637157) (lf 116558433779736) (lf 11879637157) (lf 11879637157)) (node (lf 680003) (lf 1130500272888872972) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 8707800026287440527368) (lf 7852597349) (lf 7852597349))) (node (node (lf 401423) (lf 3342681) (lf 8781713156148537688168) (lf 401423)) (node (lf 61026049777679) (lf 8264961087021922041886) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432077) (lf 137998776336406) (lf 14027432077) (lf 14027432077)) (node (lf 132507057873069) (lf 1071933684510818316) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615582834835) (lf 819744752848519196) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759972) (lf 8855446057362144362542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832803989) (lf 936849882931986459) (lf 14832803989) (lf 14832803989)) (node (lf 141303419117745) (lf 8560181044298291658772) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 990878240020267148) (lf 14362001475) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564851) (lf 8265105225299742343240) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 1153059509289091182) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 9076689887159191650340) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13490004103) (lf 3522861) (lf 8560226100085774745656) (lf 13490004103)) (node (lf 12416589961) (lf 8855211860285916020764) (lf 12416589961) (lf 12416589961)) (node (lf 12027736542807803314182) (lf 1130537656284774412) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986815079) (lf 9003074032256896827400) (lf 7986815079) (lf 7986815079))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651726) (lf 9371954882630858309662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966907023) (lf 1130517866685792292) (lf 14966907023) (lf 14966907023)) (node (lf 16175194347) (lf 8781388847497343172622) (lf 16175194347) (lf 16175194347))) (node (node (lf 7896026202252887867526) (lf 10603749406) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 8265042163909842763828) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 1130517868967493702) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724904574675183108148) (lf 7674584207470803320854) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 253981) (lf 6346391613663047041048) (lf 253981) (lf 253981)) (node (lf 4094009373) (lf 139652204838996) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 9445372551661757775880) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 9076843009546522525732) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 548869) (lf 70926084087873) (lf 7674638259462424887334) (lf 548869)) (node (lf 532511) (lf 7526983234382605828120) (lf 532511) (lf 532511)) (node (lf 12685058205) (lf 139653010145376) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 7674512142180183867400) (lf 17114603743) (lf 17114603743))) (node (node (lf 900803497552822404) (lf 3506479) (lf 9076861034940148318264) (lf 900803497552822404)) (node (lf 1044936280432230564) (lf 7084360458003596869660) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15503909063) (lf 1130484879860072462) (lf 15503909063) (lf 15503909063)) (node (lf 7449927719) (lf 6493893502061884063756) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719405) (lf 8264925065921484406828) (lf 3288719405) (lf 3288719405)) (node (lf 1071971074081079438) (lf 1130534359360454692) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114718443) (lf 747675609374965774) (lf 17114718443) (lf 17114718443))) (node (node (lf 13745439023113) (lf 864785697394393132) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 112162266251316) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917328870719638) (lf 1062958374113345606) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443547861) (lf 7305658333195195957270) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1089541) (lf 3293443) (lf 8707908129171172032550) (lf 1089541)) (node (lf 1400995) (lf 95667712540696) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 1130512367248523272) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942032) (lf 738665111585325064) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112710479093899) (lf 3473729) (lf 8781695123058330501190) (lf 112710479093899)) (node (lf 59926403964965) (lf 109961632350236) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638012103) (lf 1130538755930636302) (lf 15638012103) (lf 15638012103)) (node (lf 13282160193960349040712) (lf 6789149493632830849036) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108525703317) (lf 3383707) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174686381) (lf 8855337969871575646252) (lf 16174686381) (lf 16174686381)) (node (lf 15101206733) (lf 1130534359494672422) (lf 15101206733) (lf 15101206733)) (node (lf 70926084202545) (lf 8560226076996030562318) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 5972893705) (lf 12080930868) (lf 5972893705) (lf 5972893705)) (node (lf 106115288719541) (lf 109963377180726) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691760790363645214744) (lf 1130538760359821392) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783975) (lf 1153003976569585686) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1351813) (lf 3277079) (lf 9445624775231123537968) (lf 1351813)) (node (lf 10846928735012479320070) (lf 8265006119719660945432) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115557171377) (lf 1152996279988477960) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990885) (lf 9445561702846107680776) (lf 1990885) (lf 1990885))) (node (node (lf 96217938911367) (lf 3375445) (lf 9076897076931306881104) (lf 96217938911367)) (node (lf 8707709976289488486564) (lf 94568603549726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124504285802504266) (lf 1107970730417373204) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15906726091) (lf 7674737324360576057356) (lf 15906726091) (lf 15906726091))) (node (node (lf 30238650343447) (lf 900809545872900120) (lf 30238650343447) (lf 30238650343447)) (node (lf 64325255864357) (lf 9371765740242601426990) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 1062946276330831899) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107185) (lf 9445471637450629873684) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302683) (lf 12885450816) (lf 1302683) (lf 1302683)) (node (lf 12953526425) (lf 116561118134336) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 1130538761970434152) (lf 1810587) (lf 1810587)) (node (lf 16443580601) (lf 8781442902787499622436) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10134610055) (lf 3162407) (lf 9076843016143592292400) (lf 10134610055)) (node (lf 11879637129) (lf 9371954879332323426328) (lf 11879637129) (lf 11879637129)) (node (lf 15369576581) (lf 1130512367516958732) (lf 15369576581) (lf 15369576581)) (node (lf 15906709733) (lf 1062924286098604040) (lf 15906709733) (lf 15906709733))) (node (node (lf 5435924489) (lf 3490145) (lf 9076870070726705397868) (lf 5435924489)) (node (lf 97318524477583) (lf 105563719991326) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415751) (lf 1130537656955863062) (lf 14027415751) (lf 14027415751)) (node (lf 1080994218402152620) (lf 9445831921022773657612) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 100615582834823) (lf 10940022812) (lf 100615582834823) (lf 100615582834823)) (node (lf 1499191) (lf 7379517383576880857140) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 1130531062167699512) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818463007429755056) (lf 9445669795834234535956) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2080563215) (lf 16107044931) (lf 2080563215) (lf 2080563215)) (node (lf 1466523) (lf 131954818023496) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 5460866824533992112136) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634747966) (lf 8781587017975575740452) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358904001) (lf 9445561719338782097446) (lf 77978150488493595035746308)) (node (lf 6509797401) (lf 86871619387416) (lf 6509797401) (lf 6509797401)) (node (lf 4362592311) (lf 698134917183275016) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 9076464691784659927048) (lf 14967038111) (lf 14967038111))) (node (node (lf 13624254603) (lf 3424567) (lf 936857580050448454) (lf 13624254603)) (node (lf 1044936280432214152) (lf 7379517370382741323804) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 48933703852103) (lf 1130494775464869902) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927463) (lf 5534689831825006821388) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801155093) (lf 3195253) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583703087) (lf 7822230229749414133804) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 1153059504323035172) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 792711605648752654) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825410071) (lf 11544059948) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651925142) (lf 8855446060660679245876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1130538759688732742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 792716003695263766) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 7305739412282139934768) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 7822230218754297856024) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819226783) (lf 137997836812296) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668560) (lf 7305658325498614562824) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 112711552966797) (lf 3211591) (lf 9445831952908610863174) (lf 112711552966797)) (node (lf 59926403915789) (lf 112160655638556) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 1130493676355878932) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551800392) (lf 9445480640251838119948) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 99516339626117) (lf 3506559) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 117659287601196) (lf 1466419) (lf 1466419)) (node (lf 16175079633) (lf 1153059504457252902) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695729) (lf 9445669792535699652622) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715094462613) (lf 900819985864613942) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 8855401025763917086774) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 138004279394392) (lf 761931) (lf 761931)) (node (lf 16577781943) (lf 6789149506826970382372) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617319431) (lf 3391773) (lf 8781587024572645507120) (lf 2617319431)) (node (lf 12282355879) (lf 7896107267041817853976) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933595545776) (lf 1130484879725854732) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892515) (lf 8707754990291166740488) (lf 1892515) (lf 1892515))) (node (node (lf 783713206178758790) (lf 3359063) (lf 1099005860212703320) (lf 783713206178758790)) (node (lf 8707709976289488437388) (lf 95668115193886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124504285802504204) (lf 1130493676490096662) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 9224444023324234301610) (lf 936825694213242892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47832447049751) (lf 10939990040) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702322573461) (lf 105564793733166) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610133) (lf 1071953478740197424) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419363537) (lf 8707655917696434176020) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1946329101) (lf 13423108168) (lf 1946329101) (lf 1946329101)) (node (lf 417835) (lf 9371954901322555981888) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 1099008061853302892) (lf 1826971) (lf 1826971)) (node (lf 140753999134904) (lf 7305739405685070168100) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 13355901063) (lf 3309863) (lf 9076861030542101807152) (lf 13355901063)) (node (lf 15637733513) (lf 7526983236581629083676) (lf 15637733513) (lf 15637733513)) (node (lf 125358554317000) (lf 137998105247756) (lf 125358554317000) (lf 125358554317000)) (node (lf 1941733) (lf 1152996279988191240) (lf 1941733) (lf 1941733))) (node (node (lf 401417) (lf 3260771) (lf 401417) (lf 401417)) (node (lf 131403519221903) (lf 8265060166213724373022) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730823) (lf 1130494776941264932) (lf 16040730823) (lf 16040730823)) (node (lf 1080994217999302828) (lf 6125057700878335901710) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 118208171532435) (lf 810734798842003486) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508503) (lf 9371765743541136310324) (lf 65424767508503) (lf 65424767508503)) (node (lf 103366625961301253300994070) (lf 1130537659237564472) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 1153002877057957908) (lf 16443662547) (lf 16443662547))) (node (node (lf 122606218043535) (lf 6346382606463792283672) (lf 122606218043535) (lf 122606218043535)) (node (lf 2056347) (lf 117661435084876) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 7674476113383164837896) (lf 15101304989) (lf 15101304989)) (node (lf 141304358953199) (lf 1044925280483475492) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1335429) (lf 17248821441) (lf 8707800042780114944038) (lf 1335429)) (node (lf 794649) (lf 7822194189957278826520) (lf 794649) (lf 794649)) (node (lf 4228309023) (lf 1130485978969063432) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 7674521149379438624776) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3309881) (lf 9445669823322025230406) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 7527136358968959959068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964745) (lf 1130512367651176462) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 8781316788803793485836) (lf 16577847527) (lf 16577847527))) (node (node (lf 83418980840616371656237060) (lf 3277175) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7583834161) (lf 9371756731943835041836) (lf 7583834161) (lf 7583834161)) (node (lf 6510223437) (lf 1130512369261789222) (lf 6510223437) (lf 6510223437)) (node (lf 1974385) (lf 9076590795872761413646) (lf 1974385) (lf 1974385))) (node (node (lf 48932092846103) (lf 864786790463569966) (lf 48932092846103) (lf 48932092846103)) (node (lf 1515577) (lf 7896071254737473241142) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 114359611883600) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798732086116386390102) (lf 8707691947592964833302) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 9002839867066505691184) (lf 10000343173)) (node (lf 15369347237) (lf 98966247473176) (lf 15369347237) (lf 15369347237)) (node (lf 1581121) (lf 1130533257969762312) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 7674638242969750470664) (lf 942181) (lf 942181))) (node (node (lf 918828892453707914) (lf 3375433) (lf 1107999865461997648) (lf 918828892453707914)) (node (lf 130304007577771) (lf 117658213859356) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044949476249747592) (lf 1130512368053829652) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638241481) (lf 8781442889593360089100) (lf 15638241481) (lf 15638241481))) (node (node (lf 7822122132367603810436) (lf 702645109250031640) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170899) (lf 139649520484396) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353737) (lf 891809493645049904) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084153393) (lf 1107963581578280974) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 84122707067016) (lf 12214362166) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953526453) (lf 9372026953419035902006) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 138005084799064) (lf 680011) (lf 680011)) (node (lf 17249001717) (lf 8560036937906308562980) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 4764852231) (lf 3473695) (lf 1044931877553242160) (lf 4764852231)) (node (lf 15503515783) (lf 8265060162915189489688) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620096901296) (lf 747682759690207244) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1089999768121016482) (lf 9445624753240890982408) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 122889) (lf 3178841) (lf 1108015258624950360) (lf 122889)) (node (lf 61026184060943) (lf 8855247890182446678046) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980237) (lf 1130504671606538262) (lf 13758980237) (lf 13758980237)) (node (lf 13429734148749317144620) (lf 9445669791436188024844) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 84023517546404981246148614) (lf 774708756574732316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702859460757) (lf 112161863598126) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295916693) (lf 1153018272033013808) (lf 14295916693) (lf 14295916693)) (node (lf 141303419347121) (lf 9445561709443177447444) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 121508719730837) (lf 1144026463994478659) (lf 121508719730837) (lf 121508719730837)) (node (lf 1548459) (lf 8855355999663247949896) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1153059509154873452) (lf 2056395) (lf 2056395)) (node (lf 2056315) (lf 7674737337554715590692) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9740205143286557491204) (lf 3391789) (lf 8560181064089500958776) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 6641602571436743295004) (lf 12416491657) (lf 12416491657)) (node (lf 125358554316932) (lf 1130533258238197772) (lf 125358554316932) (lf 125358554316932)) (node (lf 1876133) (lf 9076842994153359736840) (lf 1876133) (lf 1876133))) (node (node (lf 10035389090457404407816) (lf 3309929) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 7010555477762724118670) (lf 117658348077086) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040681671) (lf 891802896575283236) (lf 16040681671) (lf 16040681671)) (node (lf 69826438291503) (lf 7674584203072756809742) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6715326495144419672198) (lf 900806791725080606) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104703966975552176150) (lf 105565196386356) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164807) (lf 1153059505665212472) (lf 135804116164807) (lf 135804116164807)) (node (lf 16309182643) (lf 6125057705276382412822) (lf 16309182643) (lf 16309182643))) (node (node (lf 999903581552459918) (lf 8264843990133075312664) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575917) (lf 117661971955796) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 9445363544462503018504) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106334) (lf 1153011673150980132) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1204363) (lf 3195139) (lf 1044926379995103270) (lf 1204363)) (node (lf 319523) (lf 7084333434206809341976) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 792718755695558664) (lf 8523341855) (lf 8523341855)) (node (lf 8657838161) (lf 9445408580458776805384) (lf 8657838161) (lf 8657838161))) (node (node (lf 5167620109) (lf 3506491) (lf 1098987168514900038) (lf 5167620109)) (node (lf 11745452171) (lf 105563585773596) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 1130533258372415502) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 6493992581253686394892) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 8265006130714777223212) (lf 12953460911) (lf 12953460911)) (node (lf 7583965257) (lf 1130531060959739942) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946225) (lf 7674737325460087685134) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 31337759285257) (lf 11677491246) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405158271937331252) (lf 9371810780636921724982) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 53332287332377) (lf 1062963871671484496) (lf 53332287332377) (lf 53332287332377)) (node (lf 13798732086115580952630) (lf 936831191771381782) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 11074117765) (lf 3522833) (lf 891809489148756016) (lf 11074117765)) (node (lf 99517413499013) (lf 7379562404179991855128) (lf 99517413499013) (lf 99517413499013)) (node (lf 8657575993) (lf 1107970729612066824) (lf 8657575993) (lf 8657575993)) (node (lf 942187) (lf 8781442887394336833544) (lf 942187) (lf 942187))) (node (node (lf 3154370575) (lf 3457357) (lf 9076843033735778336848) (lf 3154370575)) (node (lf 130304812916909) (lf 131951865233436) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925323) (lf 1062934734143586324) (lf 1925323) (lf 1925323)) (node (lf 1908937) (lf 8560117989505461846028) (lf 1908937) (lf 1908937))) (node (node (lf 7822230220957885309060) (lf 810731500307120152) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8929043885775664726162) (lf 7896026214343152943150) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 96767425839152) (lf 14430150867) (lf 14430150867)) (node (lf 111225898279995991730552880) (lf 675621313871790100) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 101165338624136) (lf 1008911880586788928) (lf 101165338624136) (lf 101165338624136)) (node (lf 1515701) (lf 109964048269376) (lf 1515701) (lf 1515701)) (node (lf 1827037) (lf 1062977065811017832) (lf 1827037) (lf 1827037)) (node (lf 17249001657) (lf 7674638258362913259556) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 1107982273275953200) (lf 9597689991)) (node (lf 12416508069) (lf 8265105198911463276568) (lf 12416508069) (lf 12416508069)) (node (lf 14295867593) (lf 828739301008433164) (lf 14295867593) (lf 14295867593)) (node (lf 7047258149) (lf 9002947931467330224136) (lf 7047258149) (lf 7047258149))) (node (node (lf 663567) (lf 3359067) (lf 9003074085033454960744) (lf 663567)) (node (lf 91276186993368266130636814) (lf 100066161770526) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906611405) (lf 1130531059885998102) (lf 15906611405) (lf 15906611405)) (node (lf 132507057823949) (lf 1152998479011446796) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118207768879251) (lf 864776894858919964) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 123156980039726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416725) (lf 1130517868027969592) (lf 16443416725) (lf 16443416725)) (node (lf 9445818464107210014928) (lf 9445624759837960749076) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 990895282651873428) (lf 1080987066810892384) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564843) (lf 8855401035659521736776) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 1130538762775740532) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 9445624768634053771300) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10268778629) (lf 3359023) (lf 8707800052675719594040) (lf 10268778629)) (node (lf 15637881009) (lf 94568469331996) (lf 15637881009) (lf 15637881009)) (node (lf 98531217821732469624815622) (lf 1107970729880502284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 9076861008551869251592) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013707411) (lf 3162479) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715618958) (lf 131951999451166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040648847) (lf 137999715860516) (lf 16040648847) (lf 16040648847)) (node (lf 16175194343) (lf 9076536752677232869390) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026205551489900678) (lf 1144001175226966046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669479) (lf 8855337974269622157364) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 108862053744710) (lf 122609976533143) (lf 122609976533143)) (node (lf 13724904574675183108148) (lf 8560027923010472411158) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6509813789) (lf 6420178589958019465240) (lf 6509813789) (lf 6509813789)) (node (lf 12953559221) (lf 123159664394326) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 5534689829625983565832) (lf 6376054815) (lf 6376054815)) (node (lf 2105473) (lf 9076861023945032040484) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 155655) (lf 17249067249) (lf 792724799788285990) (lf 155655)) (node (lf 794655) (lf 7895918115857467949080) (lf 794655) (lf 794655)) (node (lf 12684992669) (lf 139654083887216) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 666607517547266056) (lf 15101321375) (lf 15101321375))) (node (node (lf 1006739467) (lf 3375413) (lf 9445795916415010439224) (lf 1006739467)) (node (lf 1044931881714614408) (lf 7527082315773431414812) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14430036103) (lf 1130485979371716622) (lf 14430036103) (lf 14430036103)) (node (lf 7986798663) (lf 7674485122781442850828) (lf 7986798663) (lf 7986798663))) (node (node (lf 1220629) (lf 3408241) (lf 1220629) (lf 1220629)) (node (lf 62125695688749) (lf 8855220876281263800364) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978771065159822) (lf 1130537657895387172) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140203773485231) (lf 9445480641351349747726) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 31337759301653) (lf 900814494413422636) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968320663) (lf 8265096207105371308084) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 1130533262130511942) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547829) (lf 6789194535126662774806) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 872488965) (lf 3350935) (lf 9076861025044543668262) (lf 872488965)) (node (lf 1466531) (lf 6715425574329711493144) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 936833943771676680) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095056) (lf 8560027915313891016712) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 112711552835723) (lf 3522881) (lf 9076843028238220197958) (lf 112711552835723)) (node (lf 26941055082509) (lf 7822338307344378200092) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512009) (lf 1153006726288506894) (lf 13490512009) (lf 13490512009)) (node (lf 1621357445551800420) (lf 7674593209172499939340) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 99516071190661) (lf 3408255) (lf 99516071190661) (lf 99516071190661)) (node (lf 132504104607917) (lf 109962706092076) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948557) (lf 1130537658029604902) (lf 16174948557) (lf 16174948557)) (node (lf 62129856716849) (lf 8707800029585975410702) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5973155865) (lf 12080144436) (lf 5973155865) (lf 5973155865)) (node (lf 101717107974297) (lf 9371846809433940754486) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691792317210438467608) (lf 1153035864219058256) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783959) (lf 8707908120375079010326) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1105927) (lf 3293463) (lf 936845485422542896) (lf 1105927)) (node (lf 10847144912193109418018) (lf 8855301930079440338968) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 141300197728433) (lf 1153059502443986952) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876131) (lf 7674737322161552801800) (lf 1876131) (lf 1876131))) (node (node (lf 10671480967) (lf 3391829) (lf 9445831958406169002064) (lf 10671480967)) (node (lf 8707655931444491223180) (lf 6715398556030482104350) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249052440094493458444) (lf 1130538756333289492) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15906726059) (lf 891789697939456012) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830836387863) (lf 900803493190197272) (lf 47830836387863) (lf 47830836387863)) (node (lf 64325255864341) (lf 7379562416274619760686) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309182611) (lf 1062946279485440048) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363561) (lf 6789194534027151147028) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269907) (lf 1144019866924638272) (lf 1269907) (lf 1269907)) (node (lf 1515673) (lf 117660629778496) (lf 1515673) (lf 1515673)) (node (lf 1827027) (lf 1153059508886437992) (lf 1827027) (lf 1827027)) (node (lf 17248886969) (lf 9002803831672416895012) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 9445777897618454413360) (lf 11208351879)) (node (lf 15637815463) (lf 131951596797976) (lf 15637815463) (lf 15637815463)) (node (lf 15369674957) (lf 936833944040112140) (lf 15369674957) (lf 15369674957)) (node (lf 16443580645) (lf 1071931485487562760) (lf 16443580645) (lf 16443580645))) (node (node (lf 401421) (lf 3514795) (lf 9445804952201567518828) (lf 401421)) (node (lf 131403519221927) (lf 7896107270340352737310) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040730827) (lf 1130538756467507222) (lf 16040730827) (lf 16040730827)) (node (lf 8855504637150434525356) (lf 6051207674188580175886) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118207768879239) (lf 10469531676) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772796967) (lf 7896026217641687826484) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254295) (lf 1062950677531951160) (lf 65426915254295) (lf 65426915254295)) (node (lf 1990771) (lf 1044916484390453268) (lf 1990771) (lf 1990771))) (node (node (lf 6375596055) (lf 17046986878) (lf 6375596055) (lf 6375596055)) (node (lf 2056371) (lf 9372026963314640552008) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 5534653800828964536328) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634616894) (lf 9002947946860493013028) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1106053) (lf 141304358772929) (lf 7674737338654227218470) (lf 1106053)) (node (lf 532509) (lf 9371657641756916432920) (lf 532509) (lf 532509)) (node (lf 4362592303) (lf 1130480481410842632) (lf 4362592303) (lf 4362592303)) (node (lf 2089183) (lf 9445399573259522048008) (lf 2089183) (lf 2089183))) (node (node (lf 11476787339) (lf 3178809) (lf 8560226107782356140102) (lf 11476787339)) (node (lf 1400875) (lf 8264961085922410414108) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 792718756098211854) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 6493920523659648335884) (lf 16577798375) (lf 16577798375))) (node (node (lf 46732801187861) (lf 3277173) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362477613) (lf 7896017206044386557996) (lf 4362477613) (lf 4362477613)) (node (lf 62127843418185) (lf 792724804284579878) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911023) (lf 8560081961807954444302) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893719) (lf 11543273516) (lf 5972893719) (lf 5972893719)) (node (lf 9076626847213796245654) (lf 123157382692916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 1153030364848504859) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975260759) (lf 9076590800270807924758) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 2483134469) (lf 3178761) (lf 7674674293757002055728) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 7896017195049270280216) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325167) (lf 1044920334828765192) (lf 17114325167) (lf 17114325167)) (node (lf 140752589652176) (lf 8707610875103090622472) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 774704907278172292) (lf 3260743) (lf 1044949469739286608) (lf 774704907278172292)) (node (lf 90671650296583557193433100) (lf 8265096193911231774748) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638077641) (lf 1130494775867523092) (lf 15638077641) (lf 15638077641)) (node (lf 1621357445551784008) (lf 7674638245168773726220) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 117108525670533) (lf 3539327) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421747) (lf 8855446056262632734764) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 828759092217905179) (lf 123709085556937) (lf 123709085556937)) (node (lf 70926084186193) (lf 1044913185855569934) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 101715094462601) (lf 1008906383028650038) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639129) (lf 117659958689846) (lf 12416639129) (lf 12416639129)) (node (lf 1007709) (lf 129752774836312) (lf 1007709) (lf 1007709)) (node (lf 16577650871) (lf 7305658340891777351716) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4764803079) (lf 3473693) (lf 9002947953457562779696) (lf 4764803079)) (node (lf 11745419399) (lf 8265042148516679974936) (lf 11745419399) (lf 11745419399)) (node (lf 1153027620231151800) (lf 698140415009931276) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 8781541966586139164680) (lf 1990891) (lf 1990891))) (node (node (lf 1006739465) (lf 3408215) (lf 1108013059601662040) (lf 1006739465)) (node (lf 1433647) (lf 6715425577628246376478) (lf 1433647) (lf 1433647)) (node (lf 14027432139) (lf 1130494776001740822) (lf 14027432139) (lf 14027432139)) (node (lf 1941613) (lf 8560226075896518934540) (lf 1941613) (lf 1941613))) (node (node (lf 84022336846697872777953286) (lf 10201096216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 9371810776238875213870) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262711230546) (lf 1130534360165761072) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 141303419363505) (lf 7674674278363839266836) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 85837127663780156267462668) (lf 13422362691) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558540946620442) (lf 131954281152576) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 1130537662727225452) (lf 1728715) (lf 1728715)) (node (lf 135256306679992) (lf 7674674287159932289060) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13356032135) (lf 3326247) (lf 9445795912016963928112) (lf 13356032135)) (node (lf 12416589989) (lf 8264852999531353325596) (lf 12416589989) (lf 12416589989)) (node (lf 116561924391044) (lf 1044920335097200652) (lf 116561924391044) (lf 116561924391044)) (node (lf 15906676901) (lf 8707908112678497615880) (lf 15906676901) (lf 15906676901))) (node (node (lf 663561) (lf 3178857) (lf 663561) (lf 663561)) (node (lf 96218744414351) (lf 112160789856286) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027382927) (lf 792723704772952100) (lf 14027382927) (lf 14027382927)) (node (lf 1957999) (lf 6493992582353198022670) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488007) (lf 819741998096760862) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424633258023) (lf 7379562419573154644020) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 1107986671322202139) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662515) (lf 8707908119275567382548) (lf 16443662515) (lf 16443662515))) (node (node (lf 855771350710796430) (lf 7084252369413516525592) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9224227824150015983770) (lf 123158993305676) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 630578720528236552) (lf 14832804045) (lf 14832804045)) (node (lf 141304358887647) (lf 1062939679261392932) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1138823) (lf 141303419248833) (lf 8781587019075087368230) (lf 1138823)) (node (lf 6510092313) (lf 8264916047727113371672) (lf 6510092313) (lf 6510092313)) (node (lf 8523341879) (lf 738675560167014408) (lf 8523341879) (lf 8523341879)) (node (lf 8657838173) (lf 675614716802023432) (lf 8657838173) (lf 8657838173))) (node (node (lf 3020005387) (lf 3359035) (lf 1044943972181147718) (lf 3020005387)) (node (lf 11745468587) (lf 7822284264148849655836) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 137998239465486) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 7674521151578461880332) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321931657363) (lf 3309943) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 7084369473998944649260) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 936839992360697894) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946281) (lf 9445525677347623534606) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677893641) (lf 900815593925050414) (lf 1677893641) (lf 1677893641)) (node (lf 35737953558581) (lf 8265006136212335362102) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 138002668650576) (lf 53332287348761) (lf 53332287348761)) (node (lf 13798732086116386390070) (lf 9445561710542689075222) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 11074084997) (lf 3326217) (lf 9076626843361478115376) (lf 11074084997)) (node (lf 12148056197) (lf 7896026202248525037592) (lf 12148056197) (lf 12148056197)) (node (lf 35738222010417) (lf 1071941932593037320) (lf 35738222010417) (lf 35738222010417)) (node (lf 827459) (lf 792708307113869320) (lf 827459) (lf 827459))) (node (node (lf 918828892453707908) (lf 3375437) (lf 1153035862406791248) (lf 918828892453707908)) (node (lf 97318390243469) (lf 8855446047466539712540) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679563) (lf 1130517865612050452) (lf 1679563) (lf 1679563)) (node (lf 1908965) (lf 9445525676248111906828) (lf 1908965) (lf 1908965))) (node (node (lf 7822230220957885309074) (lf 774708756306296856) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16308936883) (lf 98967723868206) (lf 16308936883) (lf 16308936883)) (node (lf 1080987069898653896) (lf 1130512369932877872) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129454063665) (lf 8707908115977032499214) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101165338640532) (lf 900825489529700416) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288703129) (lf 139650191573046) (lf 106115288703129) (lf 106115288703129)) (node (lf 679963) (lf 138005219033176) (lf 679963) (lf 679963)) (node (lf 16577896681) (lf 9445480653445977653284) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2617434119) (lf 3490079) (lf 1062946276331159600) (lf 2617434119)) (node (lf 100617059360903) (lf 112160387203096) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 1130494775330652172) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 936823495189987336) (lf 1876069) (lf 1876069))) (node (node (lf 3288457225) (lf 3211609) (lf 1153051255569743960) (lf 3288457225)) (node (lf 25841409253391) (lf 98966650126366) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832771277) (lf 1130512368188047382) (lf 14832771277) (lf 14832771277)) (node (lf 110016382146554406048989228) (lf 1044912086343942156) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84023517546408279848181766) (lf 783715955829489692) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702322458773) (lf 116559910174766) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319253) (lf 1153059505128341552) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507057660081) (lf 7674737328758622568468) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 121508719730829) (lf 14227767363) (lf 121508719730829) (lf 121508719730829)) (node (lf 1548443) (lf 112163608428616) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 1130537662861443182) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 891802892078989348) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10268778631) (lf 3457325) (lf 9445624779629170049080) (lf 10268778631)) (node (lf 15637880997) (lf 7379472334386467536924) (lf 15637880997) (lf 15637880997)) (node (lf 1630279) (lf 1071941932861472780) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 9445777875628221857800) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3342697) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 8855446048566051340318) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13624729743) (lf 1130512369127571492) (lf 13624729743) (lf 13624729743)) (node (lf 110621361578709332567834670) (lf 738668410120208398) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7895918115861830975622) (lf 1008895937332641822) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407757334) (lf 7822320306140008218676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 936857579513495579) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 6493992586751244533782) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 8855139800492854706200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 123159530176596) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 639585919782993928) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099733975230) (lf 8707908128071660404772) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1062940778773020710) (lf 1335435)) (node (lf 352291) (lf 7379481339386699038744) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 1130500272620437512) (lf 12953575607) (lf 12953575607)) (node (lf 106390194929471084095537232) (lf 6493992579054663139336) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 5167751181) (lf 3522875) (lf 1107994367903858758) (lf 5167751181)) (node (lf 15772016811) (lf 9371810766343270563868) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 1071941932995690510) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 7674584201973245181964) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686383) (lf 8855301941074556616748) (lf 16174686383) (lf 16174686383)) (node (lf 7584096337) (lf 1062940781927301158) (lf 7584096337) (lf 7584096337)) (node (lf 70926084202601) (lf 891790797451083790) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 48929945329673) (lf 819754099167117364) (lf 48929945329673) (lf 48929945329673)) (node (lf 1405154423445291032) (lf 7896107283534492270646) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 48933972287513) (lf 1130533262801600592) (lf 48933972287513) (lf 48933972287513)) (node (lf 17114783987) (lf 8707800033984021921814) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1155205) (lf 3195157) (lf 8560181059691454447664) (lf 1155205)) (node (lf 125906229502117) (lf 7527136356769936703512) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241712) (lf 1130538755527983112) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 106994141370981130044981282) (lf 9445525674049088651272) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938911371) (lf 3490125) (lf 9445777915210640457808) (lf 96217938911371)) (node (lf 130304007577741) (lf 139648446742556) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663115) (lf 1130533258775068692) (lf 1663115) (lf 1663115)) (node (lf 1925227) (lf 8707691942095406694412) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 819738699561877528) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 8264961095818015064110) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 138000521166896) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107241) (lf 8707538824106122330132) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 237595) (lf 1080969474624847936) (lf 237595) (lf 237595)) (node (lf 12416622745) (lf 9371846814931498893376) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 1130533264412213352) (lf 1810643) (lf 1810643)) (node (lf 16577798329) (lf 792723700276658212) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 10134560903) (lf 3260709) (lf 1153018270220746800) (lf 10134560903)) (node (lf 11208532105) (lf 117657945423896) (lf 11208532105) (lf 11208532105)) (node (lf 15369609417) (lf 828747552983023628) (lf 15369609417) (lf 15369609417)) (node (lf 7852630117) (lf 9076734907762302648328) (lf 7852630117) (lf 7852630117))) (node (node (lf 5436219407) (lf 3391835) (lf 9076861061328427384936) (lf 5436219407)) (node (lf 91277957943850287122169894) (lf 7527136360068471586846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832738445) (lf 1062934734277804054) (lf 14832738445) (lf 14832738445)) (node (lf 132507057823917) (lf 8707908114877520871436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 87421443301511) (lf 900809546141335580) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002839869819446395028) (lf 131953073193006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364884) (lf 101160975794203) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445818464107210014896) (lf 936830092259754004) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 990895282651873420) (lf 15033720928) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564827) (lf 117661166649416) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 1153055655428358260) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 936838888352776228) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110511187370117) (lf 3408175) (lf 9445669815625443835960) (lf 110511187370117)) (node (lf 15637815433) (lf 7084333436405832597532) (lf 15637815433) (lf 15637815433)) (node (lf 12027736550504384708614) (lf 1130538755796418572) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 9445795890026731372552) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161191059) (lf 3244399) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 139648580960286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845455) (lf 1130531060825522212) (lf 16040845455) (lf 16040845455)) (node (lf 17114734831) (lf 9445471634152094990350) (lf 17114734831) (lf 17114734831))) (node (node (lf 7896026205551422750854) (lf 783720904101576748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 109963242962996) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 138001997561926) (lf 135804653068439) (lf 135804653068439)) (node (lf 1675403389523623988) (lf 9076536757075279380502) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 253977) (lf 6715326495137909162008) (lf 253977) (lf 253977)) (node (lf 12953559213) (lf 131955757547606) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 6493920521460625080328) (lf 8523603999) (lf 8523603999)) (node (lf 70927023743073) (lf 9445795905419894161444) (lf 70927023743073) (lf 70927023743073)))))))
set_option maxRecDepth 524288 in
private def p33460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c8ff920308ea19d432386710c82195c2e285bd0b7e129c25984b100f6122c2f68407058a0b341f191f7052e074c1b08105241609a43de8583147e40649068a5d1eae43147f48f63242242d27abd08d1faa3d5c908c34923b7153451650c58d0e158c85d4a5d9486086452e50bb88ae42bc80986ab00b6424e8ed88eea033406485d90b3218a424c02d920f8ac6115c33d86ab11de2474455847e947f483451f821914c528fe51f85151489483610a82131795482e1428259070e1f3a904c317064a09ec38987ed0f9d481e4f9851713ed481610582131536145c54a5203815a17ac22a51ff8be217a422a43938962020c336874107260c8c15f82bd1e4613743714f23a3fa1fc60e181de87271d0433684b101063c8c1c986e308ba02b426e91fd07fe0f0c22583dd0fe2446c325878a8727020c04084b10e8219b48ff847522ca02b48fe83ff07261fc4900c3c308951fc63f884210e250e4e04184b1010247fc8b2866d08ea02b48fe84d309663c8c3a08695072611043e7439387fe0e4c22551fd93d6477422ac45523cb086410a821113dd4776303862693d747741098205041e27aa8eed1dd13de07ec50051dd83fe082c535439384ea479434a86990c9a129c258807b0102020c16183e307d60a648fb829707261fbc8da83c310310e4e8ee85d9019a040c2a2839323f947fe3a0866d08ba1b8a8fece851dd63cae06d80d11d5d3c8e3a0866d09c21b8a78ec08901613c0e0e481c301613bae7818f2b1e463c7477591fb8ac6063c1b88a36921b247c4864e8581ba03a40798e84a3f3028c87780fd004547de1128299004547d61b5824aa3e720bc40dc81b23e322ac23d51ef803619528f6c68b08f7115c23d42eb85d61fc438951eb8086157a8f4c45700b611f23bec77d23cf217c487c901121d47961eb83e90585478e11186990ca94786883882ea3bf01748d551dd8bb2468c081805f00460a6413a82c2a3b7206c455847aa3b3216c48f8830a3af1aa412491d5a20e23ba461c8e11185474e455891d105d474624e848f1849330e6b683431985232648d88c895e32ac40fd8af0a39f00e423951cd8caa1f6c3b885d8a397010c23951c9956e07ec57b51c7879e228c4928896a38b103c21f51c388ae11e28e0c91d115546fe10d822ca37b083c1058a46a377039c0798ecea373038407780ed1d5d46de02e80630a051db63ed876ca36b180c313476d8eda17628d9c3430cba00c411751b1843a015c1b48249235f0e7c8d6c865123a223a8d5c297011e03328d4c0fb0269469e30984310ff102d605a8011016d4436214910ca34707140f945ad8c0a468a17dc29706320bea264c4c90b5a13328d2c5dd0b36187a8d1c7d9101e10943fc51a1842227e28cfc2150422081c4f5519d9796300c4008c0488ab11544fa820f148911561058213153104f625e87dd0c1e1c143fc83dd0d9904de09b80130279114e22a83d108a5466e021846ea33315142778584903f003440f881c89a3023426880b2a32f43e447151278632449a8cac42f0ff5464e334846ca3231c8c33c86aca31f1974116518d8aa615642ec518b8cf21c7c3564823911e224c40d8823122223cc8c4c79b0c6a1aaa8c3c33b07dd46163c487ce895312a48c1c69109114606199838aa2ff010c09c517d8086157409c517ba2b222428bcc91d11dd45de41188d90b49459e003800122ce0e7a8bac2a3065545460e19150a2e703ec0bd47fb8fb21fea8b8c8f322df2404449516d84420114011516b8a7a17628b4c64108ea148c2395167822620fc44851658cda137423a51638bde17628b0d15d0d55235e003800111ad20fe48f883e91fb247447e515f89ca13ac2bb85d8993f328464f85d8a2bb4564478515b8cea011423848d78226235c2d25159923e216a431c5610b49209e47b822d104e218a8abc1c9012545564799153920223628a8c5d907b207828a7c2330045453627784ed05f5452e3ec82590d321a743fd5149844609628a3c10102e9451607d8174a1e317b48785143880e07728a0c12f227f047c0114129823604a401141dd8be2077289ec3c107fe0c8c225513b8c22071406581f4a273070c89751378fb2183c38887f8a26b088c34f8258a26720244058bca9073244c41c512d838644b2420c901108123ee48988faa26317b455648d791ae20fa466c9251199234e490887491a3239c469482990522342897c5f3225b10040ef48d7923e235a056c5f3015944ae36186e4a2530c748924923920a1cea484c73d120b248c4928904905720ac484512787fe112a892c3c1089543d61db90f4a2470f8c17f51218156077a88fc225044e0fba88ec1010045443e0b481b4964b0c541878b2490e31034887484d9242213214ac81b10e20a5288dc23108060b0a88cc10303e5445e29d856ea22b15242ec5113880a048c87749f18426083c4f8511183be076c2028138a21f0cbc1b9510d838a05840f9510b8ce211ca884c859220f247443248a7925e10fc416c82d114d23a640d88e90c7d440e88187e8a20b01dc0b281baa20724ac441c90b110521f6492887ca20303ec01150ff838a07d287ec53d0abd43ee496885791ce215a87cc925124543de1da90f587fa112a879c403058902b60e180ad21e3101c0ef41dd838604940ee50ef83860772876c083037943ae36683e90bb1) (ReplayFast.packedGroup 6 0xfbc36582a083bf122c4f6862f0386077a4f6c48b038a077c22a832913ee29744f689f314c229e60d3819b1e9d29868d08a6093e73a7c7678ebb1d22086c32e885b22c246ca4f6c455084610d424589f308ba15744f68e9f1d9e3b4c75d865d10b60d140d386ab22e20e8a4f9c1c52352467a4f6c9ed0416085453c809f155127b6530821113da027c4f94a5da15e42347ef885b14b93a5e45088f694c327d404d8a1694bb42bc32e90ba93ef3a5c4fb851f01d229840d38a6290eb297443a4a619dae1cac3908ed914c23b6a74bc0e913ee3af439587211d7e3b04530c66d2255077e0ec81df0be217cc8b2913b08ea195c53080e91d4e3a5c75f8eb91d4a1cac22b867d00b6424c3574e9781d23a5c7558ec91d6319fc02d8ea98d563a8640d88ee9d2f1cac74b8ea11d523b1c10d867f00b6115c35788ef123a2194455824b08fa0d941b4856122e63a62753cebd1dae3a5e0d3861914c5298674b8ecf215e298483d4e9790b61aac477891d10ca22ac4138e9f1d8a3aec753821b08ae016c125847d06ca0da42b091731d2d209e41390b114c241f242dc67d0cfe403a413c8f1123e216c413822d14c23f3a116c21b005e0ab41164a61834e286c04f8a56904f42cc83c90131fbe0d1410e82ad04551d9625384b309620204041848b14c21d940e28eb11e5607640ef85f10be6459423a86570cea209c824c0e723763a7c7668ec51da219f410d84570e5a0aa435488f111de247c48e885b115608b41158001067e11f409c856501f63a5a758ceb11e5742d422a4eb1838a077c2f981c503b2077c2de85f1147e071421190f703e63a1e07d81388ecb280431781c3225e077c2f8916508ea195c33a8e8701d203cc7598eb10e561d92743ce87104f3abc825904920763ef433e86ab04360ab401788269d0f280407391bb1da21cb43b2ca0b10261d92742ce851e563a1c0738f0a94c30bac25384b3096201ec040808314c20f6c91383c3083e108421184530c5e488c4098a0b244a02cc26a84e109be43bc8a285030c1248a4915c0dd01e63c3c3958f10a45348a406d902f208e40ec7c581a703ca159450352299e163c9c3968f24a44b007c052913b0f9e489433a824108ea04c41ae5227a44e16f42e084df016602242815227940211541f083df07b643bc914801d014a023489d922b0aaa489a915c475027219d41de835aa45328048fc83e107be02cc01184d501fe489e30885d8a44b486c3de8284a447022406652218c121762530c2eb096601ec0408083240211548fc8a01038a29842de84df03ea487e04480b294c3449c89f80890166008c26a8a60a27f07140f781f50c1a447c87780fb004605ec052808b076244ec1f783830f9d449e0e185c30b9643bc0f981f501f6446604480229583285c0ff8ac085d744fc19183ff05d642d6211920094c318443f74a5d9242249a4fbca5d14c208444fb4a5d8416085455b47ef838a44642ec42fb823e1fba175d0b5227e0ffc1918081010618bc17582fa941729745308207141529760ff821515ed0bee05681c303b2077c2ad916508ea19d416642eb810244fc1ff8083216a18bc056913b05d612cc03d8a5d01460bec191807b2356449c06642fb87fe0c8c17d83c30f9e112c142841f243b088c90dc69d04b142d689f83230962020485a92198bd646d2893c421224e09a417b50b587fe42d48da42fb88420bea85ac5ed0bd2484c8b286752169480e2de9202a27f12c489f82eb094e485e30192030c4d44fe040808300f612c425984a7227e16f417592038b82140289fc455080e02b489d81c323f228040ef90ef14ba028c0119203023e03ec07f84750c8219b486281f30b0a0f742148431058a0c943d988190f910bae258807b0102020c17586510c86485c90c8455038602b420384750be2077c87780a3227d4866909862723fa1734056840721e2028c877913f08e9485e17586c30d96190c258807b0102020c19183ff058a0b2413a844b0846297431791b5242717a42f5847494bb028c52e42eb8962020c1759213064648561e18452a4270e4c9059211a422084c5315211a41a2912905c2192413085452451f9a3f2086410a8940a3f326f44a4c2131291467e30881f28c5f467c8fc462d864611421c9c62f0b7a18b2175c2eb06460ffc1c983dd240124be2f691b4913f24bc1e788a9113d246e1b98929111b246c44652038c8a151c23a85f1023e157a89dc67108ea17c42ae90ee87270bac1ff83230726129c258807b0102020c16282c904ea08c422584232276028c044808d233e140c30191f9a3f227d40fd8a08a3f307fc1058a6ea2770ffc2258423084245b40668a5d0162117426a81370a06108c20f83df07b6171c304817d0209297633a80ad08ea44ec3f7c5f121dd0bae1c984b100f602040418a5d23fa070c056840721de077c05187ef22760b1418b832523fe47e4011811f08ea190417587130fb20fba8ffc64d05d61c4c3ec911ea27719d48b6811f08e91fbe8fe8407038643bc05683dd23ee0a5c08f80fb08ea19043f7862703e628023f7c7ef0e262044862c6111403431489d8219040e280289dd0c51412081452250c583fe08541098ae094bb0e4c2598081010647fc90184750c8219c49048a5d13d6406422a50b5858a0b3414c80b0a033204440487131eaf10b489d4a5d8102)) (q (ReplayFast.packedGroup 6 0x46ee45088b323d93aa622b86870ac611f242dc85b1d52388c0318fd509263f7a754c0d5092e3bd40348fd490b7011c7548e2300c6018442d4ea9808e035477a806700d2216e42d8ea91fa946ce2188613234545c63de8fe89e933d24437513fa35e3ae289dc2bb05660fba80cd01910dd053e10e818d06d2053c51f824aa26f2384436507b916241ec352512f8c9e1c4a88ec00f002e196488e5127a1ee44767f19103857e138405950f78cb21aaa862c05f1c4642ee03290b581aa3bd2859d0790d5541ee47088f4a0f34704477504f86fe3fa2174c0291e8603ec795802519f633e407680d51f7a3bd40448023044e089482783ef03d60ba4911504f857607442a3504985a6092281dc21d0cfe18fa80cc8a1116611ea2c5c4a7239d16262c485c70b15404e29e85868da73f7c03180830d3e12242b082651f7a060436985a511b2240447991911fca13f4807c0db1de923e63b586710ca91b4e1328fbd010601f42a5846f08e6130432b866d1fc61cb435788f1123e23e406d86d31dea1b0427e8fe49ec3012c0aa800300e93d3e1b88eb89e93228447b86a69e5700ac0138e9e9e47115c23e815106c622ba775c1930aca293276dc6870ad211f276bca55009e23d4769c0751d8f238441a4ec18d360e460318488871f0e3c1ed83909d7f00cc90f4ebd80a207940a84ebb843646ca75cc21d15813abe0bd801301093aae10e836b049647543564ea78026003c0ba4ea5801e05da742c21d0492478403a4ac18cfe015c1254a79843a03e40c383690496055451fc86b06c72404422435f86c60f4c1af4a118c1212042c14a0f8bd227ce300862690f7058c306858690ef04942f8855e904f14b4301862a885f10bc89b46ed96ea05f61f983f5162505e60be801902f11ba625b85028a6b03ec09944478a6a0bbe408839285d717a431341f5803a029488841f38dda190c37440b7921621da049c5090a020244066407b80f6020404184b10966129c17580b705de09ec138826501260e4c22381f28127283c04941d7915221ea0eaca6304162ae2049c3d707a228048cf8455080a47e450083d707aa0f4424581d7104e03ec01181d5012617240fa41d583da0752413c45503b617c42f9916508ea195c3388a3f158227cc53c88271422216c3554a119fc241ec85c8f6106860ab45084ac19d9a42bc846882714ab19f435541d788aa47e450083d907ae0f440eb90c514aa07d2530c7b51fd5102614882e085df02dc17584a7096612c403d80810106122c2048a0f140218441774a5d8cea0902177c455080a47e450083d907ae0f448d181f503aa0bbc0eb8a558112008c05984d50fdd0bbe22a81db0be217cc8b284750cae19c433a82ef147e3abc7a49047209e412c7de854d069228861568b0c83ab03ec0ea809100450bbe07382ee83ab10141ec83d703aa04e450ac5550bb1283e200892f8bea27e41088a628beb082c10a8ab88a8f0224057440989620e4c40a854683e707cc1e883d323ba181c2f685e92426468c20486710cea46a41af4547894e12c40408083141e07ce49789ea83bf0f5c1e8860703e902de17584a7096612c403d80810106077c2fa81f304d209d422f80b70e2a07cc1c98a0f13d617b487783b10f7a189c7919145083218042a3922b1dd6036c823903b1f1640148fd9050941f0e4c8ee86070b82484c320864320321402502c0c10045151e0449219016502de2459219125e0e4c8fe80b70bd2484c8b286570ce2151c07480e71f7a412c1568811237a29ea2a3c2ef1d5e20448de9205240d0bbe07990491d9a3a7c7688e911da60aa40cd854d142907ce1c98815236a16f42e185c50bda17ac90989eb016e191c32086710cea3a143e7828513fe07cc1c3825905de151a4ffc429085a09624fec675048204740988023014a11d22fac4b103be0bac03d80810106117c49785f48ecb109c1c4462f81f605da2fac39323fa27ac2de85c30b8a484c32385f510220caa2fac42d03ea07cc1718547817e44741f744cd8c82190c389445f902a0e4a20cc66d09c21bb20efc2eb094e12cc258807b0102020c038876504f609c413281df083202bc22a862f03920224266441983be070c20c845f063a10b48fc912713fa070c04482e30166008c1f784df01fa43ba22fc1c303be27fc04480b308be135426f86110a0243bc2fa83290df61bf48fc865500461f6c2a385d88beb070c1958423089e17d43ee91ff224d27fe0e189ff09be02948778a050656108c0f781f501f6172c88f8022940b070c19491f9004603ec30881f093ff02cc04686110a0527f60fa91270b7a44fa266c4230c2207d220cc30114020c741949223099a110c20c913b0fa510665008425083e282c26a84df21de451420c89ed14c6081c3ff8a0e883310644f6c1ff042a2be220cc9fd0832406c7d0907f1e5a0da405e89fe899b282c9118a01089e1ff426684df13da43ba266c9fd012a02cc0468a5d0832133410380bd1582295407a86d1107a132445488c0899b29745028a0913f6177c3688a21099929760ff821515da2b0428b86d10992288645c8921120e1cec377850493fb27f40ff8215159127f6510820713f927b60e184d5014a14142fa85cb0a0517d688f89ed0045106606e851f1582282451085030c1e141414884190bea299437789f785c21f5c88149ed81fa) (ReplayFast.packedGroup 6 0x244c037848b0d2212241118cfb0f421ebc32a8259097a0a7c13387090d9a3ef4924928181c63a7a93acfe1122649d493fc26709fa3ef406b8ef4a4eb3f843db8fe90f823fac32f891300de3f3c24586910912182467d8fe50fea1f8435d82671f7a10ec392845317a149c628385c1096e47ae23891eb2325244e7f08fd508ae49d4023927f1c46017c0308f7b1f621a2c9388fcf0f7e1f147ef8fe91fce15941b88912a4e349fc7118fe11fbe49c428449138ed21e6c4898914a4ff3f5432f84951fbd49c693a80611f62017c7bd92711fa949f60ce834724e549d67ea865f1fc249d47ef849524f30a0471152759faa197c7f08fdf092a388c13f8fbd0cbe3f7c7f0866909161254711803908e63f3c1368fb100b61a2c93a8fe90ac60dac8fa886f10ca228448e8919111e1e6c3b48fe70f8215747f58f43087606841d052759f9e3f8432f8fdf0cd2122c24a8e23007211c42398fbd04da3ec49388f7b0bde1eec3db92750aaa125471181ab01f63ef47f5843b19f633e493c836502f615fc93dc4b70bb149e602d91ff10ca24744479277834e0e8293acfbd1f9e3fac21d8fe71fbe3d0c2af835f068e171c31284530c362dca284c27f1f79141628285c90a1149ce1b591af23e9244e48088af08fd23fe48988fea4e3016c1b48195223249ae432891d111e4862933c6f910de2284481522b81a602140198e9e912f249444b83cea16b211448088328cbf197c91580631c4601a485a523b8d6e1952915c65f008e3f847ea92672476017c0308f7b1f621a2c3df87c51fbe3fa47f385651d521da41b8922a943f280c9358a1ea4773f8432f92671faa388c3e387bf1fbe3fac7f492310ac622ac48e88d5247549be0cf854d0b4947f610e91fca4db052423e526b885a07ba933cfd508ae011c7e7926700be018402e8f7b1f623bd41b4868b1fbe06542b2847d115e240442281e502ad499e7e78fd5008e3f7c9338fb1249643147bd524b8aca492a933ce2300ce42d2925c4570d1644dc88cc36923fd197e7f0865f1c46492c14084ad24d23f3c9338691095a12240b4815d0d2212b4244826d04fe01f47d88fbd2396039c06d89ab2231499e256926724d300e404252679f9e3dec7ef81950d2212b4244856104da09fc03e8fb11f7a472c7bd8fb100ae087407380db1d3e3bd404484fd1fca0b4c342824910d62404422815502ae03dc0f180232446089c3b289aaa4c300d4042524b8cbe388c7f08281249609fc7de926124cb1af404252618066039c74f524b9faa020c92551199d3e446477a524ba4963dec7ef81ab1f9e09b47d891e124c23fa28ddc05b237647fa917c68923ea1da43cd922f10dd498e3d7838ea3c3016c8f051bba37621ba930cf431fbe3f3c3dd87b71fd60e4c7f3835f0c360d1c5bd524b84da3ec47e783690d16016422b8fdf0aca492c23e525f83363d0a827c5610ac6413c0bd5137a26e11f292ec5f103b549562e785c90b05481e9118ef490c70f5417a4687923a210a32fcfe119f633e4343865710c61a4490392391f9e1f147ef8fe7033e197c7a18e9f0086129423980cf0912156c2aa8ef50c1213dc2ec465f8cbe49247f1520790c61a1c90387c51fce197c7f192491d3e038c13e8fbca40f3f3c43192550d221a1c31c863101da3ef492e82671f6201d441a88e110da481c125525b8c7218c4914c3690495218e9148862a47f173c2c148639faa013c7ef923f0f8e1efc7f588631fd148fe7ea923f1d3e3cac92d523f9f9e3f7c7ea804f0d0e497c7bd80ed05d248fa92fc6570c6e18c42b2925908fa3fa445587b7123a3f9c46a865f0b4a3f8c2a5803f09c211d292dc0e3247f48fc7de5247807e491a92cc6370c6a18c42b48edb06da48ae458922b0f3548fe48b925aa3c33aa489b91f4922f013c456d1e100e9218e75485631156247446a82e28e9712dc2834687a47e497492c8fcf0f8e1efc3e28fdf1fd63fa47f387690d0e3f540d2925500ea20dc45088db10c51a1e22b8ea90ac61a1c45688b1123e2384475886d122e1e543ef87e11fca1a34133874b1f620874124863f059e1afc389525d809a496e1338fb0a3eb08748fa48638cd2218a92cd23f0d6e1af435982671f62087402692591faa48e424491cb24aa01d441b88351142238446d886d04961a247f487b71fbe218c7f35255a4aa3caa8e5c36b06d2472c7f45259a47e099c7d8804d23c247b445888e110da47fc1b48f7b1fbe06a492bc2e900e9467e8cf9222a4ab1a4467d8cf9004a00a47a18669094a11c423984df09aa12242aa9220a4a719a401f84a508e211cc26f802324a315042ec524f8c9a008a926c45706e23b6c925d1ff226f44dc45852498cca00fc252924789c211c2922c4df09aa1762921c5750bb14906341847aa47f03b47de523d807602c291dc1a505c7186c2d342b585c60ad404782a0a47306a47ef523782d206ea91ac4d30bb148ce3cf8654a463013c754522f91422462916c91f11d618fa915c8e1122d48a60d28fde90c71a44252848910c61e762a5879ca44f0e8413384391f79489610e804d23eb1a248fa46e78d861b9a8b9c1ad22e5486621c83a0a40f0da41b58f7b1fd2160490351cb8b023dea3cec54d23963d0a3ccc79d0c761e62903c4a5091148160f28ef4a3ff0874345824aa3fb0b4412451fb916244dc12451e1906e))) (q (q (ReplayFast.packedGroup 6 0x13f48cf922301123f9421891030f663f8c3b386c12075449e21d9127003e42ea775c3811fbe388c21d86a31faa12d41e38eea96a310ec33f8837106a228447088f710da1aac7a786438cb63fa43dc8fe689bf4a5c1c0438588ae49e21c0c43b0d460a245a8864300da388c111929100923bd41c08f4301f6010c011808925190e063218b510d3e01b4111927f1f7a388c94880491dea0b9412c8381070a0d9427b84fb0876495c7f4867b1fbe3f3c0d48cfb19f2459c15a88f31202224c1cf834701c23f9c74f8671083200fc26f8474856b10ec67d8cf90d5643dc356865b1fc61c547f382b508320fbc26e82bd03e5459e67d8cf90a96459c1a3918d1fcd4a463218fdf1c463f3c0d482e90876495c7f4867b1c4649fc7de8837114223dc87b86ad1fc61c5415f928d81c23a7a3cbc22305ce1b0c12c871306ca1f7c3cb44198eda17640818548857f0afc20c525788762d44321806d0d3e088c7ef8e231f9e06a493f8fbd223a4a441728fe51dea19e4024928d24ad190e7ef8e231f9e10ec3518f7b10923fa432182889093159c424464396a201bc34f8e231ef6012c7ef8fcf0352190c03a92939e56088c93f8fbd1c4633e406a8ef505ca1fb691189ff233d190e21d8b5100de1a7c1118fdf1c463f3c0d4927f1f7a33ec67c8837106a228447088f7112a06ec94686310cf21abc7f2871505ce13e427a921b06ca1fb41cf8713067e190c3618fe30e523fac3da8fe7068e3d0c0218a15026e04e423a85f3251f03fc2ec528d906e228447b90ba8fdb10ec3d887ed0e0a3fac8f187290cda3f8a50ac55b142942ee21d86ab21ee196c7f18fe711f21b0c7f2918b14c12d467ef8e231f9e06a47ea804f16a23dec94682e980ea42ec1744b519c463f54027843b0d4612d47ef81a924fe3ef492585651f624a4c5a882e5251d21261b6819122fa2284424517d8cf645f294cc21d05b6092294bd27f04c63ef294ac69f091148a610e824a8d8f087433f9228856b1b1c15a5293859e10ec33e84571c46013c23e88ab123a20bc03a80031e563c8c903c85b03c602f4903529185ce44728fdc21d24820b6c8fd528f85ce14128f9c67d23e544760358223070e486a42dd27f1f7a10ec88e885aa51b20dc45088b308764a2e33e847aa31319fc10e824b10de22848bec8f712324622424c83710923d8285ac04b251242d48e543538d56196c7f3835322f94a26014819f00e94a1e3e18feaa50b030c0115281887646443558fe50cb61c2447c8fe6a43323cc4808893243149fe0768e22a4f3159423e52758e6a1ab2824c21d209149c60368488a48719fc8fe4fe1811a176274bc65b14a9244e36186e292233a5c41b465f8e224652284c72d0d5110ee7f0843b24f23f8421d865f0916244c34885091ef601b424485770c1209f44888fbc8a1310ec7f087c51fce1efc7f487690a121a247ef821d00ae159c1b8879b122a2404435824aa39703e40c48154a35b15ec92149119fc219a4489865f091633ec67c80d701c63bd474f84f7007e176426f84708f3b13ec2ec479980da1604244450988763f841358fb088773f8435b89111f621e747f486891f9e244c7f086910cbe122c3cc80630912472c2b0821d08761f047f387690f362454480886b0a1110ee4888fb10f3a3fa43448fcf12263f84348865f09161e640318489239608747f591ad1e8600d4924843b0496015c7bd925383560212924cfdf034e3f3a8d6cfeb12223ec43ce8fe90d123f7c489865f09163f84348879900c612247e791cb043a068421d85098496091c0298ef509fa3f94169850888773f3c4888fb112263f84348865f09161e6403184892396219448e888f074210ec2844a7980ae29e2517c5ef0abd1e767ef89130cbe122c7f087b71fce1e747e786910f32018c24485811ef606544888fb100ae1eec7f591cb0ac2087451786851fca13f477a827f1f7a0b4421d8245235a0e82517c19500ae0874125886f1142236c30d85a28f3324447d88fcf1226197c2458fe11c4601343cc800f00da3dec1b48a2f1fd21a247ef8567244e29e47f38f430cd248e62ae8472945f1e6400d800f1fc2244c348865f091633ec67c866908e611c42f78a2f0aea15ec3d085d909721952517c9130f32003c7f08e230cbe3f7c334848b08e611c42f787b71fce1eec7f58fcf00da3dec0c889111f620da467d8cf9096e48e427c86250bb215547a1835f03720d1c5188595145d48e6026821d1fca1a141258865123a223c21e83a08f33388c4888fb11f9e3f8448986910cbe122c67d8cf9091248e42b091cb0c121e647f392271fd216042ba87af0cd248bc7a1835f03720d1c513522f808611cc238855b24f51e667e789111f62244c7f086910cbe122c24491cb0ac2388c91c804d0f82199c3db8fdf1fd63fa48fa886f10ca228448e88db1232223c3cc83a10fc2200c7f285a309fa152c77a8473019e00fc74f5227809a48ba488cfe104da244c7f08e2324fe49247f48e2324ea3f8432f86691226122c348806f091218247e7891106da3dec2bb92711fc2244c7e78e2324ea4924488836504ce3ef4348865f091601bc24486090446096467d8cf909ee030c929928092233fa47f2868112263f84348865f091601bc24485611fce1da43cd8911123a223c7f09239244d4a0e90c8fbca4933f8432f8e230cd2) (ReplayFast.packedGroup 6 0x124c15f81b103563f3c7bd856508fa22c4470886d09be1b1c7d844df800a0b8c15f8fdf1faa06ac7bd85650876124c33e845708fa22ac48e88d50b4e186c7f588b111c223d40d88fcf0f2e137c7de479784ca001226fc43b092610e474b84df1fce1ed47f442bf8f2e10ec7ea8fdf0926001433e8457057e23ac7bd856508fa22c4470886d11ea236421d92751e9e45c47f548eb857e10ec7ea8fdf0926001417180350cfa115c02f80fb209e11f4455891d11aa16942a583bd02710afe3cb843b1faa3f7c249867d08ae3f3c15f8f7b0aca44dc36342bf9faa3f7c21d84930f2e001417180350cfa33e402f80fb11d63ef4463891d11de3a5c87b86ad1fce3f8c38a82bf0aba459488891a8918f087422b88651156231c12548eb88761e5c12186a306020a12463c47d06ca15840bd4797800a3ec413480051faa3f7c1718fcf118e3dec3cb843b0cfa115c249856508fa22c447088f50446464452a8fe524b21a6485d8fe8918f00147ef8fd501f6231c45888e111ea1e5c21d84930cfa295474b90f72322195c7f38fe31fca1574361917f0f06478a463c00500c210ec249867d08ae11f475485611fd20e1c0bd479784ca3ef2171cfd51fbe1e5c7a1800505c63fa43de87b91fd63f9c2a688c711b309ec7de48c78876124c33e927511e6240446c861b0b510b8e21d84930ac63aa4455891d11aa16942a68fe70f860b8c7f5485b896e138a424c21d05a61c8c8eb4843a3aa1aa241ac67d2031208e1348004903b10d41d147ed8cfa3a823cbcfd51fbe10ec33e84931f9e1fb47d891e11fd2207448e88d511de1aac74b86571fce1e5c2a585a90c3629823cbc7970009207621d867d23e11fb621d84931e8619f422b8005044601843f68fe90d3a20747bd856508fa22c445788e1120223d442291cb06ca486c13292811f7920767a187ed1fd21a7400282230876124c33e8457223a09947de909325011fb621d8493000a158c75488ab123a23542d2854b0a9a3f9c3388797807211cc3cac07b000918e68fa8637a3aa1aaa26fc67d06da15a441183a086a7088c129824d0fd90ba63048586856b184412cc4b70a0107d62f981f4800b388c21d8005093e3f7a0a8c921118d001671183531f62013421d83531f6219fc15a80051fbe388c31c8f4302a23dec2bb857d0c6e23d44708835034a0ba20a8ce231fbe09641a98fb1087619fc93f8fbd0326054435586ad21ee196c38a8fe31fce0afc79584df00e9054621d8e231fbe00141a98fb10cfe064c10e856111de23d448e88e11086219441a824900ea0b3c0018f2b240e054231cce231fbe001412c82b506a63ec421d867f0ac2067c94488371142236c47b891924de169c35586ad1fce18d431c8f7b0b023fa43ca87ff250d18e67118fdf000a09641a98fb108764a2441b88a10ac2236c9378fe709bf20d4470886d1e9e1ee47f44353a52e096215ac0050ac23f7c711843b0d463f5425a84570cfa013c23e88b11156238448e88f5105e3a5c9448fe71e86295432b804324710966002927f1f7a388c7e782b506a6011c026804b00923ec47bd8ef504461a7c172825902e603849118e9e86a73f3c15a8fdf1c4606a421d800506a6137c2bb85810afa3fa433d863711ea238441a82e88c6f010c21d8cfb19f21aac87b86570cb63f8c7f3855d08ea459491a44df9f9e0ad421d86a309be01bc14444df800a10ec7ef8fcf056a388c7bd88491fd2137c34d927f1f7a18dc85d86790cfe3f947d882e70f5e096231bc2b50876388c7ef8f7b10923fa434d81a911de23d448e88e110ca20d4363807525263ec226fc43b0d46088c14443539f9e0ad47ef8e23035210ec002856124fe3ef47a19289106e20d445088e111b623dc48c886d0b4e18541a985810afa01b47f4867b23ea45f435590f70d5a3ec41b286351fc61c54111869f04b21e543cb831d232a1ffc1c0c8191fd50d4e00285611fbe388c7e781a908763d0c944882f123a210c41a88e110da0ad493f8fbd1ef6212436390b501f23fa47d8836502a2088c037921b05ca481215acfdf1c4606a421d80050ac21a8c7ea84b508ae19f4027847d116222ac470891d11ea20bc35590f700ea195c7f192471e55001693f8fbd1c4610ec1c0800509be3fa433d82b5035a03ec31b806d04c645cc7d88365043a0134125886f114223dc1a94637856a10ec26f8fe90cf600141c08fdf1c461a8c7ea84b5009e3aa445888e1076223d48b986ab1d2e003c32b92391fcd0ad61c0927f1f7a388c1318fb1009a49fc7de843b1c463f7c7a184df1fd219ec9448837114223dc35590f71fc61ab438a865b1fce0afc74f8639106a23844368381000a216c7ea82631f62092c1b286371062247c40e806d005233ec67c83c702f605e401080f70202040c308800d010e3bd427b81eb0bb2156415a485b809e3aa48e9928889bf00141c0837f09be3d0c862917289bf0e047ef927f1f7a388c21d87b904c63f9c7d8865b0cfe01343558911251100167ef8e2308763dec02584df1f6200147f4856706e24622002cf7b1c463f7c0c983810096137c7d88b5100ea3cac42d843b1ef63bac34d838109be3ec493f8fbd0cfe388c7ef804b03262d4403a80251e56449c477891d10ca3ae41b287b91fce196c10e8249059e23c448f88eb000a1a6c93f8fbd1c4610ec67c80d51dea)) (q (ReplayFast.packedGroup 6 0x7040f44245843a091223ec45708f9092610e8248848f087412347e58fae1f923f5c7d70fd51f9e3eb87e68fc71f5c3f1447f88ae11fa3f4c7d70fd121464548850907b22a441e48bf91ce2392450c8e7117d20de4508836904b238441248b191c222c245ec90b1179226e490889a9043248441048b9924222e22ddc9250b7522264928888913b240448a463f91da18fa2ddc8dd0b75226e46f85ba879f22741e7489991360f3a410c899079d0036410800c904b209400648f783864972455c055248122562f691dc9127016c8ff486f892a48c2432c22313fd211e1108a5c845b1984116483f80b647b23fcc1c321e11fde2f59130820b071c08242a1844a0a823fac7d90fe91e663ec87f68f2b1f643fc41d9838607620edc1c303b507860e181e08483088412046cd8fba1b3219ec227067907c60e281f083ef07140fb41ef838a07ba32fc60f0cbd156634d879889eb1f648d3447980de44d221dc05500b63bb21c0c4db08e10b361f183dd071500163ca84f50c1200147ef42bf8cfa115c8598478800b158400282cd07023f5415f80551dea016c7d882651f7a10ec33e8457092611e445888e111ea29548c886571fca00e41798473223a154e29e858289eb13d400282cd00be3abc7ef82cd07023f5415f805b1f620e1c7f4837b1f9e13d421d84930ac6069c52644ff82b2008a27ac005010600141c08fd5057e016c7d882cd035e3f3c0d58f430072060467c8cfb04ca3ef421c84ff1202224c1d183471fce19c42388473096e17bc2a985d90c1213d227fc3811faa0afc02d8fb1059a10ec7ef849300aa3bd433e8457115e23cc23c91910ac63f947f482f3223913d600282cd035e3f3c21c83811faa0afc02d8fb108763f7c24981ab1e86060402a8ef50cfa115c30784ff1fca464447788f3123a2404455889308f20e841d1856306ca0d1c7f48fe70d3a13d226fc33f0a690e0600284a707020604002884505990e061c084df059a1a7c3cc800500be12242be826908761a8c67c8cfb0ab21f3a1c0c4df070220fc7e78005059a06bc26f884580be49a241fc2cd0afa160467c800519f615641ca843b0da71a8c3e7438189be0014166805f09121a5c7f286411d823fa421d8fb10cfe00e423884b70da63bd4283805305b6180c3078611107e3f3c1b591f510de2194450891d11ee240c44783a1086a18cc38a871f070120fe0d783b102f11b4e00282cd00be00e4760843b0d4633e467d84fb0ab218de04281af0f9d13d63b587b2849719fc10e863704950b367bd89191f9e063448c8fcf1ef613d402c8fd5000a21140288ef50d3e09947de82cd00c2122430484fd1fca1b4c21d87230cf233e40028cfb0ab23f9c32d92190d4d1b4e422800500c20b34488843b12323f3c7bd84f500b23f54422869f000a0184166848906da3fa47ef857500a23bd41328fbd09fa3f9439186790c12001c0008cf919f61b4c5788f430ab2247c7f386a70a9a0d1c478883f02251b4e7bd84f500b23f543698844859b3dec27a805909be3f52163c2c707aa0b32321c5c10a0d13d6422800500c22464321848b24d23f7c15f88450d3e001403089190c86122c24485611f9e3dec27a8ac11dea07940ab884711c2225413292828ab300e4338858b08e215642a9927a958313d400289190c8610ec7e782bf108a1a7c030848b0912182467c8cfb09ee13f47f2867915823d0c50a858b0cae19b47f1871704ca1a9c90c8fbc95e310ec351869f000a018424584fd19f233ec27b84890c1228542c5866d007209947f28fe30e2e15d457887af226913d600289190c8610ec01c82bf108a1a7c030848b091218247e78f7b0d4633e467d836506da44d47f482650aea3ef427a8ac11e862bc48074b518e061d82578c48b0d3e1224304922f0cda088c17984f70196030c3b085d9142a008c23781170bd647242cd8af09583246408381b6923f001401c8cf919f6195c48f927b08e113d6002803919f210ec67d872d0e463f8c7f2866d09ea162c8b18470923f001421d86570cb6162c2ac8fe69233001413488459ef63f7c0c78f7b1f62211402b82bf000a129c7ef800500ae0afc21d867f043a24645a881b11e8603e448f8fbd1d3e388a51fc057043a472c51f8ac09d3f015c10e82d11d7a28fc1244b5180ae0afc21d867f043a247c7de8b511c473bd427e8fe50e460b4c124886f114223dc48186338df218cc3534b51800a015c15f80632455298639186a6923f09ec00248459ef63ec402b82bf08763f3c321836909163ae4432886b123a240444788451fbe06541d08919040a055a48cc9190009190e7ef8f7b057e001421d8fcf032a190c7d8821d0cfe0da4560886f1142236c47b86ab0cae129c2c5854b0b4a24662b085671d823fa2321c2bf0c861b4e00286d30875190e15f800500c6190c488d2690009190e15f84df894e001215fc2bf1fbe497c00286431ef610ec15f818119f200d407d84df0cae196c32c8fe71fc6157409a847522ca138488844df8c863dec07d800500be10ec7ea8fdf0926137c15f8181118d23ae2de88d98b82140a463c67d118e45e452a464388763f547ef849309be0afc0ca8797249a190c7e748238cda491a3cbc21d0cfa115c52a88ef123a2194455926d0495137e7d8882324920afa171c8a110dd0afe171843b1faa19f422b80051fbe) (q (ReplayFast.packedGroup 6 0x63c249814f1faa020c503414f9faa2b9a028d13121820aec79c81e500a200d4255827f04ca09ec13890df204e42147fe86c7029e1974433800322b208bc8a5c3451fd243a2898c2bb01ba3ce2888c61123450aee13f90df2296099481382bb0916129c8548a5122210aee01c82711ffa09fc86f82bb1dc200bc32e827b210a0994813805d010a44c47b88fe9035643a47d4834500ae08bc88486c6a26309ec842827f21be43541388ffd22963aec8ac88f12222126424991312181459e420885ea2cb09fc86f514b8cfe449a15dc0330576430488c826504f609c48138ffd2296126486a514b8cba19fc842805d0d5223c447788f322b2287c8b78ebb21523dc42538fe9010a43a40c081ab068a0e7c1b48fa8a26f048c20291358be643ba15dc08900ba00cc258838109b6191c75f8f1d08de008c15d82faa26313bc854512784ca409a890c4db0a6d446639b906d0e424394132902709fa42a4247883f116223d433f911184e23ff432e86aaa21713f4872510391160dca878c04d25111b86370876085e70bcc875c6992291424e0ca83a09df33be48e1438580b20e1283dc3ab0895413e39b87211f89403e19983588d4b23c43524fd18b9a175c2814fcf85aa1be27e6c55d08e93ebe7ab81789f5b19243714f7d8d96022c1504f7b884a11427bcc42308a13dd6211871a9dfb17cc81d4ef9a2a622ba77bcea90ac6413a77ac66d0dc53bce02b86c69de30dc42b38a3e9ddb1cdc773ca510c613a7e33e8e9e9d0b11ec390907a99eb06541b68567146d29464778a1fa38220fa501c61321fd0b3603d82cc91b347044778a54859b280c00288d91ef6287c1668ee704da09a41328ef91dde1cdc7778ef1031a10e45284a03943e09b400282cd11b23dec50f8cf500c24a5413482651d0a280a755c65b0d553a1600280511d0a3aac0c68ef51fa13aae0f290ea9d0b3ee40f28eaa94073eec7e681e5031a10e45018fe7147933d603092951ef201541328f7c949b1cdc3184a1f859a287c7428fe51ef623647738cf5149a063c77b4a4d9de629342b487bf1df933d67798ee71de2063452685651ded287e7428eed059a23647bd8281143e3dd467a82811f5a3f3c755c18d21d533d602a8eab20323ee250fc2811fca3ebc7dd8fcd05a233d47bc81e5031a287a776c27f1d0b3bb474280049df7441c9144eeda01e3be41668f7b000a3b9c7768efb1de609ec8494efb80ae018c7608f431dfa3bec3908ac104f63bc2875cfd5140543167df85671f9142ee01c90b58cd211c2859c03900c60212849d0191de140ee20090ee9fcf108c0f748d99fce403c77982cd1dce3bdc2b28f7b11b13dd602a903b1ee93df67be8ef51eed413e45791530b4d40ee7558f76a0330da48dd4ff3866a04127f3c2cd1ef6403c7f98ef69ef700148078fe700c6460c7bd500f81ba00127fdc22300453fe62e486269fb715942b38fda91b3001430c88d917b53fce77380631d824a5477e8eed06e2159c5cf86af87660e3a356c47108de19c42af46318d5e18c43564ff18c0e07c27f5c66d10b53fa62ae910a9fcf3bcc2468ef69fcb018c8c14fe38c2607da25dc4bb22ad3f7e67a8cf70bb13f662ae87ce9fab18440f84fcf83ca3dd27bfc36906d63dfa7ded229104a21b2166c05f059a004c03e8a8c9f6b014c9214fb38cfe09227a1c69709110b36166805f000a3d0c7d8c1af01093dee77b84991df11c9e39b87271ff13d0e06e8ef08ed71f4c3b587d09e573a8441f4f238cda11c277ac67d0e6e3a7a775c0fb1519388e2e385cf0a0529467118a509db720542294ed78c0e43fa75ec80907253ae62f681da9d5f171c2af4eab907e1a2c1688ea191660b8c12442cd80be0b340424e9f88f6470447786ac9c4728f467dc81308a52ba630186e895b3184421890fe801b21040064a8d82ee05ec214871b8c2243fa166c005059a3a1221dc7c108a50b36546818100be001413f826519f60014166871b08762b62166c4890c9a1a5c01184bf0a0e1844166817e8e37388c00242cd86ca00141ca84890ab219dc32686410d2e0b3401184bf22ae141c3018619104611c40528ae909323be47da8ff91fee014c91482db0e361b049334ae995d207ec5514a8d800a2a34742c0dd01e63bba546c26504fe056c0ac8181000a2a3421d8cfb15b3123430c8ad90cfa11ec45791c122a623bc2d48a550a96195c2394cfb81ba3bda546c05f151a3a1467d8fb31fae0dac2ac8ff299f7001430c849919f53a167da8fd906d615647fd4cfb800a33ec711c0dd1de523668da860311b133ee02f800509121564320869708e2162c25b85ef0a0e46d43078bdb17c61e4c06e8efc951b00145468fed1f663f5c77b80530cfe1224914869710d2441c7f888ff11de1c8416d8632951b001430c8a8d09322b6606e8ef8951b2e8456c91b503f617b45464cf980b23c8a0a7c67f029d2bc60328eae958319fc7554a5d809a3a124ffc4971dad27f611089fc924b070c88848498cfe2122284c6590a11248633f92748c7319fc31c491f8d0647ea48ec04d24e5246602d924a922b088c8a549118fba43aa485c4931d2d240e1b592269203013493e48ed809a47f2473c05724b5239602d924c91c3115c76d48df80b6446246ec21b231d22a62f991208457086c115422f843608ba0e7c1bf039d21c61cb887083d3) (ReplayFast.packedGroup 6 0x18a2936c5ed24991d9612b87648db71b7c36d8654a4bf2044913c52d072541ee20f907a9db70f1476d4aeba44e2baa8f8c8d10add241e491873b0b6247c4483525d84620cd41ac525b84620d6292cc6f10fd1489e10292271779495e2f687f921de00ec0518117004549463388470a49b180c2968626a497150408252498bda4812923c3c1248301dc0dd5227a44e4902921c12306b949061038be0a37708c41ad431987fe0c648dd52398a7a161291ac3272463204c915c3c508a5489e90381fb154948863788922a43701dc14652198a923bb28b8c64522e1481e2f68815240b180c31451ed8bda47b28ffc81308a147ee212880b08a1248e49187e8a3e322e426551ed902e209a8ebc6072219472e3eb8793065e472a8eac41f075a113a8e9c3e3058904c609890eea397227c3f551bb884211428d4c5ed2075469e3c987e6a32b20548bd518f865e225a8c4c6010c5145f608781cea2f717a431448d191a224b28bcc29b0dc545de0218f22a2e3193c371512d849a0bd27c2c5ed225938b62f687f09c27107c1d5844e9c233e14709805b00b23842709cf851c5a015c7094f85809601340278f84a203013424a868b00ea474c23e462f835618ba7f2c4ad1fc9409e88c8345204d3bb601d813b0386074c2ec4ee180ca440273ec68b04910bce07e833c829f019c179405180a239f4770814f09e63bb28b3c60d2345459633f804d1f6648a419791618826226617088831131452e33f865d0e6e1aa2898c19d1159449e46f8369235d43a633f86aaa1cb225c43982b0a1bf13b427141438cea050a86ac60d21fd1dbe3b7833ca15345bc1cf506d919e15aa7d4c03f08dd3ce632e8cf88d9719d4022847485431b2c1504ee1a1ca3ce240fc7150c610ba607f8548848b197433c872305d233e20a7c0511cfa053c7704143808a11ca04bc4570436012c01388f111de23d48ac91c11d8e237423e80750286025c40f414f829e437c0288e7d048a127c86a4dd39f5208ba122cdd32152439479c906d0489439602880d51cf9430616d8fb293fb27f40574ffd89460e026e9c03f1ba53dc60c280749ba743940288e7d009e053c86f867908f641b486080511cfa013c45988b1106e23d47b88dd300e93dc60a790df00a239f401580291ffa3dc433a84db08ea157486a890b21d141b602880ef1cf93a1633c8e84829f014473e814f01da41b27f4c669095e0e023cec0431fd10e0601f838089ef13dc3ce50498d0a412288cc3452231053e0288e7d029e3b860708ee0a233198c117510b89721b32842c3330719409e8bd839e9f53459c0894dd3834a43520a7c27d210a374c8728267204e1a140288e7d009a09cc7fe802b1f52442c12482db1e7213bc854814f1159442e0288e7d005621b47638075029e442c854414f807e053a885c0511cfa13bc06a8f389f53014473e8eed81de43026e9c051034639f26e8c4a508e1053e0288e7d091612440a74cf9805e0a9c8df447f8ac211fa46cc05706d248a2424c1810d8f10e41d146a58b7a161a174d1590d49055629e922081ef14f417440518072435407b81552152236436390df00a241b4259866910911b1e7fe867d0926197401c86c7210a1aac47888ef22b2470475d8f71035603ec67c833f068a04e42ae90e899f308bc000847a8d8f06bc02f808504d2409c24986c691b3055485490d504f2437c46c825f204d236601b849300a241b433a86c7109303cc860838101ce3b82363c05120da12c477690c082ab055479c805120da13bc07990c089f70d0c75d917b07450d4e8b783a281ef03dc79c815580a2036c836414fa18219a41c040f7a24e3b847d490d501ee3ff40aa848b029e409c13690df0cba129c85480590aca19f446c847c829f020c245814f094e42a20a7c057048603dc7fe805120da1a2c0a78a1f050223bc86f865d10921aa4872911909e643020aad0d51f52449c77080f71ffa0174019805120da02140c08155210a09a414083c10362409c86f8f7100ae19fc32e80f906a642a42c484930aca2ee41028cf886a70d4c424910a86a71264122c4ef2181055602e8033010a3ea407b8ffd00a241b40aa888f22de441c47986c706a6437c136902700ae091444982d3221642a21a9c3951ffa0174028906d1ba21a8c32e828506a60bcc27d90e48d8f0174028906d06ca0da4813826d05e6437c872865d09f71c8c33c86a682ab05541b284fb06d2437c136902689f70e540c08ffd00ba00cc028906d0d46197414282f321ca1c8c33c86a711e2456475d8f710872452c1d1415580a244c483640f7811201746e98dd104ea097c13c9085204e437c0ca80570d8e0da443583630cea45b407b81550aca42a4253858b09ee13ec8ad85ef24a144c621c9092a24f0144073906c95cf0ffc2258a3787ba0b22503c89f0fc901460289126915f0e142b282bba2ee22ba028c27b210a0aec0288f7104fe09c486f8ffd0cfe3aec32e91608577281c86082bb1e72014c0288f7121aa09fc86f84930cfe42a413d8271210a3ff475d8859220e092416d84ed21c9281e86a849922c9014686a803505763ce40288fa900be06ac07d8a0721520154042848b04fe099413890df204e3ff432e88c6940f017c2538084829f04fc23b85890aca409c842838f032a0da451b4051a2ca01448548565027e162415d8f3903ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c33c865d25b63ce2122c66d0dcd02660408099048a207e0718c6a8f2f23d440f4099981a02040e381c90131091604081c703921e5c6068099a2da305c79c824522b230dc47881c9038e45b460b865d0c62295404c47978102071c0e181c922da038c628865d005624c447888f522b23b1c1178797067e06040c9819f189e312c499c0430a6924c60e481c722da314432e86312322295439b8c7718c613b463346e789b21b9a3cbd2d50da91d9e027847c828b0d5c09d409998461cdc2768c26810331643b38955013202040a0c22104460a12040c08112aa350469e86610f6200e469c4081838e0724040802281330f1c69e89551a8219840e381c5013205dc0ba836506f60dfc68781411a46327c125804d1a2d05062e981c51a7228445754099838e07244b580990046088c687409999a2015c4aa8d410cfe198469e896b1a7231641f481c707ae070c0e4916d00460b0c677802f0cba02640a08193183a129c3cb8d34828324dc04d89328133015c10e81c3038a2514498895f130e25cc04c8141028a3ef269cc48b093234e46a6c66d1645348e24f8d178072307264fc65d008a33ba647c67b0d552c8e26c847092ab071c0e489551646008a63ec04f18bf06a403a4b238cc208841eb83e90586194433286bb0dc92c060e381c9249d192632486ea92ab198462c83e907ae01141618b0112a92c562b19100960300e460e84af01ca34e24aac039183a25543a9c75314ef13640f949559a7a34e424d87b08cc32554330896b92d631624c1c7170d4d25ae01c876781c23072330c9550cc21d9a488ca77013a2c8a3d8c1c515d51d9e639803901c230ca37cc0eb184d1bd68ae822c8cc3255433080e712211b5607180f118cd198607186610daa035c62446d581e213cc63346618daa255401286f50f620aa433091bf10b223f43b382cf0d821c7437c868300720fa41ef8c0d184603ac8a68c26922300e460647b1808a00e460b4767807230da37ac6d512aa009496f896b0dea19848df885911fa0fa41ef82cf01e2038c6338c77229a1b0438e86f90d06318a37ac0e318a11b5696f8c9f0dea1b540718c168dab1bd44aa92df191e1b044b5871d0cc208b442e88fb0da91bd664f83d707d20b244aa92df191e25ac2e285cd0bae174c488802518a2303433091bf10b2441c37a8c55009a412237ac6c10e3a31443308025237e456447888591a2e31bc349826b2292317c628821b002a0f5c1f280430cd2312c1ac865506861d9c4c18b0111d21a0437a8c7d0f622c5268bc6790d52127c6354c9f80722552647cc770072038c61b4c8ba4ce09224aac1c7039245b44aa49898c8e11c24b5cc8f25ae31ca4aac96b12aa0f5c1f482c9038e0f7c0e4802304460bdc4c48c8b25b2323c6bc8c72991f0a9c1558d009917322c16a82d11a45322e2eb85cd0b8a174c64582d3193d26260e481c5019925ae4aa83d707d20b240e383df039207146a38c591a9a33bc156802304460bdc68792d905b60334647495587ae0fa416485d7038e17140e489551a8e316496f8cef055a262427180230446191c68790df045a34d442c868b00b6441c12481c512d613cc05e8c8e931333bc15681c7039226242618d390046088c3238471096212bc1434955838e07248b683df07ae0fa41648ffb1a2e0bd496e81c7039235e44aa80229af331546248c5105a20aa496c495587be0f5c1f482c91ff6345c17a92dd05564b646bc89550a4e0c344c5495583860aac4aa809d131135e668b8ffb0c8e175c2e690df0a05345e96e83d707d20b247fd85d70b8a13cc27184fd09e6071c0e492e105562624261916d1a2e35e401180050d16016c323822d08e2216440dc48b10354b8627981c703920714633873325be3144154802313161c0c06652df838e07248b64989838e07244c48022a5bb0f5c1f482c9038e07240118c730442340415381c312aa4b7404e8988a5bb31cc2eb85c509c613cc0698c9aa1bf175c2e292dd21be11c296ec4a7094a0a1a7fdc1c703923fea96dd15911e21a9a96cc1c7039225fc01152d78552314296ac07501ae013c62484ef18c50aee2b182bb1d5129ae10c8a6a8db31b6436e86548d931f7436485d8a5a7089411182f4a5a317c404880890bb20f643f852cf82da05c401152cd86ae4af2965c4290c1a05cc8d152c98c1a058c0f852c78c1a058c8d152c5814a008a961c5cf0b92161a3a5c5270e9529ae108820714d51b9e3a186e6a5831ea4215860f0f310ac61fa830305614afe327878aa57b19cc12042fd8f4e182c3cc42f985fa0f7417c52bb8c1205742c352b9824a23da949c4052525197e3d3865e85630a4415852b7849a0e3a95ac16703754ace2f69112a563109440792a0a44f205c91352ad87824ab2957c54502094ab61948cfaa253108489452ab902a4622954c42108024a9e1e292a6a4eb0f1493a52a7902a113a952c3011db543ee2ff841d0f2643ea951c5ed101e4a6a950c3fd076e113a94fc559252a0e2a94ec41d0bfe1fa294dc6050c514a5e25f9156a527048c0ec512f8c9644ba948c37b00d64512946c30724414a1e1fe844ea1f705343f590fb03d14a0e1dc844ea5031ea43cc527f8fae2fa293ec81323a949e672280d51e35209e2f488268b6317a48c444cb899616c430f52758802113a939c291060e0ac2937c6051012) (ReplayFast.packedGroup 6 0x1952769c40521dd3a8630485069d0b12042c44e7d88364a324fec04513f9327e4008c9e822700c40894a2d891e28b24b5c67f12d5374e0e192d098bf013462f4c7d892a31f26e8c48f1d0907d600881f49b9b106c92c4cd18bee334260ecb231839372632d8c8e94a3198c5284dbd8a8a4aea6d7c4052485367624f90f09b0b0134860429580a647f210fc21f0529343e20b8d0e9a03180c68045b38c0616ca631c60f18c531662f58c589af3016c73e4d67835a4a42317c05f0c5d04c62f8813091c301644704d4d88463b5a454c1c31151351e20081dc9893184466f434d8cde312207ec34d01f930ce3388c329a8312cc85d4d3d80de4a52423c045108d34e621192c69a6b181c3144d23a2b6208c1614d1fa1de1fc404491409a2f04bc0f04d0f8bf6469a680c4b70a4a141a66fc42d019607da1d3c40724ad0586214833302c20e9c3d4838c98d731b463585d88b6717ac292862486df43e43f487e50b660dbc44b400d810e00b40064cd18b1e445a65ec4272259327e20886f10616248a64dc61308621e6263bc16108520e22639c6ff09e931be87f8aea98cf100c8e991ba98c71c2c3d287f498b312dc29284e298ab019c90e4c518e0a195242dc52710b5313e3d29232989710c47f14c49807a0b0412043cb896e176426b850686ef134c26e85d886eb0ddc1e583748def1b0437b486590ca468a3b7c02b0cba27fa089c54d0692044a07ec0fd0edd30de0268fb29867010c7e644ad9fca182425686690b1642ec2f7853d24f5307633484a51ba201bc2399183182f17bc25b8154981b017c07d81ab02f529461a4822e945b016c7424843908609224c3c5230dd125ce1b4824a92bf1364371495780ca05fa2ebc05b0bad247e02d891e8f6312bc6a646619da621822ebc68b1e55137e2518d4c8963128c1f4c4d922b50b962a683471459051626c84b4826b258c0fd89768133071c0e480988267069403a40978bae367404b8a5118e5025e2eb8d9d05ca12c46198daf026632f40cf80971a0207240e3916d004e128c6c2804f095e36f433e848b038a01d4417910723821d9c1c2856119be01940358c9b1a3e3ed44498d4706ca09bc0de81788267025c68080450bae367417284b11866009c2518d85009e36bc2578dbd0916071c0e1813300ea3b1c47a890b1b9a15740a24133808a175c6ce82e5096230cc6d781c7038606040d48133069e359a04bc5d71b3a0b942588c33004e0fa465e80430bae367417284b11866009c1f48cbd095e36f432e84a31b0a19f46d7848b038604d46e6890b11e2025c4ff915919be060426f822e826b0fa465e85d71b3a0b942588c33095e36f432e84a31b0a071c0e1855d026a06044ff43e98bae367417284b1186612bc6de865d094636146d7819f13fd0b9617287b10cc2326c034805d07d11d4e33183491ba519862eb8d9d14a2034463943e992e63612172cc0d18e61d4c6de85d71b3a0fa40e383d7038607248b682cb182e008c1728daf0cc213b46c2849312be026c4c346619936088c68f83e903860f7c6e482ff05b6255c04d897e85cb30343308c170ea636f40e481c70046088c68f867f0bae36742778d8500b60b942498dae85cb07240e282e4982f07243a98dbd007230cc606866118e6071460b8d850cfa125c02780cf19360b9606682cf05ca11ec7508d1e982f00e46198c0d18e6175c6ce84ef019e326a606c5d71b3a294601f84db1e0526261f483d70386072405880b5007a0b123a9c5d71b3a3fa42eb8d9d18e626246c284ef19361d4c0678c3293130714575875312e730cc24a8dae8ea70fa41eb81c3039209e413f8081058a00cc05745d78bae173428689890a061d4c639897307d20f5c5288c0d182e09fc6de84991b5d303660b84a70f612c8e0e381c9044601bc0114989931214345918d47181a017460bc0ef186530362eb85cd0392071406682ed0a0126263a98c731646351c4c481c9038a01a418b80cc964725cc3a98c7307d20f5c1808a51858a26260e181c9007e02ba4b9c1c7039245b44b9850d0bae1734281875318e600f40e181c91312351c15b80ae931301740788c3292e701a40318c3301b2326a3a9c75301ca30ca3a9c989193614342eb85c5012a138c2e6805d12e6198417687530a0126260678c33017214342eb85c5012a138c2e685030ea7018c01c8753094e26224b9c1c9038a0174066496b8cb21aa205bc0b711490036006811292ab456c26c82c8928b064c2b291008133191c01140818cc2026404089378cda00e42588b228103026404082230ea5207e1d986f982d21b52040c9450df2207c040893701d6318a4a2c81f010203ac4a24753838e07243a94945903e020406f8c488df30f5c1f489450586207c040866101d611dc2eb85cd18aa31444aa8c6f0df214024aac48f14a2452a4a2c099038e07241108037004524de1f483df03920714066893189fa0bda40fcc6701ce02023a9c03900451be633286c30e7e1b9236ac7af071909160ce83431455026604c80810df2020436a809981320914617808101c631ba122c1c9038e0f5c1f48753048a0b0a3a9c7530cc11b9e02092cc848b08848a740998cc20fa40e383d703921b9c04c916d0586091204cc0990102207c37cc6f91819207e24f849d1b291b9e04c80810dce127c40f46e7a5be02046068c37182e)) (q (ReplayFast.packedGroup 6 0xcf20eac1d5089e10949508b8f089e10940ea8c0315722cc497e831303f62be464d84f50c262b643c686ef221a468c05c8bb1027e0b845ae82ed24550b8619783f9037e0a4420982e1113221fc44085af109a234c44681cf055e0d0c1b951fd80fa08ec144444f889e30128cec0c905f145f61fc85e522f944ae1e092d08c5b06fc0e08a6e889f113c3168bcb04260f1c531462d889e2f2c1028af91eae113c5e5820515f2083c55c8c03062a18b48ce8b5d0de244ac5e5820515f21844886820f157202b45f78517080e277c8fe9343265e2e3a8fed08920fe14dc279808324f144ae5ae86f117964674195932320e21844895910d20de2ec48fe8397226e2e3a997c12325c608c492c8358914f17cc0909368910b2214107820514dd221654c81fb15c1215e4538d0e8c5b4844227c44f10ae18b41e293728c5b0ffc211862c90af4b44227d371078a4cbc9b88c0308a60c045988af903f610742ff8ab90802113c2108b5d0de20a4405e82e1110a220c42b892b03d21fac09f878d26952b2656481fb15014cbe9b883c526ea4dc421192a11a72300c22783f108022cc45c78ab917622ff40df932f23970a448e55375a5fe4dc69b8937394c607fc57c5287876a4a1a9b8d35703a94dbe0b3805d0375345e2f884070152345a9b6c4232221055e20b8156a6d70ffc8ea4aaf82122aba1a5c3f3069547f68fe8b30a6d302ac0ed53679eae2be29b2c03f243d4d8e3d085430b054d8671b8e39092638ca36dc7a10f561b6a9afd32525bd4be650292f900454d762a2810507ce17628e6c69b23994d6e14883f710413de62008f78a42b0ca490a53598022007409c533b84da1f42895d12b0d864cea9abc40108464d561e1844ea6a72fbc59886d118054d461d8838aa67f2d6c99f8b48a69f08d4163534d803e006c06650138f4e404a9a5c7d104fe06ea9a4c3ff0c59463e209918e8eeb1dd42a2833c86770cec1c5475f8e061d7a321c5bd0c854d1e25580849dab3b5407580f11be94b4e21680cb25a5499693282829dab3b540718e60a637007400980b082af17ec98d41538de243ea003c157000e054a9a2c48109692abe0868aaea6870e5c5d853418a4e1b8299fcb5b061a2f2299ec03301614cee3208712a24b108c89252018646108c1ff92009237052448d53398f2621c2996c285265a0a2a176c4f505da2b6299bc6910ca94cd630883d121fd4cce19487fd24294cc635e828a85e30bb419542a185e20a82997cf5716b9472e20986f10bf6472a996c0372579246e20b87931236343a995c16901ed4ca634787b28eff1e1432a439ba2de0e6a3bcc03d00760d62386c77f0c6a1de2383c7070e194b5699292d501651b16362850aa64f0d74020835aa64b005c00780b2a3a708dc8e9527b8c1249ea991d19d103240e2990c06b05f14c7e14e9296a63b12f40aa466f8cde1b9298dc7930fd51c3e384870f0ca94c6601d803d06bd45ae2f7916a8543023c15053178a8a176292bc61124ad4c5604f86d10bc6241a7fdc131080a070c2f99137115207d47fd8ed2a6270884113835aa3e317ec3c98d0f0b2614ec0a491f0a50310ac94052598c224962988c405025a0d7c01e81d8a61f01b40bd530d850a0a340309148a6171adc14442df883621f416f530980ca05d237fc4250dfd4c1e40592a0a60b1ae43e9530388361bc41705301884643fa97fc611221943d621190f4a46714ac91952fd9662026c55c480da5fa2d7237fc80d0dfd4bf605e8af8a5f70a5c18b82c4920f145c186841b0de2241a97cc15f1fa91d960b28764a5ef108c22752f58d321c4a979c5c925e3028c8ab52ef940a3f52976c4f50f7a1fea975c4fd0b114ba61998388a5cf1844972d1a300ca43fa971c403025a02a40ec43678b7a170428542d786ce0b5a970c4810c12140296fc03301093f8e3048fe2a487490c761400d8a9a0032503c60f18c631443ca42d788260dac16b8a068f0f18448d1878721fd4b760c88e6ca5b3017c0bd4375911a0dd296bc3ef00ca46aa11fc23f18cd4b56009817aa5a30c8c22952cda0b2415438b9056a577122c3555295851a0a14948c061243943ae03090eaa51b1ea464d52858bf6373293dce230b09499e933817a922b184c2188914a4cf0cd407d8358a4b30f6c19a9257940a43fa927c6091a7904ae3c4812b06bd490e0678e44a4671ae425a51fd8da22fba3c3c159140908e63c3823906bd1b364ef84f519361c14627429f853e1b327f1cfe30b0944b61ee82ca8dff1bfc89651d3824e0d628ddc05d00ca06d208ac6bd0fa5044624085048007045400181109893058c624436f8fba0a6c1f742df86de0b7a27fc15f09fd469e11f914f8f0e0d7a3aec6bb0eb9452e0ac924a940b031c502413d827a313a896c60f0f2942ee29e8876879b032494242dd85ba0f341bc40c5818a42ea11ec23d024e0d7a88bd01b1f420da483f510184620a22878cb3f017a2b6a86fd223001e487a860c6132219280e08e812d0045245648a806714052d6e184831516b542ee05f80228d9b12f43664ffb823a008a7f1c5cf0a013f3687787f1007602ca795c7f121de00ec90f4c73900e31ca1b0cf2b06c13ef601f84749f6700740bd47718ee219523fdc61308621fea386c70d0ca9347e2f88d1e826310140984f2b87c60b2a3d1c7a30f5a1952781c6fb0dfa) (ReplayFast.packedGroup 6 0xe4136900d00b61a2c5b78f97070a22bc459818105c6021413f805d049240e41688f1a96df1adc3dd87bf263e391401c84b308e61edc845805f010a09e413f86bb03563f4c09590391eaa114c1a48b7d062a2dba98fc7bb0f7e4c7c3dd87bf1fd24cb2921c0711d86490c07284ef20fd4cbe2a5854d08e6010c7aa532d81de41fa98fc0e11d8504ce0268132a3d31a2c8f447338ef618ec46c472f8e5e1ccc82f51e7868a479c88c53199006301a985cbe10ffe2fa2984c21114e12f5630092388a37146c28a8bd4a5ef4bdc5755305800a431c1a2907ea3cf479c38652e98bd243f295fc3c510264c12950c011001e01fc11c491b865e246a94fc52923694a4619183ff20f54a1e216861315b2468c0ac80c486230c4421f4c7d872e10fa44fc7d70522227c6e64415805631f20fac1c303e907a620a81e8a503100497b514b8236452a93cc5e91a6929460188a508e13030c98f429f8e120a7a463c05b118d18ce33c8632a47f01b494f5211882e2ce211fc667047d234e30488d2a30346042ac92e8968b1044207840d16893c565018ed29e0b088c78a47a58f3a0d623c0c7811e0a3ccc1698f0c8f031e943c0900682570efc09551fb88660fba8dcc5cb0baa141a8a7c6090b091c3e2e3870ea22f1a7c32a50f1978a163c5e350af95ea163c579508d807e11c242ac4e110a90d861b0846ea0b319042445051897e140a810c3db07a20d6a7ded23f0a153ece00e801301653dee1108f7a9f23158c15f4f8b8b96175428044e38a8e138a7bdc22505893c9698c921e9e2f487c0ec4f158d3e1b62787d15b08da466c8a74f019c6a11ba774c66908e508de11b804306bd2fd67748a5b0b2e2fd2774c59d0b1e297a1b0c04506c138d6202812d18c700fc0ec4c4f9c6a46e407480f31bd5219634e911d10c9258e110896297d711c400a86548c9319043244af7807211c2066c011001e0332570c21904222a4a4c4c60f0ff610c42ac91a292ef05442a745e18bc21774559496384460a0a4abd08d215e125c72b48d3a47e140243ac66d08d921563368fbc901b262404047f3824e04645024361880600fc02183608f53177c5e047a585aa0b44810478185b641623bfc5df0bba2faa387c5cf0a15113e00b8fb283d317f40a681e8887b1e043bf44098a0e176429f870e854349cc43a8dcc847304a40de423592c63de20eac66b257e1b8a08ac32f26b50246048830103aa113c217933f08023dea081c425250d04069a686548123113c2178090812701940bb4091889e024430787f52502318c08081d5012608e450083c715ee20345d881031e123c541b5836d1e021fcc7744103878e053c27981150d7a2bac28e9051200a0dac81740918202113c0ea8093047228041e381c30fb21ea43d3809120720a8478b80d101aa037487889771d6e183c71f905300ee020c03e92910a6e402c2f984b7014a0da42ec802302063e42048c7a50f4e1e7c3d4823914020f1c57b8b5d101a2ec45fe841301223c2421e89bd15c205342fe8ee903d2215444182350d7a1adc2ac86550c1e1c1425e850a846b3c3c11a871f08122cc2048c7a70f3e1ea411c8a01078e1f6462a86cd0c1e06ec96081c300ee020c91180cd15d64ae4048851d0a9217642f98537200a3e2c1b4902e8fe701ac8a442a1820231543668bb120160da47c842358f4a1ea40a08f0f261a1c7c39482351e263c443618c4e847310048fd4093889e10bc049413d840a2be2049c8d30542024c0808a01078e0cac0ea9143015a04f43e84115878e1f42049c101101a113c3d3810115ee28041e3832b03aa450c056813d022a024c5758537176214747968c550d9a445a09ec6bd2325024e19581d5089e040457b8a01015a045457585370a3a024c09e8f250e523c9c3618ef4827b1f6420381c30fe6447c3cf83c712ae281c09182388127024c09e4115878e045461990ec827b2bac29b851d1e521c7c79240938f4e0f1c62a860f027a024c1444af79792081457b517387060fba4bbc977017a26624abc7d90fe6447c3cf92c1029e04f450385af0d6e0fbc8ef8288827b088411a82b90279024e03b80831d8214dc04946cda582255a176d2c126110a860ea844f080210949aa4101889e1f640ea861309ea040456c82ed029e10c48d181c322e60a84949840510fe022488f84fe854345cc0ea8101089e0bb430984f515b2053c21891a31936070c1c182a1080e4a8435b86cd089d0a8656c843109ea1f6488f83ef26160a828b9c1d502023de490842eda51a113a080d173089e10c430981d503861f6493c82ed15b2468c2038101223e2814991c0a90242076293cc44f0862184c0ea87d924f24b948d1810125fb10c494682fd02f5040620381c3020203ec89d81d8a4f345cc176844e87070e0c93c5243a4863c6a8b9c44f03aa100497b83b912c7326c20092f70862184c8d1837f25ca2b6427a81c30fb249e41f782a12276076417e917283ab4bf44b1888508aa113c98581d49c6b46e46f680e71c694c2e21887870466326c3cf83c70c26443427a8ad9029e10c43c3930b140d258e4b1820f13794c2e03e930aa5fb0754227842526914b460d791a2a583007400c80cc8ee31dc42ec52a1878e4cb43e942ed85da0caa93cc1010b5d234e960844e83ab0754440cab9041e2f2a43fc3bb046e01f414145af8ee6))) (q (q (ReplayFast.packedGroup 6 0x217c8b781131eba0684363411389163f741a2866303da3d5401c84730a96044c06b41ed845633e41548ecb104642aa089c85910be441c487877b0c76236414a8f9b1e4207b431740d789163d5401c84730aaa48bc043cda71b2212346dc40078016000c3db87bb0102001c0438da71b72342c24d82791885021e3dd87b70006002c0408007095a021c73690b71fea09cc069c0f120bd021e3dd87b70006002c04080070916156401688af0d6e1a3c0ca80d309360014110814322b609cc2a5905301420d1c7b28087091201a406b8f2c81a7002c25687bb0f6e000c04080070916156401688af0d6e1a3c7308e2b0442050c8ad82730a9638fc05083471c1e034c043c7a10af6021c32a40d3895a122403480df1bf502861b4839f111e028488388e6810343648638ddf093612b47414007915e1eec001800b0916156401683690d6e0d14331800707ae12b404084730a9602841cf819525b90286448888f121a441c399402d9f423e94674849b095a3872003c7bb0d1e1edc3df86b70916002c1218229115e001c05083690059028611b835f20420d6c8c0847308e215541f287730bde195425c85d90af6281c3d9402d915e0d1424585590016000c35d86b70f7e1eec0168fe5010211cc23884b70b6602840698113043e28541f283df0711087e78d81b9146614645184113822614645c841138c222b4c5c48147037628c2069d0b71cc206546b940a196d62d9c5b485190b2a42da016c8af068a002c00186bb09161adc3db868f0f761e843d785750af619545b5802d095a02042398471145e021e25c8a14810300940218f1b204d00b62e28da70c4a14645b4400784521564113801b002a122423984710f5e305c1eb8ddf19d20d6c1a280068017000c24588af0d6e1efc3db868f0f760f643ed87dd1b7637846d486550936123411082232626311c6c98d0d1a5a3f942ac83450f5e33ac003c369133d000e24586b70d1e1eec7f4800309de002c00383e107b21f6c1f587dd195213b432a8beb1bb6088411184d90596343469682ff1baa0ab416d897e800f002c00184ef091615647f488af0f7e1edc3dd80071bbe33a46dc8ca7032a00b460e8d2b010e310c13f80630101021e1b4802701ae409c6aa82731a1500b66dc8ce9032a377c2e285d3046e010c01c81b91992157c17240078916000c0168c1d000d00b6001848b09d613bc35d87b70d1e003c02184ed091215d41e5919325d214da005c00309de3fa43dd8c8319023a2c2568df500163ab413380d71d6d002e7f487bb1dba22bc24580030ab23a6c0ca8c810f6e3b94641824306d2001c0128045204e3a8a003c4eb0ab21adc3df87b70d1e1eec23984710f62135c2678a1521fa12a400d84ed07c5000e7f4848b115e1adc3db87bb0016000c01c827904fe24dc6a084730982152c0038ee51d963a8c75b8ee31d5a0d1433182a90456216442e885f220e23ec4878d790ef618f418686d6800f1adc2458003007211cc2a58d41098224dc13c827f0f761edc457800b000e40ac8058fb720520d1433182a7045a217442f88fb22de243c069877b1e0e18f402e86d7010a060418a83a2800f000c13f88af0f76001c07381a720bd001e35b848b000600e4239854b1fd224dc13c827f058e22bc3df87bb010e00bc01687951fea3ffc7e58f450556001c7c081ab08a610e450940878d6e122c001803908e609fc3dd87b7115e021c05080e720e502862a591e6810f1adc245803908e6152c6a084d71fd224dc13c827f058e22bc3db87bb0f2a40047fa8fff1f960aac06980071dfe3e0402e8085025606ac7a281db068e073453a400380061eec7f480e11dba1254765400382261eec3db8f6d0d6e22bc7f4848b1cda37d410f82731d860d14331802f045e217442f8839108245bc48783a3010e464c238854b0086383c0e68002810f00bc26084d91cfe0ab41b18087041e02821b1c4cf1886311c6fd83631c1e010c23984f114290d8e2a6870c866346bc44940078aca237c1b4886b06c645bc8a98007212608242d1421f9bea039c71f41138f76087c457400b9fd2122c136826104ce3b0c7b6800b008611cc23887b10a961304089821f8346069c7364113843e3dcc24a8112843f0d143318e3f1bea39fc11682a7005e217442f902711f6243c1b280d30ef637ec31e814f0dae1c74740400b9e36391410f83311c1e37d40168a51204e217c0058352866300ac4309118843f39b4089d05f01c63b72005c40d10be243c42088590cc6090c3c688611882311471f8e0f1bea10dc2a68113054e1dec00580f9066218f470e8379223a222c167821f104121864308ec7082a3dce82280e31d953db686c8e83092a42b27aacf551eda428424890b69edb125424d90949eab39b4730848d1ca93c6e78d8e6d0342383a78dc1a9033a3db2761ce2b1fea12547ee4e4586860d147b94d738056409a5bed0451aaa355c25647959a1a342c2568fdc8ee30ab413c8ff487c717bc51790fd0b8e174429f877122160f8c1ee83890f2a1eca457c8af0f7e1eec84186b716fa391424d849520fe41dc7fe924296fb35cc6ba84ad04f209fc13690771fa640e4806848d00b61a2c83f89371fd2421c761822d10b2441c14a90491e3613cc8444b6f80ba0212457c7bb0f7e35d46b9931f1c8a12b483b86b721061edc84584b3265e) (ReplayFast.packedGroup 6 0x9c413c8d4304be347406fc2d301bd016613c805906620b946c1433180b209e41e5825f143e3472172c27904be09c413a80590662350a06fc3631b8101661e591c1220e09d4138825f04f20f841f3845101be0e2402c867f1f6a0b9402b88d92092324c6b58d61070a13f46ac42e58fb6172c3ec85d119aa321c1728ce707ca335c2c2805b0f66412434a8ce285cb336c1b591e1048e335c16984fd19c5016612f80df0796470466782e506be345402c847a85cb037c12f8ccf04ea344c1f383e10712172c2e883d70d3634a468d85870ace0db467a8083173d037e06f867707ad037e13c825f04e209d41e5845105ca23cc8a991070fb61f6406f83df1f6a48a41b284d50a1215ee34d85810f6514268e09107209248a41b285091f6a1f6c3ec857b0f661a5441f8d888af7158423e8d7f192a36240d384f30b4e18646bd45098fb61f646b586950f6615842c0847d1ab113561e59107209209d426a8c931ad613f450f8d5889ab0f2c8839049238247d46528dd909fa12a641f8d8c87bf037c12f83cb23820f7c23d8d1487bf097c13a8271006e0fac1f083e704420f941c583d70d2e0bdc25385cb07c212a463740df81be0f9406f827904be09c413a83cb08a215ec02d857f09aa0b4c1ef8d8889ab016c25c83d907c2112c21c84d50a1115fe1f583e10afd15ee12f827501be09e413883cb08a2470401b83eb07c208842bd857f87be0bda2bdc57f1a2a175c02a8c8d00be17bc960857b02ed17be02a8c8d02d628122bfcd1509720f641f0844b087215fc28485d7147a03cc1868d190a56291a2ebc3e1010615d63c38aea8a132d1c0418a1c81bf09e412f827104ea0f2c22882e511e645bc8e080df09720f9c1f0838b07b2172c3ec85d1089610e42848d151a5215d42bf85d70106292c3c985831485175e5758bbf147a1e4c0b18bb88aff06646578c0d0af715848e145758742069c68d450980b636341b583a109ab069c6bf44b99ab2016c68940df84be09d413c82710796114425c80df09de13540798d1889ab13bc26a80f31ab913561b580f31b49037e25c827904be09c413a83cb08a2441c06f8fb5194a0dac64940df8b960f8464680df1a3212ac63744b987ce0f8412f8275071609e413883cb08a2441c1f584b905ea13542848fb505a613c46504509991a0b5469284f18d2e0f5a26ac2471676323425580df1a3112e61f383e104be09d41c582710796441c1f584b9048e344c4988b3b1a36172c2e18083095634643138619034e28e225cc4a704f2097c13a82cf07ce0f841c580370fba1f6c11087cf0ce61954254c48515e21e1c3664451a20e0f841f38d111a6619fc228838b1aa60dac8fa8893048e014c69b8c91006e1f6433a84a70b1613f42388ba71a9e1bc48c28ba326820902228d1c1107e34dc1f2c69b07ad0f2e13a827104be09e411088ef0796350c6888d3307ca354c33f8eab1aa21f7431890f711f2352c34a8937086f353c3908d3a87cb19fc31890f71a960f5c49b8d3f1a7647841f1c7211a6e1a5c6a743cb91de09d412f827905ca359468e83cb1b060f8c8f08dac87c709e412f827511de0b941e58d8307c6175c68e43e384f2371412f8d1d05a637041efc69507af1f743ed82210cea19521e5c27904be09d4138833086c70b4427e8c98866334746b287dd07d617543ed83ed0b960f842e183e7044219d425391cd0caa37141c5869706d60bdc6e082d316750b9601b87dd0fb6088417286750caa19dc34b85090c62464439b8dcb09be3682172c33105c90d7e33e867f1a290cc63ee87db044219d432a86770d2a0cc42848d210c6224dc39b8d1886630cc41af85090c621cdc1b191e106f3361c49b8d7a86c7014449b8da486bf35c464786590c621cdc11b43319afe016c6b08509045236dc39b8ac085cb0b948c88d8885cb19f48c885091b9624dc5268da0846f35a449b8d5c845336c449b8d96843f346c69f8fb5192d07b633892e8822710040ec40d78d1a1a6414340d38cfe210a043c3ff064e1142040d1a315d500b621893068017181c21191a2800f12dc8b140038d7622bc3df87b70f76000c0058007010e00b4811826d04ce034c736402d810e122c246849b022602040f68559005a065406b41ed84f2098471841139eaa09b480840d781ae09b469584ac81af126c2458e311c5634f460e8345046e010c10f8e0f03724ba48ed4087a03609b41338f5520a6307401f8ed4800f002c001848b115e1adc3df87b70f76001c7aa803904f209fc6a084730a96021c06b90b7218e0014982909520a6044c1148fa1182e07b2114c195014107b66068365034e0cc2089d0c7216e3d940d08a5110be45bc36340d78f76000c00380871eaa350435b848b007211cc2f7827f04f2002c45787b701ae43648508ff520be0d1433181ed10b2217c883916f1126237c1b28fa50226157c87e854110924b62089c113181907b61158cf905523b7441190d682271eec3db90d904f23fd4457834504fe152c35d86b70d1e1e84089857f1f4a063405041138aaa350450a837709aa12e486b8edd058e195439787711315035e00187bb000e3d546a086b7091600e423985ef0a9609fc13c800b115e1edc24690ad16fa3f741a2866303da216442f9107121e1dec31d88d91f36044c2bf80d721f9044e246848b1fba42b41a2866303da)) (q (ReplayFast.packedGroup 6 0x19fc01b8c21057235a402c84971ab213c42f78d6a80b319646898cd51e9e441c477878d0cfe016435484f10e2e35aa120c25f04e60cc431a82410a1233722bfc4ef193114261398d1d03221e341eb8509108e0cfc48e450984e60adc63880cf01ca32646cd84ef09e61a82120c25f066218d41208509079615fc69086590e2e19cc24f8d1a8aff14241e5867b0c6a489488388ef0bde33840c8891d067e0f2c42382b701c231d2284c67b0c6a1c54192857f0c621a9c24e84970cb219bc423833f123a0644284466f9a3234542588d208aff23bc479910722de4894667836d0afd0906198867b04be18d43c682730cde09041928687199e349402581910ea21d3c3a28d191a42127432c86a90f9623d43738ec7195e00a403a4687848219bc0268ac1093a211c19f891d0322338c3a88cd8848319bc1e586870cb233841208d208d0f19ec35388ef220e19cc91286c71a4919ce33d86a70ce6013431c467391ea3b1c4778687199e0db40c88f610ace346a337c67b0e2a0f2c3378d21199e349432c86c70d5623bc8e088e10ce51b1e24b867389e23452337c715079619ec02691f5220e23bc1208ce319c243dc24b84f119ad0f2e3ee83ca848301348fa910711de21b4763867b0322247419f866f0c7201d407090f70cae009412082b9056e31d2337c49f092e18f66bf84f11b6518d613980371862306c60a83d70c6a18cc61c8697184a239431dc493185918d67a7910711de21ac44e836b0cfe00dc35386350f36159c61646338fba1c5438b8c3507970ae4337433184be09cc01b833107960f9461f43cb87960f9469443cb809a0f5c33b869b1b8a339c779819110da441c76388ef0796127c6db433187ae00dc708825f04e619dc1988d1d1836333c68a84970c7618cc417463b8322125c070807518ae00a415b8caf0dce349c75588ef0c6747041c28d1a866319dc01b8e1104be09cc19886951b8a30fc6738d8d092e3bcc0c8886d220e3b1c47783cb81c201d47558c7f0052377415b86e7198d0cc633b80371c22097c13983e707c20e24350833106d2305466e8cd7092e1fb41e5462fa3824a2a284c1a919b50cc633b9229220e23bc435916f0c8209cc01b87dd0a120f2c1988317063e1b942bf8c31187230d42f7c6591305142633b80371b063624284918b1d56364c3da8d8a8a13309424f8d7e866319dc914910711de21b4763886b22de1904139803707960cc438a83250a1215fc2ebcc31092609e22bfc191073e0cfc4234509806e18c46188191073e01d419f802504810f2e60a8cdd19c6125c8c58eab19d61ed467243318662122c80c433196860cc461c8dc1092e2e92198c7d9176e1bc45d942799b5a125c616425f806e0a2c06fc6b307ad01666898cd51ab223946b8403784be09c413a805901be0f2c13c83e507ce0f841c4848b006e0fac3ed85cb0fb217441af85850f6619d4238869505ee0f7c1988d371a2a335c6c48d7f06d21c8c169849916822cf46bd85330b2a2cfa198c493091e346c69f8db304520cc439186591e910f7e6b084931ab10cc602d88df19a6412467142798796037c02c827504e2097c13c833106be122c1ef8d7f0286356468a8cd71b1a159c53c8fd919690cc612f82750796037c02c848b04e200dc2e585d100c6161c7a184890c820f8424583d90b96112c8d1833109de0f642e184710702340426ac7f108fd0cc61ec83e108960fac1f082f707ce0e2426a84991a3634fc6b08db7066236ca26accd91a7634646ae8ef306d20634935447f94d62212198c36b05a60cc21e5c25f04ea016424583cb0ab2037c13883d70cee1a5c23f8d1b1a7e35846db8db306d61c8c169824710d2441c47f88ef0c6511fe1f5827104be0f2c1eb869700b2122c01b867508e2162c13a855901be09e41ec849909aa24dc1c082c908fd13561f583e105ee0f9c1c58da51a7634646ae8da106d61c8c1698b410dc211fe8c28240879709c412f827500b2037c1e583d70b961744228c7ab0b050f2e1e583e707c20e2c1af848b07d60f6433a83df1ab234dc68a8d8d1afe0dac24c8d7b126e0e042258d870592319421c82ab162d0f7e249848f1a3634fc6b08db70452016c8fa86590e5a3d221e5c3d7079634dc2498d3e8797122c01b83eb07b2170c2e886410d2a0f2c6bf84990f5a35ec6068143126e0e042af82c90f1209021e5c3eb07c20bdc24583d90926123c68d8d611b2e36cc1698937070208a422582c918da10e41558b0286c7368c49b8dce85cb1cd43918dda81bf016413a827104be09e46b28d1d1a86037c6c1805b0d160b941b1836506d637141eb86410d2a3704824886d116211fc606848b07d60f642e185d11b5a12346cd8143126e0e042af82c90f12211a1b1cd651a3a360c449886b22de350c21c83a1034e36b2172c27904be347406f8d8304e209d46b28cdd11be0da4435916f1a86359421c818d0741037e13882791a86097c68e827505ca037c68e8d6519ba0da41f383e107120fac1e584fd05ee0d8a1e5cd1d1aca33741b483e707c20e241f583de85cb09e412f8d1d04ea359402c848b04e20fac1f083e70ab237141c5836b05ca0f2c1efc2f506c7350c6b283d907c20d8a1e5c2e504f2097c68e82751aca016424585591b8a0dac1f383e1071609c46a183eb07b213f417b836388960cc621c8b3885cb) (q (ReplayFast.packedGroup 6 0x1f0c17286310916127c1f48db084bf19fc12f834d0f860b94353425f8cfe0d3c12f82c9094634da1a7d2bb07d10b2612f848b09460d3c6c3425f8cea0fac1ec85c30ba2050c1c0855f0592097a071c0e3093a1aa439b83e281c734ec6bd869714c23682022c04d048201641378045093e125c07142e58e6a0b942788d9289c3196432d8dcf1b4612c46c540e39a7e412431e40458482016413787dd0baa0fb42e585c3044219d41eb804501c6138434b91cd1a9e354c6e48d510f86462c6ab44e181c6013469b8e971aa247cc1a6c6750fb60d443c5855d1962367469f40e381c603bc69d40e391de038c0708c5a81c719d47fe8a1f1a6d01160269049008a038c0788da081c7011412083d700b21a5407186330a120d3c6e484e10c720d345268c688c7329346cf44e18cea1f741a882311b9e31ec27086ea8a13090402680450fda1422319c0f11b4914261eb869701e235ea022c04d209209047da83d7008a23bc07185090d2e18cc2798c948c67090402687ed0089142633a8c791ffa287c6c44045809a41241eb86750482016413b826f0fba17541f685cb0b8608840228695239a36246d9890b0f72375a022c34f009a41247da83d70cea1f742848697008a01443a1895e8a130f5c35084b11b950d3e396896a808b37241eb8045009a1a848b484f30a96328c2ae8c85043e32540cf82ba84bf0d3c423424180b209dc01b8c3104de037e0768d4280b300dc02c824104be142406f828b1a3a18e46e280450c6619bc3248cba8c670adc319466f8dce1f3a324c19d120224746e1833f257918e62e586750442170c3ee85d507da47346c1853107ae1a546e085cb0cea08842e187dd0baa0fb48e68d83009a18e465d8029226118e648f8c9900ca03ec8b680890c6703846384531892a36b2284c25f006e037c61843e58fba1f6c99b43cb89fa30e215cc03d056e487a139c497009e1fb212fc241006e1a8c145825f04e614c402c83e501f6125c15c8509004e18cc32c865b1b6a373c1e58c5e8c67009c24b89ff030206a446380cf00ca325a298c3e50aba14c2284c0370d460a2c28483d70cb2196c63d8dcf056e13843244509848200dc351828b04be09cc1f282b9092e3ac215cc497009e0f5c68d82b9004e315c15b88470dce349c32d890b11de47044378d290d2a34944558dd1191a346426d8f248573346c0d4863313fe0ae432d86e71a4d0f9624b804f07ca346c6578029251218cc1e5cec70f2e0f2a1f2c66f092e013c23b83d70d4600dc28484b5115a125c01483e5197232dc41191e1197e331c32c8695145a3302284c66f092e0f5c022850900520f9465c82b709b6478490f8cc7190a1a5448f8cc08a63125c027847707ae19dc33a80450d4600dc3ed847502861e2c25a8531067e08c41ab84db09b20f9431986390cdf06a40ce8cb88c7301d452e8833059e45bc40e832a8c67346c69081a90cb227fa284c497122d0f960138029189909ce12f80370d460a2c1208c1b006e0f5c616849323c230fc34a8c390c663b9a12fc3d70cee19d401b86a3051609043ee85d507da172c1f085c30fb20f9c110825f1836309410e91cd0d2e0e2c61f8c3906d618cc1398c2d0da60f941e58bb5136230d432c86c10bde23c4916878f090a2eb21f2c3d70cee00dc1928755108e1b9c61a833f182617bc0d090a911e509ce2e586750442170c3ee85d507da47343e8425f87ae00dc351828b04e6097c6c382b9079619243ab84e11af60394632425f84e6090401b86a30516097c33a87dd0baa0fb42e585c3044247341f283cb0eaa1f421f2cd2100a236c4026849f158109ce12080370d460a2c12f805907ca0f5c34b85cb0cea08842e187dd0baa0fb48e6806d0cb219dc284827301c2315c7fe863581de3462284c65907ae19dc6948dd91b6e013424f90f701a623d416d8ec7194a36740708cc70a1231fa1f2c659048200dc351828b04be0f5c33b80591a2a09cc6c686951b120f9447788f5220e3b1c6c28c9500ca35fc6ce80e1196a3194284c2b7011227f21f2c3d70cee19641398d8d0d2a17bc6c442739e92489212fc3d70e2a0f2c12f8d151b0e013432c87171b121a541398d8c84bf0f5c33a87dd0baa0fb42e585c30442473434b825f1bb21c5c028425f87ae1a5c12f8dcb1a4a196402682738c72127c31e425f8cea1c5c390866f1b3e48947fe886d18ea3b1c0138db1093e317a120c059006e308468983d704be35643488697051635946b5824107ae1a5c6b586911aca01b4022822104e623bc47a91071d8e36146498d611b3a32cc07d802301120cc60708c6084e70f5c34b8d6b0d22359433b8631093a357425885ef1ad1097e1eb825f0d66359212fc3d7006e3084689804d0d46125c1458e9f0cee1c541e58d690fda43da120c7150e2e0f2c6b4405984be09046898cd500b235c401b8c2104e63594198804d0fba17541f685cb0b86088433a91cd1ab21fb42e582210b861f742ea83ed0cea47346ac8037184209cc6b283310cfe14246b683e5057243dc6b44509921635821f2c5cb0442170c3ee85d507da19d48e68d590dce32cc01489451ac10cc624b83e51ab1016601b82411842344c0268cd504be09cc6b28f4f10da441c76388ef00b20cc424f8d60866337246b686e7196600a47b8405984be09cc1208d651a2633547a7910711de) (ReplayFast.packedGroup 6 0x22c405d806d0296364a05dcd75048e311c696804723ea21b4458836b0296364c24380ba8297311c4378dba817733ac696804700123434015821b07d6172c1f08069195207dc06c8da909da376c17f82db13262b1c59e814b01762092123cd7507d6172c1f083e70ba21fb46ab824700ba0184031805f19520bd46968d9319d60e2416883691072378c2c6856916790b0639b8da8848f091c69682c10fa21a24111884101bd0b061238d2d1086000c1238d2d0d12088c3ee82c10fa5210e1f085cb0102088c34480df0ab21f44420c6670f991a2611187dd0fb6172c2e886890b061a7432a826d103b19c43e946899b76364c344879b008a4cea3cdc5cb07c20202344c2230fba1f6c24982e59b8e1a4c91d42479b7635d43f6824719d60b946c988df1232219c8ac884085cb33ac6ba836907c20f9c12183890fba1f6c172869b0d12000c35b89ab0ca91a26121844d80120a12172c2430012172c2e8858723060a12123c2431aea1fb46ab83d907c211341f3824710d6227417285591bc60e2c344836b0fa21f743ed91830d2215843cd87691bc2199c32a843913510b966ba87ed1aae36ec123886d116221ac8b7886722b2090c1ec83e1089a0fac6c982e5103a376c17b82d3108210e45a348418012343424684931b52371c7f48937190608b46ea483980122cec001929485cb090c6dd8d75001234342e583e107ce17446f1838b0b060dac6068ccb06860b9240ec05b0d16355c14a8365087249da14ac6950fb61f643d9856108fa124c0018dc6848f091c6c9868b00b60a548248ca91bb613cc0798da8848f15646f18689048e0a546ed84fd19511fb66ba80091a1a1fb440e82651a5a09fc6e3867f107236ec2498d9309da00e449b8ddb010a37542f788f111de45648838ebb1de6332c0d58cea907309fc6e3881d00c6364c2498dba903b207441c827f1b8d20e66ba80091a1a197433f86ab11e223bc8ac91071d763bcc6658ceb106b00d4410c05f24a51fbe47890e88fdb35d43f6827f1b8e1f443f7881d84ca34b23f7c0091a1a197433f86ab11e223bc8ac91071d763bcc6658ceb01f6017c2ac81ab118e364a3f6cda904fe371c24c8dba81ff03fc3f783d121dd1f860098ea48f97048c92d47b1919222ea3d6c30d0f2f106c910479587fe0c8c89243a5883e0e923c7c5f91b991e261ff91288ee7108c04343a5874a42123b8c31d0dad1d5e20d889e8e8b1aec3b14743880241ea399c6d11cf91cbe6ea82a91aad1c360048005055234ea373c3eb0dcd1bde45f91a48dcf002416246e1880244a236bc40108951b4e21286d28a37147c28d46d3901649d2363c3fd0d8d1b3621892c68d8f0ccc1d2835c8d53108c9414687a32e187a339c5eb0a4a46d22e6c5cd0c5119be69a8aea8c93192407080ed1d65192671d80e71be5034606880d51be518f66fc80e11d1118e627983928c671e2c3e943cb879640f2317c6010b09175e21190d48af70f1c042455d8c0e14262f6862889e316f487744e18cf217ba258c60b0bb10f8e30185d887af0c5439e43cba0ba15a47c6424786d60b4c123434f80960d3a1a8c65d0d510d3e015819100e90d361a680ed01b637da1a6cf0d01aa38da172c1a1073d0b26928855e85831a6c47c42bb8c4e206213bcd371aa6158c69f42738342158c46b82ba84df1d44130c7dd0fb20b9c97a4241848230946bd849b1afd09061208c29091a30b2120c491092a365a075d1d11852125c6bd40e3893212346c140599afe36b42478228806f13b46eb4009806e0164004825b044219d406f80ed1a6d037e3ee87db222d00de02c8009006e309434f83d680b3002412d8261006e01646188c1f0cfa037c61680e311de47041eb869d187e158c8e140e394aa18c432b82c881bf002413080370bae016602c800904b6098406f40598012096c3ee87db0cfa125c33a91e304e61f7487b86310e2a016407191911b42257c6e540e38fba352c4af8d3a80b31cdc3908d4e808b1f6c3ec869d070e1eca004c00900b209bc688803701da306a004c241006e01140048c250c76011401b824101c623bc0048c2500b618ba004c045006e01641378c1f0482038c47791071f6a304427e8037048219fc022805904de307c07188ef220e3ed460882e506ca1f6c3ec8c392092015c60a80090af630fa004c045006e30e40048c4700b209bc60f80e311de0b4c120872307d60f8417b88fd0cfe09dc3ec87e10dee2d8461a84b10ec5002601b805904de011460f80e311de441c824800904823ed4608867f077a0d341a788f1043a1ef43e18c3f1876196c3b4922d0d82211c2518c35058230a40758c0e869f307c1f583e109fa0bdc61c82d316a50d36022803700b209bc12083bd185a122c1f583d9093230a433a8ffd12aa211a172c24711260b4c1e58c2485931f7438a87370e5a30a44af8c3481c7011401b867500b209bc60f82410cfe1f7407190f70c6230d438a87370dc6136461440e3808a00dc02c826f183e090433f848b01c61a9c32c8c3507d2097e61484991859038e39b872d18520fa461a4045848201140718497009a20d2071c045220e23bc4368ec7048219fc02c826f0fb6097c33a80e306a21e2c1a6855d0f860b246cb863d093a4642164c49f1b3a248466540e387ae038c32d84e11aa21274526425f8a1a097c32c84e1069a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x366c6d6849b086f09ec61842bb81ca0aec13d825e857710dc69d42818576350c69d8281086f126469f42818576350c0048cf10cba344433f85cb07c21f0c3de86ab1aa2354c47888ef22b2441c5288f4f1962334c07d81ad0502017c1d888c702ea34dc27e90fe8577172c2e187d908921d3c15d434f8012197432d8d06858343a4355867b1a51097e12f849d093e365a130c0e504aa016c1a782c10e9e0982160c5cb07c2350c69d82c10ad231ba160c5cb07c213f40a782c106f602021a7c0e504aa16341a784371a850d3e2c68715069e016a2c6c25501ca098c7c5858d0446037c336876117c916361318d431a7615a624e837d84d2307a1a7c5cb0b861f6422482ba8583350c69d848f1a6d09f679c867f25b5039607285d50b9646dc07280390af503ce2e185d10d5903c668c84991a3503ae2e583e104f9039612a805b001203cc07282c101d600140788c1881d70df4075834f11e223bc8ac91c111ba0004015928b18490d3e5268d9f1af61cb433e835085830c0418587dd0cda1b943a08f8a81cb00241608823069e001460c80e518a50d3e1538c6901e2303a160c30105ce03c42b440f384aa016c004834f01e615a41608cff055236fa2b4c00918320aa461a42c180b609541a780f306020b9c24e873700120a1c037869f17ca2d4416042e78e1a367a079c34f00120df407980051b3e30a432e802b0e5a23748ac88f10d4e19ec173437d9b3603c4618414b80120df40a58d0286fb0aa41538c7486cb01bc34f82c0869f0c0418580090fba1f6c33686e50dd63c14143430b80120fac1ec82c310461b9a173c7bd1b490b8e01d8ee085830ec48a4429586020a06004828684fb0214968922284ab1f1c02d414b8556314a099cd1b034a306a05dc5c30ba219a48f5405b84aa371c0998d930176016c6dd84950295016e12a8dc70266364c05d805b0f7e378c2b18dba80b709546e381331b2602ec1408ddb052a22cc171826b1a5a016c824827d1aad0a568f4826b1a590a0612a8dc70266364c05d868d0fba1f64135828104fa34b46238d570d16016c8f488b305c6092416780f10e261d246d442558266364c0048d0d0cba36ec24982551f22378a12ac2551bb604cc6c98dbb0176124c33e80091a1a19743dc86ab1bc223c44779159238229441c288ab199633ac65481ad01f60dfc03288c702f634b42b082690ece311a12ac1331b2636ec249867d01761f6c3ec82551a5a1a6414a837d04d21ee43d98c471bc215843b3907912150a560998d931b76124c2e585d11bc6160c2b18bde84ab124c0048d0d0cba016c12a920f1bc5095602d80091a1a124c33e865d21d2092c477836523820a52099c1331b75094633880de82970a0462341338296094434f86911b8e095403682c10296094434f869104aa34b409982e7188d0b0605d849f05ca311a12acde31b8e34b4675856706e228fc12a87c884a3052c6f180091a1a172c2e882511b8e19741608c8f11de441c1858ceb0b0e3d3c69e8d2c8617052c6f182511b8e0024686865d0582323c478915901760b9c623802b11ba04cc696822301be098c336872e826700246868de31b8e1974647802b11ea3b1c09942e780da02ec172c0391f610b060a58de304a2371c33d80bb093e12646238da909da24dc2778ddb1baa32a42f7826911de34b488382db00a60922128c14b01761f743ed85cb0ba219a48f7865517d6122400a85b30b0e11cc12880210b861f1487e81ad05820ec40ba42c18582168413e86bb0786355c96989dd137a0c2c4cc42c184fa1aec1e18d5725a6252c4a0830b1271094601080bb04fa355c1e383b10d760f0c0ba89cb136e4b4c1858996829702ec1ca814b115e371a0a5c55919d602ec6dd814b188e09a4696867f00ae091c24c8da909da24dc2778ddb1baa32a4360871705b6322a123c5590f35052e05d8dbb0ab233ac0c980091a1a00ac24f804b00ea3b1c47a865d21d21aac3188d2d0cf2376c13184ed0582355a05dc0091a1a35d41238c470176052c1288dc70cba0b942b48d930ab236ec675849f00960d3c4b98ec71a5a23d490e86ab051a19e41738dda8ad30024686876f035236ea172c7d104a309443e682511bc6091c6238d751b7606a40048d0d00561f743ed866705ca19541f286931b262c5469642e584a2378c1238c471aea36ec0d480091a1a088c696891d068609563ce8cca84a335d40048d0d0fba1f6c1ec83e70d1e1adc3db80030caa37841ad83451341052e12a814b04a2364c69e83e107ce1b542ac87d084ab052c11182511b2619a406f42518296088c3ee87db05ca00246868247188e35d40d1876e82970d946ba80091a1a091c62383e107ce34b41c583890ab2052a05dcd75001234341238c4707c20f9c05d836504a234b41c4806d0297364c449814b10d9094612880bb9aea091c62387dd0fb6172c2e880bb00de01ac6c98ceb03221a246f1858d06da15a45cf8255092e47bc3348dc68d1301bc6c98c47001234343ee87db0d3a47bc35b876f1b8d02ee00d87dd0baa0fb42e585c30176378c3448d93239a1adc40e46898176378c6968d75048e311c3ee85d50b961f6423b868b0d1221b46bc88d9059e33ac0328ca911da0b6c6ab8ddb0d2a1c4c3a885028d1335d40048d0d048e311c0a5cec7082a36ea05dcd2d008e35d412391f510da) (ReplayFast.packedGroup 6 0x88c0048cff1aca1f743ed83d907ce1e743388359197619543c583430d3a152c6e282731b590876122821d186109166c18531186108760048cff1aca0f641f3821d0f3a0d6c6e18345145606a46d6421d801233fc6b283d907ce0d641228cba81c7008c0448c6e81a7034c42280e283cb017c04240e3801201341ec83e7043a002467f804d1aca038c0d8c3450686370c3ce8cba81c7034c026826519ba35941f083e7071234741b4818d144d034e02680d31b36002467f8d6507b2172c1f085c307ce06c40d58359197636b431383430c322dec07185591b8a099468e838b06d62da20d8c05b009a034c2e583e1234606c43a791b91b36017418f922301d231c20d8c3e10b96020402680d31b36002467f8d6507b2170c1f38dad0c4e06dc30c879d06b6370c1a2851d1719034e00483d907ce034c2768dc103ca06c410ec7a506b507960048cff1aca172c1f083e7068632ec0d5826519ba468c1c48d1d06d22b740f2857e83630f642e1821d035643bc0d8421d830235942e583e107ce33748d18265071234741b4868511b22b3c43582050735034e0048cff1aca0f642e183e701a606ac1ac8cbb21de0d0c0d8ccbb001233fc1f583d9007224dc0798dbf09b631c416581cd055a29d2069cdad1b06002467f8d6507b2172c1f083e70ba233742c281b70aca09941c48d1d0f3a0da41ad8dc3068a2d9a026c05b04aa034c02681b1186209ec0d88c31043a092e1e3822980ba49a210ecd4301b632620d8c7d901da350c224875b103236b43de86151b8a06940758d83026703542bf40eb809e125477b40e5904636fa026c133009a0c04004825501ca01c414340e582660134069825500b6039427680090f861ef41a78295043e08740758c7f1a5209f468440eb89da08741a7830107d60f8417b80090cf61a9c47880eb22b206c4676421d8e461cb449b8dca81d719ec1f5830107b200241618063069e13b447888ef22b2441c7a78937029603ac10e8f39237e31e40009048843b08740048d051a0e0b4c3608769130248b210fc063078e4b7a075c00919c2340c0d78f3925be31d2072c04d02660c04069805b04960c2c3e1834f01ca0d7c2868009007224dc0758cf71a2a361c39686a711e223bc8ac91071e723ed46328c9509b6487a075c03906be0c0400485d50b96170c2e8849319fa346c114872d0d4e23c44779159220e3ce46bc821f18d60b3c02e80ea84c3002467e82a90451092e026813304aa016c3e187bd069e0b0447791c1049612a4694424b852a002416088f111de4564883824b19ee345479c8fb51e9e319464a8cd7006601747d8424ba382092c50f8d1a849700242b18ea923d2011c1e38ced25be06c679c8c568267013418080d300b600243de8269036204cc60c8c3f184a197433d80e514aa30b447785632382470a0d8c3eb07c245341b2413381da0132072c63b184903662e583e118dd0136069825500b603940268d1106fa1ef406c8d5307d6172c1f085d11a7e127c64788ef238221bc69b8d3d0b0e45341bd8478809b0024121828701b2013433f81330d5623bc8e085cb07c231bc41f84ef1a6d04ce33f8d3f092634dc03184ed007224dc6a78d4b0bde23c48ac822d18b6136c96f81b101e5039602d80d3009a0364224875b0f861ef4072813304c209ec12542618cfe127c24b802b1afe13b46d982611b0a13bc64b426190ce441c8ac88ef237e17bc1518a771b61092e33f805b0eb61f7461d8c3f185a1da42498c2509da30e4125915911e217bc61a866d12bd092e33f821b14a2304c02184df186a1c5c36085ef11e2279491641338cfe172c1f086ab11e223bc8ac9107026631bc040806504f630ec5288c1301f606b446384ef184904ce0158c3711ba0b3c8ba40e580b6034c02680e50266098c68d4133893e098c13d8c1a81cb172c1f08c6f04c609ec60d81330ede13bc68a404d80121f6467884490eb633f440c87bd0c2a0394131804d19d90396004849f04f63062026c0091a12172c1f08c6f04f630640d2804d1dee13bc67b40d380b610dc06980d98f860d3a069c0d300b6098415d8437049618d4026839500121f5406c90e911e223bc47a9159220e3b1c61b84130f7a3424605802b045e237403a832f26b6222c1b981931b6d036621b82610576034c31a87ef0502039421b826101a618d433f821d22b2036491642818576273a072c2bb04961f643c88be881b3016c072826104aa0a0415d843701a618d43ec8be90cfe00243ea86ab11de441c61b86f3052636846828c09005608bc46e80d907ee4592125c0d3086e0aec02d825501ca0984140800905ca3414692865d009a092a172c0d3086e0aec02d80090ad201341a882e50f7a34222b4c2611a3203bc06943518cf200240269229220e23bc6e482e50f86341a172c65d0495034e17284370576016c12a80e504c20a040048c1f1852306c61c8c190e4219740698c110012306433f835111e245642b4808911de441c61485cb0b861ef461f8f4f182a1f0c61d8627185a294430c8c1313920b8a2b4c00918321f74607802f045a237461a82a30eaa19b437242e58576016c12a80e504c20a042ea85cb05ca141a069c2db00a6034a172c3e10b96020402e82e4886f039412a8d43086e095415d8dad1b36172c2e186270c3206941e38a4e8577095407282bb1a86)) (q (ReplayFast.packedGroup 6 0x1ed46db41959ac20e7c109839c80af092402b8d611a36336c779886722b23aec3ce8cb880af092402b8d13199e06540d8879d195d06c675d834310be45bc1cf87b50361015e124805719aa1e7465987b51de235c202bc05704ce1e7465542679d7606841a1885f22de0e7c3da836b19cd015e32e87d9032a0da402b8ef312e6219c435849922b245bc75d83a1086a206401c879d01e6149465b4249801233b433f8cf319fa17542e585c30fb217441338ccd106a32b40d0803901e61ed4684836b049221ac479889324523f7c0298c8909fa34142f78d03104624dc62980e9000909268b782490741099e33f80090f3a32b453c87b50ace3422040c0bb009a00242ea85cb0b8617441a7808119e633f4676867f04ce087441a8ccd00ae3bcc4b991070932124c47780051fbe1a9c27689371a0a1c5c6814267801233cc6768cfd04ce33340ca8369227d099e0048d0719fa0f9c1ec835b0d4617542e585c30ba220d42af8cad0a9a2ddc24987cf0ab23f7a040c04d01761a8c0408835043a1f3c2ac80bb009a016c040826700120f9c1ec835b16fe00241f383d906b60fac2e185d10932124c01c8d7b1b16079449b81ab1b0e157c0798cb509b6153463282cb1441099e3ec8d61007207940c081ab01e632e427d8249886a19cc40c4081809a02ec02d826707c2172c04080630b960f8413e850d09da468c14082931a2635ac66a82370cfe015c2f788f111de4564883822d0492318416782db2446324a149c3e700120f641ad82931a4e34941a289371a421c5c5c842938b960f848d1800907ce0f641ad867f052633946718345034e24dc67087170bde2b54479820506a50a4e33f819506d22364435910722de23bc1cf8345126e375c2f78dce85030f841f3838900120f641ad87d91ac2346c66d82451b6619fc0c6836923622db43788b6a84fb018c3ee85c30fb209f434b87131e860c744f9881884e7091424c827284fb018c00483e707b20d6c35187dd0baa1f6c2e583e10b861f648d1862710321f3c34d8ec11d420c8c18e922302023fac336827702664d4c122861904e509de6d884991b3d099e02680bb0b960f84040814b8b9617442c283e107ce0e2400483d906b60f7c069814b1a3635fc66d818d224d052e24981a71b16345466b80a106d216445b340d3848a124c12040bb81a6052c13f80ba848b35841a28db48483362c1a28d5882672e1458986d1172102ee069805b0296013405d826702661f0461d41339836002460c8c210fba1f6c1ec83e107ce1ddc1a2835b02661eec61f41338f1a0dac1c5899f026502ee069814b00b601341338009017633f4120800919da33cc1f583e107ce126c24a800519ee13bc27686690f760f9464482ff1a0a0e2c68482db06d62642120c00919da33cc2ea85cb0b86174433482411fbe47843dd8d08848300246768cf307c20f9c3dd83e5071634241b589aa8177034c0a5805b009a099c05d8241048a1a443ee87db0cd2273432a4245805609146b08db51afe446402781a30cc1091601582451ab2344c25c81a51159091601582451b16345488c91d918bd0916015804f082a20c441791592382446475487bb1bb9090606987c100b502ee06980bb04823fa42ea85cb0b86174412280e118d5091624a80e118c902ee069814b00b6013434887c104ce1f743ed83e10b860f9c2e887bb0d6e4d441f291ef002a460c2b080bb08e6157c13b82451ac109de1f2801508e600241f383d90f820d6c24d82771aba3ff41984277835209dc68c8ffd01c2315a13bc3d90b8609dc6d18ddd1ffa14941b587f1135e08444ad427780560d1488c893b10be04948b78959041e0e8a122cdb51b6e240c68d414b81a6052c12242739aba0d146d142458fb601343ee89630265052e069804d00b600241ec83e702961f041ad414b80b6034c0a5805f0f82170c2e88669007211cc929855e8297016c026827307c20f6422585cb0b861f642e887bb048a161c40c86271fca3fa4185893702962c3c5858b11062a09da139c7c1043a00d43dd88210f82172c2e885871fca091413685d10b96161c1f383e1071a09cc1ec844b00120a0413e8cfd199a33b47ed84391efe2e52140c5d10b96161c1f383e1071a358466a8d131ae20dc42b38bad062a2e5213ec5d10b96161c1a28db519ca349c6ee843906d2159c5ca4273801234cc67883451aa109162e885cb0b0e3f942ea87470eb2140210ec009043a33cc6838347195908766618345069232ca0a5c009029633c462d82ad1a9506c61b68d2882671acc91d40e5801234241a18cc681a7013406981330362039465d800907ce0f641ac81411a8635942e583e10b86112c877843903322a1451481cd00fa31c406d81fb19322b4404484ff234503960d88133001233fc6b28d4307b20f8401a844b043a09140728d430872091418585c31616036c8898547193109166a180e718e1087601a8d431aca10e41f083d90896002467f83e706161e741ad8b0b043a039615480e4836306c46b2421d9a8610e40048cff07d60f642e18c7105861fc415385351426063466e41b1801206c467f413380120a32069c009009a034c14485cb07c208740408c31048a04cc6cd849b1b590876111821d0ab2037c12ac6710f9d08760048cff186200ac6b28d83009e091410e818100ea20c48ac91191b86) (ReplayFast.packedGroup 6 0x6562f6929a82971c2c62840f386da0da480440f19f1e0dac7c1407980fe01e401140e59c462842071c7af02d2162206fc08905c5036687f83d10fe1034e36186970ca902ee3b6918d0f150206408874480df149444a405b8c02154a02cceaf22f5015e01c8063094e12242c58c1708e101360048d711a120d146ee404784162a92022c9f1147a082c5494037807211ba017c31d063e2062000c057044602ec351804d0002037c33887cf000200dc1234001805e00dc02b822301761a8c02680090fba17543ed85cb0b8617440008fdf0cfa011402c833f00b61a7432a88f90cae087452a804311de47041c2876708fa333460c804700aa44741c380fb03563224062914480b717442ea80090b96170c7ef804519e61f6c3e786710f3a1e2c656854b03423be42d2405980ae00bc00085d10baa00242e585c31fbe011402680bb006e1a8c1ec83e700b21e342c18b790f4a1f3a02cc057005e00042e885d50012172c2e18fdf008a02ec01b82230fba1f6c684869d0caa195c15f4045801215842b185651a1201146664001809a02ec02b8037044600243ee87db07b2172c3ec83e70ba2197400086710f3a19541ac86770d3a1aac2c188f122b201645c08b79045e094c0188b650f26331a02cc0bb0cba013402b80370fb61f7411180010ce219543ce869d005e01647c88d59068632d202cc0e51ae1000605d804d00ae088c35187dd0fb6000433686550d3a1f3a000c04d0176197402b802f006e1a8c02c8d691b0e373c33e8a55068a23c4477915923821f3c11783850002338423e85610089016602680bb0cba015c01780370446172c1f080590482087433e8a55008623c447788f522b24704763822d070a016c6308cd500d603ec071405b868a10546728c3b00d6494a02cc00907ce0f64026835b006e2dfa017c03700ae02ec02680090baa172c2e185d119fa358432e80591afe295447891591d7632e43ce8db5048a4464115802b005e30b46358265104634fc1548db080b3002467e804d006e015c11183d907ce037c338835b048a2dfa01bc05b009a02ec02b8081006e1ddc00483e707b20d6c32d822300de33f4122805901be19b46d880d304ca34fc18582a91625034e0048cfd04be30b4276802b1b66446433c915d0bdd01663518d7f0cfa09e424780591b2e034c8ac88f10d4e17bc3968db304de34fa069cd7f091e1a8c13c800919fa08ac130814a80df00dc3bb800907ce0f641ad865b093e124c24c806f19ee034c6128d7b126e361c06c8d890cf217bc478915904560aa41328d3681b3002467b826f0e9a34dc18582a90e5a2c42037c499093e00dc3bb800907ce0f641ad82230d46037c69e866d01e203cc037825f04ca0b9c0028d3b1b4209cc185872d0f9e2c443d7870308f101be0378d3d0d3e00241f383eb07c213b406c8c3881e7372c276827681e3088c06f866d00de34f434f849f00120f9c35183eb07c203c461a827701b300e4132914d01b103c633c8499093e020401b877700120f9c1ec835b0cb61c5c36080f104be30642778345182217bc47888ef22b223f4116822b1f9e303c1518c1f09b61d6c09940f18e2e1bbc11180df0cda00dc3bb800907ce0f641ad86a304ca06c418582e7000a1d841398b1081031a8c00483eb07c20f9c6b083df01021264031869f1a7a09946ae914d007203660ca930c806f088c01b83df04a235b201bc0f101b2088c0798493093200dc0f283630ce2037c1bc40378932124c111823701be19c401b8da2846f1f743ed8d8b1b1219c48f141e581e6124c004867903ca362c67b879d196a17bc8ae8eba83cb03cc24c80f101b2088c06f81b10ce2368a0d8c00907d6099469e822301be1a7c35183e1229a4c343d78254832b1be404240f381e203640798db48297099469f40f3801233f432e82230d461f743ed86710f3a037c8f18655197201646d986771d761c5c96d40f18446127c24b8db504a235fa06cc223185a30ec24982511849015e05d86a3009a002402b82888103358424f8c2080af170c2ea805b00ae02043ad832501b2013405d80f101e6052c2e885cb22a20ca43138ae117c1052e1ec85c3006643bc2a340f3906a1e6a06cc05b009a02ec02b808101b203c61948325063e1d6c3aa83d90b960f842e180390c4e03cc87f847f0fe243bc41a879d01e202140ee811708e6466c32392c481e7170c2e5862700720fb41ec83e100ba03cc41a91a3233e1352079c5d507b2170c87784e301e503c600485cb0ba2018c02e858502960b32040c0bb0d460134226405781761a8c0268009050a02ec026805b0fb20204124865d00ae20d40ca87b5036234a46898caf0cf63aec0d0915909f623c421a803901e61aac40c852501e106c602b88350f6a09240ca867f036235c401c80f30ce20794239818104ce12641ef8d5d046e13b426d8d6b18c21bd42f742678a9619742e583e121d231bc47991530b52169430c85631aba13bc6ac41b187ce0f8402b883500120f643da838b049206541f581b104ce00e407981e504fa12642498cb7196a24dc27684db197e33041658c4d0e2e0ab458c427d87c226ac2ba426786d61ed466341b18cfe197475d81a10686217c8ac916f11e20e7c874836b0932124c3da8d8d1b4a24dc27680510bde37620cac8351ac2346c65c8ebb0686217c8b7819506d6))) (q (q (ReplayFast.packedGroup 6 0x1fc221dc3db224510e67ab8aea84b3180c2928258886f1b0c36243878066017478e80f125bd08be1a4877d045d000e001838684ab000c12a40df8006037a03cc00300f1034e00180d28297000c0a542678006099a0d0c0030341094e0018252848f000c123442b80063b8220ac003250d102600192a087cb000c1f243e780063c521efc0030fe508e60018238879b000c50143b5800610221d3c00308790e8e00191cc8743000c97c439f800613fa1cec0030db50e6e00192ee8733000c383437980063fea198c0031e050b4e0018a068563000c3c342a78006495a13ec003079909be0018a04818b000c06242278006347a112c0030f45088e00192ce8253000c094413580061b62081c003228103c600183a68167000c47c40af80061952011c003004501360ec81db07a200862de91a2803715340188378802b1e9c3fd4003809a03c400d80210c2a000c00a91f8809b03c401089c2803f106c4fb401b81e2277c026801f054e4acc00d40038042013405980af000500860268021066202ca00ac04d002903c607889c3078603c44e1804d00420ffc229844b0846205409a410185224c0a057c9df138620144f1404d815e0ca402640af820202bc4e14101a4be013602689e2815f08644ef404d809a270c10c821313be03c44a692b304dd013608089df064609f432686470446194c1138211042a081c0818965129a25e420080af078234e46a38c77044a447c3c589a513b21ecc4d989e70f26013213ec423040e25e2080c1030202108c4bc81ff03f625341588964820707141694101863a04044f3880f0206007a080c99b0ca2193432386530fbe1bc43898399020225e405e81fb194209f44b24399902a0db400f42d383860b4a057c405024602bc9494387887a0e1a04cca1508d602621c6c53d0c12121422843898bd24932127c24f23390e1e2f8914121f90e1627891a286fb122c318437981f21d4a17cc4ef05f10dce29f800682f7004c007817a86e3200c52442518842094210fc4ab043d0db61fe86a886cb0e6448d42e78bd20b9a1b1c7ff0f1d0cc61948330852b0ecc14a42498c1a09221b0c00919e10b5e16d82d685bb104c16e435f87ee472a1a9c44f25a90d4643a8360869f04c4780423f8cca08fa1a2c32923fd0c2e1dd91d285ff089c92c42fd884a202c17e42b1a566007a112c225044e1f6421283ee854f0ef400f4135826a08441038952844317e43d640e5890203920a0c09f056104ae97587fa81e3083c4b2402f8b8a173200ac3c7054d000e323801504420c2c1e381410d7a000c09584728007008418583c702821aec13780f100061f0401740f18f7600be10c809080070084137830b078e050435d802f12c6088c00181ab071e03c410c89ae80070084137830b078e050435d802f0d7a000c40c8345069e0bfc10c89a2869f088481a8f471f720d244d2400380061f32185c30b077a006a185c02104de0c2a1a2c223044e10ac9a8430b9292085c4a642e78c02189216fc2db05aa4012079c7d705221bc416f402f85ce26fc18989848007008411088af000626844db8e45164a3f2a010c227044200841e8830b07720d6c21d802e81e30d1407980f11f0d03ce1b880f320050d1681b80f31f1d0cc61e182a6861700842118979004210944f380210842266c18587d70382008420f840b134a263408a89b28617249c2ff801f0616253410189de861748ac91887fd1b9a278a017c3b5028100861e1898d08960fc41fe840108a626940a086bb12ca278c0df87fd0446089c40a880b0f76277c4f393510bf226cc1978757133600bc0fe8978803f007c4a6801f04de191c329830b0f1600540108139102a0f0c22987d304fe0b8a18fc52908bd0b8e171819b034a069c70042e385c639040cc8e0685c7068c0cb8f5083070b8c0c1818b032e3cf20c1c2e31c0e060c70b430b84de0c0e301919485c7066c0d2818f1bf90b060d1818b1f250a962f6929e84df007c4a682131385007e00f82c10c8e00541078965015a450c23a40b38ca2191c05684070dc63dea00fc01f05820f1c32886470dca09bc173820f05c6475c059817d044226944c689b3081a0e5c19790331f7210fc6978d31054a471a059c6070ffa02ca17fc39713650b9e1878315131509be00f826f06560b047ab82e285cb457c7de42e3840a25e200fc2c1078e191c32988110d76007c3e9878b24f2081410789528583270c137c3c70c8e194c40a8edb058209fc3e9860304dd0b4e4b281fb12f10b061e38815037a0b0490242cd81a218f2160c015004217a42f6813a816714244b2401f8c8e0054329801f10221aec1c981410fa614cc192878b01664ae200dc223002a006c110926502810aee2f48624854f1aec0a0429582d2498a149c4a70b050a063059012805f00bc96940af802a007c0579135016509f6200911e846701f4119828284f3005c00780b084ef1824240898684e7456c095426fa32a1e2a115c42d1dad06c640486050f4e06c493783930b7e08aa133c42d0341098618191c4848f10042f68e2d048e43ba12ac61104a743fc9728d1e84a30f0c3b842498a8a05b42c342478016037c6a642458902453a120c2970146030c94b423795b213cc27a422d877e06da115c4ed0b050876302880f084a1e620f2c9330abd06c630587f48343181c76b8ee12345) (ReplayFast.packedGroup 6 0xb4a2b8c0130a910b4e3cc879f05a515ae1df91a689bf20542d944b9902234d2254c0a5073d10be404842e8943203c2174483902a4752230c67108d9023604682110941116e35d87d288b31eac3d080ae882f0eb467d428182c60a021e4c60d038612dc13b85d908c2151413741418846183426f85d6811b050404689e082cb0594299422783a204bc2b880df044e01a425c41f78e0612f20a8c60d044607da095c12b189502364b38151011a105c1e44457890e14ca20bc9d70bba16742cd858f129e273c4ed84170bf21f7c3eb84810a5627943ff84570952249c6e6899d040e31244bd44578282115c0e08d8f12f634e440c44178bf21f5c22d845708b2120407189b5082e186c2418927113618646bb43c9811a0f240a84533814a02ac0114531890e453a1e4c9e913ae163c4ed856b079102360a8808d12f614c4101894e8a6302344bd8d470a61023604689db0b2e253c6a38532811b02344e785a1129e07741e892c68b1719c423a8e350f1513ee04481b5237600cc01144838fce1fa43c686ef09f5023630681310be2070c24190fd21de076c3c283d107b2118c05d91a3011a088a241c60d0a7a047c09785711ba6088c0118483097115c6306853d0be2070c0f890ff01b2088c1f08fe0832b0a4400f40ff818203fa0a8c151094215c40ca89db138a34e4103897a8ae30864250456d82d21ebc95b456b8412085c4bd86cd129d137e06f91a2898b4b8c13743c993b60bf44e2432790260c9c7bc422d82c6048c116411d8a8a05b408e8ff2832b259c0a884df0282116c22b89d313c214542fb85df032a041c09289d70aa20f244628095013e23344c7856d080e04fc10c82070fe22714262897a832b05044f08195022614ca0cac14113c2177c2fb851508b6115c22c8095098e22dc466856d027e086410389c5032a25ea298c2091389137e26f815083df04940ee88a703dd137e25084df12f614c4299c219138914c645384ff88460ac226fc207094107be95c83d3014a452c1cf802307a246ec0f744d5885a03140f7415182a2253a262c423004112f640c809084a710042118252894305044f043a590260db20cac423004240ea0a8c141042a27820a6c36d046905061d28151029a13542dd81410b1606544b485ed1f0a40ec04a81070b1a0f2622d84590a6106560a884d5032a259a1d2c151029a13542c584df0b8a16444e8819512c105461e489db029a0e9425089e90bfa162c2f281410a96116c22b821d0f1a15ac4678151097a253c2a892b1021e269a250c1e30b16137c2c88aea874b053426a814109be0e944e889750b5a18e46a643a58b1616444bd814d13d205046a6858b08ae002c09f86070bca137c22d85ad043a15fc3c68571119e05442a884f309aa16ec2c5854b09be115c31585eb039a3ea4762414d8282162c22d87d70b8a17ec2e681bf0bca1694462814d074a164429984c50aa2153c09f8793020e043c3bb800b12de1b1c4b643a58bf61f5c25488cf0282162c26f8975001604fc29984ff0b2626b48eb8946829b137c0f18aeb0b9a17142fd87d70b1617940df81f90b4a231445a81cb0b76050422d84570b22128429984c50aa201c409f814d0f1a041c1d283c50365173626a85b30b9a17142dd814108b2274c4b38f85048e02544bd84c70382169445b45cd89aa176c90245c58792276a2ddc141102a14341c943a58282162c49a893f021e0e9449e45a588b611643eb85fb0b7516362d989d4898b116c22b84c48b17050418189d68a671f5c2fd85328a63178c26387b10aa10f2630083c90bda18a426ac815028305044e243c98ce6050426f84590b1614c42c6895d137226ec10581fb0a2202744a18971098e058c96392c9116e230421680b910fa20f442889950792497c4e043c9861a4c0c07a83c900e213540e7458d92ce082c0fd894f1a7225ea298c1410b1a0bf44b4853103f634e44be458d92ba271c10581fb12861b344b8458b92ce179c4e945318a6225a2299c45b08ae14ca2bfcad909fa26222bac7fd000115a61118ff08aa71ff42a3c0010bb114fe21882b08283050433989d28a6b14348da4267880e1fe405190ef0152099a0a0d25f02822792262c4a920d9075e237846d001e41620a0c2050281068608b83a08283083c4b38141098a178c4eb84df139e143c0d0898f2286084c4a741a18da2027c264414192f6083c4b388b7118243e40eb81a1131e1b447ab8141133906862f684070ff2028c87780a904ce06844ce840b086227a440086f1250a1f944ed878d044609241cd44c589be273c2878459098a131c36880950ff2263a26fc52909bd138e2f684070ff2037c87744df89c6137c4bd889512cd137e10784de88cb12048a78fe324f6150c2a2833108ca09ba299c4a9119e15b226fc52909bd14c6105895089ff116c22b87930ae513ee240925525c113c63d38a1089c74a7c2f681fb12cd137e22f89c489ab041c0da44bd8402054422d89d7138a15440fc81072352259a25cc60d247112ae267928f22fd000e1c686090be2070c29e85831422121c0008155097a12fc00144a988b2116c44d44538a4a2ba2228c73d120a4a7214dc069230508fe359823121e608fc633829b0f0602ba226c4d910e90c461fa831081ff184425b85f304de03fc1f083d9234610ac87740ff838603fc2ec443d880e)) (q (ReplayFast.packedGroup 6 0x1c3618a8309061e2c1a11dc23b00720a1a232c46524651be63de85888db31ef492a44b18db212c2193c5af064d1b263ee931c822312047e881108d431eac35042c5a2b6348c16241118902182408886f91c461b22385c64704891a36361868d0e7e1c4a383c065228d12c63ec84b085f70bec07947038072021402f80632471161688e85848df3120447540d7850e035c8a446f789b60b1a37ac609234605b4137458787de1b642d7858680cf019c02e828a8de719047d645d38ba61b62375c5df14ad18ce3b586328dcf139c2ec46e59ebe395c0c28f9c8d931b2438946dba446019432646d98ba21dd41f745bb8baa4b840004459804603cc8ab4299853216ea1b7c4590b5e0dba36ac6d5100a4c6236acbd30ffe2f3a19ec16d06791b1e19884850a01119601c846486a311b433883508d8b0c541848b5e8443147c11046b582860b1a280c4b70a4e1402232c52b09021824232822301824142358c0391e4512ee0e39316814f12ec05380228d5b12d43348474879317cc1e446ab80ca4512354c40721dd1a9e8cd8fa903b11a96184831514451a6e365828881c71204071443d81e610f234bc5bf0d491a4e92890ba8d1f14f48a744bb8976008a345c7bf0b110d763da87bd06b91a261b786e28cf7104420d92108ccf028c33344f784de151427b914e8cf31ac435a80ae8013002416544bba3ee12ea333c0a9044519962e091568cab120491946538e1e453a323c1670c8d03ce05180f28ca3018c9a3407982ce491a020c04100f202fe103821114e501e6020842d00f21e2405f464d890e1622323c15d004501e6020842d008202fc03c9235040e0bf431ecaff0ffe2bf22cec15d022e06da216c207042a2832193d1f707dd01e610382150082283410380ad00822bbc05f8d47040e01045798041040e2b3402080bf05fa48d428a83c50b8a081c57e8aff04420d8c2fc86cf125a22fc8d28aeb09020c9c05180790a8a05748a74079804601e495a432786462b9a147c21915c902fe10c8041010f081c5724041838a1834965859d080e02b4043842d052e43fc8d180bf044602a497181d9087a01042e182c305960fbc18d917105e508d616182c70cca45e2043c63d084634e42ce8215051e1ff40438327046a18fe53484c58ffe299a147c2150c7a0a3c69c82fd14d10a3e10a863d051e1672193c4c50bad0a3e3068423234605b42eb8d39064e17e405c840714ce289428f82210de20c34367801f051e09bc054811300820b2a31ec63d2415131608e84c48c7b167431a85e480d318d496481630b12092443d80690b7e008c044843c8bcb4b1c1ed92c902c603041d081a1255d168620387ca8b3b3d5c90091e50d9a058c10c8211153e29fc2fc83c70b2e06ec54d808300fa147c3ff836315c2167449686f7152d14662fc83630a32465c8d2459da58e0f6c0b1914b0735165e0b183c7037601f435d83252592058c30680c1074215146de91990b0a0e7427e876089ab086454e44658a561192250c5ff0a2e1eb21c2cf3301aa399a190c0d51c790c462f288ee81e702a401140818b4203cc040863f165a0c145ac831306422ffa040c0f306022f1c18a830917fe2d64040863c85c30c0491840c5885a0a5c2038635043a1354062839f25e643fa10ec159022e0e12079c0f324be165a079c5970c7e2cb42d08bff01e62ad41888bc7043a3004333859d07f606fc33386f108360a443eb84231a9a475c05c8baf11320cbc5c583fd254d08761888bc70c7e2cb40798ab50b2e168410e84a116b1087604d86550cce4ac45c5821d0f1a16b4377800b23ae04fc1708bae86231944079cbff0b2e18fc59685a125662e2c07992a3048e10046008af50622194c5ac4311883a17fc0e087d707ee0a4437880bd1132007c19787fd1c262eba079c63f165a16842cb92b317160fdc5ff8bc7040a2bd48eb8baf081a0e5c2c98c0110020c444518f5701e62d622cbcbfd0c9a18f42d0859717fa191c33bc4230cc3204c93a459797fa193431e85a10c7e2cb45fe8bff0cc230042cb86770dc22d6233bc5f90a3e1bc41488e7d003e1b4405e8bed15ea08442548ab48cc32ff432685a10da618f232ac0b9017a2b6457a465388424a9a31fc5a10c7e194c32a8ab50cc2199e0fd8af48cc30ffc21192a686eb0dd449446558c7e481c329cbc70c7e1684329820515e9194e31c8651841e2ad2326c211156916960a585a48c7f2ff431f8647840e2bd231fc5a10f2a18f65fe8219178d18ee22f84f30b5918e62f68635080e03c48778017034118d620393228c631bc400f462b8a6644e230cc3c508460ac4090860f80fa06f2082c0a30b7e0e841cf810486430c8491844a98c22229c2f980ff1faa12a406c460b878a108c860880b122a0b4c15886b723f917f62de8f2a8b8b0484054811281031c0c29680808b43297c2e28a5f0b42082c0ff8ab5048e2bd22f7c77b121e17ba2b8c7db230d099e2f68266811b15c4239400d811a00322f7c08d0c7d179604688e88bc70c8c1d445cd9f52466c75c45c584262f1a2ddc4bf25e116963da87fa8b4316845fe4379a5ce0de22d0c21514bd16767ab8b588b37109440592828b2f1ffc5ff414d901605322c9c5ed24dd1636216822b234605640624021a5c6444c94981230b7e028c1cf802107b604141d043a9883e0ea436b42d38c1e) (q (ReplayFast.packedGroup 6 0xcfc3ac8767226e081c577833f094e4ab457f8afd0e7e088412884568ecf0cfc05f87599eae00b23a9c0b50e111d3e04181ba8e83019499043e78e822f120fac5f303ea0f9a3a5cabf10062a723a0c80317f50dc61b88a688e03124484b46e980d60a1a343d2cd0d0e1c7439190c88d0f434c39690ca8c7700b421645f78bee147c34392848c1f191432087b28b7b1af4146453f8a7e29222d6cafd100a2b922d2c13510b5146631e8afd15fe146457940df81be06ea2b5c219010d115e0168207159908f62b58b4c805b08f42d2802d0c32115a2d2c02d04322dd222bc21115150ae65c887ff172508f601685a4845b184420088a901fe4c020b0c4230dad00b6016822d047a0ae2016c22d057200b415c822d08ae0cac0b08915086221fc158445798e608b21e6c793173108b610c82b9042208b41db84ff024e183a010c3b7222644dc0919293004216f422b9300845b2a7489b9293045a00847d9808117a6048c76985bd221a10140ee8bc50a76163c89b87a9077e2e6c3c982ff0eee16b41ed83cd234516b61df82ff0eee14ec2c791370f524a4c202877907360f3609f8cd112ee233a1bcc8e321f2343c5cd42b98432084415c920881a7183406942b987fa0ee410a89f902020de421186d707fa184498091a325ca03041e681130572403c933437988460de2080c101028317cc81d81410fe1169610a8a3486630dcc23383308ad7200c5b1453f900a299a169c7931a1e2344668423d95b210c41df82d305620f7c11e856b0f06169217fcdaf26220bfa169c43105a615ac093853e8a0712a45c244579d7e06f2069c52704de115c3a586e90dba034a22bc5f30c1a12dc137885b08ae140a1a1cf4d06860d1c7e192bd20d516ae197841326b6440a287c8070e021d8a27bce43032e3d4a264ce5912ae124c7234411808611c219cc8750ea5046e19c811b24950fd61d9923682a312fc0a840b787ea02da181c41110ad07a642981e885f7143c26441578232049c011403d94c600f49138a5705f6055c1818d4d048e3d5c40a85b106da0e4c29484f3026e27e45338a2514b628d404e86f1021e3ea474a43039a9a18ec53441118a5204420abc30302ad007e186801e88a31bc41868450888f17b495543038bda4aac17dc2fb102e209c52b82fb102e0c0c52d89f902ae02742d580b5088e0db45298137146a1444087852d1d210c0e8f682fb94ae0c0c53384f70b5a20541b68247010217ec52d89f9146a02748be884b21f23d5c512841b0de20bec3f5874126d61d622d6d20702ad13de27b8247102a0db409b860708464b940058d4d14b629a44fc8a350a2e16b497e809d021e4c6c2798e9089ef055c9518a6885f7145c42788bd0991055e50681fb13f1044624080a9a40627ca01eca49007a298c9368766807b295c5248a63007a299c0888f57144a04447ab86a50ede1dac3a787710ece1bc40e285ed0ff24a7c0548517000213dc2f6929f14761fe420390ef01021d640ab892912562234415873d0d461dcc06382fb1f511dce7f88eeb027e20d40358871146a0ef488047718ede29a23b5c60708523b5c3b591a28edf2b648d9876b89c61d9e10789f88ec3202427a403d94c604445338a571492286c3a0820f013e27e401e8a690e9e1d541a0cf57144900f62f68ad91e561014524831515b246cc51a8f571492286c1fa81f3065628946a28d491d66103c14890e501be487c7a6803d06823f0a3aac5170ea902de05b9272822329241028a0c816f02dc08842618c1a09823adc29b0a0d1d6651d879314bd16ae40b87728677181c8ca4225884e09341d8822506750a761ea829d1f990a8604f86d10b560a823aac7ad0b5716ac48347538d960b2a3a8c9ef1482043c51446a5861a1a9450e44f78cce13dc7f8474f94d2299c4008a488e271c4c5e0422f8cc608ba3a6c74d150e0434553474d8212042c5c145df88ee23aa2c0c14915b90e9e1078abe842f108c1918216871b200c5f9420d8b021f22101c20d166907f63688bce820304047ab81fd04062832104c38d074d07f6104820314920404101825103f9085e1e186d6841b200c5904203842e080c10644cb95ca200c57f420d95ca0404128820c898b2afc3ff8abc8203482c17e8100868b1b4428984cb10f249ca080c101042a295a080c74f068a482c10a84c50bae02e4534804114ce0d8c49588830202286a262c21514d208541a284c50bf208541a280410e9a1d4430a8a0a8997177c45f88a109951d4628987328e9f08545124345a41610b42118215068a46823a6c20713f507f60fe89f8841b080c1068a728e931b4455e4747880249f23a2c2071419045620d87d702290d1620083448e831b4450d473f8da22b122c2c5850b051c4e4028bf088b347dc22c41c7838e4d721c3c3871d7d068609081a0847f0ef411f470d8e1a1c4a17dc40705f51686201925c8b370eec2d04505878e43b2080c30702010dce3ed837284431ffc11044a787fa166a232c4a721650b9630482e4817719c405d42d78fae0b5a02cc5e900b10dbe240846485bf1ebc1b742d18172141423c82df1e52413428282d108f2405a39dc7690bdd1cde0858b708e431b44390472f8da2327a130c223234504461fa826081cb04443d580e48e430c1c39d47138e262d2c1898b028e270c341828b1e8ccb43fc1ee866501b1) (ReplayFast.packedGroup 6 0x7c8f6802d08022be405e81c1246a2cc44098e13176204540f4401f829a007c2d98101102a007e016814d015a01042fd8c0315f22d745988091017a1bc414887fd003d05360809207005a040402085fb17de300c57c8b5d01221bc41868517083a02f43fe90fb12462ec42f1935282030404339808682030404016926d179504060438ae5169a2f045e780bd061a03148a192b903e60cac86f8b210da23c42062c2a50b9902fe17991fa810f00b45e54041805a0104369920718090106016804080ff00b404840419796164c5e9402d84320844016814d042a010403f91a1055e2a7203fc07f241208543a281010102108c200802d0c2209548d18a5b027e0b4c3a38a3a80ff00b403f92350406021a020c14d00822a7410a91a1043a02fa020c215008248243a28a67068208543a28101084610041168081042a1d1401682210bee09545fa4041805a01fc8a180ad00821dfc04080c5056a080c103802d15fa2b3485785f6818b00b403f8041010202b48a1877f179e021c87880c50bee2d32062c02d018a01fa0a6c207042a053455f8a6904062bfa15cc53d03ca03da15ac02d0f1201fa157d23500fd08f62938611038a0ad424385010a4e17cc25b85bb097612142ec85330a861692080cd3902010876016879500fd05360a6821d09a908ee18783151585087610c814d043a080c904421d829a021a101c02d020a01fa0d0c315061e2862016c203043a1b5410e8207040606843fe802d0b59087628d8207040606843ac84ca8407080c99987fd043a081c1b6863c843b129c101c207266606843fe82b915ae00b627a87110059068610e81a10daa080c0d0821d042a18fa101c1a1043a1ff41e282032502081c31e42038342087410884c48343087499981a1042a0dc20d0d333043a081c2658f572666087410384cb071a080c082c105022e0684216801701e5041631a82b107b6101c0ec810521dd080e10e9333047a081c2658219071a187430b861b04060fdc182829107320d8c178832f082a1f5c0f783e7095208ec04f82af0b6a16dc1ba84c6855f0a441fb8515055e12ac2a883490a9d12ae46288cb231e22f4255451590e621e48c788a1095716e4263442d8c22048408b81a104de19920f7c3c703ba04940f792b907a206f48768ebf0a2a0a9a20ac21d266608645e94399843a4ccc10392ff09950e3610e933304221d2a178cb9b10062eda11dc38d178108760a6851b0fb20cfc3fe861b0432081c10a82110b5a14fc2558613193613d4218928d15b212a410e879f029e0bc438981f30a3207f482b870d082a0e6435b823a843b071420392e50c6a0874193414d8a3e10b40a682152341147e3b3842d817e1b4c216417780be05da28dc6ff18e615aa28ccb21100a2cca255ca9d100a2af2209c751079e1cda204c39f03e10f3e084810d152d0a9e15392b886eb22841e743638cf62d3c2098b9c86a300741dd81570b4109ce1398350868b191c20643398a8a1c2a168c79306e90a3e7d4833884a31c5435242398a364722117c3f3068907d609881f48203100408042258c8a08920a0c40102810886375803c82b7135c25540e5859e0b42018c031045d01fe204807f1a8e146203fc2070472081c072807f15e50396072815b081208841e292bf10261ae4338863281cb081c03f84090a32056c36985dd15fa2bfc28f83130bf20944566828f05220d8c318892d017222fc29180e5215e187a128c40904a214620adc409255a081c03f851908121b4c575825102b5146e10393088a3301fc05f40df81be06f2147caef15fe17e4147440d878a06ea147c4c115fe0a3c57e87331599102610c807f010d0de6092853d054e23da1a2c40d18f9056e28c8acc8237056c08d434382ce14c211ccac500ff01fc7ab860b047101fe11c8c730b1e0d1403f851b04722b6406380c102521412140c343206501fe1a28239086201fc95c803f056101fe1a282390b1e3d5c195870d0502020405a84310c2a0ac41bc90470b2a2b8403f8c4e86f310c41588ad90a6e13cc9768408854f21dc3c2908c847308e41a285c725724c940ee83d322960f44153801100660de22e3c4a904731354956823889ab084426a4239868a18542c782391a8e20642f081f30b8e08645e745c784322c8428f90c30da2171a2f0c1dd07a214dc23182b08b8f08645e0458f895208e610883450c22135421183c509fe4b94008807d047114562e390fe86f30f1c11c430387e60c0a1a2c5e106f20d140a68514868b3d5c01685e106f212a4366814d0102163c63985e504322c845e08bcf07ee027c1a245e584322d321bcc5e10c320de428ac21917890de62f0863b0ed63d5c1bc80810bc213ee96481630bca004c09084fb00990de697f821906f2147c28a8bf10cee2f021bcc2190b1e17e42ee861f11c60de487c84231a1e19845a185f7176518ee10c863b04321dac2f080810b1e3d5c0168bd316c62cd45f984230cc20fdc04f8345180d1dae25485e08c7734e45e94303872e0c0a2f0c5e1042218ec26a87679eae182a31dcab309aa34e43b392ad0c75115e22b8a908ecf163c040463b89aa34e40408f57157e2af42fb8a828a273d5c5394457956a343c55f428f95fa144c57742218442081c147833f0eb1049e093807f0379088619f82210c763d5c22b437586ea343a22bc42d0443))))) (q (q (q (ReplayFast.packedGroup 6 0x4a44895878907b60f74032823120420c2c1ac90f300ce046491a87c1261a486c05386f281cb00b45ae40dd805a300a032d2350f1244f421292910f2a0c8c051813d04720c3407286f101ba01940d9817d06423c4a0d9c02d01461e543c4813d227a1094072912b0ffa0f04191828b26621a8c575851d08a22be20bec699229201ac923406580ca488c62784f31c7a038475a406580ca491a06ec02d01461e543c4813d246a08e489e842501ca44ac18687fd08160f04191808315d6147406e8ae70d9e48842ff8af881cb00b457d81fb1575037691a80a30f2a08e40418aeb0a3a01dc8958789027a0c343fe913d084a4a441e0832324464484016862d01ba3c2c05e8a6f15b62b4c57d83f901ca0b5c8759004827b00b45644067a236488c3e080668147002400f83bb0b36048c0408335252618d405180f30c8e01dc0d940c5817619cc09e40bb803e020409e86010bda46d406280bb06f10316062813d810e010600f80810012010430085ed0b2618a43fe88110ce60a9427d8aeb040a08ec0be8aef027a2b5c5628afd0e7e027c15082fb159a230441683c7045e15b456e40bb8012007c04081c32176077495c846307b2134405d4041803e020427d804083d31b241044165805a2be20aec02d180904560168b30820b136c7d440698116161a004c01f010200241e2859d0b8a02b46a3832300f21b2c0344101805a2d7457c8c03180a12845f740f1822e05740da4069880e47dc07982c28013007c04086350012040430085ed01e218a40b380690f7a490206ecf0901ba40ba080c02d0012007c04081010f4e12f418d839d0c6a090408287bd0f7e1d7a082c02d003e0204323859d037609f4011806303ee194a080c01f0102002431a8069848236f4323864d00450026082801f010201a43d787a7086604041ce8635015a101c0ee81c3022a00240b3816508dd002696091ab001104561e38635003e020414c864700d21ebc0db81bb00ee0452080c01f010201a43d38407038602442f680f100320b7c26681670c1218a424385310f7a173c9b7850a812300b425e4069805a007c040806902021b6c3fc80908203007c0408635080e0a64323858925861a5c8778487020100269118009064d07460168be082cb0914240923323be174a0a9c02d16b5045620381c30242045c08085d5064d0406090811708b1007e00f810100421014894402182024acc0104101803e0454954810102a6007c7ab820515ad054e5ba8101822a007c95481150bda493408a9249022a19cc1e381150202007c2b0816502a63d5c2e6812525724c9475c81b71f6605fa0e0c6070b19059608a80f100ee045407881bb00d6019409f81530bda007c14b82670ffa04042c9831705160bd43a086a308161bbc0b28535027a17ec3f4892912562234415933907ae2eca0b2d143069a2ef42c88bc482a70a9408a4101822a0404924413d840a2bfa080c3b3003e109c08a91d70bda15843fe81530bf604f409281012286077495c81b7037a0a741e9813f1d7e0a94153923f0a721c3c8da824d197a1bbc286838b06021e343f18929125620a441585730ade059457584930e7a081457e416595d6124c39e8bce827b04543fe82a5000204f20a9c11523ae164c57f820517a504f600f8115076604f433985ed236a180c2b0815303e60a7c0b2413d9d7238b43848121022e04f20b2c1150bda007c14e83b3084e15840e18fb302ca06f409081d109a215c490c416580661344112911482a7180c21385ed0386101c14b80f10ae20fbc00c825701921524373843a827b008c1e98764822b0084370801e804300b400f8087040a4d9a00fc0212566007c59b8021240e00842c985ed2566007c08a8d35097218e45c986ed16261ff45c882a10a05045601092b3003e2b5c1028b74804300b45ae802d003e045409e815300422e3a0a9c6d3255a00b457c8bb1180a300c05e8152827b02dc09e814d826244dc1df82ff0f06162a09ec02d003e2e3a08ac01f0766045420091d5083e1d0c02681230666403c1ae825b26a1045697f80b7805a024657c8205010d01360168b8e803f007c026809123ae091c2f68d350b2612e431c8b43169a1ff45b1870d060502460168b5d009b007c02691d7048e17b469a859309721ff444a850d016e18e42548309012217ec1818bb316361cbc5d54091980e2cd45db8bf3013e0e5c04840b797a62f3c2fd87ad016e12a45e040b783fa041459040918da202da026c01f095200b400f811501220c24602810516621f5c2b08bef013e4bfc5d883970f260c0c3fe83c7027a10b462e804d027e16aa09ec02d03de10d425e86bb078e301459892ff17621f5c9b28397067e3f5409f85ab1ade183c3194091805a007c08a84a917de31cc01690c117620e5c8d9813f0612103c1f9809118061ff428b843f11462294444882b10e21e343fd86ef0e4204145984115805a04545e58c051a8e108c33b8bf724ea300c3fe810516624c542548bee822b00b43698bca80eb122c03a4101824a3ae41d9811b02ca06da00fc01f24da040200fc02d027a007a080c01f020208145664101803e0fcc18480410202081457e880106062b741d9910501e22b1415081148203007c02081010b262bfa08ac67315dd0406102801e808300b409e401f805a040400f804123da2d72020c0410202) (ReplayFast.packedGroup 6 0x541f584e902c6096406080ff02da09bc053860d0c4617642bc817283c32ef40edc20f154905ce40a852904b200e40b941c78426082c54e4173808a05c601e804300e6456c0b88e490336380a0b8c2e30f861f1c23688750cae05c47348e651cce39ac7128e630ed21b04270868104360c420b8c19b092638220b1c5e902a904d60548014825704f474740ab81563e2c00a85290002170c18240ff8bda138c7e640ab802a02a400a860d01560444965825901fe016c2c18f0f0ba503fe0e280150c1a468c76b84e9015604441f78259070615e42ec85e91e1d02ae0e280ab07dd034e00a8c552292016c320846c815718348d19363077a02aa057c5110a3a2fc2055c173067900560fa80f3014e058c00a81f50c1a071425b85f30a4e04ac3fe80ab0bb202bc2a181350eb902ae0fa85f3096e005407f860d0ba21f6c8a880a50156088c0e380d2815f005437e86fb03ea17cc25b860d038a12ec05785d8825700540fa85f3096e0dbc30681c5000208f425d85d90df61bf4057c543015e11a40694015802a07d407980910afe07d407980910f4e04ac0b8824901fe18342c185bf03c214cc0ed41e183ea03cc04380a7042600f200ac1f501e6024400a87050cbe021c0a987d90f4e03fc08e860d0ac2122c24083c91d0a13c49b192550b7e052c33c865703c2101c0f983750656418415f904083c305cc21881c5096207843338f7c81ff029c08e821504320f440fa860d044203cc0f88163115203fa110c3d126b203cc11188a902c5086602180a7023a08549ac8260842b07d4306812f023e09bc2f8822701b104d636e86c7026907d6053892e83a7042c150417da31e2e4209ec09d013e29f208ec11d05fa047421880a70c1a021c109845504ae00f2096c7d702b9047608e80a701e624ba08ec0a70c1a071422a813d023a05f4096839b04de05c411190ff03ea12fc33283e1007a074c10985d906b615dc71182af0a5604120bec0a708aa3b4c2f98163a41a00f209ec13108a9031e8cd846f007206e2053c3c702c64b240dd81b70182031c094803507420ce405386732335029e96483c702c606ec0db803501820e8419c83df09f618348cc8107258e102c05c92cb0d9a312469c813d04aa088411c824d06360904184839702fa085414880a714f908563eb8397065e0fcc44b8899110e228c378834b045e08643bb87fd08b505f66978d5f1ab609fc24c8d62827b13ec9658d39027a13ec6248d3902fa083c96480c1078e058c0db83df018e04a4963840b0d9a34e410a829f05e60dc43eb832f055e0fe42cb825a87f30fe40df82910136225c425917c884b343c378890886e30d6c38a837100fd0d6e38a8090866f100c19b878306b5107620a848f1cc510561f3840f09321234725440f893a126c38043e78992255c24f8495211d0f5e1e8912c87831eec50842bd857a1a221ddc5c11ff10ece5c8810d15610eb62008482827314f42a2813886a7037440a8bce86774d8419d903d093e40fa19dc495092e415218ec8750d690c163fe918884af4b940fa4253889201fa123c335042f07ec0b2419d863a03940c8c247042e06741918329063a2b3426f80f3150606445aa81f3016a145c3688ed10416289469c80811db20cec5ab85910a522d4a123c31d03f607fc5418a25045b007c2238080842f0c8c18e8b08833b0ca418e8b5e83232a0c04d8b08830f061c79f8f95033a38620c3c1871ea6061472141878322061c70541998e7e2bba0b7ca7b0e922aaa0b5c80b00fd0586186830504ad05067a681971c7503ce0a080f30bae091c06580e48283085c21180f30bae1bd40a08033806a00cc089414182820f0c0b0414181e6091c9ab84010282175c79585bf08461bd41678d39007a1834129844906520dd40f98199007605ac24086bd0b0a1a6a0b5c53701d201cc0e840e99be603a472d40f38102007c079936d089e085c0b58401045a18441a983b303b105ae0798081003e108c200817b11523f9c2fe91a281e7108c8888081003e05ac0b78a8d0102007c0b5816f0c5600f412383bb022603cc75f83ad0e8e0dd40f9819989ee068c0cc8e0a877705ac021826e8767108c980842b23450e762fd879687330dd40f9904a871b13942ec438b8966473a1bcc247013100b60168aae807b00b401e40eb805a03aa1bac02d26a50dc6016913286bb00b45044359805a285a1a0c02d16090cd60168ab8866700b42d14327805a169a190c02d0b510c6e0168a8e861f00b45d442ff805a2e8217dc02d17610bd60168a5885e700b45e142f1805a2f6a16fc02d15d90b5e0168ada85a700b456942c3805a291215ac02d17750abe0168bc8854f00b451842a1805a2e1a14fc02d16e50a760168a64853300b44fa428b805a298a13ec02d149d099e0168b2884b700b458e4257805a2cba12ac02d153109360168aba848300b4551423b805a2aa211cc02d151108960168520844300b4540421d805a2d2210cc02d156d08560168bcc842300b457d4209805a2f8a0f4c1e921f9081e36f934e8113022499e420395ca07f60168bcb03fe07ec5248a9d013317b488980c4802f005c25f809883ef138c8d941ef88de3ea401c8dec83bb1f6c3ee80ae83670f4451b417d805a2d241078a80827b00b4547820f172d029e03280a300cf00b4440406587fe0c8c3ca83c1227a)) (q (ReplayFast.packedGroup 6 0x71a149c6010bd218a429e92e90ce21f0c3da818905260a620c7c1a5031e386a14ec29d03fe084214cc4710f3a00e40c442918bda007c8c4808081671a540594287807207b20fec20503f908261078208850308241028a6c84ff00e4237827d8bd20b22135d06520ba0904821410f8b82043a130c48b064d097e245832084bb122c23e425b891611ea112c48b0449002e288800a84b3147400542578936002a12ac599001509362c8800a8493125c0054243892a002a120c493001508f6248800a847712340054239893e002a117c49d0015089e24c800a83bf03cc0b241518e4e05420eec67f03bd02ae055875082d71bfc0b541919f520c7202bc1dd00ad02a60c0819080a7014c0544207864a081a00cc01906a1088e5a28362844319a41c54007808611c42398555000e00043fe85b30212077437e850107ca1e7425b87dd0ab60e8c3e441b1867e0a020b8c5ed1d7200d4492414d8cd21042091c00b23260cea08ec1b1002a0bf40b8811d05fa0314500411d83620bf408e81711da617cc0438205042600f40a68164823b0bf40d88123023a2802091c1b105fa048c0b842198b3e002a10aca9b03f62b8a104cadf03f62a520fac20f040a29ca0f5c3cb0aca158c7c741e19f120f2c2b3904283b701bc2978c3283a703cc22383ad02f101ce039800a83a3137c01e419983322bf209ec13d024614141a7410186ea040209ec067048e0edc211813d024e0ac20e7c0c1073d04f6033813d015f002c04d80b503e60dd429b80af1da107162bb857d06ed06d60d08a468323070c0e289ea831306f4171803c82fb46342304111836a04420bac1970336399a0b6c6e502da06240cf8e1482db3d7c79d81931c09042e03184e502c6122206bc6e901ad04263fe807e8157060405540b18212042c586406f896a05b400540478ed200c2010c0650229002e010804700de2a94005820b04f9011e0058815029e01bc023400b83a2117c2968aeb1a7207440ba922b010201bc1e292f707fe19bc2f580b11a9a02e4005813f23ae2e942ed83f106da0c0455281bf1eae182c27f8be924fe01f40c8841b0f2617ec0de8107039e212c87c887d11121fac16e86f105b205f20bac81503a101be01080f315d500860108bbc808b1ff415d402195d600840538435008a084c0e8806f15d5008657581d1086a0084022821300df01bc01e4021886a020401081da829f16cc01e4133821a3a4a088c1830079043e2e48628805b00b414c82a7021e0bd2016c02d03a608e2058c111122100761e38269029e09ac9a2826306f601ac134814f04d607840b6924f0aee04cc00a8ea7228a05d4591801d03d607d4238846f0ce2157c2f880b1189d07d69228c4e83d7097c6cd8dad093630c2099c26904d607840b6814f0aee0dec03581eb1d4e451459181ed026615d42d941ed88e207b423741e186f601ac0f08439229107ae03581e106f63d5c8a441e1829e1a7c34e869911a5053e0a7837b08f20f1c7d7414f84d60dec121813f072a078413484b503d607d40a782f105fe082498582d0829f09a40f0837b042a08646a6814f242d086644a826b096a0f1c022421586f60f1c0bc41f584d609a425a81e106f60f1c1e1817903ea09f410982b483eb10bc48a41eb84d207ac0fa8ebd01b907d6135837b00d6201c12e82630ec6143c06b41eb808209ac13484b503c20dec121813f072a07d41c987fd03d507d61778bdc83d720445d182d117cd0786135826902d9077e7a48ef2817b02f40b241c785220c1c8b0409f8bda3ae487792df00ba077a020c0dd038e0a2c956809f010e0104033409fa55a027a09ec3a5048d026e09e809b04cd071e90681c702ca03cc2fa41c781ba071c90a81e0838f071c0f0c18103c628020e3c81301b905ce196830b09fd05c622a86cd08fd05060a0803c82db0f9c20a840f083a39220a8d04f1f81050609b82e2826717ac25b83e2816f084c145409f80ce053405b409b813e026c11d4111854604f404d8aa0821b04340cf81891bcd043674681931bc9034e0b6847081531a1494c4011802a04341b3860d0a16034c00880a907a20f6c0538259007a3f5408891890db249543da816d264e04dc01c82e2822338b43338fcc821b043400a80a903d6034c0538259007a00e40c1410d8086034e06980150c1a142c25f856881a702a40f5826f0a8a453a054c0a90dea02a430681510a1502ae20983cf150902a600a80a9001e3d5c00a80ab0c1a468c76b852d0222071c053825901a604cc0a084e303e604320a0c01502220782099c03d01e6011a069d2cb001e3d5c0699149002a02ac08881c7014e096401e813301e60ff409b915b232600e41718445050d04ce30691a30266029c00a8259022220d400792df1d7205ca099c015014e0964099855d02e504ce0e2801501560f6430691a31dae13a408881c704b2029c31185d90af205c2069c0151dae04449658f57001e005412c86b301a61a82086c03d03c21014271870d0656043493081331c76069482b413397ca2f5c3688b26821b3ae41c38141026607d40868bd883eb37fc0d28f4a838f02ac1ec8015038a058c76b84e9141d05b602192e8815700540558ed6826b2e4408483b281ff03fc73c871f1cfd03fe38b87291d0102ae00a813522ce02ac12c80a7018203fc0b6935502e7071c01e416d838a) (ReplayFast.packedGroup 6 0xa2a0afc15f0f7a05820afd02d02be3e1a0b0c1eb03c1057e2b29030801709640058bf082a7457c938415187aa0f4417b84f301cd053e1568dea828b1ff43118546828308bc8c990c881ff36541178daa8167399411e9098816302c4059824104923992059ce4d04724262058ce6f2192090c85140ab82de29f43688aac80af02c453e402d805a11b433880370cea1d34039800b1cba07bc002809d06922a2a016c46d0ce200dc7d48675232601cc0168df11c4e39cc1a481cd151500b603980371f5221d40c0802d0a5a04d407f805709da13bc166871702e9015e0c0803702823ea48c980b30426066c02b80ab0892048a07fc7fd0e5203fc27982cc8277434411790b6821f0ca420b410783a20a2a076c4cf142903ae534828b1012053a073c3d110c503960da81a10626284a062cecd1bda08e476740c180c6114a059ce6d1cee090472a4091a54a0086059809101ba0c4c01040b385c20242020c715008102460438315008101ee08e809080b3007c0404027842a0814013404b81460314014d1370279006600c925f00510066014804b06023d5c38680a7010200648d9815923ae245456c826f078e08ca02bc0ed01ce37ba00ccf570d8a006402b830d06a5015e7ab804b169900662b08f5700961c3401483790602475c30383c700b234d4087823108060cdc00c85eb00f61f4435e86b3047e08d4346827900ae452443f839a80f74ca494a407595360c3453f40599a6a17ac087927923ae181c1e380590c1e18cc35e86b30f66193c89786e300ae3fc48d181bb070e06ca02cc3c71a6a17ac087927923ae181c3e887cd0d7a1acc35b878b0c9e44bc37180571fe2468c0db80c1247a06ca02bc15f02b249c48a4850b046609ba025d2a500533d5c02b802900ca012a02bc3012462013c1848086809f3d5c072404b82a60374186821c805303740b083130681009e1078a70804b1f1c2d9401d80ae009414680571c3e00747bb8fbf0326009c7e480eb1f7612947df80571c3e00747bb8193004e3f240758fbb04ae00147f4804e804f009402b8e1f1f7e0a0c0148f410096009c14c404b80ae00942de402980ae00941418e1f003a3ddc7df8193020e06e401e85bd004f015c70f8fbf06c233bc12b8243000a3eec26b84cf235a34f2012c0571c3e3efc01482391f82095c0028fe91d3a00947dd84ef004d00a60128fbb094a015c70f80591e8200a40128fbb003a3ddc0258fbf03263f04251800500f6431403a88331d8e454c47a825f06fa153439581511f8e02cc7e1407b80ae387c02c8f41005200747bb804b1f7e064c13088db106e01d202cc0251f76015c70f8fbf00b23f0403d823881df0f1c01e4059804a3eec7df80571c3e0d84677805904ae0a6400286690086133c23984eb1429016601284a51f75009602b8e1f003a3ddc0258fbf0326090c2b280eb04c23f2446a91c104ba19f409d401d803a3f0402b8e1f1f7e19a40128257048600147dd8381009f13bc74e8027819e3bba012c0571c3e00747e084af054d0076012801d11ea009c027401d803a015c70f8fbf0472009422e86a306c233bc95d837d0cb619647e38fc3028a13640e284d309ba001420c84f902a1007602b8e1f1f7e08e4351867d0cfe3eec7d584a30039009e02b8e1f004e3a7426d82a6809f230c76380250982015c70f8fbf04721a8c02c807500923bbc077804f1f7503be25184fd0449016602b81db1c3d009602b8e1f1f7e08e402c8c331e82067c01e80251f7601ee251807b0009007600e828c80b3015c3518fc70cb60164146407b80ae03bc70f405980f63eec02b8e1f1f7e08e4251801d1f5619fc95d88f51d8e36747a081ad00b101ee02b8e1f1f7e009402cc1a50079015e03d8fbf00ae3eec1208fc11a8208ec00285271f7e015c7dd82411f8201640848fcb034e1f1c7dc41a79f7e015c7dd82411f8201640848fcb0f763f241368fab06d6224c7df80571f7609047e0805902123f2c3dd8fc90ac608842a5886b22a6069c19940599f7e015c7dd82411f823504110823b000a133c1b08cef035e016404041af8c0245aa02cc1af1f7e015c7dd82411f8208842b18fc90f761edc02c41af9f7e015c7dd82411f8208842aa88350c5e3ddc2b2808080af0d84677829f000a015c292810b8072042a02bc36119de096c03180570912158414f800509da3f147df8039126e3f0c38b80dd0a4e00dc042854b03020ccc8aa84e080af0a7c00284ed1f8a018c348869f1f823eac02b8f77007224dc7e186590e2e07742bd8fb880af00e4351806319de015c34f81af0109015e2ac803900c6015c3388636821711c401b8641021506be0d78284853f3efc1b08cef044e096e2568fc0844b00140a8822483b706947df40259f7e0094121413b8f7e3f02012c04f1f7e00947bb856502763f1c15384af1f8219f4485907904b904ee01282a100e21ee40dd4025809e11dc0388181054e12bc7e0825b0cfa00940ed8f4100520a7c03a4025854e12bc12d852f1f8219f402781811f7e3f1c32d890b11de23cc4ff91c122a60094014802704ba097c7a08e9d003e152c07d81ad10aa02d4633813a854f03bc002425b809e3f0433e825b054222c447a8fc11f7e242c1be8fc70e2a1ed403f42a183023efc0758fc881671b0c059429f903620ba14cc239029a3f020e3c32f07ee))) (q (q (ReplayFast.packedGroup 6 0x2203cc5ed001101de2f5800880e3095c8644069801212dc30185eb08ce0ed2033c6730011019662c8008809f066c0cb8e64809700242e885c30b960fb42ea804a809b14b4004404b8c524a7c0a2404589da0be2020c0090bda46d40048529062e101c14b80ad058900ee94f8008806700242e58045000100a6031805f0df100868c1800f216900260208008802b08e481f4009802a0a2c025802100120f140dd81b7006a13fc10b40218012012c1e2806502d60cd40148059081a167401080770c55008602583350dae108407981090201002602583c500ca0084026816b007607cc1ba804f066a00a40048e3b006606ac0d8404f809601941ba81f3004204b4026810901ba06fc0e580af013602d4759819d02ba1d5404181fb01a21bc408581c704cd00ee026833f0096019c19a816b0076013c10b403b866a012c032806902ca34e401d808080d307ec19a403b837e013406e81e3007605741af811480cf10046a380fa8097019c025404d80d20cd40268067002a021c038828a80d3019c00a807f037e072c02680870516091c032811507f601a40338087002a0a2c03290f5033a34e4040811507fa042406e85fb02e61d5a033c01500fe10d440c807b0fbe03ac02c820f066900ee0b2806705f50056105833500f200ec0ff820b066a01e4079807f002a020408482d702ea03cc8f8836515e604c416940798426012e1b880dc802b00544f6403b8752008e011802903a207fc02580230052074404591a91f0a0024079808f075a02040bc803b0b02205470e403b864600ec03c408f804600a4025808b0646074404082551f0a002420080f30ffa47540e9808f0b664d7a047c5811c2d022e223802280f34d7c5b780c10109012e1528022805308b4011c32901e6024403f80dd08860c8c05e816f00b2012c0148259004500a601480591a8e002420081c301061d3c07890ed01f604840f983750c8e30d46fc808f0ba60fbc2d78a1080470c8c0b780291a8e03cc05e819d059e0ca40048401004603ec0f983750a6e3c9c72d90df0356044a011c16f06460ca403c808b2272229c77e80a5022e491c011408b83e60dd429b8f9e80f30ca40b78059009603cc19180bd03be0244180800903ce01e407a809522720bec0f983750a6e03a483e826506d2405203cc19d06520374084883b21f23734369815c80d3202c0ae4009801203cc0b2806900b207fc0834071a26e019409e4069801201a40ff81de80d301e405c8069001201c40798149007a0d741d480ad0652022c0ce407980d2002403880f300f2052401e835d015a0ea4194819d017a022e03f810901ba202c08d407980d200241d4809102d101a6004807900d2022c13b80730515022e03c80692272029420088a91dfa0024215828b00e201cc0b384810a461a2c0374079880203cc045803d00e6035403c80df1e5616fc1228ea70d563c5a03cc0d5001201e4045803d00e614ac03f848100e206540bb80f30d5606120cac009007a01cc295807f0df2059a0c2c03d080203cc0e1818921de060c22085c30e0e4b5a06fc18500790356004808b007a03cc0ce8091059e059c1768168811701e4304800900e2100407981c31a8e0084032813d01e24ab403f853706ea07cc06a80bd0122110c87681bb0242191c25f808b0fe20b342df85c3011e45cc508408b81be022c64e85d31dd9035603880d50c924d947884079801201c420080f3032a068c6a3802100ca0dd40f981ad00160e640ce80bd01c20b3c03c8f2724463b420d6d3450cd211d40908c62834700240ca807f00e203cc01e8073268a19a40d184751d4e010c0c141a38a7a0f020cac071255a00f432a807281230ca41294069a272029420088a900e20d12004c071235206540e882910292024422081ad00b217b48da82910c421ff48d48117256600247c28401038619cc94f8fcd000201a2048c19503a201c402c85ed236a0a440a480910c421ff47c291a9007600242688d47256610040e181bb0c8e03ec045929f000205148af85d30886048a0cac45f0a5201ca0c2c07102ef06941a64169834a03540d18f1882cf0694160414980b20eac91b411b861a0a740ff85ff0de206541ac40bd817a067207dd1391dfa22a405280fb1d0e008c0b3805881c707dc56c404b81c6012a063cbc110022fca025c04b02d2031c08d853d265616c45ea8a0f0bd214c43fe84e5000246b40e48023025200e488740c780960ebc0b48673018d051e10482808097012c0a3841f075e112c1e9881e828f0fd4132829481ff03fc0a38d990472309a0a3c257044e30ba07fc0ff1855049627984ef0021043e0c28e9882170b7c033830e80c30aac6f440559a82015402c803700721a4a02ac603007a015412a80810e0600da02ac5ed0c0608a402a862680134acc0044055821641542968f0d0c0634fc0e1903d126e00dc33e8055021e20d450a81251fe23e345ea84e7007a4984040824f0d0e01840a387811595043e01c84710ce2416c8ad801d006e3d2c13f82870a82020402c803d013e02140bb806114a23e34803885902923bea085cd3f0386042a05bc18d1c81019e033807f016e206497f80b70fbe483407540b781e60cd410592ff020d019e087804b80ce012c05b920d058502de02580b6834f155c17441a1859619ac15e4175901608420b7c1df03fe) (ReplayFast.packedGroup 6 0x1dc01b403183fe082c539400f9c0e38241208e02800f003c0188007047a090c85840078062001c007909104ae02ca018c007001e393472d823b0165003e003800f016100ae052803c804b0344015400f9fd2003c01280e11db100ae08581c9011d0096003800f04863fa40708ec8801f001c72680b11cca003c3e287bf1cf60144012876902863ba4714804301690096028805b0ac60202007c00701620294006c14d0311001e04b801b001e00ac006807701a2029425b8065007e04b43fe80710cd21a447748c1d000e05541b9829b0eb649c4040802500d21bbc198814b030e06e43dd8a67020e03ac1c782510e72088c2fd89050fd1003600d800d005736fc33483e4801b003c00d8097005613940188049090a058c0069193019e054c03f87c88093025c018915b09de13b469e81d70042036c029400d812e00c48ad84ef09ca058c082919b2326432476f8f6f1fee3cdc86e8fa701f2067c10d804906920032015c00f0036025c01580a102c6464c85c8257028100ae007801b00560286010807080a73fdc79b90db204a43747b7805322122942015c5c1001e006c04b802b00e301c485c402ba32605340f4400f8036025c7378c350cd200ac23684710182003c8c1815509ca03c2015c6910cd230d404b80d1096e0194003803f1c1611cc60e854b035e46347178e65010249c473d8255004a38640508e428037025c0158c351cca089c72d801b1cf60294018c46101a213948c6401b9cca089c72d8c35012e00c402884eb0ab23864052915b1c52139406781d7142a020470582550035033e05284e50ab2058c8cd8110806339941138e5b0ed2029473282271cb630d404b915b1c52033c2a580311c16036e06884e51429033e8ad8e291cca466c05ace0b0a9a00c2027c4e503cd00ae015822f0472025c6d890b1016a139405281632336013a05acdb1012e034427280a503ae2854027c04f1ed100ae11782392162036c69e901f09de02942768f31007a456c86980591fde361443391590056237406782a3016a3b6206dc239045e42c46d8809701aa036c060853d0719036e0828ed909de033c798407d831e01f40c08039010a2dbc02f8f351f46063413d80db04d5063603e818d2101063e03e81e081ef0294237407d830209540f180f7031e00e4042805f00f9063e0c78e53048239d20c7c2430472429a07bc1a503c6071406a819b03da30fc61e80f700ee063a0cdc18108c903de0f181ed187e30f40cd80c122be03da0cdd19b033638320c7c4cf0bb215dc0c741ed83da42f411c8e5e83db089c12b8e7483c7019c6a080731cd6078c85a86692326053400783e50182460c07b81ed033e095c662915f1ec507b60608c3d03d1078e0f182552326016c04041e383c6350473541e3829a065c7b541a98352078c72a823b1cc1078e12b8243212906a685b8e6d047a428200ac01503c5048e0f68123035107b60f6812320c107b609190e10e4a436a0d4c1a921ce1c8c83741a98e6a1c7c8344123824606a438b872d20e106a609190e30e3a419a091c7190e621ca483140e3a32600dc0718122832706a4121819f032608e483a8f5b1ace3e6200ac1ed048600520f6ce33048238e20f5c1e303d607b41248f2f05aa432a0f6cdf705aa399a0f5d09b05aa3c7a0dfc0d5018214f40f3417b88da10442388111031206fc1d8817a83cf05140474199833207e405541718ca24b7c0098170808f02e402341e3a0aa38dc124903c83c339ac8678249213d077e8de82131535076e105821314fd034e03d809503e227aa023c6b1008e45dc0c440478f8e076c3e187bd0de60fa422691770cda152c06981110dc6244c04092710d7e011c0ef80ef84aa03ba0efd097219e3d9c86690cb1fda1a0c3b4821b0cc60782023c1df03ba092484f8f59213a011c7eb41dd9cce39a47358e2503ba381a0f0c3490bdd077e11c82411c9e394c7108e511c060776340821b0cba0d2439d41db83a221d20e9c0d50e05074606080f0839b07f40cc41cb8426080a0e4c07708d9071e08381c584aa0202089c0d1021501f62c48080802f020c03e8067034611bc61981ab02261ff400b41c1a03a432c16d8f2e81430d1c0504149862e1d4a094c1f50405005e0a4853d01aa0d0c12281290002005c06940e381621a1c396871d214a090c738400981c6002202ac055001105160a28008837f0a4c0044025804a00220dac27d001106c613f8008835f06bc00441ad863e00220b8c171001100be0178008834707b400440d381a600220b1c1630011027e04f8008833b3af400441958ec200220c2c3bb001105e60e080088133026400441778b9a00220bac509001105ce217800882df138c004416b88a600220b4c3890011059e173800880b7016c0044165845600220aec55d001105269748008827b4654004413188be0022096c5b3001104869598008823738b400441179f0a002208ad1890011044e2d88008821745ec0044109a4de0022080d205001103ee75c800881eb283c00440f3a4260022078d1b5001103a68ee800881bf0bac00440dd8fee002206ac601001103463018008818317a400440bd8c0a002205cc811001102be3038008815b14a400440a58a4a002204dc8090011025640a800881230e4c004408f8c520022045c6270011021e312800880ff188c004407b8c42)) (q (ReplayFast.packedGroup 6 0x23c1e3831700124d9400983d902c605da009c1d902061a9a003c0a5000a03bc0404005878e0014009801f000e05944f54007803e004c0018025000e00147ba809506320294026803d00420664058401f803e025408b84db007e02ea00fc003004a001c04b801f002b005404480d500f6022a00fc0051eae000c0128007002600840028041003d008602680d1086e3bd200fc04d039a02c2009c003004a001c04b808f000a004c02080a526ca0344274801f01f500560578088802700141e18009819627aa003c3c7045200141e3827b078609a4003827501ce24dc97d89eb00a2046a003c22902c90016002824b014a00940018005078e001c0578097011e13a400f8003004a023c04b8005078e001c05784e902fa0024009846f0a8206d2004c0250006001402683c7000e13cc0ca812509d202bc047800908da19142a481450f9200bc1bf8110801309bc235817a800f025c04780cd2582034405284e908de03040aa8a1501260442002c0a5009a001c1e38003004a0014068801500420cac1de83b104c600ac0048022805f1334008860e80473f540bd8ad9266a1c6c33884cd07ba0d9c38781e5051d00261e3803d0006009404b808f00f205740048fd501b21ef40bd81770d521334333818f142a008c0e0402b809a0cac04b808f13d601e420386a71a2e11c432281090d521fc415980be804300f404a8f7502ea00c200ac3c3009a00940028003000e07ac273801501a2456c04b808f0e1a0ec40c880d70041001e002827b04d202943c0804d000e133457b4007813600dc0608060800b00ac1e1800500920094002827b000e06040268039126e0214343805f16963f541008aca800f01340018109099a05ac489827b04ea01340ed80550e1a0e041634005830201340018025012e001c06880050212076c266808902f5008650a81108037136437b40078006009404b818103b6001c03d809b0f7a028c03e805b0a16008c032400780ba076a002c07903b5000e00280a5078e119400183c30102001401e81d704aa006c000800702f61904054818b032e49c406d8f3c803703440eb87fd0215001e00181d70182152c1e18081078e00f412a800509da1394068915b0002119401280a91cda398c733808d01b61ef4023801b0d820772002c3c700ce001400181d7007a05a40408255001601cc72b4005878e1192001c3c708ca015c00183bd078e035401280ff000a010c09c800700f2030409b40078aa6021a002c0050006009402b80d5077a0f1c07080ff01aa047401e81a3006600fc2368191040e0c5c00584cd02da141c0b7802d005d0016001802501fe015c1de83c700da00f401984611f52466c43a8007000a002c05c8021041a01c402c4005908e035400280c502da0ab42bb80b5008900ce060803302a901b6001806c80af000c0c2404580ae00be0398e048007000c01783c7014a02cc022804b019d0116022802500061f2405283c70ce205ea022c02500061f241e380a509da121c1de83c304f609d410f8269008a49840e9804d02e2075416381230e1a2fc4041812a800713b42778487014a0ef41e383c30ffa1ef43e1807f008e000400180dd04f605c440682e501a5037606e80068007000c15c40dd81aa139425d80a5007a13b42778487009a02a417281111faa04dc21e81cc80e3130c03840bd97f62fe44008bc4804b1adc3e380248177044c23740218352008405d80bd217e095c73b40bd8472089c73040bb8352008409d8e6c8043008406a8167010e01dc8c94021825a0082015c3c70055028e0bb80898386136c08d80fb080a03b40ad406580e6398a011c06f09d20204032800d020e3dd412a834d004600c2032c06f099e011c00384e9097e139c032803d0112102402183c70311019602682550426072c1c2871b0e2e10a4032408d8eda19c42ec918d0119025e6d68c2d049235fa047c097011e09041248c2a812f36ac61782431b01023e6be82391845022e089802b01ee00e402187e10305018605e808e803b0074154814e803b018400e4083826a299a036c07701aa022a031c0c103d1016602c87fd009a018c0368097046e051a036c00d007a1ff4068820b01ba023a031c7fd00bb03440ba40598ffa0242027c1ab002d00d6036806902fe03a40bc80f3099a09bc321401f942a466a00bc08300ba03c43fe8001003e018c00b80591a7a0e448c18ec10c96190406880670d5e026c1e387cf036e00d458081a701461e2c060804f01bd028e07e800d00d204641ab835502ae0a140a4832b086647dc89d81a0803f019c068801f010248e401b4089801a04a409080ba803f007c02e800d025101760338fd5015e468c1e8805d00f2028c795405d9faa022404180f100d200340578cdf2346011c053808100ba0cac13883d680bb03c40238fd500ba02bc66f91a325fe003403481b30e1a03e423c886502c103e6034800d0e1a158407c87bb1fca058207cc3c722b60a12078c101010601260608048801b003409840e180ee022a006c0ad00ce0344006813d006d0036033800d012a0f143e98c330379003609884af078a019c00640c79fd205340ec409f813e00d441a8b6f1fa902d603c91508167074c01b40a180ee023a04bc0c717e101c60868133021e37ba034c04d01720242032c3cd17a1014e03381d1006d0146052935e8093) (q (ReplayFast.packedGroup 5 0x1e403b800d001e083c55f8011833a026c0568002801f00345e98017040500360058079001a083c1028a73001601dc0068213007a0c5410780a7010217ec97f80a70fbe002c060807908ae2a4455989290f260c0c29d882915160efc003813f0ade15cc1268477015a049c0e788ea801b002c03b800f001a00f2007c20b001d00361018f570fbe002c06080771782006405392ff001a145c04085fb0a76003c04e8b4d17364a143c9892712522134414917d16ea0efc003801d027e02b40938573039e177a007c0791539002e00480130406004c004800f153a01a47ab801b00260044033803b001600040848009041600f400380a725fe02045e7801d827e2f4c04e85e70bf62d345cd92850f2610944938929117220a426385b50ae609042b7401b80d2004c0338009001e080c7ab801900ea082c01e401380d2019c007820f040a084c01e8013062a006453840138076019c102820f0212003c1d38513040a083c539820f150601a41078abd00d2084c01e80a701024bfc107800b073a2a44055830304e62a2a008c00f00ce00245e0820f1559003e068801b0076003c05280de801f003c01e8011013e00240ff803d04262b92008c01b00220344007803d01020954039800901be000417180b7025e047c70b81cb04de2a3406c9335069a01ac99282b7018e0a22008c00f007a070c07a801309ca139c00880090395006e01d806702ed005e56c819509e6067200ac035261d004e0df80f4801b00345e2400f801a0262004c0d1012a042c0d680950006034404a80a0800f005c0dd4005815a0242001c001232611843e94001804a000c000805300dd000600083c7000a004c0128003000a00041e3827504f60f0c003804d072a00f45338039126e006c042812301ca017c014815f0101001e004800f002600f401c8b6f000d004e12a808103a6029401b400f809a13cc266816b15ed00263ef811d038a03aa000c0a5001200040128003009a00141e3803d04aa020408e808f001e018c02d80430f7a02ea007c46d099a00440bb89ea801300141e3803d04aa03440128003011e02541dc8175010201cc004919b005a003a004c06312661a3a000c001012a00240688175001a00f47ab80308013000404a800d000a01dc08a81c68003029400040078096059400a89ea8003001c001800501a205cc1e3803d04aa0864040800100b61ef40854001809a02f40008165014627aa003c025000600140528007003e0f1c004803d00260a5c20382c48027086402680c30192032c27984e922b6023c9b2801307b205440b181f30326038c058801d1655007e00380a50186032427480250006) (ReplayFast.packedGroup 2 0x43fe800500021ff40968113000500060048069001a002c060807900ee009c00380110001001e034807900ee077c01e4001814e000405683c725fe030403b800702b214140278043002a1ab2000c0c10b7e01dc000919b03620622006c00b0182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33460 : (runProg 6 (evenMask 217) (s33460,get4 s33460 0) p33460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h62 h80 h84 h98 h103 h108 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3273,Z7565,(R u1 Z3 1)⟩,⟨(R u16 Z783 16),Z4926,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1529 93),(R (R Z5862 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),Z6753,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3539,(R Z7716 u108 108),(R u84 Z183 84)⟩,⟨(R u84 Z1035 84),Z5110,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u103 Z1796 103),Z6098,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2586 49),Z6880,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1201,Z5418,Z1201,Z1201⟩,⟨(R u103 Z2024 103),Z6382,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2822,Z7095,Z2822,Z2822⟩⟩,⟨⟨Z565,Z4315,Z565,Z565⟩,⟨Z1400,Z5616,Z1400,Z1400⟩,⟨Z2235,Z6578,Z2235,Z2235⟩,⟨(R u124 Z2975 124),Z7319,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3323,(R Z7614 u108 108),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4974,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z5988,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2469,Z6797,Z2469,Z2469⟩⟩,⟨⟨Z272,Z3613,(R Z7781 u108 108),Z272⟩,⟨Z1091,Z5148,Z1091,Z1091⟩,⟨(R Z1840 u34 34),Z6156,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2626,(R Z6952 u108 108),Z2626,Z2626⟩⟩,⟨⟨Z496,Z3875,Z496,Z496⟩,⟨Z1236,(R (R Z5462 u62 62) u126 126),Z1236,Z1236⟩,⟨(R Z2051 u39 39),Z6432,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2846,Z7144,Z2846,Z2846⟩⟩,⟨⟨Z581,Z4430,Z581,Z581⟩,⟨(R (R Z1438 u20 20) u60 60),Z5667,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2260,Z6616,Z2260,Z2260⟩,⟨(R u124 Z3028 124),Z7376,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,Z7655,(R u65 Z69 65)⟩,⟨Z934,Z5005,Z934,Z934⟩,⟨Z1639,Z6025,Z1639,Z1639⟩,⟨(R u113 Z2506 113),(R Z6832 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3679,Z7810,(R u103 Z341 103)⟩,⟨Z1140,Z5217,Z1140,Z1140⟩,⟨Z1924,Z6220,Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z6988,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z513,Z4078,Z513,Z513⟩,⟨Z1315,Z5528,Z1315,Z1315⟩,⟨(R u109 Z2116 109),Z6470,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2868,Z7203,Z2868,Z2868⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4539,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1456 84),(R (R Z5723 u62 62) u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2315 109),Z6660,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3089 124),Z7506,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,Z7673,(R u65 Z117 65)⟩,⟨(R u84 Z1019 84),Z5047,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u98 Z1751 98),Z6060,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2529 49),Z6862,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3756,Z7836,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1172,Z5263,Z1172,Z1172⟩,⟨(R u98 Z1969 98),Z6276,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2776,Z7029,Z2776,Z2776⟩⟩,⟨⟨Z544,Z4151,Z544,Z544⟩,⟨Z1358,Z5583,Z1358,Z1358⟩,⟨Z2189,(R Z6508 u108 108),Z2189,Z2189⟩,⟨Z2889,Z7266,Z2889,Z2889⟩⟩,⟨⟨Z722,(R (R Z4703 u62 62) u126 126),Z722,Z722⟩,⟨(R u93 Z1492 93),(R (R Z5781 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z6708,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3216,Z7540,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3296 124),Z7576,(R u1 Z11 1)⟩,⟨(R u16 Z787 16),Z4932,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1552 u126 126),Z5938,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6758,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3572,Z7729,(R u65 Z221 65)⟩,⟨(R u84 Z1039 84),Z5122,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1815 u97 97),Z6116,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2590 49),Z6896,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z471,Z3829,Z471,Z471⟩,⟨(R u8 Z1209 8),(R (R Z5429 u62 62) u126 126),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u103 Z2028 103),Z6396,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2829 103),Z7107,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z569,Z4334,Z569,Z569⟩,⟨Z1407,Z5638,Z1407,Z1407⟩,⟨(R Z2239 u108 108),Z6588,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z2988 124),Z7334,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3333,Z7626,(R u1 Z37 1)⟩,⟨Z883,Z4980,Z883,Z883⟩,⟨(R u93 Z1591 93),Z6000,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6801,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z290,Z3620,Z7789,Z290⟩,⟨Z1108,Z5160,Z1108,Z1108⟩,⟨Z1850,Z6168,Z1850,Z1850⟩,⟨(R Z2651 u20 20),(R Z6964 u108 108),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z500,Z3883,Z500,Z500⟩,⟨(R u84 Z1245 84),Z5476,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u103 Z2061 103),Z6444,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2851,Z7148,Z2851,Z2851⟩⟩,⟨⟨Z585,Z4470,Z585,Z585⟩,⟨(R u84 Z1444 84),Z5675,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2268 u60 60),Z6628,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3032 124),Z7390,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3430,Z7661,(R u1 Z89 1)⟩,⟨(R Z959 u20 20),(R (R Z5010 u62 62) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1650,Z6030,Z1650,Z1650⟩,⟨(R u113 Z2511 113),(R Z6849 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3710,(R Z7818 u108 108),(R u103 Z345 103)⟩,⟨Z1145,Z5230,Z1145,Z1145⟩,⟨(R Z1947 u34 34),Z6230,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u113 Z2719 113),Z7004,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z522,Z4102,Z522,Z522⟩,⟨Z1327,Z5537,Z1327,Z1327⟩,⟨(R Z2133 u97 97),Z6475,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2872,Z7230,Z2872,Z2872⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4570,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),Z5743,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),Z6674,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7510,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,Z7678,(R u65 Z127 65)⟩,⟨(R u84 Z1023 84),(R (R Z5056 u62 62) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u98 Z1757 98),Z6072,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6866 u108 108),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3765,Z7846,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1182,Z5272,Z1182,Z1182⟩,⟨(R u103 Z2007 103),Z6290,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2784 u126 126),Z7056,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z548,Z4187,Z548,Z548⟩,⟨Z1368,Z5593,Z1368,Z1368⟩,⟨Z2209,Z6516,Z2209,Z2209⟩,⟨(R u49 Z2895 49),(R Z7273 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z750,(R (R Z4731 u62 62) u126 126),Z750,Z750⟩,⟨(R u93 Z1496 93),(R (R Z5788 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z6717,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3235,Z7544,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3307 124),Z7604,(R u65 Z20 65)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4953,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1557 29),Z5960,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6766,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3582,Z7771,(R u65 Z233 65)⟩,⟨(R u29 Z1044 29),(R (R Z5136 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,Z6124,Z1825,Z1825⟩,⟨(R u113 Z2604 113),Z6909,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z482,Z3850,Z482,Z482⟩,⟨Z1216,Z5439,Z1216,Z1216⟩,⟨(R u8 Z2043 8),Z6404,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u103 Z2833 103),Z7113,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z573,Z4374,Z573,Z573⟩,⟨Z1411,(R (R Z5648 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2244,Z6598,Z2244,Z2244⟩,⟨Z3012,Z7342,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,(R Z7636 u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z920 84),Z4986,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1595 93),Z6008,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),Z6817,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3649,(R Z7798 u108 108),(R Z295 u72 72)⟩,⟨Z1119,Z5174,Z1119,Z1119⟩,⟨(R u98 Z1857 98),Z6188,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u124 Z2662 124),Z6976,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z504,Z3935,Z504,Z504⟩,⟨(R u29 Z1266 29),(R (R Z5501 u62 62) u126 126),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2068,Z6451,Z2068,Z2068⟩,⟨Z2855,(R Z7153 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z605,Z4499,Z605,Z605⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z5700 u62 62) u126 126),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2303 45),(R Z6636 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3038,Z7493,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3458,Z7665,(R u1 Z99 1)⟩,⟨(R u84 Z970 84),Z5017,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1656 u80 80),Z6046,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2517 113),Z6853,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3719,(R Z7822 u108 108),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1154,Z5236,Z1154,Z1154⟩,⟨Z1954,Z6246,Z1954,Z1954⟩,⟨Z2750,Z7011,Z2750,Z2750⟩⟩,⟨⟨Z534,Z4119,Z534,Z534⟩,⟨Z1348,Z5545,Z1348,Z1348⟩,⟨(R Z2158 u34 34),Z6484,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2876,(R Z7241 u108 108),Z2876,Z2876⟩⟩,⟨⟨Z714,Z4587,Z714,Z714⟩,⟨(R u93 Z1484 93),Z5749,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z6682,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7516,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z141,Z3517,Z7684,Z141⟩,⟨(R u84 Z1027 84),Z5069,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6080,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6870,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3794,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1190,Z5294,Z1190,Z1190⟩,⟨(R u103 Z2012 103),Z6356,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2796,Z7084,Z2796,Z2796⟩⟩,⟨⟨Z556,Z4211,Z556,Z556⟩,⟨Z1380,Z5601,Z1380,Z1380⟩,⟨Z2213,Z6528,Z2213,Z2213⟩,⟨(R u113 Z2933 113),Z7285,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z772 u80 80),Z4911,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1500,(R (R Z5812 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u109 Z2362 109),Z6725,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3246,(R Z7548 u108 108),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3314 u126 126),Z7609,(R u65 Z25 65)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4962,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1567 29),Z5976,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u16 Z2453 16),Z6774,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z255,Z3591,(R Z7777 u108 108),Z255⟩,⟨(R u93 Z1076 93),Z5143,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,Z6148,Z1835,Z1835⟩,⟨(R u113 Z2614 113),(R Z6925 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z488,Z3857,Z488,Z488⟩,⟨Z1229,Z5450,Z1229,Z1229⟩,⟨Z2047,Z6420,Z2047,Z2047⟩,⟨Z2842,(R Z7121 u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u16 Z577 16),Z4402,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1416,Z5659,Z1416,Z1416⟩,⟨Z2251,Z6606,Z2251,Z2251⟩,⟨(R Z3022 u60 60),Z7364,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3375,Z7642,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z924 84),Z4997,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u16 Z1623 16),Z6016,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2494 49),Z6823,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z300,Z3672,Z7803,Z300⟩,⟨Z1134,(R (R Z5185 u62 62) u126 126),Z1134,Z1134⟩,⟨(R u109 Z1905 109),(R Z6208 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2671 124),Z6983,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z509,Z4066,Z509,Z509⟩,⟨(R u93 Z1292 93),Z5521,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z6462,Z2083,Z2083⟩,⟨Z2862,Z7165,Z2862,Z2862⟩⟩,⟨⟨(R Z615 u108 108),Z4515,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u124 Z1452 124),Z5711,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2310 45),(R Z6650 u108 108),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3082 124),Z7501,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3488,(R Z7669 u108 108),(R u1 Z103 1)⟩,⟨Z988,Z5037,Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6054,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z6857,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3729,(R Z7831 u108 108),(R u8 Z360 8)⟩,⟨Z1161,Z5248,Z1161,Z1161⟩,⟨(R u98 Z1962 98),Z6264,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2763,(R Z7017 u108 108),Z2763,Z2763⟩⟩,⟨⟨Z539,Z4138,Z539,Z539⟩,⟨Z1354,(R (R Z5575 u62 62) u126 126),Z1354,Z1354⟩,⟨(R u98 Z2179 98),Z6500,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2883,(R Z7258 u108 108),Z2883,Z2883⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4686 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z5772 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z6696,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7533,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z176,Z3533,(R Z7705 u108 108),Z176⟩,⟨(R u84 Z1031 84),Z5097,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1786 u39 39),Z6088,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2576 49),Z6874,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3811,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1197,(R (R Z5305 u62 62) u126 126),Z1197,Z1197⟩,⟨(R u103 Z2020 103),Z6370,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2810 u39 39),Z7089,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z561,(R (R Z4246 u62 62) u126 126),Z561,Z561⟩,⟨Z1386,Z5611,Z1386,Z1386⟩,⟨Z2231,Z6570,Z2231,Z2231⟩,⟨(R (R Z2969 u60 60) u62 62),Z7311,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4919 u62 62) u126 126),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1506 29),(R (R Z5848 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z6743,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3261,Z7553,Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3274,Z7567,(R u1 Z5 1)⟩,⟨(R u16 Z784 16),Z4927,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1531 93),(R (R Z5864 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6755,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3540,(R Z7717 u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z1036 84),(R (R Z5113 u62 62) u126 126),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1800,Z6100,Z1800,Z1800⟩,⟨(R u49 Z2587 49),Z6882,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3825,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1203,Z5420,Z1203,Z1203⟩,⟨(R u103 Z2025 103),Z6384,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2823 103),Z7099,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z566 16),Z4319,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1402,Z5618,Z1402,Z1402⟩,⟨(R Z2236 u108 108),Z6580,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z2976 124),Z7320,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3324,(R Z7617 u108 108),(R (R u65 Z34 65) u97 97)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4975,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),Z5994,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2475,Z6798,Z2475,Z2475⟩⟩,⟨⟨Z281,Z3614,Z7782,Z281⟩,⟨Z1095,Z5152,Z1095,Z1095⟩,⟨(R u98 Z1845 98),Z6160,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2628,Z6958,Z2628,Z2628⟩⟩,⟨⟨Z497,Z3880,Z497,Z497⟩,⟨(R u84 Z1238 84),Z5464,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2057 103),Z6434,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2847,(R Z7145 u108 108),Z2847,Z2847⟩⟩,⟨⟨(R u16 Z582 16),Z4450,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5668,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2265 u60 60),Z6620,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3029 124),(R Z7381 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3422,Z7658,(R u98 (R u65 Z70 65) 98)⟩,⟨Z936,Z5006,Z936,Z936⟩,⟨Z1641,Z6026,Z1641,Z1641⟩,⟨(R u113 Z2507 113),Z6834,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3694,Z7811,(R u103 Z342 103)⟩,⟨Z1142,Z5218,Z1142,Z1142⟩,⟨Z1940,Z6224,Z1940,Z1940⟩,⟨(R u113 Z2708 113),Z6991,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z516,Z4079,Z516,Z516⟩,⟨Z1321,(R (R Z5530 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z6472,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2869,Z7207,Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4546 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5733,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2316 109),Z6664,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3091 124),Z7507,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,Z7674,(R u65 Z118 65)⟩,⟨(R u84 Z1020 84),(R (R Z5049 u62 62) u126 126),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u98 Z1753 98),Z6066,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2531 49),(R Z6863 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3758,Z7839,(R u8 Z365 8)⟩,⟨Z1177,Z5264,Z1177,Z1177⟩,⟨Z1974,Z6280,Z1974,Z1974⟩,⟨(R Z2781 u126 126),Z7030,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z545,Z4170,Z545,Z545⟩,⟨Z1359,(R (R Z5586 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2197,Z6509,Z2197,Z2197⟩,⟨Z2891,Z7270,Z2891,Z2891⟩⟩,⟨⟨Z724,(R (R Z4714 u62 62) u126 126),Z724,Z724⟩,⟨(R u93 Z1493 93),Z5782,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z6712,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3232,Z7541,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3297 124),Z7577,(R u1 Z12 1)⟩,⟨(R u16 (R u8 Z788 8) 16),Z4933,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1553,Z5946,Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z6759,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3574,Z7731,(R u65 Z226 65)⟩,⟨(R u84 Z1040 84),(R (R Z5125 u62 62) u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1818,Z6118,Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z6900,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z472,Z3830,Z472,Z472⟩,⟨Z1210,Z5432,Z1210,Z1210⟩,⟨(R u103 Z2029 103),Z6398,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2830 103),Z7110,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z570 16),Z4354,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1408,(R (R Z5641 u62 62) u126 126),Z1408,Z1408⟩,⟨(R Z2240 u108 108),Z6592,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2997 u126 126),Z7335,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3335,Z7631,(R u1 Z38 1)⟩,⟨(R Z905 u20 20),Z4981,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1592 93),(R Z6002 u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2485 u80 80),Z6805,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z291,Z3642,Z7790,Z291⟩,⟨Z1111,Z5161,Z1111,Z1111⟩,⟨Z1851,Z6172,Z1851,Z1851⟩,⟨(R (R Z2652 u20 20) u60 60),Z6966,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z501,Z3884,Z501,Z501⟩,⟨(R Z1251 u72 72),Z5490,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2062 103),Z6446,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2852,Z7150,Z2852,Z2852⟩⟩,⟨⟨Z593,Z4474,Z593,Z593⟩,⟨Z1445,(R (R Z5678 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u45 Z2297 45),(R Z6630 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3033 124),Z7489,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3451,Z7662,(R u1 Z90 1)⟩,⟨(R Z960 u20 20),Z5011,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1653 u80 80),Z6034,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2512 113),Z6850,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3712,(R Z7819 u108 108),(R u103 Z346 103)⟩,⟨Z1146,Z5231,Z1146,Z1146⟩,⟨Z1948,Z6232,Z1948,Z1948⟩,⟨(R u113 Z2720 113),Z7008,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z525,Z4106,Z525,Z525⟩,⟨Z1330,Z5538,Z1330,Z1330⟩,⟨Z2136,Z6476,Z2136,Z2136⟩,⟨Z2873,(R Z7231 u108 108),Z2873,Z2873⟩⟩,⟨⟨Z671,Z4574,Z671,Z671⟩,⟨(R u29 Z1473 29),(R (R Z5745 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),Z6676,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3100 124),Z7511,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3503,Z7679,(R u65 Z128 65)⟩,⟨(R u84 Z1024 84),Z5062,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u98 Z1758 98),(R Z6074 u108 108),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u113 Z2553 113),(R Z6867 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3767,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1183,(R (R Z5275 u62 62) u126 126),Z1183,Z1183⟩,⟨(R u103 Z2008 103),Z6292,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2785 u126 126),Z7060,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z550,Z4194,Z550,Z550⟩,⟨Z1369,Z5594,Z1369,Z1369⟩,⟨Z2210,Z6520,Z2210,Z2210⟩,⟨(R u113 Z2921 113),(R Z7276 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z767,Z4904,Z767,Z767⟩,⟨(R u93 Z1497 93),(R (R Z5800 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z6719,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3237,Z7545,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3308 124),(R Z7605 u108 108),(R u65 Z21 65)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4955,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1564 29),Z5964,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),Z6770,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z244,Z3585,Z7773,Z244⟩,⟨(R u29 Z1057 29),Z5138,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1826,Z6128,Z1826,Z1826⟩,⟨(R u113 Z2605 113),(R Z6910 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z483,Z3854,Z483,Z483⟩,⟨(R u8 Z1217 8),(R (R Z5441 u62 62) u126 126),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2044,Z6408,Z2044,Z2044⟩,⟨Z2835,Z7114,Z2835,Z2835⟩⟩,⟨⟨Z574,Z4375,Z574,Z574⟩,⟨Z1412,(R (R Z5652 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2246,Z6600,Z2246,Z2246⟩,⟨Z3018,(R Z7346 u108 108),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3355,Z7638,(R u65 Z62 65)⟩,⟨(R u84 Z921 84),Z4987,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1604,Z6010,Z1604,Z1604⟩,⟨(R u49 Z2491 49),Z6820,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3651,(R Z7800 u108 108),(R Z296 u72 72)⟩,⟨Z1124,(R (R Z5176 u62 62) u126 126),Z1124,Z1124⟩,⟨(R u98 Z1860 98),Z6192,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6977,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z506,Z4050,Z506,Z506⟩,⟨(R u93 Z1281 93),(R (R Z5504 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2070,Z6452,Z2070,Z2070⟩,⟨Z2856,(R Z7154 u108 108),Z2856,Z2856⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4506 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1449 124),(R (R Z5703 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2305 45),(R Z6640 u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3051,(R Z7494 u108 108),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3462,Z7666,(R u1 Z100 1)⟩,⟨(R u84 Z971 84),(R (R Z5019 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1657 u80 80),Z6048,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2519 113),Z6854,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3722,(R Z7823 u108 108),(R u8 Z356 8)⟩,⟨Z1155,Z5242,Z1155,Z1155⟩,⟨(R u98 Z1956 98),Z6248,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2755 u62 62),Z7013,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z535,Z4122,Z535,Z535⟩,⟨Z1349,(R (R Z5549 u62 62) u126 126),Z1349,Z1349⟩,⟨(R u98 Z2170 98),Z6488,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2878,Z7243,Z2878,Z2878⟩⟩,⟨⟨Z715,(R (R Z4615 u62 62) u126 126),Z715,Z715⟩,⟨(R u93 Z1485 93),(R (R Z5752 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6684,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7521,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3527,Z7686,(R u8 Z159 8)⟩,⟨(R u84 Z1028 84),(R (R Z5071 u62 62) u126 126),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6082,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2557 113),Z6871,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3797,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1193,(R (R Z5296 u62 62) u126 126),Z1193,Z1193⟩,⟨(R u103 Z2013 103),Z6360,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2802,Z7086,Z2802,Z2802⟩⟩,⟨⟨Z557,Z4214,Z557,Z557⟩,⟨Z1383,Z5603,Z1383,Z1383⟩,⟨Z2215,Z6530,Z2215,Z2215⟩,⟨(R u113 Z2934 113),Z7291,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z773 u80 80),Z4912,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5816 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),Z6726,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3255,(R Z7550 u108 108),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,Z7611,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4964 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5980,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u16 Z2454 16),Z6777,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u8 Z261 8),Z3594,(R Z7778 u108 108),(R u8 Z261 8)⟩,⟨(R u93 Z1077 93),Z5144,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,Z6150,Z1836,Z1836⟩,⟨(R u113 Z2615 113),Z6931,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z489,Z3861,Z489,Z489⟩,⟨Z1231,(R (R Z5452 u62 62) u126 126),Z1231,Z1231⟩,⟨(R u8 Z2048 8),(R Z6424 u108 108),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2843,Z7127,Z2843,Z2843⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4414 u62 62) u126 126),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R Z1434 u20 20),(R (R Z5661 u62 62) u126 126),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2253,Z6608,Z2253,Z2253⟩,⟨(R Z3023 u60 60),Z7369,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3392,Z7652,(R u65 Z66 65)⟩,⟨(R u84 Z925 84),(R (R Z5000 u62 62) u126 126),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1624,Z6020,Z1624,Z1624⟩,⟨(R u49 Z2496 49),Z6824,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3674,Z7805,(R u8 Z302 8)⟩,⟨Z1135,Z5186,Z1135,Z1135⟩,⟨(R u109 Z1906 109),Z6212,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6984,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z510,Z4070,Z510,Z510⟩,⟨(R u93 Z1293 93),Z5522,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z6464,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2864,Z7180,Z2864,Z2864⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4519,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u84 Z1453 84),Z5712,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2312 45),(R Z6652 u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3083 124),Z7503,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,(R Z7670 u108 108),(R u1 Z104 1)⟩,⟨(R u84 Z1016 84),(R (R Z5040 u62 62) u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6056,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6858,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3732,Z7833,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1167,Z5253,Z1167,Z1167⟩,⟨(R u98 Z1963 98),(R Z6268 u108 108),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2764,(R Z7018 u108 108),Z2764,Z2764⟩⟩,⟨⟨Z541,Z4142,Z541,Z541⟩,⟨Z1355,Z5577,Z1355,Z1355⟩,⟨(R u98 Z2180 98),Z6501,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2886,Z7259,Z2886,Z2886⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4687 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1489 93),Z5774,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6700,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7537,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3534,Z7706,(R u84 Z177 84)⟩,⟨(R u84 Z1032 84),Z5098,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1788 u39 39),Z6092,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2577 49),Z6875,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1198,Z5306,Z1198,Z1198⟩,⟨(R u103 Z2021 103),Z6372,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2816 103),Z7091,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z562,(R (R Z4247 u62 62) u126 126),Z562,Z562⟩,⟨Z1394,Z5612,Z1394,Z1394⟩,⟨Z2232,Z6572,Z2232,Z2232⟩,⟨(R Z2970 u60 60),Z7312,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4922,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1508 29),(R (R Z5852 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z6747,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3263,Z7555,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3284,Z7570,(R u1 Z7 1)⟩,⟨(R u16 (R u8 Z785 8) 16),Z4928,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1532 93),(R (R Z5868 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),Z6756,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3542,Z7725,(R Z189 u72 72)⟩,⟨(R u84 Z1037 84),Z5116,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u103 Z1808 103),Z6104,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2588 49),Z6889,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z455,Z3826,Z455,Z455⟩,⟨(R u8 Z1204 8),Z5426,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 Z2026 103),Z6388,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2827 103),(R Z7100 u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z567,Z4326,Z567,Z567⟩,⟨Z1403,(R (R Z5623 u62 62) u126 126),Z1403,Z1403⟩,⟨(R Z2237 u108 108),Z6582,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z2986 124),Z7323,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z35,Z3325,Z7618,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4977 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),Z5996,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2482 u108 108),(R Z6799 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z282,Z3617,Z7783,Z282⟩,⟨Z1102,(R (R Z5155 u62 62) u126 126),Z1102,Z1102⟩,⟨(R u98 Z1847 98),Z6164,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2649 u60 60),Z6960,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z498,Z3881,Z498,Z498⟩,⟨(R u84 Z1240 84),Z5469,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 Z2058 103),Z6436,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2849,Z7146,Z2849,Z2849⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4462 u62 62) u126 126),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1440,(R (R Z5670 u62 62) u126 126),Z1440,Z1440⟩,⟨(R Z2266 u60 60),Z6624,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3030 124),(R Z7382 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3427,Z7659,(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z957 u20 20),Z5007,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1643,Z6027,Z1643,Z1643⟩,⟨(R u113 Z2508 113),Z6838,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z343,Z3707,Z7815,Z343⟩,⟨Z1143,(R (R Z5220 u62 62) u126 126),Z1143,Z1143⟩,⟨(R Z1945 u34 34),Z6226,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2713 113),Z7001,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z518,Z4082,Z518,Z518⟩,⟨Z1322,Z5531,Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z6473,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2870,Z7214,Z2870,Z2870⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4547 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1458 124),(R (R Z5736 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2317 109),Z6668,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3093 124),Z7508,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3498,Z7676,(R u65 Z125 65)⟩,⟨(R u84 Z1021 84),Z5050,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u98 Z1754 98),Z6068,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2549 113),(R Z6864 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3762,Z7844,(R u8 Z366 8)⟩,⟨Z1180,(R (R Z5266 u62 62) u126 126),Z1180,Z1180⟩,⟨(R u103 Z2004 103),Z6284,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2782 u126 126),Z7035,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z546,(R (R Z4182 u62 62) u126 126),Z546,Z546⟩,⟨Z1360,Z5588,Z1360,Z1360⟩,⟨Z2198,Z6512,Z2198,Z2198⟩,⟨Z2892,Z7271,Z2892,Z2892⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4715 u62 62) u126 126),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1494 93),(R (R Z5784 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),Z6714,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3233,Z7542,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3299,Z7587,(R u1 Z18 1)⟩,⟨(R u16 Z790 16),(R (R Z4935 u62 62) u126 126),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1554 29),Z5954,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z6762,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3575,(R Z7769 u108 108),(R u65 Z227 65)⟩,⟨(R u84 Z1041 84),Z5128,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1823,Z6120,Z1823,Z1823⟩,⟨(R u113 Z2602 113),Z6901,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z475,Z3843,Z475,Z475⟩,⟨(R u8 Z1211 8),Z5436,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2030,Z6400,Z2030,Z2030⟩,⟨Z2831,(R Z7111 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4362 u62 62) u126 126),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1409,Z5643,Z1409,Z1409⟩,⟨Z2241,Z6596,Z2241,Z2241⟩,⟨Z2999,(R Z7336 u108 108),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3339,Z7634,(R u1 Z40 1)⟩,⟨(R Z906 u20 20),Z4984,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1593 93),(R Z6004 u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6809,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z293,Z3644,Z7795,Z293⟩,⟨Z1114,(R (R Z5163 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1854,Z6180,Z1854,Z1854⟩,⟨(R (R Z2653 u20 20) u60 60),Z6970,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z502,Z3885,Z502,Z502⟩,⟨Z1254,(R (R Z5497 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u103 Z2064 103),Z6448,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2853,Z7151,Z2853,Z2853⟩⟩,⟨⟨Z594,Z4475,Z594,Z594⟩,⟨(R u124 Z1446 124),Z5694,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2299 45),(R Z6632 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3034 124),Z7490,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3452,Z7663,(R u1 Z91 1)⟩,⟨(R u84 Z967 84),Z5015,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1654,Z6036,Z1654,Z1654⟩,⟨(R u113 Z2514 113),Z6851,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3716,(R Z7820 u108 108),(R Z347 u72 72)⟩,⟨Z1147,(R (R Z5233 u62 62) u126 126),Z1147,Z1147⟩,⟨(R Z1950 u34 34),Z6240,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2731,(R Z7009 u108 108),Z2731,Z2731⟩⟩,⟨⟨Z531,(R (R Z4114 u62 62) u126 126),Z531,Z531⟩,⟨Z1343,(R (R Z5540 u62 62) u126 126),Z1343,Z1343⟩,⟨Z2152,Z6478,Z2152,Z2152⟩,⟨Z2874,Z7233,Z2874,Z2874⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4582 u62 62) u126 126),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1477 29),Z5746,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z6678,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7513,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3505,Z7680,(R u65 Z129 65)⟩,⟨(R u84 Z1025 84),Z5064,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z6076 u108 108),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6868 u108 108),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3771,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1184,Z5280,Z1184,Z1184⟩,⟨(R u103 Z2009 103),Z6352,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2786 u126 126),Z7082,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z551,Z4203,Z551,Z551⟩,⟨Z1370,Z5597,Z1370,Z1370⟩,⟨Z2211,Z6524,Z2211,Z2211⟩,⟨(R u113 Z2927 113),(R Z7277 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z768,Z4906,Z768,Z768⟩,⟨(R u93 Z1498 93),(R (R Z5805 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z6723,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3242,(R Z7546 u108 108),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3309 124),Z7607,(R u65 Z22 65)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4959,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1565 29),Z5968,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z6771,Z2435,Z2435⟩⟩,⟨⟨Z247,Z3586,Z7775,Z247⟩,⟨Z1065,Z5139,Z1065,Z1065⟩,⟨Z1827,Z6136,Z1827,Z1827⟩,⟨(R u113 Z2612 113),Z6913,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z485,Z3855,Z485,Z485⟩,⟨(R u8 Z1221 8),Z5442,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2045 8),Z6416,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2840,Z7116,Z2840,Z2840⟩⟩,⟨⟨Z575,Z4379,Z575,Z575⟩,⟨Z1413,Z5657,Z1413,Z1413⟩,⟨Z2247,(R Z6602 u108 108),Z2247,Z2247⟩,⟨(R Z3020 u60 60),Z7348,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,Z7640,(R u65 Z63 65)⟩,⟨(R u84 Z922 84),(R (R Z4989 u62 62) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1606,Z6012,Z1606,Z1606⟩,⟨(R u49 Z2492 49),Z6821,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3652,(R Z7801 u108 108),(R Z297 u72 72)⟩,⟨Z1125,(R (R Z5181 u62 62) u126 126),Z1125,Z1125⟩,⟨(R Z1869 u108 108),Z6200,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u124 Z2668 124),Z6978,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z507,Z4051,Z507,Z507⟩,⟨(R u93 Z1286 93),(R (R Z5508 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2073,Z6458,Z2073,Z2073⟩,⟨Z2858,(R Z7156 u108 108),Z2858,Z2858⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4507 u62 62) u126 126),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u84 Z1450 84),Z5704,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2306 45),(R Z6644 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3079 124),Z7495,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3464,(R Z7667 u108 108),(R u1 Z101 1)⟩,⟨(R u84 Z972 84),Z5024,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1658 u80 80),Z6050,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6855,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3725,(R Z7825 u108 108),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1158,Z5243,Z1158,Z1158⟩,⟨(R u98 Z1957 98),Z6252,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2756 u62 62),Z7015,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z536,Z4130,Z536,Z536⟩,⟨Z1352,(R (R Z5557 u62 62) u126 126),Z1352,Z1352⟩,⟨(R u98 Z2171 98),Z6490,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2881,Z7247,Z2881,Z2881⟩⟩,⟨⟨Z716,Z4619,Z716,Z716⟩,⟨(R u93 Z1486 93),Z5757,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z6688,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3105,Z7531,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3528,Z7699,(R Z165 u20 20)⟩,⟨(R u84 Z1029 84),Z5089,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6084,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6872,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R u8 Z376 8),Z3799,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1195,(R (R Z5301 u62 62) u126 126),Z1195,Z1195⟩,⟨(R u103 Z2015 103),Z6366,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2805,Z7087,Z2805,Z2805⟩⟩,⟨⟨Z559,Z4215,Z559,Z559⟩,⟨Z1384,(R (R Z5606 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2229,Z6532,Z2229,Z2229⟩,⟨(R u113 Z2939 113),Z7307,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z774 u80 80),Z4916,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5841 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,Z6730,Z2382,Z2382⟩,⟨Z3258,(R Z7551 u108 108),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3319,(R Z7612 u108 108),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4968,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),Z5982,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u16 Z2455 16),Z6778,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u8 Z262 8),Z3595,(R Z7779 u108 108),(R u8 Z262 8)⟩,⟨(R u93 Z1082 93),(R (R Z5146 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,Z6152,Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z6947,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z491,Z3866,Z491,Z491⟩,⟨(R u84 Z1232 84),Z5459,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u8 Z2049 8),Z6428,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2844,Z7137,Z2844,Z2844⟩⟩,⟨⟨Z579,(R (R Z4415 u62 62) u126 126),Z579,Z579⟩,⟨(R (R Z1435 u20 20) u60 60),Z5662,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2255,Z6610,Z2255,Z2255⟩,⟨(R Z3024 u60 60),(R Z7370 u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3399,(R Z7653 u108 108),(R u65 Z67 65)⟩,⟨Z926,Z5002,Z926,Z926⟩,⟨(R u16 Z1625 16),Z6022,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2499 49),Z6825,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3675,Z7806,(R u8 Z308 8)⟩,⟨Z1136,(R (R Z5188 u62 62) u126 126),Z1136,Z1136⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6214,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6986,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z511,Z4071,Z511,Z511⟩,⟨Z1304,Z5526,Z1304,Z1304⟩,⟨(R u109 Z2110 109),(R Z6466 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2865,(R Z7181 u108 108),Z2865,Z2865⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4534,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5715 u62 62) u126 126),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2313 109),Z6654,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3085 124),Z7504,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R Z7671 u108 108),(R u65 Z115 65)⟩,⟨(R u84 Z1017 84),Z5042,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u98 Z1749 98),Z6057,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2526 49),Z6860,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3733,Z7834,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1169,(R (R Z5256 u62 62) u126 126),Z1169,Z1169⟩,⟨(R u98 Z1967 98),Z6272,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2772,(R Z7021 u108 108),Z2772,Z2772⟩⟩,⟨⟨Z542,Z4147,Z542,Z542⟩,⟨Z1356,(R (R Z5579 u62 62) u126 126),Z1356,Z1356⟩,⟨(R u98 Z2182 98),Z6504,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2887,Z7264,Z2887,Z2887⟩⟩,⟨⟨(R Z720 u80 80),Z4694,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1490 93),Z5775,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z6704,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7538,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3536,Z7707,(R u84 Z181 84)⟩,⟨(R u84 Z1033 84),(R (R Z5100 u62 62) u126 126),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1789,Z6094,Z1789,Z1789⟩,⟨(R u49 Z2578 49),Z6876,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3818,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1199,(R (R Z5308 u62 62) u126 126),Z1199,Z1199⟩,⟨(R u103 Z2022 103),(R Z6376 u108 108),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2819 103),Z7093,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z563,Z4251,Z563,Z563⟩,⟨Z1395,Z5613,Z1395,Z1395⟩,⟨Z2233,(R Z6574 u108 108),Z2233,Z2233⟩,⟨(R Z2971 u62 62),Z7314,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u16 Z781 16),Z4923,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1527 93),(R (R Z5855 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6748,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3264,Z7559,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3295 124),(R Z7571 u108 108),(R u1 Z9 1)⟩,⟨(R u16 (R u8 Z786 8) 16),Z4931,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1534 93),(R (R Z5871 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),(R Z6757 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3563,Z7726,(R u1 Z195 1)⟩,⟨(R u84 Z1038 84),Z5118,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u103 Z1809 103),Z6108,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2589 49),Z6893,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z459,Z3827,Z459,Z459⟩,⟨Z1205,Z5427,Z1205,Z1205⟩,⟨(R u103 Z2027 103),Z6392,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2828,Z7106,Z2828,Z2828⟩⟩,⟨⟨Z568,Z4330,Z568,Z568⟩,⟨Z1406,Z5633,Z1406,Z1406⟩,⟨(R Z2238 u108 108),Z6584,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z2987 124),Z7332,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3328,Z7625,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4979,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z5998,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6800,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z283,Z3619,Z7785,Z283⟩,⟨Z1107,Z5158,Z1107,Z1107⟩,⟨(R u98 Z1848 98),Z6166,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6963,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z499,Z3882,Z499,Z499⟩,⟨Z1242,(R (R Z5471 u62 62) u126 126),Z1242,Z1242⟩,⟨(R u103 Z2059 103),Z6440,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2850,Z7147,Z2850,Z2850⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4463 u62 62) u126 126),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1442,Z5671,Z1442,Z1442⟩,⟨(R Z2267 u60 60),Z6626,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3031 124),Z7383,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨Z88,Z3428,(R Z7660 u108 108),Z88⟩,⟨(R Z958 u20 20),Z5008,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1647,Z6028,Z1647,Z1647⟩,⟨(R u113 Z2510 113),Z6848,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3708,Z7816,(R u103 Z344 103)⟩,⟨Z1144,Z5223,Z1144,Z1144⟩,⟨(R Z1946 u34 34),Z6228,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2714 113),(R Z7002 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z519,Z4083,Z519,Z519⟩,⟨Z1323,Z5532,Z1323,Z1323⟩,⟨(R u109 Z2128 109),Z6474,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2871,Z7227,Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4551,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5741 u62 62) u126 126),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2318 109),Z6672,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3096 124),Z7509,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,Z7677,(R u65 Z126 65)⟩,⟨(R u84 Z1022 84),(R (R Z5052 u62 62) u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u98 Z1755 98),Z6070,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2550 113),(R Z6865 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3763,Z7845,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1181,Z5271,Z1181,Z1181⟩,⟨(R u103 Z2006 103),Z6288,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2783,Z7054,Z2783,Z2783⟩⟩,⟨⟨Z547,(R (R Z4183 u62 62) u126 126),Z547,Z547⟩,⟨Z1362,Z5592,Z1362,Z1362⟩,⟨Z2199,Z6514,Z2199,Z2199⟩,⟨Z2893,(R Z7272 u108 108),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z731 16),(R (R Z4730 u62 62) u126 126),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u93 Z1495 93),Z5785,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),Z6715,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3234,Z7543,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3300,Z7597,(R u65 Z19 65)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4936,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1555 29),Z5956,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6763,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3581,Z7770,(R u65 Z232 65)⟩,⟨Z1042,Z5133,Z1042,Z1042⟩,⟨Z1824,Z6122,Z1824,Z1824⟩,⟨(R u113 Z2603 113),Z6905,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z478,Z3847,Z478,Z478⟩,⟨(R u8 Z1215 8),Z5437,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2042,Z6402,Z2042,Z2042⟩,⟨(R u103 Z2832 103),Z7112,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4363 u62 62) u126 126),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1410,(R (R Z5645 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2243,Z6597,Z2243,Z2243⟩,⟨Z3011,Z7341,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,Z7635,(R u1 Z41 1)⟩,⟨(R Z907 u20 20),Z4985,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1594 93),Z6006,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6813,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z294 u72 72),Z3647,(R Z7797 u108 108),(R Z294 u72 72)⟩,⟨Z1116,Z5173,Z1116,Z1116⟩,⟨(R u98 Z1856 98),Z6184,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6974,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z503,Z3886,Z503,Z503⟩,⟨(R u29 Z1255 29),Z5499,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2067,Z6449,Z2067,Z2067⟩,⟨Z2854,(R Z7152 u108 108),Z2854,Z2854⟩⟩,⟨⟨Z599,Z4494,Z599,Z599⟩,⟨(R u84 Z1447 84),(R (R Z5696 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2300 45),(R Z6634 u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3035 124),Z7492,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3455,Z7664,(R u1 Z92 1)⟩,⟨(R u84 Z968 84),Z5016,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1655 u80 80),Z6038,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),Z6852,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3718,(R Z7821 u108 108),(R u8 Z354 8)⟩,⟨Z1148,Z5235,Z1148,Z1148⟩,⟨(R u98 Z1951 98),Z6244,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2734,Z7010,Z2734,Z2734⟩⟩,⟨⟨Z533,(R (R Z4115 u62 62) u126 126),Z533,Z533⟩,⟨Z1347,Z5541,Z1347,Z1347⟩,⟨(R Z2157 u34 34),Z6480,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2875,Z7240,Z2875,Z2875⟩⟩,⟨⟨Z696,(R (R Z4583 u62 62) u126 126),Z696,Z696⟩,⟨(R u29 Z1483 29),(R (R Z5748 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),Z6680,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7514,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3506,Z7681,(R u65 Z130 65)⟩,⟨(R u84 Z1026 84),Z5068,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6078,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2555 113),Z6869,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3793,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1186,(R (R Z5283 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u103 Z2010 103),Z6354,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2787,Z7083,Z2787,Z2787⟩⟩,⟨⟨Z555,Z4207,Z555,Z555⟩,⟨Z1375,Z5598,Z1375,Z1375⟩,⟨Z2212,Z6525,Z2212,Z2212⟩,⟨(R u113 Z2928 113),Z7278,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z771 u80 80),Z4910,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5809 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),(R Z6724 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3245,(R Z7547 u108 108),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3310,Z7608,(R u65 Z24 65)⟩,⟨(R u16 Z796 16),Z4961,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1566 29),Z5974,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u16 Z2451 16),(R Z6772 u108 108),(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u8 Z250 8),Z3589,(R Z7776 u108 108),(R u8 Z250 8)⟩,⟨(R u93 Z1070 93),Z5141,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,(R Z6144 u108 108),Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z6924,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z486,Z3856,Z486,Z486⟩,⟨(R u84 Z1228 84),Z5443,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u8 Z2046 8),Z6418,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2841,Z7117,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z576 16),Z4382,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1414,Z5658,Z1414,Z1414⟩,⟨Z2249,(R Z6604 u108 108),Z2249,Z2249⟩,⟨(R Z3021 u60 60),Z7352,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,Z7641,(R u65 Z64 65)⟩,⟨(R u84 Z923 84),Z4996,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1617,Z6014,Z1617,Z1617⟩,⟨(R u49 Z2493 49),(R Z6822 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3671,(R Z7802 u108 108),(R Z299 u72 72)⟩,⟨Z1133,Z5183,Z1133,Z1133⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6204,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6981,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z508,Z4062,Z508,Z508⟩,⟨(R u93 Z1287 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2082 u72 72),Z6460,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2859,Z7158,Z2859,Z2859⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4514,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1451,(R (R Z5707 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u45 Z2308 45),(R Z6648 u108 108),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3080 124),Z7500,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3465,(R Z7668 u108 108),(R u1 Z102 1)⟩,⟨Z979,(R (R Z5027 u62 62) u126 126),Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6052,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R Z6856 u108 108),Z2522,Z2522⟩⟩,⟨⟨(R u8 Z359 8),Z3726,(R Z7826 u108 108),(R u8 Z359 8)⟩,⟨Z1160,(R (R Z5245 u62 62) u126 126),Z1160,Z1160⟩,⟨(R u98 Z1961 98),Z6260,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2757,(R Z7016 u108 108),Z2757,Z2757⟩⟩,⟨⟨Z537,Z4134,Z537,Z537⟩,⟨Z1353,(R (R Z5570 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2172,Z6492,Z2172,Z2172⟩,⟨Z2882,Z7257,Z2882,Z2882⟩⟩,⟨⟨Z717,(R (R Z4667 u62 62) u126 126),Z717,Z717⟩,⟨(R u93 Z1487 93),(R (R Z5759 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z6692,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7532 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3531,Z7704,(R u84 Z175 84)⟩,⟨(R u84 Z1030 84),Z5092,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1765,Z6086,Z1765,Z1765⟩,⟨Z2575,Z6873,Z2575,Z2575⟩⟩,⟨⟨Z406,Z3800,Z406,Z406⟩,⟨Z1196,Z5303,Z1196,Z1196⟩,⟨(R u103 Z2016 103),Z6368,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2809,(R Z7088 u108 108),Z2809,Z2809⟩⟩,⟨⟨Z560,Z4234,Z560,Z560⟩,⟨Z1385,Z5610,Z1385,Z1385⟩,⟨Z2230,Z6569,Z2230,Z2230⟩,⟨Z2946,Z7308,Z2946,Z2946⟩⟩,⟨⟨Z776,Z4917,Z776,Z776⟩,⟨(R u29 Z1505 29),(R (R Z5845 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R Z6741 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3260,Z7552,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3320,(R Z7613 u108 108),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4969,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),Z5984,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2456,Z6794,Z2456,Z2456⟩⟩,⟨⟨(R u8 Z263 8),Z3596,(R Z7780 u108 108),(R u8 Z263 8)⟩,⟨(R u93 Z1083 93),Z5147,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,Z6154,Z1838,Z1838⟩,⟨(R u113 Z2617 113),Z6951,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z492,Z3868,Z492,Z492⟩,⟨(R u84 Z1234 84),Z5460,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u8 Z2050 8),Z6430,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2845,(R Z7138 u108 108),Z2845,Z2845⟩⟩,⟨⟨Z580,Z4422,Z580,Z580⟩,⟨(R (R Z1437 u20 20) u60 60),Z5666,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2257,Z6612,Z2257,Z2257⟩,⟨(R u124 Z3026 124),Z7372,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3413,Z7654,(R u98 (R u65 Z68 65) 98)⟩,⟨Z927,Z5003,Z927,Z927⟩,⟨Z1628,Z6024,Z1628,Z1628⟩,⟨(R u49 Z2505 49),Z6828,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z340,Z3677,Z7807,Z340⟩,⟨Z1137,(R (R Z5192 u62 62) u126 126),Z1137,Z1137⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6216,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2681,Z6987,Z2681,Z2681⟩⟩,⟨⟨Z512,Z4075,Z512,Z512⟩,⟨Z1307,Z5527,Z1307,Z1307⟩,⟨(R u109 Z2115 109),(R Z6468 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2867,Z7183,Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4538,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1455 124),Z5716,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),Z6656,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3087 124),(R Z7505 u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,(R Z7672 u108 108),(R u65 Z116 65)⟩,⟨(R u84 Z1018 84),(R (R Z5045 u62 62) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u98 Z1750 98),Z6058,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2527 49),Z6861,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3735,Z7835,(R u8 Z363 8)⟩,⟨Z1170,Z5259,Z1170,Z1170⟩,⟨(R u98 Z1968 98),Z6274,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2773,Z7022,Z2773,Z2773⟩⟩,⟨⟨Z543,Z4150,Z543,Z543⟩,⟨Z1357,(R (R Z5582 u62 62) u126 126),Z1357,Z1357⟩,⟨(R Z2185 u108 108),(R Z6505 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2888,(R Z7265 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4702 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5777 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z6706,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3211,(R Z7539 u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z182,Z3538,Z7711,Z182⟩,⟨(R u84 Z1034 84),Z5104,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1791 u39 39),Z6096,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2579 49),Z6877,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3821,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1200,(R (R Z5312 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u103 Z2023 103),Z6380,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2821 103),Z7094,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z564,Z4314,Z564,Z564⟩,⟨Z1396,(R (R Z5615 u62 62) u126 126),Z1396,Z1396⟩,⟨Z2234,(R Z6576 u108 108),Z2234,Z2234⟩,⟨(R (R Z2972 u60 60) u62 62),Z7318,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4925,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1528 93),(R (R Z5858 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),Z6752,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3272,Z7560,Z3272,Z3272⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33460 ok33460)
