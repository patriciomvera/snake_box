import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s29665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 7305793455477668479024) (lf 57349)) (node (lf 303139) (lf 8264916043329066860560) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 98964502806580) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 6493884492663606050824) (lf 876645) (lf 876645))) (node (node (lf 13356032135) (lf 107212048367632) (lf 1108016358136594520) (lf 13356032135)) (node (lf 59926403915789) (lf 7895981168451274506268) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 954875276826345544) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941713) (lf 7674584201973245181964) (lf 1941713) (lf 1941713))) (node (node (lf 1187857) (lf 1135001675037114412) (lf 1187857) (lf 1187857)) (node (lf 7717953587) (lf 810734799177547806) (lf 7717953587) (lf 7717953587)) (node (lf 5704933395) (lf 1130533257969762312) (lf 5704933395) (lf 5704933395)) (node (lf 8523800687) (lf 828740402667782158) (lf 8523800687) (lf 8523800687))) (node (node (lf 12282159251) (lf 13087260744) (lf 12282159251) (lf 12282159251)) (node (lf 12416639157) (lf 94566456295468) (lf 12416639157) (lf 12416639157)) (node (lf 761939) (lf 1062939682415673380) (lf 761939) (lf 761939)) (node (lf 3375405) (lf 6494001601647080685604) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3309935) (lf 1098975073886994480) (lf 1597575)) (node (lf 12148056197) (lf 7084369458605781860368) (lf 12148056197) (lf 12148056197)) (node (lf 1630403) (lf 1135006070600597556) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 7231871349203642138632) (lf 7852630117) (lf 7852630117))) (node (node (lf 1187977) (lf 864776894858919964) (lf 1187977) (lf 1187977)) (node (lf 26941189316623) (lf 810733703289798684) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 954875279242330188) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528305913909) (lf 9002803818478277361676) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956877) (lf 819754099167117364) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 1008893184392626206) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974708232082422267924) (lf 85221547114508) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3293443) (lf 6789194534027151147028) (lf 3293443) (lf 3293443))) (node (node (lf 1220745) (lf 116556286296131) (lf 1220745) (lf 1220745)) (node (lf 1548443) (lf 94566456688684) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 828759096714264624) (lf 1826971) (lf 1826971)) (node (lf 3408183) (lf 8707691955289546227748) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 1098979471933505592) (lf 4630814725)) (node (lf 1368229) (lf 954842291477479440) (lf 1368229) (lf 1368229)) (node (lf 116561454579844) (lf 9298167919530025418806) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906726091) (lf 7674728314962298044424) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743115) (lf 810737553727979550) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384938639) (lf 7896125283639350624284) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681671) (lf 1008922873220038740) (lf 16040681671) (lf 16040681671)) (node (lf 69826975260727) (lf 9076689873965052117004) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1543675923) (lf 105557948653632) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 1008893186406088734) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254343) (lf 1062934733740933134) (lf 65426915254343) (lf 65426915254343)) (node (lf 3375377) (lf 891794095985967124) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663780156267462668) (lf 123153758814275) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 918829986596061230) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 1062950677531951160) (lf 8389369885) (lf 8389369885)) (node (lf 3178821) (lf 1107975676206186532) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 864770297789153296) (lf 936857580050448454) (lf 4764803079)) (node (lf 11611234443) (lf 963849493148254224) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 918839885556187200) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980484269) (lf 6789041407241773760524) (lf 16980484269) (lf 16980484269))) (node (node (lf 25839664226315) (lf 878297596391964716) (lf 25839664226315) (lf 25839664226315)) (node (lf 106114751783085) (lf 1134992876326813724) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395921) (lf 698139315229851656) (lf 53331750395921) (lf 53331750395921)) (node (lf 66528305946681) (lf 6494001589552452780046) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 99516339626131) (lf 1135014321366990912) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 810742499382820908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 792718756635082774) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3440927) (lf 7674638250666331865110) (lf 3440927) (lf 3440927))) (node (node (lf 8191210140077751713934) (lf 702640714760290320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 9298167915131978907694) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 138001997561926) (lf 8523604055) (lf 8523604055)) (node (lf 3375445) (lf 891803991590617126) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155655) (lf 3309923) (lf 7674737344151785357360) (lf 155655)) (node (lf 1368227) (lf 7822203192758487072784) (lf 1368227) (lf 1368227)) (node (lf 4362543153) (lf 9298077846437966217268) (lf 4362543153) (lf 4362543153)) (node (lf 876647) (lf 630578720528236552) (lf 876647) (lf 876647))) (node (node (lf 40133315338245) (lf 79173293465616) (lf 40133315338245) (lf 40133315338245)) (node (lf 90673421238057828838834188) (lf 774704906270769180) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344237589254090412032012) (lf 112158642372680) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130857723101360) (lf 6494001588452941152268) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 26939175854089) (lf 107213927465004) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282405043) (lf 9297969747952281223198) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 698139315498287116) (lf 16309215443) (lf 16309215443)) (node (lf 8523849793) (lf 7674728318260832927758) (lf 8523849793) (lf 8523849793))) (node (node (lf 14429708439) (lf 1008918473160097859) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 9298077842039919706156) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 1130511269750145062) (lf 778315) (lf 778315)) (node (lf 3408175) (lf 6789194542823244169252) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335443) (lf 3277173) (lf 7674728341350577111096) (lf 1335443)) (node (lf 10846928735012479320070) (lf 8264961079325340647440) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 46734412161093) (lf 9298023804341949300790) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 7231916385199915925512) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 954848888547205148) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 864776895194464284) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132676) (lf 9298122895628379537484) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104664576181) (lf 7674674273965792755724) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11879456911) (lf 1008905279020490804) (lf 11879456911) (lf 11879456911)) (node (lf 93089501971846011145191444) (lf 918821193455861790) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 698139315632504846) (lf 117112149942421) (lf 117112149942421)) (node (lf 3482023) (lf 792714904183635988) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 116561319805012) (lf 1269787) (lf 1269787)) (node (lf 1564827) (lf 810743598491795502) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 1130512369932877872) (lf 1663131) (lf 1663131)) (node (lf 3277113) (lf 7674737337554715590692) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 8707755023276515573828) (lf 13221568645)) (node (lf 1450149) (lf 1134986279256653840) (lf 1450149) (lf 1450149)) (node (lf 12027736542807803314182) (lf 1135007170112225334) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 59930564993069) (lf 7674737322161552801800) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 112709673787525) (lf 86866250981406) (lf 112709673787525) (lf 112709673787525)) (node (lf 8781505959783715651726) (lf 918820094346887196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966907023) (lf 1008923972329013334) (lf 14966907023) (lf 14966907023)) (node (lf 135805995245751) (lf 1062926485121859596) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12013723795) (lf 954868679756505152) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 6641611587432091074604) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151174) (lf 747682760227078164) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277077) (lf 9076861015148939018260) (lf 3277077) (lf 3277077))) (node (node (lf 14832607389) (lf 138551552344184) (lf 14832607389) (lf 14832607389)) (node (lf 8389107757) (lf 1135002771931070510) (lf 8389107757) (lf 8389107757)) (node (lf 15101304989) (lf 1130512371275055172) (lf 15101304989) (lf 15101304989)) (node (lf 3293509) (lf 7305703377987562766374) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 918823943845543952) (lf 1062958370959065158) (lf 2617434119)) (node (lf 15771984011) (lf 9298167898639304491024) (lf 15771984011) (lf 15771984011)) (node (lf 1663051) (lf 9298113881832055013440) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 7674512144379207122956) (lf 1957999) (lf 1957999))) (node (node (lf 25840603750407) (lf 878307491996762156) (lf 25840603750407) (lf 25840603750407)) (node (lf 12953460911) (lf 7084324430306089467934) (lf 12953460911) (lf 12953460911)) (node (lf 1513254010118275088) (lf 1130494775062216712) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1007731) (lf 747675609374965774) (lf 1007731) (lf 1007731))) (node (node (lf 14295408773) (lf 112161125400648) (lf 14295408773) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 8264961094718503436332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 1130538756467507222) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178789) (lf 7231952421693516349462) (lf 3178789) (lf 3178789))) (node (node (lf 1581215) (lf 6420178585559972954128) (lf 1581215) (lf 1581215)) (node (lf 8523358271) (lf 1135002772065714222) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 114359611883600) (lf 1843423) (lf 1843423)) (node (lf 3539285) (lf 1062940778773020710) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 9076689893756261417008) (lf 1106053)) (node (lf 29140078338053) (lf 6715425569931664982032) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559225) (lf 9298113875234985246772) (lf 12953559225) (lf 12953559225)) (node (lf 876579) (lf 6789041405042750504968) (lf 876579) (lf 876579))) (node (node (lf 1188989884648439812) (lf 774708756574732316) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 130303739076749) (lf 7822203199355556839452) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 123153356161096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577896691) (lf 747674509863337996) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 918841538044854318) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308953267) (lf 819742001653530654) (lf 16308953267) (lf 16308953267)) (node (lf 46734814781461) (lf 792710503452598284) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389599329) (lf 936826793724870670) (lf 8389599329) (lf 8389599329))) (node (node (lf 118208171532435) (lf 1135019264605519939) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 954857687056285740) (lf 499763) (lf 499763)) (node (lf 104576584825608356753915930) (lf 1130517866820010022) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244337) (lf 792723700276658212) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3309943) (lf 7674737348549831868472) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 7527136352371890192400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 100064014434358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927719) (lf 9002803816279254106120) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 85769960579100) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 9298023790048298139676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 1008918475173527628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 138554908754100) (lf 9002839847275296391180) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 114908697043081) (lf 98966986276916) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025301) (lf 954849990474891294) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 792711602964226062) (lf 134704470204565) (lf 134704470204565)) (node (lf 3227913) (lf 7305739396888977145876) (lf 3227913) (lf 3227913))) (node (node (lf 1302683) (lf 123153356161059) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 8264961095818015064110) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 1062946279485440048) (lf 6510321741) (lf 6510321741)) (node (lf 3473723) (lf 936838888352776228) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074183301) (lf 711647910458277904) (lf 8707800059272789360708) (lf 11074183301)) (node (lf 1450121) (lf 918813496874467344) (lf 1450121) (lf 1450121)) (node (lf 117661100425350) (lf 1008911876090298432) (lf 117661100425350) (lf 117661100425350)) (node (lf 13429788191944845590572) (lf 8707800026287440527368) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 6346382602072256233604) (lf 1008895937332641822) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 9298113862040845713436) (lf 35737416622125) (lf 35737416622125)) (node (lf 999913480043151502) (lf 117656200872022) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16577642678) (lf 6789068429939049660430) (lf 16577642678) (lf 16577642678))) (node (node (lf 29139004465171) (lf 1008911880586788928) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 8264925065921484406828) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 891797948303196180) (lf 135804116164759) (lf 135804116164759)) (node (lf 3375389) (lf 8707601875600417259542) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 138549404876924) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 918829989548884014) (lf 12953559197) (lf 12953559197)) (node (lf 16980353229) (lf 138001863344196) (lf 16980353229) (lf 16980353229)) (node (lf 3260743) (lf 9076590809066900946982) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134560903) (lf 954842291477438480) (lf 1062963868517204048) (lf 10134560903)) (node (lf 26941055131661) (lf 1134986279391297552) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 9298122889031309770816) (lf 13758980235) (lf 13758980235)) (node (lf 1648378493627318318) (lf 7231799293808627335180) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9731956871) (lf 918828892922937388) (lf 9731956871) (lf 9731956871)) (node (lf 1450157) (lf 774706005379743774) (lf 1450157) (lf 1450157)) (node (lf 1712333) (lf 882790748243132424) (lf 1712333) (lf 1712333)) (node (lf 2072701) (lf 7305703364793423233038) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 117660831105096) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 864785694508711980) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287332425) (lf 828752501791981604) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309861) (lf 882787996242837526) (lf 3309861) (lf 3309861))) (node (node (lf 1581213) (lf 711647914015047696) (lf 1581213) (lf 1581213)) (node (lf 4228243487) (lf 7527136372163099492404) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 130852286480472) (lf 1843297) (lf 1843297)) (node (lf 3277145) (lf 7231952435987167510576) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 9002947953457562779696) (lf 1597573)) (node (lf 10773348923200854310916) (lf 8264952072126085890064) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 9298167918430513791028) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 7674521149379438624776) (lf 1925283) (lf 1925283))) (node (node (lf 9731907719) (lf 878297595318222876) (lf 9731907719) (lf 9731907719)) (node (lf 8707709976289488486540) (lf 7084360458003596869660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 8456699976) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224480056519836713138) (lf 7305703363693911605260) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389073414974177288) (lf 95668451344430) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638579221) (lf 864777997927317534) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 828747552983023628) (lf 64327135043605) (lf 64327135043605)) (node (lf 3162371) (lf 9076861011850404134926) (lf 3162371) (lf 3162371))) (node (node (lf 1237141) (lf 112163273293900) (lf 1237141) (lf 1237141)) (node (lf 94905178124558540946620442) (lf 1008900882584829996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 1107976778201088038) (lf 1810587) (lf 1810587)) (node (lf 3375413) (lf 7231952429390097743908) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 9002947957855609290808) (lf 2483134469)) (node (lf 100617059360903) (lf 864770301345923088) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747289221) (lf 954863185017077814) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400242012120989734) (lf 828737104132898824) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 42333143965709) (lf 85770363232284) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221903) (lf 85769960620060) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730823) (lf 963886876543598676) (lf 16040730823) (lf 16040730823)) (node (lf 2023543) (lf 882782498684698636) (lf 2023543) (lf 2023543))) (node (node (lf 14026940553) (lf 1008906383028650038) (lf 14026940553) (lf 14026940553)) (node (lf 9002839869819446395028) (lf 9298122870339612098590) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 882790748645785614) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195149) (lf 7674728321559367811092) (lf 3195149) (lf 3195149))) (node (node (lf 10478020865789331144716) (lf 1135030262339436640) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 7822284274044454305838) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 891813891691561016) (lf 8389369941) (lf 8389369941)) (node (lf 3375425) (lf 9076734923155465437220) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 783715955024183312) (lf 1098986069003272260) (lf 1105927)) (node (lf 3154485291) (lf 954842293893496848) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852103) (lf 7822338327135587500096) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726061) (lf 1071931485487562760) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046286980775231620) (lf 1135014319085289502) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369129474381430828) (lf 963856090620674076) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1071978770662473870) (lf 1135030259856408672) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8121147449) (lf 7305586271203111387150) (lf 8121147449) (lf 8121147449))) (node (node (lf 10182981046450943836164) (lf 105564055994432) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407757334) (lf 7527082324569524437036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951430) (lf 1071941933398343700) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3490077) (lf 7674593214670058078230) (lf 3490077) (lf 3490077))) (node (node (lf 10551960982613777367054) (lf 7084252365015470014480) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16980091061) (lf 954858786970566702) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 1107993270875504708) (lf 1826911) (lf 1826911)) (node (lf 3375437) (lf 7305793449980110340134) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208351879) (lf 1008913528579162128) (lf 9076861048134287851600) (lf 11208351879)) (node (lf 33538393350181) (lf 6420241642551826022428) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 1008911878103760960) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 8707538819708075819020) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671480967) (lf 1008900880973979692) (lf 10671480967) (lf 10671480967)) (node (lf 1450129) (lf 783713201413275678) (lf 1450129) (lf 1450129)) (node (lf 14027432081) (lf 936833943771676680) (lf 14027432081) (lf 14027432081)) (node (lf 1139548161054703804) (lf 8781442890692871716878) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10256632915856606773254) (lf 13087211592) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1405189058262908980) (lf 963864884029227052) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 12691900407449987498068) (lf 936838887815544859) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3227943) (lf 9076734915458884042774) (lf 3227943) (lf 3227943))) (node (node (lf 1843345) (lf 7084324422609508073488) (lf 1843345) (lf 1843345)) (node (lf 12953575599) (lf 9298023803242437673012) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 1108015261108060268) (lf 15101321425) (lf 15101321425)) (node (lf 3473755) (lf 8707691961886615994416) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 7674728336952530599984) (lf 90117)) (node (lf 319523) (lf 774698308798349328) (lf 319523) (lf 319523)) (node (lf 864796144030826654) (lf 7896125296833490157620) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 942181) (lf 6789032397843495747592) (lf 942181) (lf 942181))) (node (node (lf 7305658333200028598407) (lf 1134996725959720976) (lf 9076870070726705397868) (lf 7305658333200028598407)) (node (lf 90671650296583557193433100) (lf 8264916049926136627228) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928820162573) (lf 1008918473160097864) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941681) (lf 738667310608580620) (lf 1941681) (lf 1941681))) (node (node (lf 9346855575561) (lf 1135014320024813612) (lf 9346855575561) (lf 9346855575561)) (node (lf 3691405331) (lf 7822230222052832739358) (lf 3691405331) (lf 3691405331)) (node (lf 14430150867) (lf 1071941932593037320) (lf 14430150867) (lf 14430150867)) (node (lf 115457101795695841518534718) (lf 8707691943194918322190) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14429642899) (lf 954875276826345539) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 7822338316140471222316) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 1071946881670430756) (lf 761931) (lf 761931)) (node (lf 3391789) (lf 7674593222366639472676) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3342703) (lf 1107982273275953200) (lf 1204363)) (node (lf 99517413499013) (lf 819734301850910736) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 7822284278442500816950) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 7674593206973476683784) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 89620667236380) (lf 1138699) (lf 1138699)) (node (lf 61026184060967) (lf 7084369465202851627036) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 9298113888429124780108) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727329169461) (lf 9076590794773249785868) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 97316511015053) (lf 864790095440904244) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325255864357) (lf 86869472247838) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 76974069055500) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3326211) (lf 7231916391796985692180) (lf 3326211) (lf 3326211))) (node (node (lf 1515669) (lf 116561319755860) (lf 1515669) (lf 1515669)) (node (lf 2056381) (lf 1135001672554086444) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 1130504673351368752) (lf 1728715) (lf 1728715)) (node (lf 3424567) (lf 7305793448880598712356) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9076861034940148318264) (lf 9463472261)) (node (lf 1450151) (lf 963849490866438160) (lf 1450151) (lf 1450151)) (node (lf 954875284410613892) (lf 1008906380545622070) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906726059) (lf 882780299661443080) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787531) (lf 819744752982736926) (lf 112709673787531) (lf 112709673787531)) (node (lf 7010555477762724118670) (lf 8265060165114212745244) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13624729743) (lf 1135023662652391508) (lf 13624729743) (lf 13624729743)) (node (lf 69826975162423) (lf 936825694213242892) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 3422740499) (lf 918839888039215168) (lf 3422740499) (lf 3422740499)) (node (lf 31339772796951) (lf 1134993975838441502) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106488855) (lf 1071941932995690510) (lf 48934106488855) (lf 48934106488855)) (node (lf 3408145) (lf 936830092259754004) (lf 3408145) (lf 3408145))) (node (node (lf 10537312397) (lf 123158389571680) (lf 10537312397) (lf 10537312397)) (node (lf 4094074909) (lf 963865983540854830) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 1071957876786708536) (lf 15101305045) (lf 15101305045)) (node (lf 3195205) (lf 9076861023945032040484) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543626759) (lf 79169669324816) (lf 8707800060372300988486) (lf 1543626759)) (node (lf 15772000427) (lf 9298122862643030704144) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 7896161332227578953792) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906480301) (lf 7674485122781442850828) (lf 15906480301) (lf 15906480301))) (node (node (lf 25839664226311) (lf 810742501865848876) (lf 25839664226311) (lf 25839664226311)) (node (lf 11879702701) (lf 85770363666460) (lf 11879702701) (lf 11879702701)) (node (lf 53331750363153) (lf 698140414741495816) (lf 53331750363153) (lf 53331750363153)) (node (lf 8120901689) (lf 6789149494732342476814) (lf 8120901689) (lf 8120901689))) (node (node (lf 12147990677) (lf 105564056043584) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651925142) (lf 7527091331768779194412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 882790749182656534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3473695) (lf 792716003695263766) (lf 3473695) (lf 3473695))) (node (node (lf 1302685) (lf 9297861653864642740240) (lf 1302685) (lf 1302685)) (node (lf 4362592311) (lf 1008901982499110958) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 1062958374113345606) (lf 6376054815) (lf 6376054815)) (node (lf 3391829) (lf 936839987864404006) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286727) (lf 3342691) (lf 891809489148756016) (lf 286727)) (node (lf 1400995) (lf 8264925050528321617936) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 918833288486420532) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843843) (lf 9002641686692668473352) (lf 843843) (lf 843843))) (node (node (lf 1188959098322862084) (lf 107212048416784) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90673421238059478307602444) (lf 7084333436405832597532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827885064449117683724) (lf 116556688949320) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1990771) (lf 6789149493632830849036) (lf 1990771) (lf 1990771))) (node (node (lf 44531361898505) (lf 810743601377476654) (lf 44531361898505) (lf 44531361898505)) (node (lf 12148170899) (lf 810734802801426462) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 698140415009931276) (lf 14430134419) (lf 14430134419)) (node (lf 8523817057) (lf 8781532962685419290638) (lf 8523817057) (lf 8523817057))) (node (node (lf 12282159239) (lf 1008918479804039244) (lf 12282159239) (lf 12282159239)) (node (lf 12953526453) (lf 918828890439909420) (lf 12953526453) (lf 12953526453)) (node (lf 1007711) (lf 891803996086911014) (lf 1007711) (lf 1007711)) (node (lf 3457327) (lf 7231916400593078714404) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3162487) (lf 882806687940509752) (lf 7158066364012550996100)) (node (lf 10847144912193109418018) (lf 819734305072136208) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 42336097181701) (lf 864791192469504054) (lf 42336097181701) (lf 42336097181701)) (node (lf 6778560549) (lf 7305703361494888349704) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 1008895937198424092) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 7822284264148849655836) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 963882478899740748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 134706483601589) (lf 828739303156154380) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14026940559) (lf 1008913530995081268) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 918821193858514974) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206597) (lf 698140415144149006) (lf 134705007206597) (lf 134705007206597)) (node (lf 3514795) (lf 8707655917696434176020) (lf 3514795) (lf 3514795))) (node (node (lf 237595) (lf 1008923975214694486) (lf 237595) (lf 237595)) (node (lf 2056383) (lf 810743598894448686) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 936845489918836784) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309881) (lf 891802892078989348) (lf 3309881) (lf 3309881)))) (node (node (node (lf 10000375941) (lf 734172510832263184) (lf 8781541999571487998020) (lf 10000375941)) (node (lf 1515685) (lf 79173293506576) (lf 1515685) (lf 1515685)) (node (lf 98531217821732469624815622) (lf 918839882200711232) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930162339885) (lf 891787498916200456) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 112711552868493) (lf 107212987498526) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715618958) (lf 7896161312436369653788) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040648847) (lf 9298167937122211463254) (lf 16040648847) (lf 16040648847)) (node (lf 16577872086) (lf 1107962482066653196) (lf 16577872086) (lf 16577872086))) (node (node (lf 14161207443) (lf 963875884313002048) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 783720897994670124) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 792718756500865044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162391) (lf 7305649325995941199894) (lf 3162391) (lf 3162391))) (node (node (lf 103914386137229) (lf 10939777144) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107741) (lf 95665967923246) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 936856485035114564) (lf 14832804045) (lf 14832804045)) (node (lf 3342661) (lf 7674638259462424887334) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 918813493921603600) (lf 1071965570348023878) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 1008885489824694288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7181279307) (lf 954868682575216704) (lf 7181279307) (lf 7181279307)) (node (lf 69826438324271) (lf 8707529812508821061644) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81604190059559036492267526) (lf 94568939323436) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879702673) (lf 774706002158518302) (lf 11879702673) (lf 11879702673)) (node (lf 1513262256791027728) (lf 792718755695558664) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2072827) (lf 8781397854696597929998) (lf 2072827) (lf 2072827))) (node (node (lf 14295670933) (lf 112155286896707) (lf 14295670933) (lf 14295670933)) (node (lf 1515577) (lf 7527136367765052981292) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 747687708499165220) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195173) (lf 7674674279463350894614) (lf 3195173) (lf 3195173))) (node (node (lf 1843359) (lf 7084261372214724771856) (lf 1843359) (lf 1843359)) (node (lf 4228309039) (lf 7527091336166825705524) (lf 4228309039) (lf 4228309039)) (node (lf 1827031) (lf 1062963871671484496) (lf 1827031) (lf 1827031)) (node (lf 3359063) (lf 1071947978161979430) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 936845485422542896) (lf 1138821)) (node (lf 55528894341157) (lf 7084360451406527102992) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559217) (lf 963869284357554228) (lf 12953559217) (lf 12953559217)) (node (lf 106994141370981130044981282) (lf 7674485120582419595272) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1188989885118226438) (lf 878296495806578716) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 6936768500368374268044) (lf 8264925057125391384604) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082885) (lf 1135030259721961544) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443662547) (lf 8707610877302113878028) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398541) (lf 1008901984982138926) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929043885775664726162) (lf 819742002056183838) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 792718755963994124) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389599297) (lf 9002947934765865107470) (lf 8389599297) (lf 8389599297))) (node (node (lf 118209782145171) (lf 1135019269370642508) (lf 118209782145171) (lf 118209782145171)) (node (lf 499755) (lf 954857687458938924) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 91269867700262) (lf 1827037) (lf 1827037)) (node (lf 3309873) (lf 8707655926492527198244) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3342711) (lf 891813887195267128) (lf 2483101701)) (node (lf 12282355879) (lf 7822284257551779889168) (lf 12282355879) (lf 12282355879)) (node (lf 97926681079912863791333380) (lf 7896125297933001785398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 7231952413996934955016) (lf 7986798663) (lf 7986798663))) (node (node (lf 15944059559947) (lf 107212853674012) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318524510351) (lf 864776898818342940) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898083468) (lf 1135019264605880396) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 134706416484532) (lf 9076626823570268815372) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 11879456909) (lf 98964502765620) (lf 11879456909) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 9298113863140357341214) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364932) (lf 792718756098211854) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260681) (lf 7674674278363839266836) (lf 3260681) (lf 3260681))) (node (node (lf 1269907) (lf 123156242038880) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 819750797746552878) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 1071953478740197424) (lf 8389402717) (lf 8389402717)) (node (lf 3506491) (lf 8707800041680603316260) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 774708755769425936) (lf 9002947964452679057476) (lf 13221666949)) (node (lf 1515657) (lf 9298077826646756917264) (lf 1515657) (lf 1515657)) (node (lf 44535120453701) (lf 105561169920064) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429720636300764741676) (lf 9002947931467330224136) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7526974222789667537028) (lf 1008893184392585246) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941189365777) (lf 954848891365916700) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071971074081079438) (lf 1135024762298269782) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 135805928128694) (lf 9076464695083194810382) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 46731190509587) (lf 1008911876090257472) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 783720901215895596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068487) (lf 936833944576983060) (lf 135804653068487) (lf 135804653068487)) (node (lf 3391773) (lf 9076536757075279380502) (lf 3391773) (lf 3391773))) (node (node (lf 10551816850382935736334) (lf 138546921832515) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980123837) (lf 918829989951537198) (lf 16980123837) (lf 16980123837)) (node (lf 14832738461) (lf 1062957274601717828) (lf 14832738461) (lf 14832738461)) (node (lf 3293511) (lf 7231952430489609371686) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208302727) (lf 963859940119330832) (lf 1071971067906162768) (lf 11208302727)) (node (lf 59926672416811) (lf 8264852999531353325596) (lf 59926672416811) (lf 59926672416811)) (node (lf 1925323) (lf 963875881829974080) (lf 1925323) (lf 1925323)) (node (lf 1958123) (lf 7305586270103599759372) (lf 1958123) (lf 1958123))) (node (node (lf 11745239183) (lf 918841537910636588) (lf 11745239183) (lf 11745239183)) (node (lf 12953460909) (lf 9297933719155262193694) (lf 12953460909) (lf 12953460909)) (node (lf 14027432081) (lf 1130511267736879112) (lf 14027432081) (lf 14027432081)) (node (lf 8389566573) (lf 7674638246268285353998) (lf 8389566573) (lf 8389566573))) (node (node (lf 30238650327059) (lf 123156241842248) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524816023605) (lf 864785694911365164) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769429) (lf 882795697320525860) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326245) (lf 7674737329858134196246) (lf 3326245) (lf 3326245))) (node (node (lf 1843357) (lf 711647914417700880) (lf 1843357) (lf 1843357)) (node (lf 8523341871) (lf 7822284277342989189172) (lf 8523341871) (lf 8523341871)) (node (lf 6510338137) (lf 1071986464089030764) (lf 6510338137) (lf 6510338137)) (node (lf 3342681) (lf 7305739412282139934768) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 9076734929752535203888) (lf 1138823)) (node (lf 10773348927598900822020) (lf 810727105817378832) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 614467) (lf 1008905281033994292) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 7674584199774221926408) (lf 1990851) (lf 1990851))) (node (node (lf 1122439) (lf 810737553593761820) (lf 1122439) (lf 1122439)) (node (lf 8707709974640019669132) (lf 8264952078723155656732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 138546921832520) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007157) (lf 7674638245168773726220) (lf 2007157) (lf 2007157))) (node (node (lf 10035389090457605750796) (lf 107214061633582) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 29140480991253) (lf 9298023791147809767454) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 882790748511567884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3187075) (lf 7674584206371291693076) (lf 3187075) (lf 3187075))) (node (node (lf 10134659209) (lf 1008922875703066708) (lf 10134659209) (lf 10134659209)) (node (lf 1564861) (lf 9298167914032467279916) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 1130538757541249062) (lf 1827027) (lf 1827027)) (node (lf 3391797) (lf 7305739405685070168100) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 9076734934150581715000) (lf 4630618117)) (node (lf 819750800901554310) (lf 9298023783451228373008) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 116561924366530) (lf 8265105215404137693238) (lf 116561924366530) (lf 116561924366530)) (node (lf 7449976939) (lf 8781478916191355863048) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217707533) (lf 107212853723164) (lf 42334217707533) (lf 42334217707533)) (node (lf 96218744414351) (lf 1134992876326420508) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027382927) (lf 963886876946251860) (lf 14027382927) (lf 14027382927)) (node (lf 69827109511255) (lf 7674737324360576057356) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14027202705) (lf 100066497855542) (lf 14027202705) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 963857190132301854) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 891797947900542990) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 882786896731209748) (lf 3244301) (lf 3244301))) (node (node (lf 10478164980977407000588) (lf 1135030259721961539) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 8265006131814288850990) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 1130512370469748792) (lf 6241820701) (lf 6241820701)) (node (lf 3408193) (lf 1062939679261392932) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006706695) (lf 810737552788455440) (lf 1107993268392230980) (lf 1006706695)) (node (lf 3020251147) (lf 9298113855443775946768) (lf 3020251147) (lf 3020251147)) (node (lf 44535120453641) (lf 8265060184905422045248) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127639725) (lf 1098953083654438920) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7527046286980976582788) (lf 89620801896478) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1369121227842879504) (lf 1008892086491807772) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1712209) (lf 138546921832568) (lf 1712209) (lf 1712209)) (node (lf 66528440164409) (lf 7674521152677973508110) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10182981059645083369476) (lf 105561169879104) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802505322663) (lf 8264952087519248678956) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917328870719638) (lf 1098963531162615828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3522845) (lf 6789194535126662774806) (lf 3522845) (lf 3522845))) (node (node (lf 10671546511) (lf 702640711539064848) (lf 10671546511) (lf 10671546511)) (node (lf 12684992669) (lf 963865985822670894) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 1130538759554515012) (lf 6510338135) (lf 6510338135)) (node (lf 3391821) (lf 7674728331454972461094) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355835527) (lf 79172890550288) (lf 1071986461069115480) (lf 13355835527)) (node (lf 26941055082509) (lf 7084324429206577840156) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 1135012667536113728) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958125) (lf 6493992581253686394892) (lf 1958125) (lf 1958125))) (node (node (lf 11745222791) (lf 94568939716652) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 8264925058224903012382) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 85221278679048) (lf 15101206673) (lf 15101206673)) (node (lf 1139548161054572732) (lf 9076590795872761413646) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10256777031044682629126) (lf 138549404860488) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1405189058732695606) (lf 1008900880974020652) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 12691900403601495457864) (lf 936838892849070116) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3260711) (lf 1098960780235833366) (lf 3260711) (lf 3260711))) (node (node (lf 1843393) (lf 774698305577123856) (lf 1843393) (lf 1843393)) (node (lf 12953575583) (lf 864790092957876276) (lf 12953575583) (lf 12953575583)) (node (lf 15101305041) (lf 1108015258960576620) (lf 15101305041) (lf 15101305041)) (node (lf 3539291) (lf 8781478938181588418608) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 882802289893998640) (lf 155653)) (node (lf 417827) (lf 774698309201002512) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 8265060178308352278580) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 7305541231908302716936) (lf 827459) (lf 827459))) (node (node (lf 1122313) (lf 1134986279256612880) (lf 9076897092324469669996) (lf 1122313)) (node (lf 90673421184014633310388236) (lf 774704905868115996) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928551661581) (lf 112158239719496) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906513073) (lf 8707601870102859120652) (lf 15906513073) (lf 15906513073))) (node (node (lf 26939175854093) (lf 94568939765804) (lf 26939175854093) (lf 26939175854093)) (node (lf 7717969971) (lf 8264952079822667284510) (lf 7717969971) (lf 7717969971)) (node (lf 16309199059) (lf 1130538755527983112) (lf 16309199059) (lf 16309199059)) (node (lf 8523849849) (lf 9002839848374808018958) (lf 8523849849) (lf 8523849849))) (node (node (lf 10671546503) (lf 963882476215304259) (lf 10671546503) (lf 10671546503)) (node (lf 12953526455) (lf 8265060173910305767468) (lf 12953526455) (lf 12953526455)) (node (lf 1007709) (lf 792724804284579878) (lf 1007709) (lf 1007709)) (node (lf 3457325) (lf 747687704002871332) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3482023) (lf 9076861030542101807152) (lf 1335435)) (node (lf 810742502000967812) (lf 7822239221555506102288) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1728707) (lf 8265006136212335362102) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 747672310840082440) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 918823944650850332) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994319) (lf 7896026204447548293148) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793800333) (lf 954875279644983372) (lf 121509793800333) (lf 121509793800333)) (node (lf 112434676557187077582389300) (lf 7231952416195958210572) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 114908697059469) (lf 98966985834548) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864341) (lf 86869874901022) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400518164) (lf 1062934733606715404) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3350935) (lf 7305703368091958116372) (lf 3350935) (lf 3350935))) (node (node (lf 1515657) (lf 1135023662652096579) (lf 1515657) (lf 1515657)) (node (lf 1564851) (lf 7822230230848925761582) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 882802294390292528) (lf 2056403) (lf 2056403)) (node (lf 3178809) (lf 7674728330355460833316) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 7674737355146901635140) (lf 10000343173)) (node (lf 1515687) (lf 1008885487811231760) (lf 1515687) (lf 1515687)) (node (lf 1630279) (lf 1135007169977974838) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 8707745983091911983112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049483) (lf 864780749256523806) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715651750) (lf 918820093944234012) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040681615) (lf 116556689244244) (lf 16040681615) (lf 16040681615)) (node (lf 69826975031351) (lf 8707800028486463782924) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10134659219) (lf 918839882200670272) (lf 10134659219) (lf 10134659219)) (node (lf 65425170178103) (lf 86869875294238) (lf 65425170178103) (lf 65425170178103)) (node (lf 65426915254295) (lf 1130534357884059662) (lf 65426915254295) (lf 65426915254295)) (node (lf 3457297) (lf 9002947938064399990804) (lf 3457297) (lf 3457297))) (node (node (lf 12684861581) (lf 138549404860536) (lf 12684861581) (lf 12684861581)) (node (lf 8389107765) (lf 1008901980485648430) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 1130538758749208632) (lf 15101305037) (lf 15101305037)) (node (lf 3227973) (lf 6789194543922755797030) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617368583) (lf 79169669586960) (lf 9002947965552190685254) (lf 2617368583)) (node (lf 11745452171) (lf 963849493550907408) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 8265096213702441074752) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127393965) (lf 6493920523659648335884) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 25840603766799) (lf 810742495423397932) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953460911) (lf 1134992876461064220) (lf 12953460911) (lf 12953460911)) (node (lf 1513262256791060552) (lf 738675560167014408) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1024123) (lf 7231871352502177021966) (lf 1024123) (lf 1024123))) (node (node (lf 14295474325) (lf 105561572532288) (lf 14295474325) (lf 14295474325)) (node (lf 9076626847213796245654) (lf 7822239236948668891180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 936833944711200790) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490079) (lf 8707655918795945803798) (lf 3490079) (lf 3490079))) (node (node (lf 12953313437) (lf 702640715162943504) (lf 12953313437) (lf 12953313437)) (node (lf 4362592303) (lf 1135002771931463726) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 1071965573368102982) (lf 8523603999) (lf 8523603999)) (node (lf 3424597) (lf 9002947947960004640806) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548871) (lf 3539303) (lf 8707755012281399296048) (lf 548871)) (node (lf 1466531) (lf 783705508053106704) (lf 1466531) (lf 1466531)) (node (lf 12953575609) (lf 8265096207105371308084) (lf 12953575609) (lf 12953575609)) (node (lf 843811) (lf 6124958618387998687240) (lf 843811) (lf 843811))) (node (node (lf 9740205138888510980100) (lf 734173611149213724) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125901) (lf 783712101901647900) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 1008923970718318664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986913395) (lf 7231871351402665394188) (lf 7986913395) (lf 7986913395))) (node (node (lf 44533509398543) (lf 864786796906020910) (lf 44533509398543) (lf 44533509398543)) (node (lf 16308936883) (lf 7896026205547059920926) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 738675560435449868) (lf 16309182611) (lf 16309182611)) (node (lf 8523817025) (lf 9076680867865308987406) (lf 8523817025) (lf 8523817025))) (node (node (lf 14429642887) (lf 112161125761100) (lf 14429642887) (lf 14429642887)) (node (lf 1515701) (lf 7896161321232462676012) (lf 1515701) (lf 1515701)) (node (lf 680011) (lf 1130512369261789222) (lf 680011) (lf 680011)) (node (lf 3178801) (lf 7305703376888051138596) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3252619) (lf 8707746009480191049784) (lf 1089541)) (node (lf 10847144907794593103878) (lf 9297978747454954586128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042086981) (lf 1008906378532159542) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986864231) (lf 7674638242969750470664) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 1008892084880957468) (lf 11476787339) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 8265006121918684200988) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707800064226900869260) (lf 1008918474770874444) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104664330421) (lf 8707691942095406694412) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9731940489) (lf 98966986227764) (lf 9731940489) (lf 9731940489)) (node (lf 93091568025198314593337364) (lf 7896161313535881281566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 738675560569667598) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 9002803822876323872788) (lf 3178761) (lf 3178761))) (node (node (lf 253979) (lf 1008923977362178134) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 819750794525327406) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 1130517867491098672) (lf 1810525) (lf 1810525)) (node (lf 3359035) (lf 8707755005684329529380) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 702640711203520528) (lf 9002902928456405270596) (lf 11074117765)) (node (lf 1351817) (lf 7822338300747308433424) (lf 1351817) (lf 1351817)) (node (lf 12027736550504384708614) (lf 954868679756546112) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68726792233005) (lf 8707754990291166740488) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293049477) (lf 918821190502998046) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 8265096193911231774748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845455) (lf 1008923972731666518) (lf 16040845455) (lf 16040845455)) (node (lf 16577872054) (lf 9076861010750892507148) (lf 16577872054) (lf 16577872054))) (node (node (lf 7748434236364146507923) (lf 963875879145463872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 7527055302971760164908) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 828747553519894548) (lf 135804116164807) (lf 135804116164807)) (node (lf 3211543) (lf 7674584207470803320854) (lf 3211543) (lf 3211543))) (node (node (lf 121506572181645) (lf 8456699971) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559221) (lf 7822338317239982850094) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 107762542116932) (lf 16980353237) (lf 16980353237)) (node (lf 3162439) (lf 792724799788285990) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 918841536031588368) (lf 1098987168514900038) (lf 4765048839)) (node (lf 1417261) (lf 1134986279257047056) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 8265105220901695832128) (lf 5167996939) (lf 5167996939)) (node (lf 69826438291503) (lf 6493929530858903093260) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961448974183116652550) (lf 94562832375852) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12953460909) (lf 7527046288075924013086) (lf 12953460909) (lf 12953460909)) (node (lf 12396644407632368042000) (lf 828747552714588168) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056435) (lf 9076545759876487626766) (lf 2056435) (lf 2056435))) (node (node (lf 99516339626117) (lf 112163272884296) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 7822284272944942678060) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769431) (lf 792723704772952100) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227941) (lf 7305793441184017317910) (lf 3227941) (lf 3227941))) (node (node (lf 12953313425) (lf 711647910793822224) (lf 12953313425) (lf 12953313425)) (node (lf 4228309023) (lf 8264961099116549947444) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 1071971070926241872) (lf 14967038111) (lf 14967038111)) (node (lf 3424599) (lf 1098969576328855590) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 8707800048277673082928) (lf 1204357)) (node (lf 10773132750418740527108) (lf 810727102596153360) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 869299194305118384) (lf 963869284760207412) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990891) (lf 9002650693891923230728) (lf 1990891) (lf 1990891))) (node (node (lf 1188989885118226436) (lf 783715955829489692) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 8707709976289488486564) (lf 783712105122873372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 123153758814280) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662515) (lf 6789194529629104635916) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398537) (lf 1008901980485607470) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482805) (lf 864777994706092062) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 792710508485935116) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389402689) (lf 1098956382189322254) (lf 8389402689) (lf 8389402689))) (node (node (lf 118209782210711) (lf 112161125810252) (lf 118209782210711) (lf 118209782210711)) (node (lf 516147) (lf 8265105209906579554348) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 1062940781927301158) (lf 1810643) (lf 1810643)) (node (lf 3162419) (lf 8781442902787499622436) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 936849883469054008) (lf 4630585349)) (node (lf 11745419399) (lf 7896071233846752313360) (lf 11745419399) (lf 11745419399)) (node (lf 97926681115941660810297348) (lf 918834387595395126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 7305739390291907379208) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143932939) (lf 1135014318951071772) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524477583) (lf 954848888547246108) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415751) (lf 112158642733132) (lf 14027415751) (lf 14027415751)) (node (lf 1135041812513849524) (lf 7305793435686459179020) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14026940557) (lf 864791194952532022) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 954849990877544478) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 990909030104334484) (lf 792711607997562894) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3293449) (lf 828743701202665492) (lf 3293449) (lf 3293449))) (node (node (lf 1269899) (lf 123153356161091) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 819750798149206062) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321693) (lf 882806692436803640) (lf 6510321693) (lf 6510321693)) (node (lf 3522875) (lf 8781587017975575740452) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 774698305241579536) (lf 1062957271447437380) (lf 13221798021)) (node (lf 828759099600830600) (lf 918813497277120528) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166964805) (lf 1135012667535720512) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980484331) (lf 9076734907762302648328) (lf 16980484331) (lf 16980484331))) (node (node (lf 7527046280383705464964) (lf 89620801847326) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416622097) (lf 963856090218020892) (lf 35737416622097) (lf 35737416622097)) (node (lf 1071978771065159822) (lf 1135030259722158176) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 66528440393785) (lf 6124994650483552600078) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46732801187861) (lf 1008913531800387648) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 783720901618548780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 85222083985428) (lf 122609976533143) (lf 122609976533143)) (node (lf 3440925) (lf 6494001593950499291158) (lf 3440925) (lf 3440925))) (node (node (lf 10551960982613777399830) (lf 138551552360572) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 8265096203806836424750) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 1071964473856475204) (lf 16980353181) (lf 16980353181)) (node (lf 3342663) (lf 7674674288259443916838) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355786375) (lf 1008895936393117712) (lf 1098992666073038928) (lf 13355786375)) (node (lf 24741897609229) (lf 711654511084814364) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663115) (lf 1008911877701107776) (lf 1663115) (lf 1663115)) (node (lf 16040943791) (lf 7674521151578461880332) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671480971) (lf 954857684640227372) (lf 10671480971) (lf 10671480971)) (node (lf 11879686289) (lf 774706005782396958) (lf 11879686289) (lf 11879686289)) (node (lf 1843409) (lf 891797947497889800) (lf 1843409) (lf 1843409)) (node (lf 114852565098911132447113276) (lf 792711605648752654) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 47830836371475) (lf 123158389325896) (lf 47830836371475) (lf 47830836371475)) (node (lf 1405158271937331252) (lf 918828887084433452) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 66526426865737) (lf 891802896575283236) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162407) (lf 891795195497594902) (lf 3162407) (lf 3162407))) (node (node (lf 12953297041) (lf 6420241635954756255760) (lf 12953297041) (lf 12953297041)) (node (lf 8523341855) (lf 8265006135112823734324) (lf 8523341855) (lf 8523341855)) (node (lf 6510288977) (lf 1099008061853302892) (lf 6510288977) (lf 6510288977)) (node (lf 3359067) (lf 7674674293757002055728) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3260783) (lf 1062946276331159600) (lf 1204359)) (node (lf 12148121765) (lf 9297969740255699828752) (lf 12148121765) (lf 12148121765)) (node (lf 680003) (lf 1135006070466347060) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 738665111585325064) (lf 1990819) (lf 1990819))) (node (node (lf 9731907717) (lf 819744752848519196) (lf 9731907717) (lf 9731907717)) (node (lf 8707709976289488437388) (lf 810733702887145500) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 7896161338824648720460) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727597867093) (lf 792710506137124876) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035389090457605734408) (lf 1135014320159031342) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64324987412517) (lf 864777998329970718) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 891797947766325260) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3195139) (lf 7674593213570546450452) (lf 3195139) (lf 3195139))) (node (node (lf 1237129) (lf 1008922877850550356) (lf 1237129) (lf 1237129)) (node (lf 1548467) (lf 1008900882987483180) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 828759092217905179) (lf 1827019) (lf 1827019)) (node (lf 3424565) (lf 7674674287159932289060) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 1062950674377670712) (lf 2483200005)) (node (lf 11879637157) (lf 864770301748576272) (lf 11879637157) (lf 11879637157)) (node (lf 954875284410613892) (lf 963870384271835190) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 109412288176133265261412394) (lf 9076626821371245559816) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 42334217805837) (lf 774708756708950046) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105872015) (lf 85770363273244) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966988943) (lf 1008922872817385556) (lf 14966988943) (lf 14966988943)) (node (lf 69827109511223) (lf 891789697939456012) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674638247921714299016) (lf 107214598504502) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9002857885867424645268) (lf 1008893186003435550) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653250196) (lf 936833944174329870) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3162383) (lf 9002893894868871446548) (lf 3162383) (lf 3162383))) (node (node (lf 10478164998020038606868) (lf 1135030264486920288) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 864786794020339758) (lf 4362575901) (lf 4362575901)) (node (lf 8389369933) (lf 936849887965347896) (lf 8389369933) (lf 8389369933)) (node (lf 3473729) (lf 1071946878650351652) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1543577607) (lf 819744752043212816) (lf 9003074065242245660740) (lf 1543577607)) (node (lf 7181017131) (lf 954842294296150032) (lf 7181017131) (lf 7181017131)) (node (lf 48933166964745) (lf 918839885153534016) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307900154029) (lf 9076861008551869251592) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171471) (lf 86869874860062) (lf 1171471) (lf 1171471)) (node (lf 1369129474381430800) (lf 9298167905236374257692) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 53331750395977) (lf 698134917183275016) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121131097) (lf 6493992582353198022670) (lf 8121131097) (lf 8121131097))) (node (node (lf 12147925139) (lf 107215269593152) (lf 12147925139) (lf 12147925139)) (node (lf 135801968320663) (lf 810742498980167724) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 738675561106538518) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3359007) (lf 7231916392896497319958) (lf 3359007) (lf 3359007))) (node (node (lf 12819095695) (lf 7526974222785304559632) (lf 12819095695) (lf 12819095695)) (node (lf 16980091053) (lf 9298122879135705120814) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 936857584546742342) (lf 8523620447) (lf 8523620447)) (node (lf 3457357) (lf 882796792335859750) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208417415) (lf 89619862323216) (lf 1099008059235991640) (lf 11208417415)) (node (lf 59926672416805) (lf 774704902646890524) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132727140421) (lf 105561572966464) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958097) (lf 6789140486433576091660) (lf 1958097) (lf 1958097))) (node (node (lf 11745353871) (lf 94566053601324) (lf 11745353871) (lf 11745353871)) (node (lf 3691421747) (lf 783713204634501150) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 137997836812296) (lf 5839167571) (lf 5839167571)) (node (lf 1139548160517701820) (lf 7231952417295469838350) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10256777044238822162438) (lf 138551552344136) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1405189058732695604) (lf 94566053642284) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 12691900407449987481672) (lf 1130517866685792292) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3309863) (lf 1107967979624792086) (lf 3309863) (lf 3309863))) (node (node (lf 1008911880251736208) (lf 7527046280379342618640) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12819292335) (lf 98964100153396) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095056) (lf 1130538762238869612) (lf 123709958095056) (lf 123709958095056)) (node (lf 3318163) (lf 9002839867066505691184) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 9002893910262034235440) (lf 90119)) (node (lf 1351843) (lf 783705504831881232) (lf 1351843) (lf 1351843)) (node (lf 35738222010417) (lf 918833288083767348) (lf 35738222010417) (lf 35738222010417)) (node (lf 827427) (lf 7674476113383164837896) (lf 827427) (lf 827427))) (node (node (lf 40133315338247) (lf 89619862372368) (lf 40133315338247) (lf 40133315338247)) (node (lf 90673421238059478307651596) (lf 9297933718055750565916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947140) (lf 1135019264605519944) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1712305) (lf 9002749775282748817420) (lf 1712305) (lf 1712305))) (node (node (lf 44531361898509) (lf 94566456254508) (lf 44531361898509) (lf 44531361898509)) (node (lf 92487031301390908245950482) (lf 810734802398773278) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14295916691) (lf 698136016963354636) (lf 14295916691) (lf 14295916691)) (node (lf 8523849825) (lf 9076626824669780443150) (lf 8523849825) (lf 8523849825))) (node (node (lf 12282224791) (lf 1008918477656555596) (lf 12282224791) (lf 12282224791)) (node (lf 1515703) (lf 918828890037256236) (lf 1515703) (lf 1515703)) (node (lf 778323) (lf 882796796832153638) (lf 778323) (lf 778323)) (node (lf 3359023) (lf 8707610890496253411364) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3359091) (lf 7305793459875714990136) (lf 1597579)) (node (lf 1368103) (lf 7896026197850478526480) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 864791192066850870) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 6789194527430081380360) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 918820090991370268) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060943) (lf 8264961085922410414108) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886822541) (lf 963882478497087564) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664576213) (lf 7305739392490930634764) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731956873) (lf 1008905283517022260) (lf 9731956873) (lf 9731956873)) (node (lf 64324987297813) (lf 8265060166213724373022) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 1071941932861472780) (lf 134704470319301) (lf 134704470319301)) (node (lf 3449251) (lf 7674638249566820237332) (lf 3449251) (lf 3449251))) (node (node (lf 101165137297544) (lf 116556688949315) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564843) (lf 8264952088618760306734) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 891809493645049904) (lf 1728667) (lf 1728667)) (node (lf 3211577) (lf 882795692824231972) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 891820484265033796) (lf 11074084997)) (node (lf 1368201) (lf 79172890853392) (lf 1368201) (lf 1368201)) (node (lf 12027664485213765386246) (lf 100064014827574) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941613) (lf 9002893888271801679880) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743109) (lf 864777994370547742) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781442908838841073806) (lf 9298077833243826683932) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040845511) (lf 1135023662786642004) (lf 16040845511) (lf 16040845511)) (node (lf 113038991888536552793096246) (lf 9002947933666353479692) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14161191059) (lf 954868685058244672) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 1134993975972691998) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 738675560972320788) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195157) (lf 1098959680724205588) (lf 3195157) (lf 3195157))) (node (node (lf 14832345229) (lf 138546787582019) (lf 14832345229) (lf 14832345229)) (node (lf 4094009373) (lf 95665565270062) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 891820488761327684) (lf 16980386013) (lf 16980386013)) (node (lf 3260741) (lf 7231916401692590342182) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764852231) (lf 107212047974416) (lf 9076734941847163109446) (lf 4764852231)) (node (lf 15772016811) (lf 1008885489422041104) (lf 15772016811) (lf 15772016811)) (node (lf 99135164195684672269221896) (lf 954868682172563520) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1135037413930401964) (lf 6789068428839538032652) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 25840603750411) (lf 864785697394393132) (lf 25840603750411) (lf 25840603750411)) (node (lf 1450159) (lf 6420241643651337650206) (lf 1450159) (lf 1450159)) (node (lf 12396644407632368042000) (lf 747682759421771784) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1040507) (lf 7674593210272011567118) (lf 1040507) (lf 1040507))) (node (node (lf 12147925125) (lf 107215269642304) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651826838) (lf 7896026213243641315372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 1062934734277804054) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522847) (lf 9076590800270807924758) (lf 3522847) (lf 3522847))) (node (node (lf 1302673) (lf 6346391609265000529936) (lf 1302673) (lf 1302673)) (node (lf 4362592287) (lf 95665968316462) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 1130538759688732742) (lf 15101321431) (lf 15101321431)) (node (lf 3473749) (lf 9076734924254977064998) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 9002902917461288992816) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 783705508455759888) (lf 1351717) (lf 1351717)) (node (lf 12953575601) (lf 954862085102796852) (lf 12953575601) (lf 12953575601)) (node (lf 942187) (lf 6493893499862860808200) (lf 942187) (lf 942187))) (node (node (lf 9740205138888510980100) (lf 711654507528044572) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 7527055294175667142684) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 117655797940296) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 111830139851395719213236274) (lf 7674593209172499939340) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 26939175837705) (lf 107214061240366) (lf 26939175837705) (lf 26939175837705)) (node (lf 12282388627) (lf 8264961087021922041886) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 747682759690207244) (lf 1744981) (lf 1744981)) (node (lf 8523620417) (lf 7674737325460087685134) (lf 8523620417) (lf 8523620417))) (node (node (lf 14429905047) (lf 112158239719491) (lf 14429905047) (lf 14429905047)) (node (lf 1581241) (lf 8265096202707324796972) (lf 1581241) (lf 1581241)) (node (lf 1007699) (lf 936839992360697894) (lf 1007699) (lf 1007699)) (node (lf 3211569) (lf 7674638258362913259556) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3277175) (lf 9002893914660080746552) (lf 872488965)) (node (lf 10847144912192639614982) (lf 819734305474789392) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734412128261) (lf 100063611781174) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927751) (lf 792708307113869320) (lf 7449927751) (lf 7449927751))) (node (node (lf 7453250302387237781643) (lf 89620667629596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 864776898415689756) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132620) (lf 9298167931624653324364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 138554908754132) (lf 8781478918390379118604) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 97316510998665) (lf 98964100112436) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322573477) (lf 8265096195010743402526) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206549) (lf 747682759824424974) (lf 134705007206549) (lf 134705007206549)) (node (lf 3211529) (lf 7231952420594004721684) (lf 3211529) (lf 3211529))) (node (node (lf 1286299) (lf 117660831383638) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 7896026214343152943150) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 96767425839152) (lf 6510321749) (lf 6510321749)) (node (lf 3391803) (lf 9076689887159191650340) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 734173610343907344) (lf 936856480538820676) (lf 13221601413)) (node (lf 1515697) (lf 8265060158517142978576) (lf 1515697) (lf 1515697)) (node (lf 14430036103) (lf 963875879145504832) (lf 14430036103) (lf 14430036103)) (node (lf 13429788191944845590604) (lf 936823495189987336) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 112711552966797) (lf 954849988058832926) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 954848890963263516) (lf 1450033) (lf 1450033)) (node (lf 1071978771065159878) (lf 1135024762164019286) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 135805928128694) (lf 6493920524759159963662) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1220629) (lf 1008911876090232867) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 7822203208151649861676) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 882790749048438804) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277079) (lf 738672808166719510) (lf 3277079) (lf 3277079))) (node (node (lf 8117414155484147122316) (lf 13087260792) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 8265060175009817395246) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 107760394633284) (lf 14832803997) (lf 14832803997)) (node (lf 3211591) (lf 8707655927592038826022) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 954852740864573456) (lf 9076861042636729712710) (lf 9597689991)) (node (lf 26941055131685) (lf 79173293899792) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679563) (lf 963875881427320896) (lf 1679563) (lf 1679563)) (node (lf 1648386740300103782) (lf 6789077436038792790028) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 9731956875) (lf 107213927022636) (lf 9731956875) (lf 9731956875)) (node (lf 11879686289) (lf 8264916051025648255006) (lf 11879686289) (lf 11879686289)) (node (lf 15101206733) (lf 1130504670667014152) (lf 15101206733) (lf 15101206733)) (node (lf 2056427) (lf 6789194530728616263694) (lf 2056427) (lf 2056427))) (node (node (lf 7822230220957683957892) (lf 116559171977288) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279136309) (lf 8265006130714777223212) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882121) (lf 1130500274499485732) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260709) (lf 7674728322658879438870) (lf 3260709) (lf 3260709))) (node (node (lf 1286289) (lf 8264852992934283558928) (lf 1286289) (lf 1286289)) (node (lf 8523341879) (lf 9297978767246163886132) (lf 8523341879) (lf 8523341879)) (node (lf 1826975) (lf 129752774836312) (lf 1826975) (lf 1826975)) (node (lf 3211609) (lf 9076861025044543668262) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 8781587024572645507120) (lf 1335429)) (node (lf 10773348927599370608674) (lf 7822230214356251344912) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 565315) (lf 1008905280631341108) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 9076437670186895654920) (lf 1925315) (lf 1925315))) (node (node (lf 9731907719) (lf 783712101566103580) (lf 9731907719) (lf 9731907719)) (node (lf 8707655931444491223180) (lf 783712105525526556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 138546787582024) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880243) (lf 7231916387398939181068) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035244958226898321416) (lf 1008913530592428078) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 31339638579237) (lf 8265006123018195828766) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610133) (lf 1130500272888872972) (lf 64327403610133) (lf 64327403610133)) (node (lf 8120967233) (lf 1107963581578280974) (lf 8120967233) (lf 8120967233))) (node (node (lf 7896026205551422750854) (lf 112158642372675) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 963864886311043116) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 1071947981182058534) (lf 1810635) (lf 1810635)) (node (lf 3195187) (lf 9002803831672416895012) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 8707800052675719594040) (lf 1409392645)) (node (lf 12282290311) (lf 8265006115321614434320) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115943859833552900) (lf 954863184614424630) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 7674674271766769500168) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 89620667678748) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015240155279) (lf 1008892084880998428) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027415695) (lf 1135019264740130892) (lf 14027415695) (lf 14027415695)) (node (lf 138554908508340) (lf 7674728317161321299980) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 114910844559501) (lf 107214598111286) (lf 114910844559501) (lf 114910844559501)) (node (lf 9002857885867424759956) (lf 963857189729648670) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364884) (lf 828747553117241358) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3326217) (lf 7305793440084505690132) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 123158389522528) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 7527136368864564609070) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 1130511270958104632) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 9002947946860493013028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 878296495001272336) (lf 1071964470836396100) (lf 7231862348606289805445)) (node (lf 1400875) (lf 8265096187314162008080) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 105561572573248) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726093) (lf 1062924286098604040) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980976582794) (lf 86869472206878) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416605713) (lf 9298122869240100470812) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071978771065127054) (lf 123153759010912) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8121147481) (lf 6493929531958414721038) (lf 8121147481) (lf 8121147481))) (node (node (lf 10182836931262867980292) (lf 105561169854499) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104703966975552176150) (lf 7084360466799689891884) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 1062934734143586324) (lf 135804116066455) (lf 135804116066455)) (node (lf 3473693) (lf 7305658333195195957270) (lf 3473693) (lf 3473693))) (node (node (lf 10551960982613777399822) (lf 6420169578360718196752) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 954858786567913518) (lf 12685058205) (lf 12685058205)) (node (lf 9298167940976408625308) (lf 1098986071620747332) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3457353) (lf 828753596807315494) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134610055) (lf 1008885487811190800) (lf 1107999865461997648) (lf 10134610055)) (node (lf 59926403964965) (lf 711654511487467548) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772246155) (lf 9298167925027583557696) (lf 15772246155) (lf 15772246155)) (node (lf 1958063) (lf 675616915825278988) (lf 1958063) (lf 1958063))) (node (node (lf 11745222795) (lf 1008900885470511148) (lf 11745222795) (lf 11745222795)) (node (lf 1581233) (lf 7084333437505344225310) (lf 1581233) (lf 1581233)) (node (lf 1712273) (lf 1130512367248523272) (lf 1712273) (lf 1712273)) (node (lf 1139548161054703836) (lf 8707655914397899292686) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 47832447049751) (lf 10939727944) (lf 47832447049751) (lf 47832447049751)) (node (lf 11511308769138242404404) (lf 954857684640268332) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 66526963769417) (lf 1130512369127571492) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211559) (lf 936831191771381782) (lf 3211559) (lf 3211559))) (node (node (lf 1581201) (lf 6641602564839673528336) (lf 1581201) (lf 1581201)) (node (lf 12953575607) (lf 864790092555223092) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 1108015258624950299) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391835) (lf 828759094365454384) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1071953475720118320) (lf 1335431)) (node (lf 11611185285) (lf 810727106220032016) (lf 11611185285) (lf 11611185285)) (node (lf 1614019) (lf 98964503199796) (lf 1614019) (lf 1614019)) (node (lf 133056612024482) (lf 6789149491433807593480) (lf 133056612024482) (lf 133056612024482))) (node (node (lf 1122437) (lf 864780749122306076) (lf 1122437) (lf 1122437)) (node (lf 1433647) (lf 9297969746852769595420) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 8265096220299510841420) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727597867061) (lf 8707655913298387664908) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 79724190736521) (lf 95668451393582) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538930286613) (lf 963857187447832606) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726248130400632852) (lf 936833944040112140) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3219847) (lf 747678907909849108) (lf 3219847) (lf 3219847))) (node (node (lf 1515671) (lf 116559172272212) (lf 1515671) (lf 1515671)) (node (lf 1548459) (lf 1135001672419835948) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 828759098861748272) (lf 2056415) (lf 2056415)) (node (lf 3359031) (lf 828752497295687716) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 1071957873766629432) (lf 4630683653)) (node (lf 11208532105) (lf 918813493921644560) (lf 11208532105) (lf 11208532105)) (node (lf 112163408068740) (lf 1008906380142968886) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040960235) (lf 7305793433487435923464) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017446539126980612) (lf 783715955963707422) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458746023) (lf 7822338307344378200092) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040730767) (lf 9298167936022699835476) (lf 16040730767) (lf 16040730767)) (node (lf 66528440148023) (lf 8707754992490189996044) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1204243) (lf 100066497904694) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 9298167906335885885470) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 85221681332238) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 7674737328758622568468) (lf 3244303) (lf 3244303))) (node (node (lf 10478164998020038606860) (lf 123156242088032) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 864786794422992942) (lf 8389140541) (lf 8389140541)) (node (lf 6241755165) (lf 101165472350264) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 1098968476817227812) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 864780748316999696) (lf 9076861041537218084932) (lf 2617319431)) (node (lf 11745468587) (lf 8265105194513416765456) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 9298077853035035983936) (lf 48933703852101) (lf 48933703852101)) (node (lf 16980484301) (lf 6493893502061884063756) (lf 16980484301) (lf 16980484301))) (node (node (lf 17043571204107) (lf 783720904101576748) (lf 17043571204107) (lf 17043571204107)) (node (lf 1369129474381414416) (lf 1008892086894460956) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 44535388905489) (lf 698136016694919176) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121131065) (lf 7674584203072756809742) (lf 8121131065) (lf 8121131065))) (node (node (lf 14295408787) (lf 1135012670153392192) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 9297969755648862617644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 747682760361295894) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3408159) (lf 7305703369191469744150) (lf 3408159) (lf 3408159))) (node (node (lf 14966579343) (lf 8264843985735028801552) (lf 14966579343) (lf 14966579343)) (node (lf 16980091037) (lf 1008901982096457774) (lf 16980091037) (lf 16980091037)) (node (lf 6510338079) (lf 108862053744710) (lf 6510338079) (lf 6510338079)) (node (lf 3244369) (lf 7674737338654227218470) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355901063) (lf 79172890812432) (lf 1108015258624950360) (lf 13355901063)) (node (lf 59926672416781) (lf 7527046286976412385308) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162629) (lf 1135012667670364224) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958065) (lf 7305649320498383061004) (lf 1958065) (lf 1958065))) (node (node (lf 6420178585566483398790) (lf 107213927415852) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3557187603) (lf 783713205037154334) (lf 3557187603) (lf 3557187603)) (node (lf 7718215763) (lf 1062934733338279944) (lf 7718215763) (lf 7718215763)) (node (lf 9335178535360133824700) (lf 7674674275065304383502) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10671546515) (lf 8456306755) (lf 10671546515) (lf 10671546515)) (node (lf 12416639157) (lf 1135001672419442732) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 90170356072484) (lf 778333) (lf 778333)) (node (lf 3326247) (lf 9076861016248450646038) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 7822194185559232315408) (lf 1335331) (lf 1335331)) (node (lf 12819292319) (lf 1135006070465953844) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 5239505895649074839560) (lf 843877) (lf 843877)) (node (lf 3375457) (lf 9076626843361478115376) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p29665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36b416082bb096e12f407b82b69b233b64088808700be016c0cf90d91db63b9c7ea8fe30dc6108402c8d9108a13c7618883b49b23076c7f1819f1faa066478e8d911b1e108408080590a7e15542a790f11fb6130c2d58fe5088210ec00985d30b8a43ec07f51018aae43f62108450a1eb0c241b041c98b5607241da50d99db2043c088805f00b63b8425d8fca82af055c05b8214a1af43cc3d34ed984863b6421080592037063c228501787b20f741124ed99db2043c088805b1de61084159808700b2436c160901708a2155c80d87011861104e004800108260de276cc2431db14316315800d00021454190843521b20de2787d08d158a02ec5424edb8d0e3b6621082b3021e021c02d8059097611442ab8ef51df6067c0c78eef0db630ba24dc81f0f510ace19f810f0222017402f806100b60164159849b1db23d7c8628f5689370cfc02e805f00b6016424d8f611eb23b6c86d449b867e017402f805b1daa0174030805b00b2436c17390e685670cfc087811100be018402d80590566126c78790091fbe431615a90da839307242fd81fc89370acc02f806109363f2608786871f913f9e20f820700aa00aa793c5030b55126e19f80590412126c11d4dad841243d224dc2b3021e018402d849b0ee7090c778449b80c20acc08782b51b52369c3b9900105820af415d81db067e021c0808059001200040cc819f1e4a3fcc80584b7097a03dc15b81970292052c1da85ab039217ec24d81fd080a0f4c2eb850f0a561b8c807832506fa104e0ad90f90f4d0ade805819f1fe60664792841f1b52369c10480590a7e060c01580551f1a0c8415b85ab0a12140c30f843b093a191215bc41f093610ec28786e321890ace3b9833f021e0444043810100be016c02c84210566436c15b8fdb1b1e3b9c6c881db01fe130c2648199033e004c0118f1d1faa3f8c0cb853f0aae153c7f385ab0db63f9422042b7867e1a1c86b42b39b5a10843b9833f021e0444080805f00b601647938fdb1f96363c7738d9103b60adc15984c3099243f40cb80150292052c1da85ab082607240fe90ff8b8a170c22150fd80be044402d8dad021e1dcc7938ee70202021c7ed81991e3a067c7ea8fe303b63f2c26484c31b22363c210853f0aae153c7f385ab0db63f9421d85c50ba643ee17481fca193128c21d4fe58a1e14ac86283251fc93c9e02f805b05ce432277cc43f0882172c2d54dad8ee6043c088808700b606640cf8ef91b5a090c7794dad80b2108405882b50576400c7938ff5202636b46d5824108a23e3c26184c90a7e155c2a78321203616ac36d90c50a1e10ec2519015052e0a045be50c58012000486250f990721d1a40dc83710353be6087808705ce3be26a2cd451a8616aa77cc19f00b2108402d84bb1dde3bd422884b90aae3be477d86db0e02326287bc055087d43be3fe87c88ee71dcc19f811100ba017c02c90ef21ee436c7ac50f78222017c03080590332067c87b90db1fbd43de08880870202017c02d805921b63b9c7f18f1d1faa076c07f8023032e14fc2ab90f10db63f9a877c33f0ee643ba76ac4bb1da943be087868721dd43c628a8009000243c287ac059047543160ad90c50af543ce41c876aa1df017c030805b00b2435c86d8fc8a1af436c864c4bb1dc13bde34886ce8ee7044402e805f00c2016c77b90c91db643bc25d82431da91c963928772a1933bdc088805f00c206640cf90c921ae43a61218fdea1af0444043805f00b20024000842104863c747ea8fe30a2a114429f855721e63f9a864c6871ded02be0da80ae9def043c088805d00c2016c874810f0222021c0cc819f1dee017c006800900023f2c7938ff52026145412090c91f1d3bde0cf8199021e021c02f8061001a00240008ef71f923fcc792900b0a2a09047c690c98c560c8486b84349def043c043805b00b2108425d8eef1dea3b3c28a84510a7e155c77d86db219212143408ef6a1e71b6c878c57b21921fbc41c80b90e8e0562863c57b218e10d2877ced9056a3d5a876c81f0fe13b6e76d82b51eb143ae10f802aa1cb12ec87250dd873e0b223aed0dd0eb943a67b090e79ebe12ec76b50e589720b22871c3cf05da43861c78414a1bf03f416450dd908a1ffa0b4c15f02d200aa86dc209047543663e188390f4d1cee416873aa1af056c3e390d5903e1d2240ac82d1029434e34886aea18b43143a350d18dd61bf2867c8390f851fae42287ea8fdb42bc400478390761e0a393c7270fd943068608b1d03e229da860c1e9218143363e487fd0ee1432e1e790b8a193003400084310af6431e3e190c590721fba861c79d106a1d52860c1e3156542fe12f82c4a17b1cac41f50bb841608341da50b984be0a6285bc4710b5542d61cf82c4a1671bac1ee86650dfd1ca63948745023542c63dd90af90761d4a856c21d07aa0a4a3cdc83b0f3542ae21184250b5542a62b484fd0a3d429e27e854aa14b097c1ea83b4a14706ac2e081bca1430e34358509f8ed2201e41b87748e371c6c40386128f1720943c54787908a1e1a84ec1450055426e2818536a13321143ae4765900a1d92421c8451085425e1ce8360a12b0f5414a472b8e561d62849c1ab016e06fc848c11b211f1d4c41d8742a11b42345c380b91405423605b80bd14a1422e0d685df07ce0752844c645076616aa843c473099d) (ReplayFast.packedGroup 6 0x455e8ae8fb90832455a8b6c68322d9422e31b910282971b3c1ae8f4c827f3ecc0a58fb121163e0c02f813f1f3a024c8c4d18b0e6a1ff43be87370f6e1fcc39788390f86462419f805f04061084228824f1f1e464c7dc8635045a30be61782a31f69464e29f842106623e942bd850f08821b3402986911e36145c7db518b8e6a1ff43be9189067e017c101918b1f7218d48c8c22d231f30bc7da824f231b0a8c7c7518b8d9a1a4436e8fb68663105c198518980be080c39a87fd0efa45d611782290c6230bc7da4331806a10d48a08515221a3edc1988f1a985f132c76f82a10cfe3e3a09fd1751f621b8c09f8f4d185e0d248c3d1011f7104fe7d8805f01261cbc41c87c30e6a1ff4371872d106e1d2c3d587370f6e1fcc1a3813ea30b0d1c8c1d0fd2303155c7a6508ba11645fe1228f9ca2e3068c78d508b9f6645c4845517b8a26145c7d28dad1e35422e8bd8f4d22ea090c7c790db010a35e4203c42108a2291c0c480f3164604f405881f703f207bc6298c911572101c84585b5037e45f6857875ea2f745d41218f8f21b60a7c02e809322f31cd43fe879322cd45d68b8917520363d327b0cf610f85406e210901aa2ef072c0b75175867e0174049872f0e6e1cd439688390f6e1ff441b87c30fe61eac3a5813f86f20c5402e8fb106d602148b98fa5082e00d421a8433221a143c28a84851f723c6c7408545009605f409f81c302dd45ce0b8842108a2291c29f81a70af605f40f780530a1e04fc0b7510d806a10d48a0850f221a3eda8b8c6e31f6145be1018637045d45b62048f8ea2d720042fb516984860a7c7c7916788120b72862c203068e4314049414b9f62052c3718f9d22c645961228f82a2c745647d45161854208b28abc35d22ae3d328afc419040618dc117844b067e14fc367515b8fa64534116414b9f523ecc0a58f8322b30184049913d8e6e1edc3ea90e882973ea40308fb101261cdc3db87d522ba3ee439a87fd0f2608240a58edf22b23d341ae823b04860a7c7c78a4702420b6c13f8e8082973ea40308fb101261cdc3db87d522ba3ee43f9872f10721f0c20c808501ba456c7a68243148e04f40a58fa5006a10d428a913c82970d74104841f009e110421f850f0b96030c2bd802b0a7e05140a58ef70a6d457620c86330a82112a8adcfa900c23ec404987370f6e1f548acc41922af150c223515580a6069a89fd13f0121454e3e688370e5a02428a8c7b70fa9453e0a08f1aa29b1ff43be514b8b3a12a28a4c4a701a9451e018913c8c2318443049145854608b28a1c6150d5d450620b86270a2610d289fc7370f6e1f54224513d83323c6a89dc419088d3b567c7810102123b7c88482c10576445c2538497052a133c1e785e903f9158620c87d1088d15560c78d7d1af6153c2aa8560986f108476a4561986e108421d8c2f08de15c42d585c5187d157e2af859b0ac144e6281855ca26f068478d5135883e1102899c1c3221144c6019802f1d0105ee20c844b02f60cf43e8512f8c66151c225512d81220d9e3fe873486cb0d941d28366a257018c052800ea2531de4416873ea24f080c892c22d2247403c0485121840605041a3822f02fa1dec19ec81f0e9d0ce619e839d06712d5e8908bf907922d5a890c3bf07720eec5af511f88de134241ec83d0f0b20943c2511d8d3e1a84634511b84b20ac288cc5290b55445e05380d0a22b1a44358511387fa0d7a10cc20100720a0410c5111814e03fa887c0a701a9443634886b289170fe424550ff883e43fa3dac3990f7e1ed23d1c8350f45442e14a829d04c2034a884c0a701a5441e0da81af01a5441610582610055440e0308f56a1f70d2411750f1803e187a874c6370893106422450e780a614da414c81f1051436618483b4a18f082430f50c5845e403e403872c9fcb0e842d54fd58bd2134250bcfd5143a1a7450b4fd58d3e1a8452d4fc9811e1dae3b58f6190721cba3c8c82d0f213d6641b878c9eaf1064224808f1db71f3441b872c8fcb20d43f24ed5809211026d6c053088136a60078769106e1c626c8c41708651dce41b87cc8e4f16642d484aa8e3f080410c46fd8dda1a4c2d5454b8eea20dc3d240ad84be02b407f45278d5a1bea06dc1890bda078206bc0d70026036a25ec4e102351246353861e8917097c17082c8887b122c2c184908827152c3938760856f174437e42b58dd61bec159c6910c3d0726029843c82af142c25d855a8293003c38f871c801b003400090c68017002c02e814900c2017c7ab810f04863d7a0a4c00b021e044402e805f02923d841218f588293002c02e805f00b63b54121800b021e0174030805b21cd002e087811100be01846c8800b21d24022043c5270a5616aa005c06100be36447e48d91021e018402d877304860ad46c8810f00c2067c7f9900b00161b6c3709011201e0d7477b400b80c23644087900b033e066479282b500b204040ed82b3010e002c11980ff0026009c0308ff304823e3486283212002104c2878440801712f425b819f1fe606647928da91b4e016408081db1db2002c0048001032e008c0a4814b01fe0af40e4840506f61e9c38f87470ed609047c6832102ad0ad615a82b71b22043c030819f1fe61b8c80542b7856e0ad615a818f1b593b6605682bb01fd0ade29f8d91021e021c0308199031e3c9480590f12002)) (q (ReplayFast.packedGroup 6 0x108429f84508cb700240a586031e9a44047dc87530bfe180408080910e6e1cd43db87fd10461df43d58f8304863e3c0848edf03b64444265829f0ce23ed2302c55708a1180e004814b1f621d4c30185ff00ba024439787370e6a20e43db87fd0f861d1c419877d0c4e3e0c1218f8f0c0a3ee436d854506961b1a313c6070bfe0d1c117460582123b7c0a587530842002430281011afa35ec104813f1f4a188c3138fb31f6e1a4430f865d1e3614540a0843102b2056c23c81b7062a035c32d86b08cbb042476f81010096070c899865d222d158620f918482973ea40a58243049e3e0c2b08f9c82973ea40a58f9d232a45920a5c10100123ea47c781091dbe043c7408fb10c0617fc3e48fb92326052c7c147c980c245742a086db0fa61f343fe883710621cb436380910696465a0a5cfb100c235f46bd813f1f4a00d4313814b01211f1e23784d48f57080c87d4753a29a44c23a4c349068e46047dc44338c76194a1a2c77f0f6e1f5422585431f610c7e34b86cc83bf05040be4009820235f46bd8d7922da3ee40ef8fa90842448c02f805d00b6002c7c18f4d1dbe3a041048245014e090c7ce8fb11f1e076c26184c9227a3e9421987c90f861f1c3fe8839103e1eac3f7874900123c6c006c04b2139002636d800900021454006815902b615f40db831f0be216d40fe81bf080a1d4c1bd883b068a1b143af81d31689448e8b68fb9228e3e0c892913122a63d348918635040608bc1a4819f1f3944968a38f8303be3ea48b68fb9229a449476f81091f1e448c31a8203045a0aac8d1512583be3ea48a6916d1f72451c7c18635040604048cf8f4d03b6444414f9124a33f45348a9c63504060d44891822ea28f077c7d486331d02451c8a6c4211afa35ec016803500623e9478d843f0882129424b84510a5246628a3d12f03be3ea43198e81041235f46bd80a704863e3c26184c9227a3e94048872f10723ec43e18432a27b1084027843f0882129401585070b5518ce0878632a25f3b7c084863384863e3a0efc06122da3ee40ef8f83225e3d348a38632a25f10641a8912f22de3b568a687d28c6745b47dc806122a618ca0efd16d1f72090c1048061088a04046be8d7b1f1e04240878edf1d02029c31987cd106e1cb489e802d006a00c47d28f1b083e44cc0e1802b094a125c0a385ab03be3b54888513d80c20242319c6330891158602f913d233600148a385611f61466e02f8090a31310848c2c04f094e10fa8b6d16d1f06466c7d49189230a467a8c4c4211afa35ec016803522623e94228843f0a9a154c25284970b5546167d8805f230a46247ce518580be024439a87fd0efa461402f8203045e469631891a38cfe3ed28cfd19b1f5210846be8d7b1f1e04240878edf1d02467c01a80311f4a3c6c8998451094a125c26491a18a9a16aa8cfd19b1f523ec48b68f8300be467c8c4d1890121467e0428254a33745b47c1805f1f6244f402f919b1f3a46760d1809100623c6a8cdc05f233546662f585aaa32746648c945618ac23d328cdc091233300142b09197a28e3d322b0c05f068e150c0be874f103e15828cad193006245c28c9c05f231f454c874516da2da3ea47d881011afa35ec1218f8f0212043c76f8e81027e3e9401a84330f8620e4397809100ba3d341ae85570da110ce01a8417021e3a04219843508f214548998f1aa2ff18bc33851738c5e1122899c04b020204248998edea2db018420c81011afa35ec1218f8f0212043c76f8e81014e3ec409f8fa5006a024439788390f8610cc21a84790a2a3c6c8a8c1c30096034a09fc0a70412107c027843f088200ac25284970a0e04fa223d151088d04fe2d585eb03be444411986d08127024c09f515f80c24572417c6950769101e204837a812717fc0498607080e3e0c02f9172880f024c3418f8f22fe024c7d880950e6a1ff43c987ab041245b48b3829f0dc608ec19f837a8297052c7db40938c0e180c2ff8fb30c42188c7db8fa5083e457c228853f1f62464c7dc809300be3e0c203882f103e1ccc04a409381261cdc39a87b70ffa20cc3be84071f0608bc1168349231e3e72203c0851af209141218f9d1f1e1b6c363833f0696436c2038f4ca327107c22886910aae3d3402e80930e6a1ff43be918b1f0608bc8c6c33f0d99462e20f820904860acc3398688a2bf3ea40308fb30c423edc7d880950e6e1edc3ea915d1f72052e34886050bfe1cdc39a87b70ffa1f543be844b22be14fc2a1814b1f05460e3db8832a2f73d840465157800603b2308c8210ce104fe09f861122ad4436287917a8c2318447dc910d1f3a09147c1820300be18d48b9c0930e6a1ff43be918b045945a61508fb509963b7a886c6111f72025439a87fd0efa44347c191638406017c87dc63521f544367d880950e6a1ff43c986111f721b6c886833f22c5025604980010129443639a87fd0f5645b41bd4611a21a3e0c02f80930e6e1cd43db87fd10461df433d86831f6a3e3c3188611054619c2886d17f221a01748c1510d9f62024c39a87fd0f261b8c8869163a2d2436a886cfb101261cb441b874b0e6a1ff43d587370f6e1fcc39788390f860dac042833f06ba3d341bc831522e63e9420b910ca2af455c8b18f82a31719ec341918d1f69455e8bf82091f5201847d880930e6e1cd43db87fd0faa1e4c8ab91690475) (ReplayFast.packedGroup 6 0x14fc10182511f1e14f47dc86350db6101c0328edf09963ed4151822b0efe1edc41188330ce2183c36344078afa1084118807508a23e740468f830e9214f47dc87ab0eea20dc3d28fb10db609442038f8e8a7b08c42be82511f1e3ec47ce808d1f06108403a84510e92080c2ab8f4d00d21b8c204837b0f52207c3bd822f045218c48b442bb80a6110421f852d09ad08c67ce8e1b0afa0aec03f8f4d011a3e0c1a3807b1dbe017c10182550cfe1a0c7da8fb30c6208c215dc08d1f063e7470d805f040615f4210800908a214fc3a482bb1f6e14f47dc85571f623d342318fa504aa19fc3418fb51f6618c431d86f30c4208bc89087771e3620e40298813087e11e4327453d80be18d436a853c857715f4004842108a217ac7ce808d1f061d2429f8e1b00be080c6be8d7b04aa19fc3418fb51f6618c431d822f0efe1edc41186710cde0aac3808edf1f72130c2ab854d1f623d342d5846322423e9478d852b1b5904fe89e8e80811b091c2be8421010211441048f9d1afa023433984c10cee431c11d8509067e1b2418885550d31023670d80091f62118c7d2857d0842020422885eb04123e7409f833f047602347dc834b0db63d342a782bb0cae3ec42be84210012118c7d28fb7221a090c7c7808108a217ac1048f9d1afa35ec26180f701e616ac89e8e81021e29642968f1b06720c9450d42bb8afa0824040833f04760a7c1218f8f1c361d4c21084510bd60aec76f84d500b604242378473011610fc21d861f0e6a013c35587fd027a286c3c9836d05b90aee2be82431f1e108404084510bd608246be8d7b09860aec07b80f30b5644f42958e812192043c7d9829704fe280a046c57d041202047ce8e1b027e0cfc11d80091f62118c7d2842108a217ac6be8d7b0a9a190432b8e1b1f6215f4210800908c63e946bd8d7d010211442f5854d0c823edc8868f9d0dc2155c1218f8f0986023407985ab14b214b40d3413f9f6a15f470d80091f62118c7d282430102108422885eb0a7e35f46bd813f1f721b6c31686270aaa3edc34686c7105620dc3d28379064a3c6c02984410a5a3c9a313cf8f1c3600247d884631f4a15f421084510bd6168c261846f0aba3b7c21f8109009e04f431345559f623ee436d857d1c3600242318fa5084211442f58d7d1af61a4c2ae85ab0a561552349c5950a061a4c35784410876013c32f84ae827f15f40048fb108c63e94210808108a217ac6be8d7b0a9a190409f865789aa165c237843f21ce10ea09fc57d084200242318fa51af635f404084510bd615343208fb70dc2155c7a6805d04863e3c3a9808d027d1906104918b0566190432b85ab0a5610ea09fc409011604fc1bd4231855618ec30482308f9320e440944d788de16aa269c4d30b3a135a2becfa9001215f47d8845d0cb51f0e076873d906e1cf23d6c27f0c46121421946078af60b6a2becfa900123ec47ce857d1f06117470d87ad0c0d180e10186028f5b18dc0368543224244da304c6710efe1edc411457d9f62002422e82471c350cc642287ad073104fe3d4881f0e6502366be8d7b0202043c09f8e808013002404687c900f63b7c03a8e1b00fe3d340408f8300b200440108331049e3e3a198cfb102120a841a2809506a21cbc39b87351f7220e43db87fd10261f0c3f9877d0f261d1c30485ff0c620cc47da8fa5087e110423c867b0a1e0b747d9864f0e261c542be47c980fe01d40408e1b0036004402c807b1dbe3e0c7ce8f4d068e0d147c791a5068e0d147c78203218a08bc08081030eea3a0441b872d012200c478d81c305e203421a2c20302120a8404a900f045102360048345034a02323a5c515007e056a046c08d00111d1e10191608cbb17a42fe408d868a067c0468f83068a01647a68e1b1f5218dc20c8fb10a86112c3e688370e5a4672308c031012102361a2805900fa01e476f8f4d1c363ea47d88543011a04247c7867f0d06068c7da8fb31e3618bc8b9863b02821f4c0bd87fd01ca1842046cf4d1c363ec42a19171006202321a2cfa9068a01cc7c186371f3a01c47a683470832016432e46338a8618ca046c08d0e6e1edc3ea913a868b386c7d48059068a01f47c181991e3600c48c74633883218ca223c3d906650d167d48f4d1c363e7420c80591f62150c1a284471f0618ce31b86330295111e03c912e868b150c20c8059012a111c39b414b868e45ba004c0091c360d140d2819d1e9a3ec42108451013e06841238f8300d23e743a485eb0a7e10846be8d7b1e361d1c8908fb90bfe182c318854d02963ed47d284c11df11d1e1238f8300d218d4890453d8f561a3436391830efd14e629c85950a7919767d8854308961f4440f874f02fa050489b465b834a386a1a2c0091c3606941a246339daa112a1a2c3451f51189e0c78a2a868b181c0358f9d0832091c7c182030c6e0d1c1a2822e8c0f06747a64603845a0b742bdcf590ee9052e01f8515028210d40be87c1012720dc3a54009812615ec0a580090ea6181c2ff82451f06017c04887350ffa1df48c8457b9f3a052c3a980090af63a04005863301223e0c39a87fd0efa189c3d591871e9915ee004814b1f6217fc30086031e9a44047dc86db0cb6017c02d8f831dbe35ec6be810103b6132410480a7098644f47d284cb1f6a444414f81991e36145432e857b0fe2207c40e86708cbb))) (q (q (ReplayFast.packedGroup 6 0x36a478c824d1b5a02c412890251f860a5c01c827b13f63b6482f84b3009206847e18f490282386a6d6c251204a044c83c8f4f20be01240d281a120863d240a080371e3636b47e18e1b864208543b790d502b6143c89a4dad847e3fbc70d8dac9e37094478d90249e9f0944812803b1db23d3c78dc27b1e353d3e0d08f490a2a3c6c7a6c62b0e3e433421a4ed988be115476c4da99b523b7a7a5c3a7053136a60d28f7f028209448128105014a018c8218da91e3709347e14da9806e02c4107820104f60c8414b88551b52085277cc68720f13b7e0d08f489db336b483c4e81a1aa1dba70dc637034a06740d090431efe209c7a44dad897641ba416c4cb210520ae3b4821a8967069482144ad895a165c25946978c6e01b415187f2886300fc21846438582436a286c82b0a8620b2220c50d0d2e0532146c06b088109ae146864304d535f61fb84148f2b1e143ca4d7b86120cca6bcc2670c3d35de2d085a909a114c62988442985f17bc0f0426b815209aa409c8131e9505ee2fa84ea81bf18dc20c80650406050401f814901be05ea407c80f09d110c628a8430908b11bc254483b8b8614d241cc175029120de20a839d06bd20d61178ed5089520ce2f783ff03c120c6024843e905b151c7e0482b9e9e15047a948278a8608c2412c0ab01a5208e104802a903f0c3c0a6481d88de12aa409c5430a8a3eba407c7b30f89203631b823090171ecc27448098a6244d2402c07521f91ff66ba8d770b550da61d683688ff71c843be47f9890236423fbc10d020e39ea3f9c7f30ea503b6076912904591fd63a9863705421fce3ea87f18cb608b23f7c7ef1f56114c7d347ef88be11647d147df8b261f7a3f1c63b0c111f7e2cb84d082f701ac0bd47dd80be449a3edc3c72125130631784c08c6701b431947bf8dde422236dc41f0db51ede02f8746829701b40a545278dd6149a0dec1ab0379074e0d681d283af06b40eb46f58dca1bd210bc201042d085610082148437080410d41bf835606fa0e0c1ab038106e60d581b8837706ac0dd4431882e10c221bc417086d07560d681d48453080c114444b8832112a116c20304591c0e3738702889b106422647678f7e1d9a3adc7bf0eb51c8e3db87228e6f1edc39b47218ffa1c823e9c7fd0fa51f5e41287dc8fa320943eb4745904a1d123cec8350f391e5e41d87968eff20ec3bf47cd90761f6a347c8450d1d1ea642287a88f3f21143cf47b3905a1f7a183c839060d1ce641c87388e3320dc38c400f906e003a347c8270d1d18f6407863c8c73203431c46139016184a3d8c8090c2516463fd85908f5f1fe42c847a98fea16423cbc7f70b210e663d983988f2b1ec41cc477f8f5e0e62183c797060d1c663ca8306801f1c6400747218e42003a391c723001d019e03391728eeb01b48b7475988ba457a10cc62504311d4e03690e881b706c406d42b78dd60ada0e4c41f03911d3e10390168e9301e476c414d8366053234cc6ed0d3109ae105826a839f06bc0e74225840e0892221c41f0885191637786448df71bac37d46f98dd61be237bc6eb0ded0c4e106831283c306c40f046ff8dd61bfa21fc41f087d10ee20f843a8e7f020486d4735883e43da38ec5d121651b6e24f843e8dab0eb41d383608d8f05fc015429d8c0219c214bc297073e0a72355c59709a91a4e01180d08d1b1d641cc88050f65076e0ed80fe8cb71edc3bf465788de12ba327c5ef08de133a316c8010c4320ec3f141d183a207f22bed0b10815110620c84408a9f008c0b745298a5a446221ac417086908be101822e8983080c8b982ab22b50d76081808e847701f4104835d0475114607b802a8883150c22544078406451209fc0ab0b5502367b080908013023432d840700be080c046857d0842002409f8f4d00fe181422887531f7217ac2a78fb10c6a118c7d2824f1f1e18b43108627045904fe294833f080e017c046857d084200246be8d7b06a23ee47d884631f4a093c7c7813f002201ec220843f1dbe172c08482a109821b44320c5532341130624b84951d0244c47d982bb811609fc39a82db0ffa1e4a09fc08d0afa0024294840706a23ee47d884631f4a093c7c7833f00be080c2108d7d1af611443a985eb0a9a0aec78d81410c5a1884045872f0e6a20e43fe871d0efa08b43058631001e3ed405184cb09823b7c366912b0c3a04fa310c57d084235f46bd86208c5b101c617857c8a53023412785291f1d189e3ba88370aab1cb40454529880e017c101857d084200246be8d7b0aaa3ee431a822f0eea20dc3968fb108c63e942948f4d00fe11443a985eb0a9e022c310c109021e3b7c74084c3009e16ac252843e8a5300242318fa5080e080c02f8635045e1dec40f874f0eea20dc396857d084235f46bd854502fa00140a0808b1e36042408780531dbe3a04220843f092e14b429484c9899216aa2aac0090afa101c02f82030c0a3d347d884631f4a155403d8edf054208a43ba87790ef620dc416881f0e5a1cfc3a786208aab15f43028f4d080e080c2aa874f103e1dec8ba4605884201fc30246218012118c7d2840700be15f42aa807b1dbe04241509157011515562be84211afa35ec228853f0bd615340be82bb229d14f6084808a880f3e0c122808c846301a4890422b8b9614da046cfb11f3a02347c1857d084208c403a84510e92) (ReplayFast.packedGroup 6 0x86c766908504da0c840538f490096202482f8d9108f203640e690ab0b56051c015452d811e14b408a90248c8718dc116452d84f2090c7f783450006077c72e84cb231e41ba276cf1b021e3f221a2c00304f2077c72e80610689131e03c86428017002c0484345899641ba046c035011a450216ec53f067e20d213cc4ed0346410c16e81df1cba3c6402d82791fde000c2638f7f068e0d143da44c7833213b216ec2dd1eb1125e1988781050d0b762968ecd1e32077c72e852b20f2042c7d482dd0e5a1dcc2968ecd09da014c13c8fef000637f46fc852b20f23ea43a9906f087e44d424b84c70a5114b627680030162014c89a843f0a5a3e9433e84ae9f4b13b4029846f087d3d4e25c84ae894b013c252843e9df300c4231833c9bf70c8410a44ed89da41e433e800289db3d240ef8e5d09da410c0188f1900b6000c085808b0e621e443da82791fde3c64150916689db13b47a44df786ce022a276c1df1cba00c478c805b09da022c04881091df113b613c8fef03be39741258fc300063c6402d872f0e5a1cc486790f3100e1ecc127902502121d1c2ff8f1b1d9a41fc27684650cfa41e2276c1df1cba00c419e905f0a56013c83c843f08f217d427647b58cfe409231ec629064e022c3b5821a86271a541894639809645da23ec109220509e678c8f5304f2409216ec1df012a3972152c055088509e60ef8e5d0212089c02d80030cd237dc6fd867d0482091483c8fc32086080401984091f6e1cbc39687310e660d9c86790f30ee61e443d9849b1f6a0b7c16e908504de09ec13c82a51d9a3e9482f841708c218ac21a821b1b22143c18a831708fa11ec35987b50d1618f43d88639227613ac2ed84fd0b213e9602788091e920c8483f8f838dc60df27a9c67f00050d7630a86b283b700bc02d835c8017002c04a415b80aa44d2034c15b04350036315833c8007077c72e8069204a003408a9079021e3b34295905f006a000c25d906f03b6420c3178061227d1f0e3158d910e3e11e4136910e801b077c72e800d20de3d4c841800d20de01a481287c30d2e3fba3e1d083001a41bc31781df1cba09047e18033220514ae02786da898712340a2c7d70f5d00360018069204a077c72e84bb20f20514000805d00be3dfc7f7907f08ca025439784c3219e417c3e184bb20f2077c72e907f08ca082403d84210ff214ac7668f49014e00320a2c003097641e40ef8e5d1f4a420c034902503be39740a28f490062022c3968807080e3fbc39790cf0006130c82f852b0f8709047e1452b83be3974018862b1f05130e39887b30e5e43cc25d907900f637f46fc90fd098613a423c843b0e6a10fc4168fc3009e14ac76690850c523c6a0a2c003097641e403d81df1cba37f46fc8fa9028a00b40198035005e3f0c82f8ecd226a1cd487e852d092e20b20a2c069204a420c00184bb20f201ec21081df1cba023c397872d0e62433c40387910f66101c7f782091f823b34053804b0f8600ac0a28f7e9f833f0402880531f861fe482f4fc189d211e4240843f20bd1f0e0b8908300d240942038fef0412000c25d907900f61084053804b0f86436c0158241061e09140e1836307360e9c7dcc29509d211e406c44c989861322203c631080d1f0e0258069204a000c14f82db04da070c0909116800701a4812908303be397478c800320861f0c4038fc1048a3fba7abc4e90f661cc23e1c00320861f0c0ef8e5d00d24094084805b0aa91f0e0ef8e5d0066092c7e1400383be397403490250212420c7ab8ecd1f7200b4001803520be41fc3e1872d012a119436d90788f87077c72e8109054e016c3e14fc18c621eda7dac3231f693ee6034902521060a9c0ef8e5d0212016c8bc8fb69eaf077c72e8069204a042484182a700b600bc0528f571f6f077c0458e5c9f1f11e476cc62b1b2105ee318802f02063e3a034c1df1cba01a4766802f1db21a1c83c811120fe119404787310f6605ea7dac62904353ece317845708911fe631587f89f6305ac19b4faf86120d8a034c68700d13b660ef8e5d00be090c7f7415b9d02056a3eec5151e99076e0ef8e5d1db2115c027905e80d3077c72e90791f4a420c1218fef0c62077c72e805f04923f0c019824f208641e47ce8f190246029c3ee80910e5a201c0348f7f00ee076a3eec1df1cba0a7c3ee4fa983be39747d2c46520fd3e76318805f02163e3e155808f201e08b27c1c33d20fd3be677c90249eb3417c0ef8e5d08c641fa7abc7c30e593be683f81df1cba119477c4f5388ba41fa7a7c62f00c200bc0888f569db3077c72e845b08ae3b622a5c321068e01a42a583749e3700e413d871e807f00fc190821a80d301a41a3822e9dbf0c241fe83629c37164c2ae4dad82d6426a6d4c183029920b6281919883bf02840ef465b8b96195a259c0410c560cf419087cb0e4a086a19ec5150869077e0ce8251204a3dfc4168f1900c612cc8378075048e43f47f7853f04a60a84821834704521dec19e81df1dbd12ce7bf882d1e3236a4766907f1c36018c02186371b5a1f5432d84b29b5b150c2258dad08aa3b6683c86db20bd12ce0a584b2905b41fc25986e3105936b62a18459089520b67bf824d04a240946d687a5100e3b641238fef00d208a43ba82a3105a41ba6d6cfc31b5a3b661a38e1b848e3fba6d6c37906423b7a6d4cf7f20fe)) (q (ReplayFast.packedGroup 6 0x361c40bc2a30c62017c16d857b045910de13f81af090a188c3d68b4d14fe2d6440b82a321de10dc0aa82411a911fd631d804719ba1fd41208d0e8feb0a8c318805f0c1208b201dc3a107660a642d481b3075216640da803b1ea6081c1078fe70fea00ac25884211046215c13f91231a4e346c68e8d0f058a0a8c1268cdd08ae243a42bc5990b5212c41d981af075234946f98241058a36541518911017a2262411c3a107660a647a981b50366081c01585990b523f9c25887f5007606bc1d488f31126208c6928df31ba602e424088571bd64494470812b05914496153812b1a81208e1d083b3053216642d481b503663d4c7f384b111e6081c01587f5041e00ec1d49123058a208c8994f5380760e841d9829903660ea42cc81b5224e3d4c8909125058a082401590d11212240c38288fea24b448447981b3036a238489988231be636041518d9504124494015482391c223cc2d481b30b4206d4241913f227a37b426782a30842208c6c7513f8b5206cc2d081b522620824015842109b144f60da81b1226f13dc07f513391c206cc0da81b11a4a349c15182a71a1e341c10480ff0056107c27b912aa24344cc8908d249ea7449c01d83a107660a642d481b3075216640da84af0962107c0158209058a3d4c89888e1226644dc692513384f609fc6c05131a2620a9c1508d96a26316a42d085990b4e34bc1518d449ea706d40d88f52a24f00ec1d083b3053216a40d983a90b3206d40d88db11a2636cc6b69127050212bc258841f005608241628d8511c20aac6998f5389e603fa01dc3a107660a642d481b30b3206d401d8db11a261fd46b68281224e12bc258841f005608246c28f530432369c3b4863700da201c11681b1117a12fc2798d3301ca214a893cd6d050223cc242843f1b491fd66898db10b5206cc2cc81b5040e3f9c01584b11b4a10842428da712da115c1268cea80770e841d982990b5206cc1d48599036a449c01d9131058644cc1038fe7005612c4210913d1a1e341c68d8d1d00ca1fd422b824d19b944f613f913d11c144ce1d483a107660a648939131058600ec2d481b30b3206d489b827f22662384015841f096244f647984851b0e0a8469c51379a1e341c68682a104fa2382899c3a107660a6401d827f226613c40d7827f112223cc05c84f710a544ce1d083b3053200ec89885a90b42166425784d111e63d4c895513180760e841d982990b52166425f84af097e44c413f9132a26312fc8988d0d04fa44ce479843f225544c62658d1d097e347c0d981b5040e3f9c0158d1b2256114c4b6512fa01e023a479c1b3036a23c4479802aa25744ac241847f1a3544ae68f84851b9500ee1d083b30532449c0d981b5007600ac8958dd3087e34941038d8104f616a42cc84af09e612fc42981051a813d4e2d485991ea610fa895c3a107660a646ca82071b02349413d85a90b32109c13c84b10ed223c440384811bd644a689484b91bc544a631b806d225500ee1d083b30532449c6ca8d250b52166420f84210962374c6f1803b0c6e01b48948d8104f618ac479871f09021da46f5880722571d1c25f8d40a25336542108de30c6e107c6e9803b049a33fc08784572205449e2d481b30b3206d4104802b083e12c48938d25225209046c05129883e374c13d88f3090219f46f55125883e374c315803b0842378c1238cff08ae4492893c5990b52107c25891230b3216a420f84b104fa23cc8938d1b08fe19f468f5127883e1214241867d1b95449603084eca247107c891827f11e612141208d72a247090468648e1836606d447088df0055448613e8d0ca23312ec68e45278b9a0f64293510d817a06fa880c5710ae6291a87dc4250842156a87bc20b04120b0a874c2650591439e32a861ea1ab1aa430f50c98bb61774639459d8cbe12c21c9c5b5218d0a2e2d1859d0ab90a161458393050942ae17390aa8f8f13c43e350c7878e02dc0df50b38bba177c58e50ab84660b1a84ec3df0df53f0e2ea8fc2a1130eec16890888b1b0e1c11b82548597163423d851c858f0b2c1d382c6a12703cc33b82eb0591422612c8286a10b197c254508384660d9283fc1650a6941e63858711193541be351832c829b142c0a6505f889e447a821c3d321a140962ca855c815f11d4057501784de0ca27f7c23305890cae17e836f065516f632685bd0de93f0e1ef90d09f830e5c137832a9f6f089c35c83649f5308e48894f598cb2187a063c3dd1eb1030606380c100553e962ce84ae9eff1e8c3b04f598b8e3972283c50702993d263ad87e89e33058c19b4edb843a0cd2766c5030ab5397633090d09bfb1bf43594835875a0a52404c3a705291ed61fc82c88f030bf4198431d863a0a22299c53309111dae1e085b7017a14f60aa81c08a671f5c3ab452d8a6e14cc029843e899b08cc16144bd8176039416981d7097a13163a28762868b017c22e863701223b6c22542798c563c6a0efc05b0a79073601f876b0129051e025816f035e07342d5400384f2000c0ef8e5d1bfa37e426684c5028e00b401a803120be3d242949134828f051c0018279099641bc0ef8e5d097e41e422d83450a59051e0018279099641bc0ef8e5d097e41e422d84c5099a0d146fe8df90e5e1cb486790f30ee61d4c2248fef0bfe082403c8243048209148128fc320863c6c0198fb50e3e) (ReplayFast.packedGroup 6 0x349401680550092014c8908d8119fe355c05f87398e7237ba39dc05d01151ce600581df08ba1194338cd411bc612ec6f540bf8e5e1cb487988070ee61c7c6fd85ff0c5237046fa8def017e378c1228d9500be1d1c2038d41099637ca05fc06108ba1d642258df9070e14fc77b400780760e841d98299000e02fc39c85a70b32012402285350b5212c4023867104fe1e4c2428b7517061fd46aa873b08be354425c8d528feb06bc53f83a1075e05543dfcb59034a0cca3c9c04904fe19f46e5912b0226226239cc3a107660a6401d8007017e19c433e87388e7716a42cc842708aa12c45ba473999f609fc1d083b3053216a42d08599095e33e424185fd0bea2e12338c5a90b3233740248047008a12c4890867d2256342468d85990b4e348415dc5350a2a2e0a05fc007057602fc68e803b005a06cc0da84b91a3e04543388fe71a3644ac3118461101e3642338c2bb017e3474003803b005a343431287390ee20d9c2658910817f0aec003803b0ce2341c05f845d1a4102fe016810900c2023c39790cf21e602fc68686250e7102fe0d981b51fce014405f4671805a19c425f8d1f08b6018404791030e5e17fc31b90f31a1e090439cd1210e3e3432338c115097e347a329c2191bee1dc229dd00f03b510de3b8836700150aee15d80070076189478d877106ce1db439d810f04fe00b421b8892898f131c6ee84651bbd131e22d845d1bd110de01684830c4a3c6c3b883670cfa37a400581df08ba34f42658ddc8577001c087827f007600b41d083b3053216a40d985990b4e06d421b82bb1fce0144110824b0962131c29d84851b6a361c02f808b0e5a201c3d58dd90d2214d4359453b8742166486881af14fe2d642cc85a70fea2d641d483af1a9a2e1c358836f0d220d845b144c78b3216a425883a1035e169c37f853b098e2d6453f8b8917061a8c0aa8d5a8577043c13f808507420ecc14c85a90b32194c33e84af00120aec2658b7508b635d2329c4830cfa0022263c67d225510de003810f04fe021401d8241086e043c26388e10e6212fc26587b3001235d4241845b09d110de33e82bb87420ecc14c85a90b3212bc09e8009090627f2003c3b3086e0a7c01d802d07420a6400382bb0e721a2c13e86250e3e1da43b6881b102a194c68180491ba9194e345862504fa0a7c1d983a90c7619c4329862f0f26012489590e51b8d1e4e1d983a919ba33d408990e519f11ce61d083b305320a7c15d83a905921ce43c9863b013e337408987ad19f22044872881b22fe33d23c9cd03008e360a39cc623005a09f438f87690eda206c40a88570c46109c31d86710f5a194c317911922550aee01682bb0e72337402480471a364484686862305b61c7c879878e8e7309fc16d878f0f9243cc3d682190d171a2c02a804919c91a2e67880471ae50aee2d485991a4e340c13f8049096237542428898800f0ecc1d4843705920a7c01d802d000e448434586250e3e1da43b6881b0f220b6c1d983a9053e04540878d1f1a4e439431d86710c5e3472003c3b3075210dc164829f007606cc0da8fe7000e04540878d1f1a4e1ce4872863b1a3a18bc030867108921f4c410400780a206d40d98fe7053e00b4003879305761ce668d84570e711e4e0da81b31fce1e4c0474007836a06cc7f38007012a1e4e3978731219e1e4416d827f017f346c68486231df23482003c061000e1ce405f8dd51bca118425d8dec8e73346c68e84610976347a05fc27f05b61e3c3e487390f5a02fc6e384bb22551a2e01685a90b4216642d391211a1a043c16d878f0f261ce41b3808b000e018405f87fd090612ec004443780760e841d98299086e448441188f30d161efc672810f15da205c6b54aed886e23cc3df868b19ca043c01d912121b609146b888e10e6223963c8840905bd2386087802d0b5216842cc85a70116018402e87fd203635723dfc6250d1623cc1d083b3053200ec21b88230c7644840da81b104321db440a87910ca6238424187bf19f244dc66f47bf8d160e841d98299007610dc411863b2242189410c876d102a194c241879111c219443b8810f05b60b7c15187bf021e448401d802d0b52168447284cf0e7e0d9c87e818f011601746b248e587420ecc14c84f70e1228123dfc1b5036234bc89b8d8e8d1723cc1d083b3053200ec21b8823224216642d085a90b4e1efc0168d0d19ba189438f8769100e1a2c687805f080d1a2e31d8d0d0c4a00b438f876d102a194c3b883670ed2080400b8019048a239468d912b082e2bb438d868b0c3d2bb63178d1d097624460ef8d0691cb34646868201002e00641d083af00a63424199861f06421a2c4728b490e3619b45b048f3813e00ea470c2a7020a0b6a44cc09d13f9208e8908d830c4a349c01682190eda1dc439d836721de208c0248d03021e22646f68483112522662d485a10b32169c0ef808b1a8a018425d8de4912702fc003808a9047349c01685a90b3206c42588dd5090a2d345768d911046215e04f8d02904716a42d085990b4e043c22b8461017e37946f680e70976351221bc03b07420ecc14c85a9036606bc2cc85a7036a3f9c02884b1086e37546938d59090a09fc53f822116b21fd60aa8535170510de2cc85a9036a06cc7f384b100760e841d9829900a2011c0da81b31fce00b411087f504fe10dc678810f0482)))) (q (q (q (ReplayFast.packedGroup 6 0x1d403784e909ce13ac2a181a5034213b40828d371a5e203469444ed9a32343c4068d0889d734740828d3a89d3342c0828d2a89cf34840828d3e8957002c1d985a10752169c68984ab1a66040c675807100e601d46b082c31b4e36bc2ad8543034a36146b083a9075e06c46cf835f068e2c340728bae895701bc03d807900ee33ac6d38d851ac200bc6d783458a860d12005c0070d02002a093c421099d002e005824700160ecc1d481b5036212ac09382c509cd049e25581b5036207642558127001512ae00384318b52168415dc67b09a90a4e51f89db017a27ea138c677058908561d983a9036a06c407f84cb0589076633b80fe8353111439340b5871a0952005c2bb000e002c05a41518cf6360a05ac5a90b4219ec267403988c20852005c0070cf600e412280b500160aec274805d80ba37342308de880bb118c2328dca807732c4656870d18b5002e2d482bb0b3202d4255803b07420ea40058cdd19f233c46768481082a1024625400b8072090401d82bb007243f405a81b503661084104802b005a001c1d983a10526015c0cc87390b4216a426a81510016347c685805d01221cc43d984eb0bea3482005c27b00150546104842107520ebc4fd80f30e7e0d8c364861f17022df432a870516fd002e39c80091ae612047ab800a816b06d40d984210072082401582bb007616a41d983a10b423f9c029829309aa02d439c8151048a06a430281a683530e841d7833321fa16842d3855d02e213b40d880dd035206bc079823313da276c4fd8a151496288c1e182fd0dce0fd42f281d90ebe1dfc13782711a19054601d82bb00720e841d981b503663f9c14980b50e72054468f84651a4105462d085a909aa43f40da81b30842082401580531fce00b41d083af02a200246a9827b086209141998dbd064227dc07984ed831e1cfa218cd650e761cbc8798dfb048a36f20a8d0fd036a06cc21082090056014c23281510e7e091416dc18f034d054607981b503663f9c0a8827b1afd054650283a10752091420a8a030e1a27e205ac1b503661084104802b00a6109c0168cdd19f21a2c089827b19c209146768dfb11ca1db201cc2bb007606cc0da80b519ba33e467381130862054468182a30c6213a47f38ce5007209ec16d878f0f1a43cc40d829d0e3d13a667c8cf108be33ea218c0070cf602d467382bb19ba00ec1d981b307420ea40da82c51a060a8c2188fe70526339413d8b4a886333e466e85a90b3212ac6788481178102d601d82bb0e72001c05a8d0f00be10c42748817011e1cb440384070cf6349a274c431016a343c02f803b05761ce40d981b51fce05443fe8d27011e403c2034431816a343c15d8d1f00761ce40d981b508c2346c7f381510ffa09e469340b5857602d42188d8f08ca364a218c2bb016a05442188ded08ca37c2218c02f00760aec39c827980be189c20341518cf6001a05ac03b05761ce400380b50cf600bc21081b3036a0544103802b00a209e402f808f0e5e1cb48678807080e37b46ea8d59090210c46f842799b1e361c2408f570129054601781511b1e361c6b5821584f243343fc4151805e017c047872f0e5a43cc40384071b0609e46ea40b580760aec39c8421000e0ecc0d983a1036a3f9c149867b016a017c02e8d971ad6357c13d86051b321c045c040b5836a06cc7f3802f011e1cb4398881b0f221ecc05a8d8f1b2e35ac13d84ed09d60b7c30085ff0e1e19ba05ac02f011e1cc43d9872d100e1cbc87981b503663f9c0d78203080e360c13d821511da23ac53e802b00a635640a88149016a13a46f64817805e00d468d480f8c5e440a3fec033005e34323fac7f508ae118c6ef47f59b8e11746e647bf817a27d239cc115021e347a393c5a90b42133a005c0950016045468f465380c2112a273c12701fd12c66d28dab086f127421f403b9a2616a40d98599036a00ec21b802b083e369415d8dab095612046d78dab0b4216642fe85f5131510de6d780070d02081c1d083b30526344c6d581af0b4216642fe85f5115623dc4df89b3017a1c144c3865f137100ee00386810076369421b8ceb1b5e118c6898dab0e4e12046d58daf0b4216642fe85f5190510de003803b1b5e36940228d4b1a2616642d385150a6a1a046d587270902117c64042bb8d02001a01dc0071a260ecc1d08055052600ea023c67b1b6500ee0248ceb0d0236bc6d5811108ca025439887b31b5636bc0d785a10b3217d42fe8ab716f602f427340078076001c6d88d13008e36940248ceb00aa35b40168daf057611742328da71b5612ec699805b0206194a15dc04919d601546b6802d086e0862023c0071a2636c401d802d0c460aec1408d6d008e01446758d4b1b5e118c77c87cb0e6e002a15dc5990b52109c25880071a2636c4242803b07420ecc14c873900a2352c21385990b4e0aec6d747398b3216a421384b1000e344c6d88485007600b41d083b305321ce46758d6d090a188c10c877121de36443c9c4631b5d1ce66b680451a961ce419081a51b3d1ce61d083af0f7d19c622a8dee817f16842684007800e00ec05f809f19fd02fe00383a107660a6401d80bf1ba6349401686711b0201446e987390eb3118c6f747398e721cbc8678d571ba606bc2cc85a71bde14d4218851516ee02f455a467184f21dc41b3800b03be115c2308670817f) (ReplayFast.packedGroup 6 0x19c46f14137a13e1c7a097c04f093e441a05fc3b3074206bc0da80d301ae013414a4007807237ac00380bf19fd001e01c8deb000e14ac6e98035025e36c409b8d57049e3604315828f1b2a09146e0803f0ed21dc43b9836703be350425d84bf1bc637cc0308fb2851f001c09781371aae093c6c08db1007237ac02f828f0f82201c20391291be50a3e01c8deb0a56374c3158292849f00e46f5852b1ba600d40d981b5040e01341274137825e00e46f5852b1ba600d41d981b3074206d40258137052a081c127c24100563654210805f1bc6115c8c74137835e06d406884f301b104be01c8deb0a56374c01a81af036204dc124824f1b023704315812f0ee243bc14782ed0526355c025910709de07f2147c0391bd614ac6e9862b035e06d422580d0825f18ac0d781b50e3e00fc1368d5700960342003c0391bd61a1c003412399fe11746f740bf87660e840d781b5049a094400582950262010c0684039825e00e469280bf09b60ecc1d08123052a04b4076412389b6048c2d085a90c0904be67f866f025e107c01c8d25009e0a3c3458d9519fe182c0918d41017e36040198f9d0cfe37ca305ccff0cde182a345c1b3036a0824040802a8c1702fc6c0803302463504085805b011e1cc43d981b500723494097804f035e0ecc1d08fb8851f048c2d085a909b61342097c0bf1b02374c315804109b616642d484a90246350401c8d25035e06d41478101025e33fc230805b011e08f4397826d219e0364225c04b1aae0a4e77c8dee825f0ecc1d081af036a010c097829501b10a3e26d85990b5212a46e981231a8202fc6c080391a4a03b4883826d008633fc085846100b608f631580411f921c7a091c28f0072349411e8db10246136c14980791b2a378c26d823d1b6200e46928123052601bc67f80bf1b0200cc03b8d6705730d146f742938b5216840da81b101fe0ae4267428f8072349426d823d1b62048c07681b5036201ec17180fe847b02fc01c8d2509b60ecc1d082cf052a0484076c5a9035e16640da80d701a2013c25440bf8072349426d85a9036616640da8207009a03b46ca823d051e3f9c0158dd3095210848838de3020202fc08f8cff006a422a05fc0391a4a06d402684db0b5206cc14782070056108405f428f8526136c2d485a109a200e4692804d035e06d42258db102460a3c068444b80de33fc0768d950526378c11e811522b10a4e03f807b047a03b46b38d411b2a0ecc1d483af0492092c6d882c31b820d7c1508347175908f639b823d00ea378c22c8dee847b00e4692804d040e06cc0da8fe7005610846e984531bc503b626d85a90b4203b403c860a81db00e4692804d040e136c2d481b30b4206d4015842109a200e469281b5009a136c2cc85a903663f9c2548121220d00e605880ed1a8200e41498d9500f208f4003429380721a2c67f811101da350426d80b105260924003429380be089c03d80770496112a01ccd810072374c39c83b301620e8414d82928e731a2c39bc66f19fd0a4e3458cff022203b46a084db0b52166405884af035e10fc14980110252001a01cc68b19fe00bc088846100721fe46d887cb04861cdc6ca805f011d1a2e0768d41016201bc128800681db136c2d480b101da33fc2d080dd09a201d400386058cfe1352076c0dd09b616a405885a101da1814005860b81021342302c24301db19bc052810700b636540768df30c0a359c01781db0e5a03ac150867f1b6118166ca805b0cde076c39687730ea6378c3028807045e0cfc30546058c6a18146fc466f88ca37ba305c72d0ee6016c0d981b10ea6378c03f81970aae000c3d5819f1b8103b6155863101d903ae101873d100e08b411480eb0c1605cc00746338bca075a313c601146e181e533870d14d518063008a3d0e2e29ba300c70f0e1628e227dcdab1bda101c6c744ed8f76102a275c7850f7913a684689e089cf139c2748103020e33e2274ccdd0216347a273ccdf1a0e044469e44ab835e06c40fe444b9b2a359c6f18dc11bd618dc22d90c4816700c4005805907660e846758cdd0166337c03d807900ee33d46738ce308960a6467f827f095613a41258ced0296139c3bc44e9801633ac0598cdf00f20e841d9844b053201640188cff19ba09fc2558ce504321db4273c79119ba33fc13f85a90742166433e82df19f212bc8688483170e1c4c5c444ab99ce33ac0ac8d028897002c0598cdf00f616a42d0867b0d02133a0acc2a30c0e101a059cceb001602cc67a808119ce0a841d480dd07660b0c66e80310742056414c8cff04fe27d409e84fb16a62d443858b5482b303742d485a10cf61a0426a40b3888a03742d485a109a2168422280dd0b5219f426c40318956139c018810502123372018c4e7001602cc66e8d0700f601e403b8d1d1a1e342c0188d191a421174319403180620d1469040318062068c68440b389ce12ac0878cdf09ce12ac0878cfb0956043c273800b00f633d403c8ce70c6e080c20c807719c6044c67c8059002216842d385430ab613a40d18ce1028200dc27587770efa43e40a487d30166112c0ac84550a1e44d467844eb880e12fc68144e98956043c2738ce30a86339c31b811319f2002c02c83b3074206bc1d483af19da0d7c1a3814b154a1df405b80b90fa62d9c619844b0532115424e8cf089cf12ac005807100e6)) (q (ReplayFast.packedGroup 6 0x12c2033c00d000e019c6d7846508c612c2033c06700f634cc210800d0d1601fc6b08d8500be080c04281b100e200c46898095005e02940bd872f1b6612e409e844f148627b4432883880e3019c210800d0d1601ec6c2805f000e020c048872d100e01c40234067884200343458d8500be001c0d981af036a002c01580832312081c6d28d6d0c561e4c048872f219e43cc76c871f08f20222006c0110016013c0068da50f260044005804b001a352c0268d6d009e369403382451b3e12cc6d74067801a019c6d38011001600b400386811b0a36ac33d8db31f3a04ac69940678022002c025800d1a9601346b6804f1b4a00b4003806103b6367c122867b1b0a11146d98123098234ca006c01100160134025804f005a003409c813b02a205d412281cd00c2093c04581df0122076c396877300cd077e6ea81df1a71022e008800b009600b46ac808b101d093e6e18d3703bf18bc23e41db807e44b43b841cd9b8e35446ba8d3b1b7218ac08481cc82eb001c006813b02a20044005804d0096013c01685a9035e168409084cf0942035c136817500c20244397872d21e61dcc22485ff0c5e1c7c6c141759b8e35446ba87dd1bbd0546008800b009e1fd209dc67b000d04e609c80110016013c00687f5000e19ec09d41498c6e1fca09dc227005a0044091813b1a761a5c6a1413b80be0424047872d100e1dcc20387531bc9048e1d983a9058a002c0da81b10e4e049407f400d8022002c003800d0d02048a095c1210429048e02f804d0096013c01680170032001c02e81230256354c08a808f0e5a201c203867b1ab104ae027805d00be001c308872f0e5a433c403840702563be433d8df082570134003862b02a1048e02e805f000e353c6b98dcb022a184413c863d0e5a37546eb88070c7e187c3488dd90c6a1edc2658d38801b001c340813902460044005804d0096013c0068115048a04ea006c011001601340918139009e00b40958245029202543978733219e126c0ba8db5001a35c20bac0110016013c025804d0276169c2cc853502ea35cc28a83a10b420ea42cc84150bfa10242fa8c6482eb0c842048f82829337346bf8dbf0c56073201fc62b007d04ae0918011001601340258d47009e353c315802d000e16a40d785a1012a1cbc86790f31db21c7c23c826d0cf604ac06b413b9b96354c0048dbd096637a209cc1230022002c026804b009e00b40038d871a9235ac31586811b1e045404a872f219e0cf46c9412b82421352091c0110016013c003868100b903ae09a806881bf081c026802a8133042469e408b9a9604246944083835e06d4041408984da0362041c02d006a00cc6d28d6d094e0a4406c40679a5a019c6c140718c62101c11682ab1a6501be0968097001501a62509106806f3d843084007800e04ac01b8d4100f601bc09140398c520c9c03440378256001c01b8d6700e201fc091403781be374c0038011007237ac041803719fe00bc36d8d24806f001c04c808302ea04ac06f8dd3007237ac0808089025e33fc6928037051d020e06f8dd3007237ac0418101025e3494018810304a233fa041c007013600e46f580df1ba604ec0978d25014a05c406e81391b2a001c02c8cff0106022c396814901d5022e0038059011504ee09c8d9501be374c0038059007237ac04c8cff0a563494052813b1b620a84075855482eb001c03a81391bc605c46ca85a107520ebc2d381a51bde156c6e0835f0a860d1c51341498556077a09cc12b000e020403981238246378a095c007007237ac1d983a1036204e467f812b00f2020403e8d411bc6359c1278101027604d46d882991a4a00bc0ed80a50e5e1cb43b9823502922be457582d103ee2c520a4c41900b205d40a4860d220505d60ba913a849f001c09580811bc6106403e8d6700f2350409c8cff01be374c02c80391bd606c40978d25005e040c0ed80a513da218c3978237029205cc511412b827233fc06f8dd3000e00e46f58d95049e3504095807b00ee04bc6f18d671a4a00bc15c424f9b2a04e467f80df1ba6001c01c8deb049e359c03f8de30c6e0a340978d25005e040c881428d807237ac09d81351b62349429d87b6849f03746ca813919fe001c02c80391bd605c4041824f020204ec09a8db11a4a0a8401781db014a03ac396424f827233fc06f8dd3000e016401c8deb025e34940bd81df897237ca09cc1b1000e016401c8deb0b42169c037807300ea01c409c8d411b2a378c6b38def0ab618dc2a1828d163e290c3ea80e50fe1037e003824f00e633fc01a80df1b6201e46a081090102378c0ef8059007237ac047872d0ee6019c33e8df2849f037c0ef8007049e33fc01a844b1b62365467f8de3052637ba225c0df1b6236541278cff006a077c0038059007237ac1d983a900f601fc6a082c31ace0a84084808f140e1cb409a80eb014a3492149c0590c6e0d146b380771a82042489787b6849f365406f8db103be001c1d985a10752169c037807500e235041618de31ace37bc2ad82a10a862f0a06fc1df000e00e46f585a10b4e04ec1278cff00de01cc03a80711a8236546f18d671bde156c31b8543051a290c3e780df051f06846ab424f8492077c0038d810c5600d402c8011036606bc6f780910e5e433c8798435067a086c2878d57062a05ba0efc1df0eb233fa0efc00700ea) (ReplayFast.packedGroup 6 0x16ec05b8b8e892b17442e6873885771bfc19c86470929080e080849d06120e0410184a103f9080e24e8309067e1a3c18a87590ef21dc41ec82030e6e335c56f8be3173a330465881ab077a1ce41f280b704b216ec10a87510eae1d5437186df0f0a1f941418287041e1894199814f0a3e14942c784ff0a02010419882bb10551de608083d50ea61dc63478cd8894308cc092449d98861a3c1f1849d19b20f6439b8cd715be2e746588371077a0b5c10a449d87c60f5466c8cd715be12843308371077a42bc3dd849d08151d6608082d509f62f841ea87538e6e1d1e1ec82f1043a198488581230e7b059c199473b881607341de8a828e730ef426b808f03522e1239bc65f056d1cce1de808e8943336456f8661056e0ef4250473195b6023c656472f89be10a421e472d831205ea394c48520511c9e2c98fa48e3320fc395808e8dd3198c88446db8dde098c1da41d3835a42643c381d306611b1e3828b9889cb17942724697973a127c56f468f8e1212ca0c2c1850d8d14ee067853a8d1729cc0728a928ce31ca43b1466f95de127c539460b8c162da20bfc17f0a0d168607c85a08c870bc409142a9872e0aa41a9463f87e2075a228c0fb08a118f61118167067118d63af87830efe0a0c17d820f0665131e07283f1098d1846844860d8f0a1d5a305c49f154d18168888011221d16f635783368b531e1c3a845a7830e05ea2d0c0f50055167605880ea8a630eb41cf83b30a61163618686988b0711cc322457d861600aa0e9c2ad069a074a2aac7512132075a29dc5d3039d14c685d8d79076913ee16a82d716a101a60b8822700d1139607281d689af2b340478c9e899b2f7c0728b3c824f108c09344938c9a124a263c5e303ad13061f381d6897b0bc410e8123066512ce3898cd6896305dc2f181d486770f5410e82f102460cea251c5a3095112860478cb0893f1704863449d859e0b5416b8be3173a087412f9094892b083c142449381760a1a23ec6730c3d112e2f584d48893097c14a44378cea187a21ac3f10979093e2e8824e829317a40a4413987f204e2165c583059510c61e08fc0825f176c0974413813616321d7c50320fd0d662e8859c86af0f5c78c433d87aa3b6a183c03d1bf50bbe032874685831ba434742bb840a1c6215cc205060d08f61e3823c83b717a40ed429d8bd20292075c3cb01d502ce2e280b2852701b4321428f879216f20bdc5ef02f50a362ea909c8103020487e405580aa0892127c6eb093a124c7f290d0847b16fc88642158b7e15f4886420387b205ac356833683bf08cc88941db88de13bc26a41cd87760b5c20541a98b76431a047c5bf011d05ee20080fd03c105d630f86ed061a42920b0c1951065056620981d482a30e9c1cd82ef0529052627a813b89aa165c2fe413985d242d420a412f8aca429a095c3fd099904960c383ff06bd048e1d6839d043a0a52075c5c1037d037e1d3839b05e2198c14c40b388de13bc25740a58b8a13bc2fe408b8116135204cc665056d02560b281ce812313c432b408f817206fa045d11100f6133a044c33302c24412041c3e305a20964205839900ef0d04156406f892a128c2d5406986b20e541ab405380a614c2033c8050bd630dc41885cb0a06135a02cc5cb08de20b2017c1b3036a037a006c007001a0224218400d801a00bc059800700b20044033812500d1019e006802f00b201ec67a8cfb00ee338c2a185a10b4e156c2cc8cf908b217f42fa8c8c80b300340178cfb016606c40339111053e020c67c806f19ce085467a845900b101be0418067011601ba041c067001a00bc67d80b3000e06bc2508069097604bc06b802d0096013467a8cf104da338467284550fb901be017800d19f602cc2d481af0b4233e426784210d1600b4027804b009a33c46708ce508be14543158f4d086a09b43e280d70f6611e42fa84e480cf003401781210165016e1c78254805f01bc017809b001500be003805b005d01760ce855c80b70044021800a80b301b40a44047808218ac38f402f835e06d4068866301a50036003800d005e011c3fa8437098d011e00385a90b42011c005807b0cf6022426a404788420034345804700f604aa023c02f000e158402384b900b9011e2d485a109aa001c00680ea805f001c34085a90b4200bc09d84ce805f00bc00684210d1601640958421001a1a2c023805f00b634ba023c421001a1a2c02381b5036601640158207005e001c8c4867b00cd0166017800723121084006868b008e06bc0da805900fe01ec041867b2262019c148824b01b211e40488035011e1cbc39690cf100e206c6c885ff045a0a746cb40919ac6361c6ea8db50c624312033c0830122019c6e584fb006a44ba048c1af036a360c6ea8033047a023c136872f01b2433c7c74067835e06d4033826d01b211e4048840710161de2048cd6b1b0e00cc8bd8ed880cf05646b5823d1b0d00be00385a90b42002c017807b057500be0238067001600c402c80071a3a00bc047872d100e35dc03c8d8b080e19ec6f2408b836a06c4160807901fd020e08a809880e300848784067800e19ec04481a8808f001c0238007010602246d5800d00ce369c0388061035e06d43178f4f22061124689810102161f3c2b080d11a66433c8798da505221f0c6b64083805e020c68940898d02001a038c45708b6))) (q (q (ReplayFast.packedGroup 6 0x1f5c05b83cd00f2040439b80d70112182e17b841481132f8c5ef83a707ee2ec435e808905ee1b347514511881e3a52044c737179e245c489847d021a11ec32390d10b2e022223dc43d08522f1219ec07915060f34080873701ae01e41e68737170a02e43568b8f0b762d4457783f101ca06ac5cc8b9d0dce1794272875f0ec61d948578745109203340a782f7082a0e941fb833316d20a9435e8703067a0a8c08d8e9708f6144219ec241067a2dea03bc1e9079a0bdc6be82f702ea0f3420a807905ee1fcc30587cf079a04041d286c705a609643a387cb0666059c88b807715ba2cfc1e3849d03a61d4203bc25905a61f3c37283c90fa629cc3e2866f03563a543a8878700ee0cc23e9c25905a61f543b1878b055a068411382548f97096416987cf05ee01e4080820f0442445c3f88add19b22cfc3e581ab078e1b9c27287d31d291fc617b87f90dca0b4c53987c503561fc474a47f98792096416987cf03a61d4434b849f0e0a2b6a3a3c3cd05ee0e943f986c705a61d1c10783331dde068412a8e0f1dea1cfc3718ef108ba32423f9c0e5167e2d0438284cc8e8f01e430587cf0e8e1b1c16982591a623bbc69a87f115ba336459f83c70fa613923f8c25905a61f3c1e487d30faa1f1433787dd8c1a0a0a3eac3c904b20b4c0e984e50ea21a5a3e9c75f0ec61dfc3c580768d8f01e45cd86c717391d1e072874705a62bba03ec75b00f91f3e1f883f316811f2e5cd80b715b91f1657780b714e505d65f0817517c51f0e2c985348c1731043058c43161e1f063a883f3213213923a3c68b01ca2cfc3378aef07961d5c05b82590f0a0a0a321c0b71cbd01e603c8747043a0f541c681630c851ece35f879389fa05662f181588e8f01e43c9810100f20e343a347718ee207f23d3d111002244223d2c0dd02351de62ba8c508a2314443cb477183321ce23a9c18b1f510cbe1d6832f05291cee1fc84148e63198436dc8090829033605c81ba8113191430f407986f201e406683f9011119261e5808e819b0de40668088881b0f2c851433d817210a474640cd80f2103406641758e0a2f7a066c07907ee05d406683a7074a0f54080821d215a0a54199866322a2006c86d4175819a01e41d283d502e90b36278868885673d642c1861e82eb087412a81a106650336207807980f20acc1bc80cd12a225540ba42b385c601e211bc0fd059903361c580cc82eb097c1ea821d052a191c006817482d730fc35d8c3a819b01e417080cc82470c241af407986f201e4044c68f02d501e61c5807880fb210437a407985e20de41ea81010e6225544a88123043a01e418482370666022403e81fc811305b4044407d87aa0c240d886db067a0de44a88955030e0acc1b140798e62048c080807903fa058c03990db00fa069a03cc07902450c0e0ce825482470de4398895112aa0bc4080821d04aa0c0c09181fd0136022610e83d50111048e10e837902d60f540d081e306720ccc556869b0c92048a39cc5a1185d1cc617880cd87aa1052044c0cd215a0eb4044407980f2436a397ce0f1cbe044477941c38b26165c26c407980f2070a391ce0f1c02041c71647198bd6133a181c21d07aa011402183028d1f31e432cc70518e919262e083cb0c8e198c37a871918b5070e03e8c2e819b03340e1416b86f231dc1c5816a8c27037433b82c882d70de463b83d505da10541f083fb02d5070e1ea81c3018a15f4199416b967e08741bc8c7705da0f5420a83a5074e0fe419990ad19b22f840a780b10386139456e875f02d642bc65f85bb037505d632c817480e701cc86d4379880a0002070c40101c10c0e85683ad0665033e06785d30cad080e2728b3e8003000434782030e1a0a347e186a90caa26dc4d9861e85771e143b1417995de13945a8400184061d4c00082d701271c345cc40018ea61ecc10183e900020dac39d87bb215e024c386873081270014347400184061c3456d868f04061c343a98001000a149c39c87570f0a04043d989b713662e6484682e703fa10040498647050e095c070c67721bd024e1ec86f90d5210dc3b8400587b21cda000c7530f661a3c1ec820307d20c54080870d0a4e1cdc06b8adb0e720aec07087570ebe1eec19f87850e760de43d387a521e6024c184833f0a4e0f6437583e9062a04045ef8cad173232f484684e504b2422459e82830c8e192c0d8818707fe1be410d877900a60004002842f02f239c2070c10107b21cdc06b85270f660fa439c82bb0ea21d5c395875f0f121eec3c280e10e75038e5c28b8f16f602e439740e18356149c1ec83e90dce04044d889b517be32b45cc8cbd187e4234272825901060a0c8448b3d0662037407080e3041e1894323864905f60c0c1828341066a0ccc86882af0bde014c2cb86690cda1364309873f0e4610bc74642bba15e1ecc24e82ba8f6f2bbc0d48b2e8f670ef41dd8a828ea70e343a9479387b202623a9c68f07b204043a9464386661984321478f8d7219a4381468f8d1e080c3c6c70d19a91d6633182968407080c34787588ef30ccc1da820f04ae0a0a3b8c58f21a91d6666c828d1f861aa44df89c321cd163e13385828b170734275c4eb211114063308fc283a7426407281d30b16075a27fc221066512561108338857742bc24a83bd011e1e0c1ec8739170a1ab405b82ba893b053c0b581bd0372) (ReplayFast.packedGroup 6 0x6ac3978319038114ee1ed853a8a9f153c8a844e587e61392470c69d1819226617e882a91270ee41964865835e0162431c3ed07ea310a42bc25907821dfa41ec3c50de920e61ee83b4906708cc1c3812490570f0c3fd866e904745f4263433d804a007c07f42ad872e0bec19e82ac90431a8465f478187d61e023eac3eb05fa1a32345c3c30cde430c345469782e21a5a3e9c7d317ea1f545f647d390421f543e9482198ea0dbc61246ab86220d820b5c5930d5501de03b816a802b008c00a80d290370f3c3c642a985521c0a40bc6eb0b9a140c264855a81330f7404c480fa16219ba406c187185d202e27f89b88ffb1d4404747fb82aa14c23fcc04301a51fce32f82cc8fe3197c37b47d586da0dc460b429388320a4a3e9c373187d1f2e1f183e918850d661b6873a85cb107c211865906b105ee2f18ccc81fb0b94870406982f601a407e47c78c8e410a3e2c3f707070e0c20a479595be1a4e3868ada8123174432f809083a7174432f846f03a518e63868c1686330c8418c87950505012e02586930c711cbe1e0872e8f6f1a4436646138c161edc309431b86360a0a149c06d0ff60a4a1d6c3f50bca182c0ea80dd02e20eb409547b7873e1e361c7865a8ee30b141c383ad875a077a3a3c67702711cf618781de8e770f8c0e6472f8ea21d5c19887850e470e5c18b828284df09bc1cc471b86a61c0c113866902711b1e0c786978bd644e2345c15520dd0b3633b82cc8cdf0f0c2dd8155037912c61f684b086ab05dc2f183551efe075232dc2e90e75174e05c807c8a63430c196407d8b820f2c03e80ea899b009400b80d2894301340258332847708ec0b58c42847701dc66b86bf199901de35e86c51991000603b85d3000225444aa823b099901de2e9810100ee07f4298838d094114c603b82e70202174c000895503fa13341ec86eb0cb61bec2ca80e10e5a14c41d686d10d31196e4aa86eb0d5214c617384010a62038232cc0270032034231ac2210e7918ce2f283f503a918361ec86ad0b9a1bfa305c3f50c65174e03b83f9099a0f64174838b0829162e33b87c68a230f8c20544cd899a0b9c03b40fd81fa1442266c38d0999144633b82c689ff254438489be89f7099405744b384160824162445188a212ca26acff91f120a0474a44cd899a0812250c3090941133603b83cd0e7512ce16390e9047200aa254cbdf0b162e6224ac5cb1e4d08161028494893b1c8c397810302163a6a24accd908f71e3463b4205840a1c2432c4077871a01da1abc50b0b5505b61eb816d09fd0cf6113835e81131354239861e80f3261c4c5802a80ef01e40448001011225444aa807704770a3435490e71f8501e603c81e300ed08162598c78823711bc278847d09a901e603c808900ee08143e7823b02360cf40008b16867b06b412c800106ae31dc63c82fb0dca0f24142c08309c90816044820481c713ec0718bba8237022434d811a84772dbc5cd87091739046e03b83d700f200040b18c7717762dbc63c86e50792038c12c83f30476316c2e981e3039e2c5c05881ad0c6a1392044c1f100ed020e3b2839880ef022419e82f700ee020c1ec86fb0ba2149c0448a9300f22a0c20a83fb0235038e16a82d316dd0226071808900ee0f6404185270df21bec32385d1050a1442071c205011301dc1ec80830a4e1be439b86470112038c142c3c7016e0b4c12c84cd02f3183414340e38112020c03b83d90df2191c39b852700f22e741f980e30ebe07a40bc40e380f21f34071408980ee0f6439b852700f22d4405b84cd0ea21d5c84c87850fae07a45f1808300ee0f6437d8737179e1be4323852717aa01e45a889171226165c2c98afb0bca0fd40eb80dd08f60cd41078089050911ee1d2830d082a11f434284d48113043423d4077811201dc19e437982ce1252044c3790111080e278865a83a7195c2548175809e445a044c1ab010601e40448c7717762dbc37283c9093e02dc16982590ea21d5c3c28283041e0ce40b3815d02ea0cd41cd895112aa04043b8417585f60c2419883eb184902261e6817503d2020c03c87cf0d8e0f1c169825903a60bec184808904b20f1c0d586e706621dfc3a8875f093e080a0e9c0b7078e01e419a8337041e1f7424e408999b21a5c5a081d30ea1020e0448083067b0004556420580022eea041c20501120cf4288825905a602dc1e386a90d5a0f640d58315000225544a88c7918ca1b9c1f981a90ea21d5c04183310f0a037407282fb050e0a0c58b8647041e11f419985ef07b206640f083a721a225444aa85970c8a4352288c07909af2dbc1a0c09317390cf65dd822f97c61c345ef420581120cf2041c3f30dce096416987510eae42bc395878706621d143c287bb05620ab41028117050e0a0c336866b00be1894019821b0ed2201c11783050106254c38d433d80021a3c63b423b87920a3c41e8492811307a403b833d01121ab41e680790e6e182c08dc7cf05a608ec56f8a730d162b0c27280bb0ec61d1408d84df156d08ee1fb810101ae1f3c12c82d303560f1c05b8511047613343a88787055a074c5a08b0f0dce0d0419841d3a132074c2728c42899b0f1c0d484d6847706ac3e780e5099a2d0458787b70dce1af43a8833105ee0d041a18e891d4608ec7364089867a1aa43568bd5152606a43a8909915f62f8c1fa86330eae)) (q (ReplayFast.packedGroup 6 0x3874120874f1c4a1cdc151806d0b3e180c40881010f5a034c70447258c461c9240cc63b083e390c31184211c9609141258e251c3a167c13e88110ca11c96020827d0ca22064392871e92f31f0c49b89b70f8624dc4de8705138525c61e7865a926f1fd4495c9c90e0e273a3fac7110e162752377c6ef12551f0e20f842119e61f0c37787f508aa117467885f88feb1f0c377841f084233cc3fa8cf50bf11fd63e186ef083e108467987f50bf11f0e20f842119e61f0c49585f9884610942fc492b8842107c4958e431c96114c727492b8842107c495845b08c2411a495c421083e413c22b90608f87108420f87f519f5049e2f481268bf317ec2fc85aa8c1301b41518609080d1bbe3778421083e1f0a43cc2a30fc71f8c20347c38f8638fc22c8e408f87117c22a8e488ddf118c377477d87022d42299c0b90a651dce43c800112551bbe210841f08ca117482246d38c361ac4369897d12ea1c444bc46d3810a108420f846319ce41b43b986df1391194e81185471ec5167e403806d080d0ec631287c921e6194410b86f1062a1ac21b3c5030f863b321b0c6ad18990b7664c8707192d00d6120824b040e169416e86d30b3e093437786ed1a1e187c1b08dc9006a33cc37683b11b1a379c8b1877d06ce466a1b0c36108ae24da1d8c6cb031e1b321b0c6ed1b1218dc1b08ddb0d961b3429f833f19e61dd476a865286c30d846c442dd8da609341038d0f0b4a33dc67486ef0dda187c1d88d0519e618dc03686ed0d960b7436643b199d20d861d583b10d720d241b086d91279169637786ed0b491b4e3698d0f1b6d1b4e1268cef0da636ec22b82070dde1bb430f89378dd625f44c0870512f11b4e37786ed040e1696210861e8b3f081c1d883ab06be093436986ef0dda343c30f842119e6167c2d284210ac60ec41d5835f126e25c44c086c51b8a366c1a38d6899e733cc67e8de108ae3742679cd1319e611746e44d1388aa118c67b46d38dde1bb42cf86d321f6187a687c6ef0dda081c20f861e9a1b18dc1778d0ba13e011a38fc27d0e3d342613e8e8292430d1c4904d078ea206f2681c06d0546101c2bdc57b05b133fe8188455205133e60208fb499db435c10d4773a0d21bcc836444d8ee61132675c00920720c9c7994ce7a066409c2318e34901f203c2054ce59f3211547cd4ce39c66115471a4ce188ae3e9a2cdc59b0bf9337e3798fec8db70f3c36d4cdda0b21bcc82a4c8d8fda17da640c5c5229617f2631c3d30df1313e2e1909a989b0c241c08fb0975b0f4c39b4b818e162782250cb810942197c25085b5175a27641e982b717012eb62da870f13c907462f881d08cf30f0c0de44fb975a134a066c5bf01990c661c3831886f30e341bc417f82be05fa07bc0f709f5163e33c858e842b0f1c10a4a2787da0fd45da49e9944e27a47e64c4b878e06fa61dc4dd18ad30de00d801101b10c2e0ae830a981b17742ef85db16752f3e2ee85df13e518fe072863e97872e8c3248a88820b12740848105021a381a5e0c5eb0ab52ebe08a81131bfd168e2cd85a280ff01fc87e4a3f947e404a5d6c44b21f909a613486448567187c13182b2947f28fc7884b8385a62dca5bac2d505ae2d52406c3ff101920d61d2839b066916ce1038b74894316cc2da89e28447034c111883509412e062da85b113b92dfe576870b16b11836330860c96ef16d43ed486d90da1374433463d87aa088c31e832f06652dd6105829496cf16c42d78c5896c7314c3858c5696b3295426e8a4a8617142c1854a8b951629ec16a8a7895170b5c1698a8a951b2a342bb8a9496a3063c0914b4d84fa09ec7624667a286199a576caed148d2d2e35e86c518dd2d261de83bb15092cb65028a0f05a228f258fc3f707f21cfa55fc5b50b6216bc55f4b15962a15b42b98b2c962b2cc42b28b36961b380c71381131c6d0cbe1ea832e95f32be42b6857319752be6668856519892bde7038e51090a3902267c593099d29fe1038a7e95db137452848df91be2164168885291bf0b5c16a88de95d7313c2bb8c6e819303240154ae98c32199a185c30b1b512b9e2d985b50b622b1a009c013002203fa553c5b30b6a16bc56847298e5240da552cc5d16e208f4557496f954a15dc2b9896e954b25dc2b8899e94ff082412a4a7d82ce015a539c3bd07760efc54349eb8eba07524f3c9e713d527de4fb8c6f0ae6318a521c4e3190d15f685d857d076929068808a590aee290251fc109021a393a4f5cae915ee0b4c4f54a27854e0a847f549e98556407a067c66309e2033a267c597099d02d610e80b493cf27a457382d513cd27a616882d713d1288e74e82811f2127ee4fd8c670ae2314a50ac3e306a5281e7e683471ec527f67fb8fd7054640fa4fdc5770ae631324fbc56d0aca319a2d1c5a309b127d678081091c7116f619b86910b7927b62ed854893b719bc4c5d17d0961245e30d86b2855f179484c88430f0e075438182af02e23eda488c3e907ce2d02479c5cd09221bea476c6a11055238617e885687070f441c1482191c2208460c48e18d3e23821d7c5cf075d01c603886df0dc63c52038cf010dba3c12011c33d00e2187a00ec023003a03fa038c071004e03fa475c32306423cb2472c38d0442027c12a435587da0d5239ec5cd21a114f61e185bb0a791cbe0d581ad14e50c660c0873c8383) (ReplayFast.packedGroup 6 0x3db479b8347007a0c84676837482630104030841f08b2091c7ed86370082108420f845900c2094c67f82471fb606740d08f6f104e3ce2036c061034a04c402080610842107c09b824d048e339403690271b7236ec0ce85f903423cc428a81390ade15ac4db41398082052c2bb81388297108420f899d06ce26b2036c687083e11547f88fd3033a3da42a181a11e5e00f403687690d0240b4312871e82730104210841f136e26bc2b88367134501b631b806d089904de204841f0d0e0934123813708aa3f1c31b819d1eba150c0d082311e4504de210841f20023e340ce8f5f03423c940a0803f06423a043a5413180820184210813108aa117c128825320121024818413180820184210841f04a2094c09884092002116480141318842107c67f8459204d0106030841f0da604c412882530c6204e4204841f0da604c4020806104a604e41288247026e052c4ae861b12ce1b2c382870b12c2255410cc5c7042f179c2fe414b80c2107c369813104a2091c1298139008204dc7ee824d0b3e18c430d821702961b7c82c82190f8a1b3210cc3d3079a1ac210bc41f00c21b4c098824700823f741298139068e18ba0a5c775127a1dec1fb87c509360e0c1e783d306ee22cc47f89c9064609f413d807c826f107c7ee905b0db20d244ae893d07ee425c3e240418da6114c098814b20e2018420f82471fc618dc036824d0b3e010431582530272094431880190c36009c33d813708120a8c2038d030c061ddc136827b020243cc7618fb50436035483a83150cbe1ac20a5c6d30262018420f824708a63f8c1298139049a167c12886310f561da4403814b033a3dda09cd02b08a640d2098c6d300c2107c340824d048e094c098813920563f5c81e8f9f0f561dcc03687691e02201c20384be827304c4030824d0d021b4c10c81391f7619f43048fbc827304c40308253049a09443408409042e04e413e895d0db623fa09cc2170262102410c806104a6091c340895d0cfa04e483d82a31235085e09884090da6086431b806d042e1a0430d841f0db219f4116905520f618ac02082a3080e340c301877704da09ec08090f31d92086c32c83151f861ac2116c67d0da608640988061049a1a0430d841f04fa340c84087e30ed2201c35a421982620184123824d04a21a04010841f004e3f747c28fe90c4609f43d584090eda1dbc40a879109360b7c16c8101053e086433e8feb13d218ec3d684331dd21944748847901fe1bc438887f909ea07941024219849a091c7c2837d0642068478f4217826201841298247049a1a0420f82191fba3f5c7c28fe91fda337c31183230dbe085c3b787251052183c352421982620184129824704a21a04369806d0c6e08643bb82ef0f8608b210cc253049a1f2210bc2190fde18a413e87ab042e0c8c81547c9a1e6107c33e87e30f923eec304c63b0c111f2687982190f921fbe82a8cf920791f2687982190c521f2413e863b0f56337432847e3a0ae3ef43d5907a8f871b4c30d86b5a31a1dd225fc4bf207d086682c87ab20f904c60308253048e09443698ff71f9a04c43b488070eea06745034131883e01841289005049a3e440208681203a188c1298ff70c36011c01f82191f6a086c1368f291d3a408418a81310cb23f0c0b286b48f5709f4023422d880e08b43e187ab13fa12fc78047c3a10212fc78b477384fa3432317c19d1ee1182631786088e9f067403046ef9d96151c73b46d380c2108436982471fc11b4e21080610da6069481946d388421b4c03086ef08423eac20f9047081206740d08f751e820d1c01f832121ae0dd2377c25120151b4e12680608c63404c22990048b3f108420f87ef00110ec613d8ec8826f41cc229905680c30ec420f859f0dde1a04343867d102204dc40c82410c62115c0308fdd20aa415c31b88788c6310847f0906920d6017c15186310fc504de37784210b3e1a1c408867d0d020ec43e18033026e09143a7840911d21dcc22b862b20d241ac10d827d0c761db439287910de20b7c369893700011dce20f859f026e09143a788e90dde1a1c4088409006619f434083b10f86415482b862504fa18ec10d876d0ede20543c8849b0ca20b7c37881010ee61fd41be41378b3e00cc377841f0d0e204433e8681076224ac22b80611fba415409b90569257108420f90471fc241a4835805f04fa342c20348e9862a1bbc210859f0d0e204433e868107621f0c1b5840906460c8447484570da641a483586f10c761c92474c61b083e416479d90550d6614bc358827d208643441ee88e890330ec42cf8421083e33847d548118762167c210841f200a115c805474f8762167c210841f2066115c81543b18b3e118c22e841f08421bbc34086870cfa4124800904b0762339c210841f048a092c7ec8fa300be00cc09bc62504fa04dc20343b187621f0c371892b136d0ec620f84210b3e117437786810f860ec467386e30e9d0ec62cf845d08c6108420f86ef0cfa412c34390010d021f0c20f845d0842118c824863b0c361d3c122824b0dba3f647d1904d00be09f41d88777080d167e37787c3083e10844bc859f0d021d3c2bb86e319c60e3c4aa870d13851d3e4db857113461734821895d0e1e273a2cfc9790de2108420f86ef0032009c7218e4b0d021a1c33e8fc31cae38bc72c862f0c76206471c84090e4a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104416242818502240447d871103f623da140c6590502082c00f820d058b0ed40d7812d00150a061e883cd0cb20b14096861d040e1ac4352828109aa09f43c88e7c89ab191c103879109a90a06103828104fe3e243c8c6f30dbe2712352c6a5050209fc7cb412d802e009409680d08d4b3a1c13e8ea08cb31964105820d076a07dc3bd42c5801a42ec16286590d4a07ec3bb80a110e91dde388870713951a960508882858b003485d82c500b70824103805a858b1eb416283d1079a081c3528113001209ec0fd87aa8d4b005c012810101a2094c104820d040e0c0c0fd819d03421e4435288ab13721ddc03e46a589c6228c4bd86a500f91e46104820700123a3c7548e750f2239a23d6c2c507a2005c012810101a20f34104820d040e1a04208819d03420c0c0fd87ad1d0a3a4c7568e790f2239aa3d6c209040e1eac13d80b71f0e3e847a8834711391eae48088f70e22194a162c7ab15d213c43d582c50cb3104453f42c588220f4400b8025020203441e6801f0c3a081c16286b103d2068407f87ad0cb21ecc00488eb1fe91ece3fb810711d63a523d6c017004a04040688e5f00e2194a3d5c3cd0822081c10482551ff23f3c7c9820d034206741818f2b1eca1e4619089208ef7005c00f8025035e034400547779366249c34f89b88eeb0fec1e990ba8ee7028453f476d8b861c921aac6c506a91d7638488868a6307cc45b440d8a621032345c2fd0d151d3e00b8025018e1d3639b80d48e97224405d88a4899b005c01280d101321332286c50d10263eaa39ec96306da24fa39cc5c70e4b13d432e44ed8efe13b238fc2d5101d08c617182308da706bc37583df21751ad6104861d0d960d92352c977124a1a7c4bd46599182039448546578e1a2742162c20904160b9c33d82c486bf0824106818f120a0d7c47d83f70e1a239a329c8af016e23ea328c63b12be1c444ac463b8e2a1c5c4e2463786da2262318c09f043e0952317c6ad1b59127611990f4820b12740828baf1c26043c731462d817602e45444129836606d4015812921ed18ae0008a66819b1d44066401b8036004406946298ad21eca19bc30907020cda312c4f30cad187e2ba84290b6e14920c8c50b0322157230dc5df0c7d185e05b81790725147e2b284fd0bee18b428f43678b7605541b3460f86960d1c7e842b99ece0d247aa417d822e423c0df414382860d0c15c874d02f9076e33481da831706040c580c28567177c4f585f680330064159457d803215f2304c01911e5061600c818488a30064228411b8032046a044c019011111f600c847c8c07006439c45a1803216822ffc0191eb110de00c843682d300640b445f98032439a2ecc01921a9030600c80c08a97006488244918032124215ac0190569136600c861e8057006401544858d0e0952211c2eb058d00de01b8ef888430124221441f8dda1bac3584375803229fc30f4135826a035a172c6ed0d99032600c8299052a029c87540c38032030c064402f803200bc00542238446318438b8cb484471c2c3878c5c82971c346564127824e052c761847f1d71052e2418485209d049e8388ec90902415201fc3811dbd006600c81270a96052a013c3ff030e0e047d7401980320bcc1e78027007e07c43308bad06ea07dc1c582231e96105209bc2f70f8900660f882f7003200fe09389370295006620f813703ee049c1fd82e50c2e186c011814b0032108421184d90bb200fa09bc38f024e052c09b8414850b06b437383f50509107e1c781270296196c09bc3d3126d0086140827b2029006600c8127029500662a5867703e2107c38585f9110204dc2fc80270032034c20f87070bfe19f4210802103d203fc3ef860305b224744c988b511b202e40728e628c0719f42108021004e17e40f480ff0fbe107c38385dd026e180c33d90428c0724744c98903086a23622ffc1370bf221b427084e312d9107e20f85f983ee152a20fc67b0a9604dc4cc888b0032009c0f888bb01a602e420f890905e6167e1e7829705320e9c1258414883f107c33e81371332138475b8ec50c9a275482185cd135210a44c0454b8a96259c385895c8a971c3c38b89ce826f13c409b8936825304a4090800a897f177c2fb449b8ce2075a226cc8d0cdd10962fb87d710050dd61ee837b0cc21cf448b42e586ea0b92181c30306bd00fe01f842488931d742fb4433a13218fa212c86711de25b44658435121d101e32f8fc286fb16ec35090a886f70f7433086f886ef0f7472e42e581320b921bac4f9026f174409b43678cde3d2428f42ef8f76073216fc5cd05b3198482140fd87f20f4c07e42318cc21122116c3df039d086e7528e0308ae3a9a0ecc2fd06de1afc1aa414b807e25d209cc5cd0a6904de211841f210904c617090ca824f13d421084230bd213440938021004e07e40f581d880db194c80540418bce156a01fc03f008204c42bb806d0ad626ba098c04100da26b42b789b680db1084212874f178100fe27a803e80c340347c682811d3100fe036804100c2108420f813108aa117c126824704a6167c7ef8cff08be1154210819d03421b8c7b98f3f068e00fc86b837a8263108420f813100da0184126824704a6167c7ec9027026e108420f819d03423db42a58f36826f107c210813100c2094c1238fd9049a167c0368421083e17fc813819d0342) (ReplayFast.packedGroup 6 0xa401987390202111c0fe402983c600a4019820d040e0a4c09283d9071a0cd435680790d0e13844b78ec2824b0b3c1738079086a04941e383bb113d04962708435024a227c4b18923121a06ac1c98b770dce0fcc12c872b01ba0e6417e880d12690496104820d06be1c3c45b8931042a0dac092873c80f30e244a1402980660b3c39c8101002e007c0148025000223dc03c892705ee0f8c223c6831f850f8e4a88209041a07f445583e3042a0dac1b6812512710f8e10683e307ca24e4419891286b306841ac443591ce1c3c48243898e1e26521acc033034a02141678739071208b41498359023a10d44c384e312d110d627084df12e50d6614987390e8642bc21a8359124e238c1c9889a886b261c45288f10b6a312a1acc7450f7a1d0c857873907f622441ac843511550d660808209041a07f444f812506b2227221ac3d3068a196c44688950823177c21a43fb8786023a1c4c20d040e111a149c2930e950dfe05d908886bf0fa41f2891e869b171c86886850cb90d160d886eb0ee90cce30d80e50ce10c5e1de85bf03790ae681285fc852702dc05c88f084eb208c24f41ff89fa0d9a0e7c37f093904b609689d10e26272a096c70d0e12271202dc27500b604b44ac81f913661c3c4e5419785a2102a096c1cf025a1874850812d070e0ae40ff829304ea073c0968ef7071a065a181c1770c51065e014801f032e07e41818717135624e435f817703b23df42b689268573073c096861d071a068c35985cd0a0614d43758017057107fe13a805b03f207fa15cc43f00b20e8439b429383ce09d6019805b049f09d442f41cf8066093c0e781e703d621d20e7c2930e2e073a149c24f0066079c43e424f839e00cc096836b002e0e1c1c681a3049e23ec43e88d503f207bc4d988af0bbe16d431d897704e2263421f823d09ba14e4857896f22d509c62e887f0849f09c4149828d049e1c5c493424f8572093c181c71711a1093e17e81d9049e1c5c455424f91da093c2e685370a061c5c4d5429383e607e442d885d109e212c17e81d911da21cc627886e84e30c5c0fc827084ef0b4410a42718e26220a127c7171335073e019812d00b6256442f81e7118a0dac00b8387071a068c0f789351246227c17e81d911da252c4a385030a7208ac21f406f816e06e2019c12d071a0a4c096836b00b6067c0e7803312b2248c49a889f05fa23b44a3806f03ff0e244a8406f926a248c4ac861d03d623140ec894b0bce1b3489c40338202005c01281cf01a204b414981a3033e1dec1b582090c3a081c01988fb127624b432988af07760b5c1f1873b05fa344468b8e7b1d12399468a8e6d042a1eec1a881550efe26348578ea3133e09dc2e583930d9e140c74f89b30bce01bc29a40338202005c01281cf01a204b414981a50346067c3bd870d116e07fc1048207002e187416b80b71d3a380473d8e891cda1b7436b8033068a3a847518e990d621acc36785530a9a173440b8535020a093c21f41cf825a07cc0d1830300b6073c1468271062f1c5c38989b8839f040400b861d004a1ac41ef85d50e9a073a181c12d0526016c0f181f30346040400b861d004a2564491893512a223140ec894b06061ac435983df0baa3f0c1d79149039d0c0e146865085270e1c09642718ca226ca096c209003e0834103802514fe06843b9819d04e204b4092830303be1ad41cd88df01fe0ccc13a835f07760a4c46a8919139624b412c828501ca3b7418b8eee85270e6c38b87130e1a26fc32b89310a621d3c1b980b71d2904b6096827590fa1c34443412d825a23ec0ffc70d120904b60ce82090c3a0b5c0968411127504b616b83bb033a0684104820703fe04b414983e306e23d6c0e68d9d1b423e247e28e95069a1ee413a833085270b5c44e80b71d2a0a063718e9c83ff07cc15c82d707761dec104801703fe1874103802507c60dc41408f211eb607346ce8da11f123f146d186cf028200f41a687b90662096412d827504ee0a4c74a8ff91fe6071c06a84990c8109c653f819d040e1dcc0d0805b0c3a08344ac88e710be0fec49a84d504e20e6c19986cd12c6248c35e836f0c1e1c2c0f989508c1f239c096889f016e3aca138c209041609c226ac93510be082430e890d05a61046366828087f71dcc42f8a7f033a082400f820d004a04940ef88c501fe243407282d31dde1b8c77a43898e16258a116c5d504590ae638b893885030a041c482b91eb50e261a8860f1f890a067ff860f1ecd066e4e287771365016e02d82810736083410383890666068453f405b85020fec02d83f9117e22f4460825907820fdc46183e105fa236c3738659109e07ec0f888d1111a06ac346839280b70a041fc83f707f6082400f8207004a10444988905127e247c02d838f0cb203fc44380e505a63b747708eef068e3b5c190819b1d9d104614083f9003e00941fd81f701fe06b41fb83e10d4a07ec0f8864309aa1044272887d0e1621d2208c2fd0dce1d7c42b84108c87005c01280d111c6216c44d82d301ca190a352c28107f2246438581fb12251966050805a89ab24ec3858938882323ec38588f687a319a4344428183f60a043bb89b3058b1c144df4281850207ec37582b793a2271438589b88503005c105801f041a009414083d30da60ed4006800b0c8e0adc06c428185021964105801f041a)) (q (ReplayFast.packedGroup 6 0x107420d86e70bba16420f2c907017a08f42478756818f031c4da80c713820cf40f244878162024219ec1f7018e014c43b833d0b8226ec2df8bad13110cf6063833d0836107406389c10dce014c0d584870f521d440008929078606fc05883fb1312431c47c85910ece139415b8914890f031c4e085e50679119e029841d0a4105160a287e90eb619ba212c5090b19106617e836f11d90cf60f488d2828b014c20b841d02aa148a081c5cb0205014e06380531382031c02988ad0986014c0a241e58e1a254a029c41900a6079419e81f10e1e25242b88940867b079402989a70ae225fa105ce411e12042480141f5889e2f020f2c1f5084a079438589c683cb014c2338425099a17743738417083a106c19e898f0b621c3c2fa8fc312b6191c0f2848711ae082c3ec44cd8e161092233c42508ce07c4387895a88cf07c42b684d4884b07c44e6871712c907d6383846680a7014c0fa8425099a1c2c0f8895a899b07d4387805283eb014c0fa8424898707c44a941f5818e07c44a98145818e1c344da4053818e27044e68425099a1c5c26c85cf13a625947e1828d03ca2eb416c864711ba265c48381ad0bbe014c0fa888880a716c420b841d0836138405d81450986014c6e744d98e2e10942668417083a106c4e98965134e3f0c14685af175a191c34d89970a361f9c3eb848703ea138444444d58e2e2532266c4cd0e222732266c0c71381119e0f8871512c9109606388ad083322e438588b0828b16c420b841b028a08b2105c1ad0f51051605884250911031e06381fb12ca031c0fd829d128a1b9c0638941099a07e40f58861118e137c2f285bf020f105c20e841b035602e40a2410388de20b428181b50366040c0c6844f1d99040e0b48025087214d2063c1f904160a74063896b10d6261439285ad0b8e17242e18991114e260c2b3810303d62332081c1ab077e1b9420b841d0832106c1f385e3020e1ebc3d487970fa21d443af846701d6040c0eb420b818e179c1058709014a1ce44c8420b8bce031c0528996818f13d406385c30cb9031e0f585330416233c06381f31151031e2f281ad0dce107420d85bf0f521d4411e88f5018e1c244d2420b8a66082c2db841d0dce106c26c81ad0bca1ea43cb875f0ea214ec0fc84d48a77182c06e85e50e6618fc44b86770291135637384d50e12221226cc88f1192136429d453392fe082c45c84d90a6509de1f2827689b3137c26c453b83f22142299c1f9111114c62e385fc8a431a841b344ffa15e1672276c5951781123e3eb848e89cf1f8428d44d9882e106c39985bf0a65135620e841b09aa16fc0fc87a90ea2031c11e885489ab07cc0fc884c828b05142444107835a107420d85910ece1d6c0eb8107037d13360f981fb114110de29085810a490816102843709671c5438b870f19b510de102843718f61c2c63f449d8e2618aa248c001146d11f60008a68886f1c1c3888c7c881f0fa43738259077613b2200c25f073a0c3c14a81cb009a00921afca43195d0d366478571197101ee03d90fc824720d40914021969a0082162c821182e32f43518cd4856f198c09842298b7e1f6a0c5c2a100ca08a200bc0170315032600b80c88187005c06142b5802e169200cc01700310ac600b8608830b005c0c2411b802e046a044c0170111093e00b847c846f005c3014209802e1682103c0170bfd076e00b843682d3005c0b4419b802e17e2096c0170bb1030600b80c080b7005c248402b802e0ad2014c01709b1009600b802a804720bc37d4017804607ec00b805b004a00a415b4025802e081a011c01700b6081c0128022802f0be400b401f817a184411e4017803e19dc17480170336052400b801f05d2076c0cd812d12c60b8c473885f0cee082446280dd0c161d7c857849f03e6227a096c0170259082e2e48724841308241058401046d076e00f801705d2008a00fc2f1003d066e328880a803f0bdc00f402983361ddc162401f802e007c011c12d12bd007e00f8017059e194401184fe804b04b44ac870512c5008e012812d11ce258c0f583f304b2186430e8023118a0394272875f0ec61e0c3c5835f0562076c4a14025921a1c2448f401f802e220c00f875d10bd007e00b8883110e1c1c00f40178052005c207824e803f07ec43a4017859e0b9c17b86d3099a00a41788853093a1bac00b820b003e009425983d90afa0d3425544b390be216c1b9887c893b00a442f885907ca1b4c4258215012221a224cc401046103ee11a80fb058d124e65b808f15c9003e0a08063001d0206187814c80b3016404041cb85c642e2046c463011900860108e9a8097072c025443587fa10d2181c3ed06050df60aa837c87070bcc1c142178b86085a0c8c5ed03210d861ec8360872b00d46b742af87e60aba0e0c3c703810ab61ca82ac88a317ac40b443589661142044c5eb01110f8e0b3863c803311f400c438987221c8a1c1c3dd0e610d7e1e4849286b30fdc1c14345871a18d219ec6eb10c90a6e2f5858a8527059429d420787ba081a118c6eb107108361b682fd1125081e33085b2838b0f74118412586da085203cc0b9066500a601483dd0202082c103866105363f0c266403385aa0cca014c101002e009401480d501a2071439b402981220404375803306b200a41e98345081e42ec2cc90430d0a0ba419e84e68053) (ReplayFast.packedGroup 6 0xe9c1d5867d0cf61b6c14c804d0162093c06982410a1211d42d584d10b5a129430e824d026200cc1e7841507c207c43e281e900ca15ea0ddcb4514ea18f4598418b978e11245914065841600cc202826d147e1b8c0dd87b70aae0dec03282dd08c6384c70c818b1c4506ee37185f30bd615740b887310c86197432b81d50ebe42bc27381bb0a2a303a32bc6571646113459847318dc617cc2d081d50ebe42bc39884630232388c72a834917651cc664c87070c550cf61c7803285c315cc22442398e0e32ca08cc61b01ca046205fc239067a00bc1da408d85c2097c1e7808c806300340188647017d0cf6188833c8e471a8459947218dd6173441641398a0604e238ec1091e2515ee77f8ff5021238da0c5c2a1068e15ec0c546858a121b32081c5eb020519c60d381f502d1153e2f5855d0d9200622a5c63b09ce1a120c9c01b21b6069c31880b50a9d02060c98080837f19c407581bf07863082064c54b019118ee5d48449160d04fe2eb80d3220e04fa098c4e109c6180c3858c84811b04c431d829480cb40648018ef31f9638b4032808c8da70bcc01945138da6144c28a81a11e891b4e82981a10a2e3ce2367c1e9006511262ef84490c351afe5e5870717911ad62148b24806717c431385f100660264102403380661aac356c37b0d520062019c0330d560ddc2e6837b0d3619847e1822309c227ec356870b156631ac5fd8c5706ce161c22646ad97ee2abc6338c7d18a618f62ee844c80671aac3308fc307ba00cc1718677038a072c02682410c7900ce38787170d560ddc2e6837b0d3619847e1822315c633143228c1f17ce138431b80b90eae0b540198c470e8a2d143d28160878b0f141e18ab08d5717c4102444d8b6a15c422646098c12315a352c72d03f91a66635857318f918be2e6862e89471654251468b94de15dc52544bd87aa12f2343ccb50aee3222342ca950c3629d2338ca770c362a5a32ec65d0ae215dc567465d956a15cc55c465995c215dc55d4657960215dc58346538b6a16bc55546519842331c3378ae48c8b307c662866f15c5126612f84988c8719842e683dd0dfe1a9c00c463da2120b1a31dc04d22110d5e50b83568c6b1c1c634462b990e2aec1fd8bfe8c131c1c62a44738b9a11cc23a805b02d214da1abc60914b106ce0d983568c530db434545b78b6e2cc230ec21d05e2425230cc61917ee31ec3518c668c3344745fc869d17e5185621f83ae8c2329bc2b98a5c8c1f165470d460994da1a8c50d460389c613846444045808a08b22ffc5090d3117e627080328b6706342d941cb8cc2072a2faca770e1629d22eccb1d0e0e2c6a2dbc6a30d3a2c1a2d9c183004916962d28a6f0e2229c22d2c7070e1629b22d0c5a1168a1c445a345a18e0e1c2c5a1454d85e61f121a6c4170b160b642e682f30cc2167404c853307a6098c3e290e3074e0a5410e85a10b4a0d346198c03194e106464e434d8a9a1c2c1a645a599562be42a6c4e10a9a17dc2ee8cd1197630f420c8c148b432b543858ad88a9b200485783fb0a9a30522cec1f10b15164611983870d5505d60ba88448b17105c39c858b18da33343868cc885770aec272411b88de1bf408d458b8afa160638b870f19a115f6639870b18dd154e2b98b8c8a9b1c2c609453b81ee009229ac78307720f9412c831b10ad084e1088213098514ce2da85b11581148e86e878c897f0ff47f74417897e07ec25f841704c631c4669853317ba07cc56b81eb1672148c3998751213219dc30580dd029114ce66981eb167213943af90af03e62b5c3998523853a32a2273c3c3037d12fe20b840199961004669407989c201e220ec7ed0e65105e20b81fb097e1072262c0dd0275130e26184c4882f105c66487051999136631f84d5a2fa0e4a266c7c10c91014e3768f1c801f014c00744c580a61ec2261c0530e4112fe384871319a1123e2dc86a310790a1e05d825905a60a1a233c469095d04662628118883b31cc3828c6e88371adc81044178e0e1c4466844018e161c1c667433d840e1002144c5d505b1098e532828914c61ce413142898e1228d40fd826394ca297c3858a6083cb191c19a820f051105162138538820f17bc0d8871d0ba211bc37e8018818f1a6c115405380a6031c2da841b083a05144e685dd03561b9c3d487e1067a1d6c24784c3175a263c20b823d11fa0b641bd85cd0d36268428d85f5020e07dc2734145818e1c2c0a284c3091e2eb44cb81e518c6410c2e684cd134e119c49986a9049d051624784c3175a014c06385b5082e10740a2870b132e079463190430d36173426689a709aa146c17981e90c421a2446e880109b612fa0a2c9cd067a1d6c24784c3175a263c1318053047a23f416c837b0b9a05144d041e580a6031c2da84170836191c33081e484c71854261848f018e2eb40cd8c6320861a6c2cb85cd0c8a098c29184d50bba1362291c48f00a6031c2da85f30bea07dc27384cd139a263c3738106899b133406344e7818e21c42b9887e89b3014c06385b50356105c20e841b09aa1b9c38587a909ce268226ac053018e16d420b841d132e269c483851b1e9208f2266c5730e16269a0a2c053018e16d434d812d028a24ba261c4c3018e1c4438389cc8987031c4e3870b13a5123e063848f0e2e1c3c4e6448f818e256c3858964867b014c06385b50356))) (q (q (ReplayFast.packedGroup 6 0x43a4133815d025a0cda049c0930f56079c175870d167a08f43a89099070e0eb2026c69b0b9a426a016c7ab03ce24445a08cd7005a306c1b08cc107020c241fe8233039e077c64a877d0d7205c43b18ccc805b079c5ce80bd12220bac080831506e6085405083870466325412a8055044a00b40268ea51c063a2c22b846104f23a9c75484b91d5d007e117801f0f5e024c00f87af0d261ec412c83bd07ca09dc1b881ab0dce079c11e8b3d0ea2426419883430c651ec63868c3e8d271ebc0f786928f5f2e740f78adf05a2310c1f28cd706e2085200fc7ab0f5a0d043d8801f055f1c343d7401f8f62096416883e5047a085400f870d0ea20dac3239099055e182c33480dd182e0f6427b816b21a11ec63d88c1a8f67079c5a047b187b2007c32386f90d520be42cf47ad86820f9416882590f591ebe0f38b3c8f5b08543b383730dce335a3d5c1ef0f290ca60f7823d155909be2df80bd18961d543ce872b06da0bf4194826f042914f61e1853d0d421fea3d3c53d1e920df204bc097004908360aa820c82bb05740b38024841b1a8410647a5931608f23cbcb6f017a2ab23c9c4fd0ad214823c8cc1702aa32f23c5c46909110a8e42387a10e060a8c1a9477ba2fa18fa18ec259063914de2e1853686ab0bf41aa477787b21bec86886a903351dd615387028ee702f43ee823c8ecf16fc05e81c10429103e168836d05fa103a3b1c5670f251d765288ca1170e06a4562474f9712431c529474d96521c2c595419787760f940cb465789c2112221ac6770869155e32b87070aad1d2e2af870b18390da613283688e87099c158473d8712215a39dcb4b0d76309a398c0f30cee090421146ff85ce01a236dc9f30e1627c2369caf10e162bd2367c6850e2a2b920adc6cf02b62dca367c70f0e162dc235fd17d218d16362c687070e162e7a346ca050e16280a30bc61709190da61fe90d8825708cc1b4812a80cb00d403245d98bb21c3c38a8b468d0b2ac43838ab28cbb2d1438b8b1c84d309a4559465995661c5c571424581e619dc12284228caf2b943858ae08c7b0f4c32d824b038918ee1cf90928c6b08f426e8c8c8c632f4c3858bd08a2b1454388870b17d118b6564870b158918ae5c5870b170d185e23481188be72a2420889e48b5713742fb45a38d52167e27b824f0d1105e611e80bd02f10c761e4864d0dca08f405e87510eae01f41988785063916466248711188d16365d087111745157e60f87111841155e571871115c9152e0d5868d218d14be0d590c7078e1a32295c4dd09c22922226c4dd0899147e1f986e711c108de0ca8081046d134657a823d14ed1296096858c892b125405c80bb14f112563df89d688ef18b44f280bd140910be3018b5884530b5c11443a98bb60ea2216c3fd0b21072e1ee81ca869b00cc1a641cf87fa073a018c10100610ea62d7851e82530ea4094413b8bd204ea01cc03d00710f161e38616806f118c01b43a58b6a17da199c3dd0cc21bfa176c6a703750b761ec812d0df50a4631a8c6a84d308f45b9420b8b6a16c454741bf885e10b426141bb849e02220c9c4291e11062e559870b155d056e38b8ba0829b2e0c5df413f88ee09a2028c22500a2013411640458086011208cc5eb0e4237f205fca73078a2d5a032c25f017d00ce019806505be0462032c03305e60f3c032838b082a0e9c08c86610c390196032803303d22f3c1e782f30f8a04641448099027e2dfc3858a5913c2286c2268a46827f29bc52e8a1f13ca106451741198b4a0196019881b00c9032654b870b152901c683c82dc80cb019401983cf05da01c40f4801d0026198c00c80c90a12034a038c065013200cc36785a108de17ac1e782ed0f8a0e3c0f88415074e0ea41d58495154e198c27880df0db61874058824d02b601c427182dd0e161292038c071041628fc16e852b08c60462038c70b0e22326c5f48577089101962f5803303e20f3c36987c500ca17c487183a5074e0eac09f814d00e104fe01981f103d217c487183e1074e1b4c1e780dd0f4e42b414c866115ce16842ef81d70ebe426485787ff027e17dc27084e3190a1c441af413f827e1c2c3888577193504fe573813f0e0e307432c8cb30172139a09fccb519b6192457140718066438c1e786d30f8a01940388b1f21b6168c069c18d03e901c6019838f00ca1b4c2f581f121c60eac01882550c62006428482910d02167c06984750b56136c2d680b100660e3c36982550e6a18c405a81f103d2438c1f083ab079e1f14032840500e20b7c0c98171027e0acc0c5870b21822c2c58984191669062e0c581bb0c7504fe2f9865d027e195c0ea875f215e139c5fe8571181d04fe3858577094901c62d680b10be2168409f85df09a205c40d3852f00e217dc3ff8801213242bc2a5870b037d01c629580e506660464038855708c60b72295c6bf0aee145628a8be689a3177c26881d50ebe42bc29580e5066604642ab846305ba1c4431545579e160a8c772452b8d7e2a342bb80eb17c90a463448291020905360ce81a10136027c0a6802508ea02bc22580190a5614242ae87b706f614e409f45158e0e2f92268c449144e0aca252cc0118622af420c8c8a867b1a142af406580ca00cc36983cf03d2004c1c7841503e20e9c884867b053104c63888cb480cb1b4c0188033079e17ac19e841503e2) (ReplayFast.packedGroup 6 0xf74321835d00521a54348803f06ee16642ca869b0d12079c0f7807f080608c413080c101620154386812d00c6007a060c7d301420a5c09e821f0496132c06580770076000c81d84831d6501fe1c3812b02421f7c03f838702a2104c1b18181018104ae14b829904821b52065c5eb0b66158a049c5cd0d4e0cca03fc24106ca063c03f403f807e07dc63c405598ea2ab46128c650fa6052c5fa404d8196013201fc017007e032c332804d8ba2189201fccb1080a013200fc1ef15b5005e00b83d90e6e00fc5c281f7003e2dba01fc1f703ce015401f8c2518ea2c5c63c86bd18b617941f6801703de2ab411e87512132210c305870301ba19a4044c4f702d61dda01fc055162e31d462d81ef155a1e5c00b836118ca0e041e38c7907ea179418483d9047a1d443ab909910861e140ea860b02e203740448bbb05d60ff401f4089a132182c06e83f50bca1fac37381ad002e096419884f7026a1aa412784d30112111463686bb09fa15a42a4401783ee135c0fb81df03ee079c00b812b03de1cbc0498c75162e30941f681b70cbe13e463c85e5039e057c5dd41cf8d7a147c423870305f20f420dbc01701262c5c09581b7184a31d427b81d918da140c175867701e603ec239844a836f04ac0f78093002e2c5c39787d3177630942e682f9036e191c37b86a70b3d06de12c81ef18b60bf41f68c750782089c37385e50d7a147c15181ce812704ac02a865f09f2024c0afc2eb02bd024e00b81ef0e5e024c61f8bdf081e335a049c1ef0e1a2b7c1068be280ab007c656870d044d005e0f3812b002e015463a8bdf19ae0bac0498cad0cbe13e40afc5cd0dee1a2435381da80ab015400b8bbb02560ff4849839f0e8501563868017025617345f182270cbe13e417580a1070e08cc18c8255036e0044112401784b604ac02a8c750f5a005c65640558256096c106825d0f9e2c5c10880178cbe1734048801702660154187815f0a0d08461098c5a81cf09641e081790ee6182c325821101d2039c26142138bca253c373825903560f0419487512132210c198860b06020bfc07480e704ca1c0c336866b054e084c3b942658d721aec3638c6c84bb1c34106c1ab078231e411382d106e6065c10687ba84b707bc016cadb005a2ab2095c1f70255091612c83c702f1052e17e853c8257077c0f383c102561f4c0f7872f029631d46328c79162e2ab461286a102aa1b9c1f785e505fa1af4196853d0f321e5c421833118b61c0c12c865f09f219a45dd82eb0d11052e09581ef0f2a091461f8cbd19ae18dc0a5869b04e109163868c4308323302095c12b03bf05cc5fa412b83ce09140f781df18ca2eec63c8b17155a0bac2f2812b0cdd077e0ef825b15b62cf465e8bdf0f2217942dd82eb0cf204ae095875084b71c340efcadf19ae33045f183730d421e4c4158ccd05f6063c1c381de848b079c0f7872f0f9e0914373825b0ba2197c27c87370dee0e741cd835d04ba31d46328b17155a17941328c6d031e028417c838706c61b241ba42658b761e9c1be84fd01621f8423387a884bb1b9c397825907820b443868adb197a19bc3a88757215e024419887850f7602c41c4840a84b707bc122814b18ea319462d8aad0d421dac0aa87550fca187c628414b803e052a0d9c5eb0366030a122c7cf078231e456f8cd719820b441b9880e844f31e400f8cb0841b121c0cd41e587821e6c80b877e82570fd484c88430c1618cc06e817121561e3c09541b7818606da0e7cb6f155a1e5c0d5849680ab13cc422862500aa104c06141b7895a12bc21c8471004905ee2f2817a833742bc62581b90b0a14d2095c3fd0255013600f804d05ea13dc096c66106f61a24339812d02e7305c094c70d1835036633082f50b460dea026c01f009a1eac1bd869b06ee1734031870d188618dc6604063987e18dc65e404d803e1eac0f3804d167a1c345a0404d86ee17341bd869b0b2a01342f283e70b7e0c543868791197a324418b84290ea21d5484c87e503aa14940b885670a9e3322026c69b19ae33040aa866f192a1d542ba84290fca10da016c70d15bd007e1a0801f005a013403182af0f65018e3d581ab07760bac1f3823d0ea2426442180d90dce1794319860b01ba018c31c87b1096205cc3868cc902520dac1a583430e060cc43348257059213dc21181cf0f6e090441a4129861608f43ab87d70f0a1d443cf8843017a06ac1dd82150252149c65e89b10dce1ae436186c1069e0cc412d825d04e606fc21e84db0cee073a094c7030cd2108c113812906a503663d58c1b188603641b88cd681b308f405e81b70ea242642588ccd0eae149c27b830b07b21e143a8879f077603641138129142a1ae40e78675025a10940cd86f8839f0bac3bb86890b2a1954252819a825308d41c683d905d61bac17d83450252009413283b5057e04d4354812d033604fa09ac2fb072e0f640f286f881b333041c680a105d6239412a82a5192a10a47528c37026a048406c867708ea13ea026c341062a1f4c3d581cf03ce01343868b3c809b0fa437381ab07720c5411e82150ea21d54386879d187e0bf41aa826f066233240a78791009a10c20e7c7ab048a0284175823d0eaa1e740e78cc1041a0e6c31d420d8b9a434437d86550d4e0dd20e7cc43041a335a016c01f012600b201fc03f1f521ae438186690592)) (q (ReplayFast.packedGroup 6 0x7bc29f89f705c213f40c582cb02b60dec34d82eb86ce04b2165c1ef031606ac17084fd0a7e27dc11186530bb602f417586e70e162fdc0aa876b0ea21d5485787a90fca200416585f685d72fec3d38c7c85c331ac3858c6685bb2ecc3d28b5282c7079c5a240e78b5e039a0a6cb75029900d60b18034846f0ffc11b415f87a6196a04ec53f013903c6078815e82f7177c0bd42c983621262160c03f174d05ae18a816a80471bb401142bf950e0fec5af402180420022159cbad08750abe1578a2304fe3422157cfbb07624072153d02b2082146479a42a381ba19a43da429198ce10a462940d5834608b2055c0d5015604620b2c165075e129c1164279a22a08aa0e9c4f103a509de52d871314b1020e17e8083096109be0698264827b028417c813c84d317c4295835f14a5099e78784e884cb140c239872084c727942708ac884c309640e0425d88ee295212dcf7920ee150c833424b870e420a118c4770f4e29ba108c04f0e4d05b626a84c6806b0f5c1c6816d006a35ea0b6c38d07ae0c2418c82110ea605b401242278baa3f0c32a82dc8427084c2a9822684530f64095c38b0cb5018e095806315a9089e1098b96843f1cac32442138aca15b45c84211836a0da20e7c2910e2a073a106c6090e2a1c3c64d415182a20e920efc6cf0e1e1a120e7c70f198d070e7bb854720c106fe19e855a82d705ac0e1809d02d600fc01381bf03e207dc5d6852704c614cc60681cf0c7e1d7c84c90af0ffe077c1c98b8d01ce2de20efca8108222b020e7cb3b0e162cda0e1c1f7069906fe0fb8416813b05ac04e81f7004e00fc0e18033039e07c40df41cf8066070c2d881f10a4e077c38581cf041a2e4450184e1089215c45be420d88f2177c2d88411047a42bc4008aed148217da0e7c1cf13c1077e01985b10be6077c5028ba11726138417041df8bbe16c423c8411047a18448578801085e17da0e1c5a1038607dc2d881f10a4e077c2ee870b13e22bc453a8b31047a42bc40080e71645077e29381f1038607dc2d889f3168a11dc2688b3509c21d5c85785730fae20042fb85890d6a12220e7c4111509070e0fb8032813b02742ef816b007e07dc01981c3039e07c457381c50e0e294c563863f22fa1d3a0e2c1c51591073e0fb80330bbe07c4293862d038a1c2c3ae877b14a107162ef8a5509b22e2a0e1c1f7006607c45d681bf8bbe155c2c684d90b4906ee2c8870b0e0e31120d4c1a90e221c1c66241a9998e1c2c661417985a6446a04ec16b004e05e204bc09d012d05e63a68bad0b4105ae0b585810afa05ae0b5803f0be206a40e28223037e0814387865902f203641a64179877a0f641f885df0386056c12c82d1047a05e43a8864709ee426437c81d70d5203740dd41c5835205ac01f85f1038a18bc10241c5844617c40df81cf040a03640e241cf96ce088c2ef81cf154a42bc40089fb0b56314a0e7c5df0e1631ac1348573215e200461d85f6838b00cc0e141bf844606fc0f781c382b6104430041bf83de0d320d4c027035206de38b870f168906a6013818196321c2c58e417789c611220b5c0050d55015602a8cc50ae232620afc5eb09e6417a01fc03f02be2ea2073c57101cd00fe013807f0296145401f852702d62f5c2b88bc682d715cc0a9c70b17b100fe0f885df079a07dc2938bad007e18c40b58a0d09c217dc3ff8801213242bc0a9416b807e177c3858a97141e13842fb8801215e08f45aa854d069a2ed41f6817706060acc5e684e11411054e0a9854d069a12c45d9414b95fa1c2c57f407f829601fc5de414b8e2e1c2c5df403f8b6a16bc5484027804e00fc0a5415f8e162eaa0a5c1e90295054e54a839316a505463f6839282972efc3858bbc804f009c01f81e9025904d65b0870b16b904be54e870b154103062b680c0825b2fec3858bf68243157c383874a804f079c013406b95d615b42b58c52804f00fc0f48601024216d42f8802718fa04b4019834d219215b410280990c1a0dec1118c6b0d36138427e85f710021884035851a825b009c63e81210b6a17c45b98393016e1d5c85787d7100208141ec87370a4e088c63584e10ae60e942c4848900d710a462b4027824216d40d585f10dce17741f9812d00660f541a68027040a1c2c1bd87370c1a255c34d822318ce27dc27084fd074a0ea43ff880102a6210c3f587a9215e1884381812f13da11b4235808f0a3619b40358391058206fa013c6b9004e1cea096c5dd024216d42f8820502b60f6439b85270726088c85784e1100227ec2fb412183d20482095c5650ada2b3a090c1e30315039e27185f681970dc45f540c18aca303a03fc70f17cd018e2b68573159500fe0f3803f0e1e1c5c5f3403f807e01363878717183d00fe20285f10c4e12cc01f8033069a176c387840507b21cdc0f185270cb2088c57c8603083a0e9201fc4b3080a0f6439b81e30e2e2d24293870f05aa0f940ad8659009a088c12c803f016e1d5c2708773042a191c3a28229041e0dac37c90d1023a03743548085101a093c0e1816b0e7e121202ac5770ae6322a026ccc515c606a45d0403f84b20f1200fc5e50dce0fc412c83c1047a1d4484c8843066218cc30582fb06020bfc0b883630d721c0c336866b054e039a00bc0170cc201340fb801f01b2005a00fc017003e1cc40e2401f802e0dec17a84f70cc2) (ReplayFast.packedGroup 6 0x329427083fb017201e485782eb166a1eec06e80d9101a30e2043c01f02361c3c02d8057069a018c0788095039e16bc2b280cf0192021a04ac3db0e1e0a4c0f18095010e176405885f881e3007c08d87150e1e016c02b834d00c60c540ef85b5024a03c432890af10020914106412583be16d416a83b90e2a1c3c043849309c202e403c90af05d617643dd80dd01b2203462440f18b6a03c208dc05b00ae0d34019806302360dec33083770d363f0c2e6811d823a1c2c4fb8aaf03fe0b8208ecab3059631aa064c4e10892032208dc5f100c60812078c0570cc6016c1a68063003e080c058820d04ba139a06cc36d01e103260f185d8810b1744042408798c21c5465b405780c601fc031815b0be2081400f8057080e088c20880870e161c3c0f18b18810f078c32e40858bde074c08d4057803e018c0ad8089016e096416983c10b6a431c3ab87850506083c3a890990c361f5c3a283c50c8e06ac02d80c90446035c27082eb023a037404280570dce1c2c38787811632203461340578b6a17c4102865d101a015c0438c7d188e0f9409240878e2e30ac20c82e080af17bc37585cd21a21bdc1cd839f074202bc61781850332015c213878b010d032604481ab02b609641e085f1040a016c06486e70e161c3c3c08b19184e074c40640c98be2081439b83a10ba209c402d81d3023617bc32e408983161c3c32c406380b6022403180d905be0a241bd834d0d360324165815317ad03660f880630192018c17b81e90296177c04483d3071e10541f0801f02ee00c409b80d90782016c318849509c2082c06b83fb02a21d443ab90990e8a1f5c0ea81c504722f9c5d982dd0dce0bf45ed854b04e612342348721178e11345eb42398e1615dc5e541c59d2a04743718bb3068e2f1c744845d0e7e3a6206ccb550e162d4a031c08902ee007c06c82df05120dec34d805b069a176c55f8033047207a427082bf07f6018c22485f481b302240bb801f03e20f4c09b82f7071e07a420a83e100b6035c17a862d038a0b4c20880bb1d2a03641b78a7485eb16d417a862b07f61d4484c861b0da50bd61698259016e3a5468a81c0857f1d4485790991002186c58a85f6847318b41658ca10e1632920e2ca850e162a220b6c16d038a16c431641c582da18b42708411089215b4542416d80b605b403c8b870e160712044c51503e207a40bb801f00b602241e7834d026e08e212ec7ed048908e62d085570376186c0ec875f215e0fec11c8cb4811305dc573801f011216842ab86bf0c350226044831500b6186c3af90af04ba1c1c15f8b8884bb186c3af90af178607120bbc1f102ed09162ed84e30ad617da0bbcbad003e155c28a817703d216820bbc5b500b6186c3af90af218e16341a685b500e215ac0bb401f803e07a4118c05b0c01007e02d85f1003e189a0d9c3d3026d007e0f8805b05ea2f3c00f81b30e1629444f08a59089a291a0d9ca5513ca29742268a4a803f016c25082ed05ea0bfc041801f069a06b41e985cd2086191c12281b30dce1c2c4f08a2b04ce280c1e184e704b21f520d9c0d714aa2794502825d145e0f0c11e82590ea21e043458d22803f07c400f408380b61b6a00fc3d300b6020c00f82fb0e16278452c89db1455007e02d81b307ee0e143e282f3003e27941188a5c81070f4c16f85cd0f8e020a17fc05b141e1c2c506408380b60fc412282fb0dce1c2c5018a2b04b20f0404142fb94de0764517424580b60fdc1c287c5003e0b3c52a89e5048a28120d9c1b313b9007e0d6805b0e16294443d89e1003e280a17ac05b05da17c45d6862684d3016c217870704d10bb602d85a4812b173c04a42eba122139a0ebc2590a95020e0d68082836729443c98a4c82c7106451940f385c642fa078c3b90a210366589870b1621022657a870715e5016e0fb80d90be2081402d870f0e2e3344078805b0e1e036438b8cd10be2081411181ef15c6058c04481e70b9a2d141bb83e702b608f43a8909905da075a044c05b0e1e1c5c06c81630be208140798089183d058e2ef816281e7016c38b870f044607bc5718cc5089a326202dc5f1040a03642be805b01e31744375809108de03c40d9405b81b217c4102805b025a02260b580f30cee022202dc2230be2081417a870b03de2acc17581e721662d8c2bb805a85d71c2c55982e10d3214842c382ea85eb03642be85f1040a31f40f781e716320bd42e68377154a1d4484c860b05db037428185cd09ee0bb429642f598fa17740f78aaf04460b84175c44d16c50b2e2b281fe82672c2c3858b0681b307dc35581330a4e07bc2ed853f05961c3c32c8af901b21c5c387800505f6088a165c6ab0266149c0f785db0a7e27dc0c582cb01b303640ad42cb800a088c1758b6282671aac17a82cb0cbe09c435380910266167a165c2f50d560b2c0f7870f0cb2088c38b85db05fe15ac64c42ff8b9a0ddc0ad87170e1e0bee1758c9885eb0b2c0f7870f0cb216d438b8c1f0d56176c29f8cc515f2191427e81ff215e1a6c40085f704e2136c3878717198a088c64c85af09ba10a42fb88010c42147428d832700120a9482742cb8d560b2c0f7818b0bb614fc0358b6300b717341bb815b05d6088c32f86f70d4e1cdc1cf824f0b06016a175c5b50c690b2e35581ef0a7e0b2c2e8865f0dee1a6c4fb82e1031613f417542cb8d56)))) (q (q (q (ReplayFast.packedGroup 6 0x3f0c32a828d07be175400f859d01fb06bc015c02b0516046207dce271fea044474a40f782163bba041c08301c7001407140e79c4e3fc42308ff4816300140628c50812b001432380b104d618141da83e101ce019404a80f117322cf45ef8cd705764222078c00506e604a2073c0050c4e0254073870d0951039e0028be3173a13ac0cb40c5800a32443868c94812b00146328bbb162e314462d80e509be064a044c57b021a04547084083800a28dc50082d1141501960028a19146e0dcc533402783e207cc01340358b6e2d0a013c5010409007e0f88005004e007c0f9808900d5009e00f8027006a001400f81f303c6000418a80650129007e0f98005003e305c04180050251007e0f8801f007f1bc41024033800a31e200fc1e3000a007c06280330fa6039c3868b3d06aa30fa019c0050a0201442f0802701e2244401f870d167a2e64019836b05ce0c641198255008a10d2019c677039a1ee484c8033098103c60028027162e03ec07840f384661dc2078c00507ea31d435d83df0baa319427e856902b205c4146835d0056092a01fc005007d0316002847a803f078c0028027019e007c66b8c7916822e741b989110bc607640e68c430f72426426080dd0cee42aa00fc005004e06bc1ed8cd719b22d040e581d9018a007c62140e7800a309463a81d9162d033e0028a6a804f07cc01340c98e121c4c60f406b800a11f2013c02703e201ac04e80c18002189a04ec00502e500060028000812b149c52b4089893a021e0028490810707c45fa406b800a28dc0008bf480cb0194002800113de299c1818a2880cb001460b8bed06062c12013c1e3004d015638487131989009e0f980270de20154202820480ab07cc02a406385a62daa02ac1f100a9016e002823a80ab0014347802783e6001402a822f004d015e002870d17c501560f98005004e0f941dc805514d22cfc16a84c721321ee4205837319a90156002802700aa016c3868b3d07be1754263875f0e6e3f0c1bb87830c8e015a02dc00516820b541ef85d507ca0ee4263875f21321cdc7e183770f061ee4323840b06e6015e0028cad06fe2e6202ac0050c0e009a01fc70d14cd009e0f8803f004d01363c1873c807f00140f9840718ed009e002802703e62c5c63b8c5b146e2eec27285d50ebe1e0c7e183770c8e2dbc1e08286804f00140f981f118f1007e12f83fd00a6076c171825f07fa014c0798065040e0a52002c00503c6009a002c05b00c6007c013804d007e00140ad404d86f6198416482e3065d001602b800509c200fc02d80630a4e009c00f80f10e5a03da013c055036e013200fc055003e009c0db801f004e013602a803f0301001601f801f0be2081402680050445015602d8063044e0152031c03f003e0136026812c80b700fc3554057807e08c202ac05b03a200fe02b8bad007e0154293801f00d6009c1c581f102d6176c04e8083162a1d3427085f502a2021c3694055807e007c0f48132807f015c5d680550a4e01ac0f8838b003e00fc04e816b00c6021c55f816d05a618ac109865680c701541c5805700c6021e10e838280c7015402b806b03e202545d6808702d6016c064823d0ea2426425881b314561c2c517405580c6015c5d6801f00b60224136863d06ee0d3402a803f0b5a11242708c0b0e16301a044c1f10112018c02b83d3003e04bc1c987512132186c3c6803e8113007c09a4063803e016c50f870b1435015e00f806300ae01ac01385a080d70f34095405785da007c03183cd0716196c01f861b21321ffc0b581f10aae16d402b4063803e048202ac56d01820b7c5ae403381ba42aa00fc0cf00c6016c00f815b00660d341bd866106ee1a6c7e185cd01120474165870f0e2e331200fc05b019e1804031801f062a039c11180bb05ce00c403585d507be0a347e181e30c8e195407d86b3005610b407e80550e1e27ea07ec0cf023616c402d860109c2018c18a85f710021f3430b80fc8237177c2ee865c81fb16c402d860109c2162c60685f70ffe200484c87cd087a03f4385870f052103f632e84b118561c5c62340fb9f8619541ef82b080d7016c06780e7003e17c4352805b0c02088c27085b101e202241c990af1002162c122856d00d61c3c64c40f793ee1c3c57c40f180b6180404481510bb6177c2ee858b0e5a1972073c063003e0b9c3f940cf803e03f403140c980b61a3204ac05b17022792043c05b14a21c2c52a40638be2018c10240718cee03743da406380b6018c0d485a503e207a42ab85a10cde177c85780711002039a031c5f100c6081203cc4f10011018e0f880630d56007c4b8836b079e0b8c02d834d03d21f142d085a50aae06ec2da81d906aa12c466d875f215e1924273813101620ada031c6ab00c601e203fc5cb053619dc16684f108de191c38c800d056a132203cc557003e016c20b807915ce035c0f4801f05d20fe402d85a50b1a168486385df0cee03dc3a887570eb642643eb884100fe182c06e852280ff016c2d280b704d201c40a885770d0e336c14780fb0c9a1a6c0b48145087901e633b84f108de040c15a871880c7155c17685b50b1a431c857880100af0914038401f80c601fc02d8057069a176c00f811b0e1e021c1bd866106ee026434d8fc30b5a173403c8ad304c62b242b284fd0bee2004310851b08522af203cc2d50596) (ReplayFast.packedGroup 6 0x5b4337828a8057013404c83e90e1a05940608202804707ac06d8045034207a40f380b30122008c0d4820701b60114026804f031217b407c828d02aa06940158f34816702cc06dc1e903ce024401180050272024404e8139012207a40f3804d0e5a06c406d80cf028a0264389850304de052a06dc13901b60f8440681e70e5a07a40b080c102ca0b2420c828a81830ef402686270e1a03020b0c1e90362058209cc80d03d2079c0488023036205840ab404583d2079c0488023009e06242f68045034e02cc07c838702ad02ce022872d016604e409a870d02c904e61de809103d2079c026804f0e5a06242f683e50c4e0b5407c840b01321eec38690af040619bc14340f9a27204e488a853881eb046c2dd8292816707a40f3809100460012022c1dd01f203d40f481e70122008c0d18169008a055c0ba8004808b07a404881e7009a03d407c8169040a0374011872d031206440b5820703520114146882b0cde02cc3a880830f0e0ab20c8c1e90122079c011817502ff065c386818082eb07a40f3809101ea03e40b48627009a1cb41de809907d21c340b2820301831c7c1434099877a04d40ef826b05aa0f94407409183ce07a4060404f83d607a404c804f036202440b0c1610409024610280910875055e10381a9057a0a3420c821c82370ef439981bd041a05541494099813205d4104811b034608da08dc191063e055a04cc189023602640bac0db075644d4081843e82af05fc89a409983d207ac0c4811b0bda03d4104850b0322055c5e084cb02ea0c3c07882050dd602620bac1890236082428581910342207c22086cc810b041c04241618a0609ba08dc04922a903c60e484430092069a076c28d04d61c2414140e38e12046a059c0b30002081c0ca81610362041c2288227051a0fec0aa87550fca0874022861f0445038612b825901c205aa059c1e705b902660d8846f0ba219043274095a05a40dc2408eac81270e0416d408783fa005c2eb4065809e10fa01ac035150e1ce40d74035806a29ec3848a88806b07ec0d7402f89de17140ba80b2801b025401a400b801600bc1d983a1001a191c14a80ec80a7008c0fe404d80a60bfc026800102e50136026805305fe0dc400082fa80a7013406081c10dce008c04383bd035601941b584ab03fa0ffc0c385a701c60f9416a809301e208141ee809906ee0b442c9808f03c21d4439580dd0f0e0ab41cc825700a60062078c0f1009907060a2837303bd038e0b283730581024e02683e90dce0304032802303fa169c07184ab010e1c341028203036e09643b382d1010a09c2043c18506e60602026c2dd009a000417f404d809a169c04381fc809b0b7401980870002081c0d4821d009a07040c383ff040e0dac00c821d06220d8c3648269040a1e4c049828c838305ac0d483c300660b7411c84e50ebe42bc0478705044e0264116404d82d60fcc0d481ab0dce0b740e280e3016e096402681c10ebe17042df822d044e074c40684e50471021e0438050861f140c3384179809244d201cc517007100b607283f1218e16a40bc4005800a00b203bc00500ed005e0028016858b0014162403b800a00ea186c0050e5d0c0e0028862860300143e542ff800a1f4a17dc00514510bd60028a0a85db001457d42eb800a2f82174c00519a90b8e0028cae85c3001456e42dd800a28da168c00519590b360028a4e859700142bc42c9800a2ec215fc00518590af60028c248577001461f42b7800a3102158c00518850a6e0028a568527001464f428f800a2cba146c00518c90a2e0028bd4850f001465e4283800a32fa135c005198109a60028c6c84c70014666425d800a2c82125c005164d09160028b0e847700145824239800a2c5a118c005167908be00289ee845b001463b4227800a316a111c00518a108760028c74842700145ad420d800a3012105c0051431081e0028bf48407001460b41ff800a30620efc0051835076e0028a0083ab00145b441d1800a2e6a0e7c00515dd072e0028b84838b00145b741bb800a2e3a0dbc005173106be0028a82835300145564197800a2b7a0c9c005156d062e0028ac2830b001454d4183800a2b320c0c00515b505de00289de82e700145334171800a29a20b6c005152505ae0028bba82cb00145ef415b800a2cfa0acc0051925054e0028b4082a30014658414b800a33620a2c00519ad04d60028be2826700145ce4131800a3252097c005190504b60028c90825700145224129800a2f12092c00516f501be1e3806e8243278c38989e0823f1adc2ff411d8e0a314a053c0a7023e1fe208dc00519b22b7c6218c1b0c52330208cc2f107aa0e341f18345061a081a07ec00519ae310c1b78c1a81ab0bc430e86e9215902c60028b690d8a2e52055c005002e081204ac09516061a7458440958d3e1c8a028c1f30047008c102402b800a31d43bc8c648047008c00f859d01aa3f0c01583af02ca013c30a402b851a008c1ef85d5033e007c2ce81af06ba00aa022c00518ea2fd43508c64804708140028fc30046195400f859d0fa6063c14683df0baa03f2011c023034208b4022828d004e175400f859d035e101c0554023851a3f0c013805107be175437581e3003e16740d784070232063c0cc8183062608b42b083af0d661a04223809504aa189c05880e701121d2415e80228233)) (q (ReplayFast.packedGroup 6 0x2ea064c18b0b8e02ea027c04f05d5018603080c91cfe09f475f40c984f609fc7d640c7818e29c4536870d1475031e0638a6f0e1228e2063c7050e2628f2062c115021e3aa201fc03f0005030604a8ea508fe3aa205dc00100bd02e6214807c80bf017c31340b183e200d203ec07d023a02c403e8739044501f60fd81f7025602ec03e80b9016e0f1c060875f215e03ac0478159175a04ba060c1fb026207ec17b81e904ba07dc09584e502520fe430940bb83e202c40f982228173009c09240b181f21ce40624091887644d410880a4811b16542cd40858bce0ae203ec19300fa1ce455d407d832604e40fd8aa880d30ff4079405d87a61f12013c1f100ba07c40808027079e0bcc3e281e900d20f3c3c68164804f04040f483cf05e61f1403480270006051411884e5099a438c3af82d109fe037a013c02700e707dc02f4027879e0bcc3e281e90202009c034818080bb07dc02e406b80d2000c37881e9040901a6034806b032d01a6034806b02a501a603482b100d71c14001406986060c3402e800100061bc4382816d040a03f40ec82fd0d3e098c034814f0d3e106413583cb0dca0174000807300fe054405c8649063a01f43a887550266191c3c0879d079e0bcc12b806a80ff140c081841f045501ce281813505ee19dc03f805d02a202e403e86470c9a04cc046848a80d70a54107832a80d30f0c206405d80ba017e0b980cf00be1c140d9817080bf1c1405d405d83fa07a4313405b8cde42f4247405580b6040402e82c500aa1a8c0288ae10cde1d4484c805f17ca139466d405f89ea19bc3a890990cee336c30580dd0275015602d861900aa330a02ecc1d00b6032430c405b83f60b12027c1350e0a059201dc18f0d920c4489c811e807300e410383bd030900e61dc83c3035100ae0f880508007013c05d80030056078c0d88101010a09c2018c135033604ca015c0bb0202013c0018bad0379000e01580bb0202000c1c6838f00a500b60e782d305d9000e05d804f005600ec00083d305ee10541f0815f03e2040400180d7006e00b474a8d1500be0a040c082d1040606dc2df8260805b00ec17b81f1005a1b4401b810101ae0004018815f00ba01a40ce81a1013e3aac7378e67044a050473e80390f6e3ac2016c0370202035c000803102be00b402e8eb300b601a40ce80731d5639bc74586d706a20aea034c15f1c0604540848ea91cc212dc25d80910e420acc10d405d80be0b4c0ea821306de06da016c0370202035c74a8ea301fa017c36c87010462060416881b70b7e00b201bc1010391000e05d804f005600ec00083d305ee10541d3815f03e21bac08082df05b219841c1837b05320a942ca85930b2e1edc00d9111002a051c86d8003006e3ffc777805b01820174073867d1ff61c040e08152806f000402f803701ca091411d836f046100de77080c71df5000e86d82a5000201a407e824d00be01ac05880c7006e000a063c3490db20aea058ce0d1dda1c0408a8eeb0cfa3b9a035c10901ca0a84710824b051e10a412e405f859205941b782c0806f3c347698eed1c2e188c02f80371e2d01a6034824d02120bdc71e80891c3e19f41508e3b0e0204d2034cefd1e0e3c0c7688ee30c46016c02e8e1100be00dc4fa403b820206f2015c0bb0202013c0f480230b16007c035817f000207a4011803b00d216ec08d87510f3e0004080804d00b600ac37f81dc80d309ac3868286807707a41808001020217341bb806903c2084c0268215007501a62e681e900460ddc01d81dd0e660db418081010ea242bc3cf87bb01b207341678083026602c4034406b81760004080804f03d2008c2c5801f057a089c10381a900660bf40d583c303461b9c1f78751066201ac14685cd06ee0714070825905ce05aa035c1e901760404011858b003e143c0ab404f828602ec17482b702020e3c17b81e902b606b41f681f100d60b840ff83c308320bf41b781d90506100428180e912e207440a5804f016e1af42f28177215e031c04781b91ffe0b8c0a7827882ef211c3d0871a818f040403581ff078642bc3cd877f03ca023c218814f018e0b8a074c10100d607fc1b782fd02b60bac0a583ed0d7a179427282850ec21d943d18849055102ee05d80e902870ba4116870d029503a605d81f702e102ee00b82fb041202ec14482df02ee0a6c356820b083205ca05dc017175a0b3417d81db041a0c5411481f107160bd40bb80d7017607a41f5825903560f1c11782f7019e1b9c2f2823d0ea2426442183310962182c319830501d2050c1a787751d29083600b81db05f6082c0f8817703560f0400b8bad059a0f4c3c682f504b2033c11e86e70fa9082600b862683c3081c16b821283bb0aec38682b08393026405d81ca813b027410341c1819e039409a41bd8002014a0cdc1ab077202dc0cd41af836e1c1409941a380020fec10341578002055a0cac02303f9064657086a115a1062e2e3801683131c140c0417583fe05b60ef8705040502f6011858a817702ec16680bd02ed02ee05d80b70315058662f870518c104e63848abc825b170c416411d81f2315408e8c5681f303e464d870d192d03e638487131931036e06d816b07e600ca06dc3e907ca04d2060c12d02621af415f40b385820b541034099817202ec01a4091824a0b4c094404f8dce1b940a540458582) (ReplayFast.packedGroup 6 0x6f200bc023019e005c02f817105ee005c02f80cf004601740b84039804600e41c2802b015607f201cc039031e140c0fa85eb1d9a008c0d38169036a099406e8475036a00ac0d3805f03fa0bdc01683f7004e1f1441b839f0746016429480d700f212ec05740398046063c01c81a700560014071805f00de07f405d82f7036600b401382c50f8a012c0b680b71d41038e00b80dd83ee081201cc385015600e206dc6dd00190156092810901e638fa006c35700aa0032015c1ef005502f609280f31c8d0276026803302a2049c326812f14b501be01c82f70176017435b4053944a284402d8a2c809b29440ab8a310e1a2952022c297006700cc0ab89f88067280c3868a04806307a4018820500a6017c02285cd06ee149c04e804d006608740db802d03c6169c1f4800502ca06140e640338062081402980450b9a0ddc293809d0e1a0e1c2d380db02d6071412c805f03c6001405b81ab078200b437380330f1242bc3c18857063601ba019c1c500be078c002802d030e1b9c1ff880d01ba074c15682270b7e075a018c20500a6017c02285cd06ee149c0268033026605dc0f180050b4e036c01882ee80a707b405540318062077a022c18b020207a401cc0bb00be03e401c806b043a00e400186f10176017c07c80e2807302ec02f80f900a6027401c810d017900e602980bb00be00b407c803901d2027402680db000a102c3dd90af0e6603d4022866f033603b408381ba81d3169c029c0bb00a5039e0168001058a106a036c06d01cd00ae0f980bb0055036606c814301e6042482440d9a0e2415407e9068819b01f475b40c9a05240d403e8e36812f025c82940c38736202204ac095209e390408e90448183060480540979ca601f483a4095812a392407f8e4e812b01f4081906080a301445b540899cae046c834408783222a7a034c12b024a4152028c159170d007604a80d90181004e04b843b003a01e404985930b2a01440c78023010e156c2e38013018e0e1c044401389960e1c0348013034d025e2e185cf0329007633f809300a2008c043813b0b2a164c0c7855d0d92008c33f868301d200a2009c013003a05ba049c09303f2024c2e18595031e164c2ae80c90bf617141c080f1012e434c0d38167029e07ec364855b061607ac0c483090b5a031c0618079019a1df41208435066a0edc1ea814d1516279c12781531a0d03361c0818f034e053c0f583fd06b602d406b8105018a132c4f380fb00c62a2c0a980cc80f301e48029013025638ba061c18f0702090c1248122812f024c06485c3031e16542c9855d07020c240d085bd07361df411f90d30671024e05d81930616165c27b844f0186112c077809702ba024a061c193089e13dc064818f061606242c984cb032e44e42eb80c30279065e364824e8327063c276418983de172405d4057802e017a002c00500e6040402b81b305c206240cb418b83ce017a0c2c19b0f75060e3bd90c6830338bc081900482ff047407f8e2882fb00b402f417780660b5c099415fa06a044c75541538bce4264262860a81d7096c0e185450a823dca058c4091a0501de0fd802d82ee057c00186f1004e05b4080817702be07c4016805780d60602016c177071e00b40af80030de2013c1fc82cf082a0e7c0f880b1093e1d4484c90af02ee009c02b8101059e01ac18180eb028a054c31986b90d2e01da0afc02d02ee0b3c1c2805d009e08cc3a341538bca211c3af87030546182a058c17700ae0bb41c7815f02b6023e118870502a500b60bb802700ae0a7c01682d302fa1d7c04780b082fb1394099408f85a605dc01381010176084c1e190af011e072c5d6816d835e0742086c1a9043a1e4c14640eb81d61b9408080bb00d606040db8287040608c415d805b06060bf40b6401f803e1672044c6b7059e0224204861902fa394c0868e1482fb045438e41778202015c0de4173820205c607c81fc816743f42f4911f104a3f52041c08305ae0b545a7408396da0b4c5dc405783d605c40f4808302ca015c0b5408382e207a408080bb0166078c04182d50352008c10e81010b161e4c1468643040905c60f581e90b4e00fa0b6c2730a5d01e603c812501e638a203cce2d00fa400a033cf9100ce3e3407f8f8b1062042403c406780ce002427a8067001212ec76e84b91f2a3e4412382531f020b1c7c482ab0dc60592033cf91072a35b407980671f15042e088810b0aaa06e2020c08d008105660e587131712171c39281ca82af07ec02f411781ca045c0be87410afe10ca0a8ca5114061934536414781e638e20a1d06301fe414201ac3cb079200d20a0cebb1d86150c73a413f9d8215147394139827204fc82980ff20e904fe08480fd20b104e6836904d01e64192030c021055e0424030413582aa04bc101407d88c601f2098c4df00f904be2ba807c8257118403e4129885601f2092c46500f9047e2b7807c823b117403e411b88b601f2084c45900f9040e22b807c81ff115403e40fd88a601f207dc14d165903e60808050805707bc01540f781ee1c343898cb681ef32d43848cb281e7117c03e40eb8b7217040c140e98bd6421c227858f027e03fa036c06d0a8615047b340e79ebe01b42a29010811302242bd80f71c4d031607d80c5161903860e380d681bf2e1c16b8c5c80c710240318bb681b3120c39440cf802e))) (q (q (ReplayFast.packedGroup 6 0x1c4c651401586e6032a007d0411e8e3dec12682471f7e3fb4190834717d5002e00b81a1013e10fc03581a50056015c02c804d001602ac007812701ae12f435b835720b211fc83e400f8156005c035801301e6000435b835720ba3cf48178015001d002e0d0806b00260694015805700b2002c8148f39209e005452c89e102aa000450d4015825e28941b88a32801f29644f0815102aa12f401c400b84a20284002802b017211e400b800b01ae27fc1268020801702840158017049a0a5c3fc80a9002e0a541e783dd04ee28ca002c4790842028404f8017005604c4128824d04a6091c0048201000a04a405c800b04da030c14b8047002a1fe405380a901761da43b780a3058605bc87680191dfe3ccc0ce800f1ed5006600c8f111fc63d0c1908ba50542404a00cc53f0dc60b2a005c02b002e027c0508479084204c4128824d04a6001405c8009002614fc06b8099024e008400e8e9b008e2d9403b876f16da43b41b882ca800b11e481480051d6e0a5c04c4005a0a20024801827d040200543fc80a70176028c784816f1e7200f4183819d0ed2003c7b740018116005c0488059000a02ac00b802b00c60004178803b00e203840638029003204c404c80cd024d000600280010026005c005861d016a097c39f400b80b2001400082b500260c2c00b802b00c6002c110802501ae03442518048804b005c000800500b202ac34480c709960412005c38d04aa1cfc11a807f01ae29f429d4005871a02ac185808b00c60944126809f01360284005802508ea06840ce833921a61abc30786fc800302ac02c800100a60c2c04580170056018c03382e521a61b340df8509033e06740c6837906760ce402d80250492020406c8139012a001402480d7013a04c406f8113022a1b84704406780c602342ac405b80c615448698339054a01247f3400183320002029c18f0001012601a81b5216d005e341807903420124035819d0156025c027805700b2191c01580630cf600ec03880850002165c2d690d300ea093427d83390026029c056805300b6005c0334053816e04841ab80530c6e09da05bca3913b2058c510405b867202dc05f84090c32016c41e836f107e317410f8aae80b7308c02d8aa2817f02fc6228373185102fe1b7836d18f502de0af8ceb022603cc75240ad807202b46048bef17f23074608813106e204bc81a40ad807202b45f886190ba62a62056c3bf015a1bd4389800c815b20fc3958713180e192454e4039943628743898a12802f23ac00b803880d7140c05b404980f2018c024806b007501e603c808b00c601c421d4081819202040958146810338cc092902a80f303040318071011a022c33d86830156025c027805700b200ac05f802900f204c406484090102034c05680c502320352062c6b70c3200da05fc06300e2022c34180ab01ae199c06280bf0dbe099c03c80df081204c41488eb6818302ac02b8059018d025e00980ab033e0694027805700b200ac031808b010a01c421d90d3071a00dc30c800d0e26021e38680871892331c20c8c20806f025c01b8e5b0256416205fc0bf01823b1c0878e52818304540898e0a817f3a8480c81111c6102ee06b80a92129009e05d80bf0212009a05fd02901fe40c205ec0bd021203cc80040bda01203fc80140bba06640d407e902a8083402c80980fd200900060208000816f20ec00040b381660002057c5370001023604680008123024400040ab84320002052c12d000102160428000805f00bc00040938a620002047c76d0001022e10b800081071c9400040818276000203fcc81000101ce0a4800080e30294000406f853a0002035d0ff0001018e2f3800080bf17a4000405d8b86000202cc1f90001015e0fd8000809f07ac000404b89ea000201fc4ef000100ee2fe8000806b1714000403198ba04bc62c402781e6409a00cc13115ed0016060800502fe4002002c0c102fe01f471540018002001200bcff101e63fda000c00100e5001600080570409000e87e8011087d000600080170005000600c8003007600c4013800105ee040420b817b02da0d6409b817d000a0edc1cf80b7006a013c1f884c701ca09d412c81170ebe126c0ff814b050a1e0c18d810a806b19dc25f4019807e0062001c03f0056000c37886e50062009c00082f702020014186806b006a17041188203036e051415d8303218e179417e87510e56060c1cc9099009e095c038860a807f07a40184019811e000c19f8019007706cc0184027804e00c60008173006200fa01ccff50646406200cc15b00620ada009c01709ea006404f801703f600e42f5829d002617f200cc017011a0062014c0f702c2317200cc017007207ec14e85eb0bfa00ec2218013034202040c781a50126171c2cb855d0d9200ac011802904a210d43398019011602fc01180c70096016454580fb13ce057c0a987fd00c5016635b90211fee1b7c006404b8d6e036c025901901e6401a025c0830a2604bc09880de8077005c10b84f5002d00e60fc8016806f02f404b402d855e049c02840178072005c050804a802f07dc01c81a100be00b402c80bb03e2001400b81a5006e039c35b82c51ffa3cb409a86e3050d00de00b8059017617ac01d80390342017c01681f1004e069403f817501ae00dc74a8e65064a1ac4750405985f20bdc025c05f0046) (ReplayFast.packedGroup 4 0x8414b400b802a41847f1800b0cf602c48394013802a016401280210015004602f809300b2201403d800d80e6031c33f8104800b01bc002804300b2000400f801b014e02ca003c0110d950016002806f00ca003a002c00100b2007c0378059003643f2000c06300e20004014843a8003016402580ab002e00ac011802900ae000435b8013000a001c0628037001a1bcc04340298096022a008c5050d2202ba003c0070096004408d811d20e1001e00880070096418c09280888023001c0258e4d1ca2042404440078096001c0088e5101e6395a008c00700fa04ac838400780de0ad40258011000e01a48284007800e00a400180a5087500a62cb80288023001c7228d0100de10ec21f805d002243f4031882d096a00ea01ac08f087500c67618eb901fa3af2016cebb01fe3ada014c05f007500960128113017a007633f801c804b013424180d9004319ec00ec4cf0105006605e8040802b00d440e400f812a015404a800f1c8603f4725400f812a046c095904680170a5c0164005800a00fc002803500c600ea002c04b0342027c21f806b00160014009802b00ae02ac00780310002005461a8ac5194232cc3148c06802b04bc00c400f801602ac0d0809f087e01ac0028013033a0694027805700b2000435b800f001a186400a82a70033)) (q (ReplayFast.packedGroup 3 0x1e00181a5001e01bc01a400380ae0004004800700de000a003c01d0012001c0378734800f001c005800100b2007c002802100c20a5c0088105013200bc028401180b2018402240078016002400080590b160014128824d106205e40ce81a1000e03ac036850d022609ec3ac803280170014008824d048e094400540118022004c75d811d1c0d004e09281091c0900467618ebd02363822005c009000201642c5800504aa05e40ce81a10282001c00586ef1d79002e084813e801300040028011001e009c128824d048e0024018802d021203cc75a40098032001400a800100b2162c00f8013001209ec005811f04ce) (ReplayFast.packedGroup 0 0x12c02b8001000a000c0d2800700be024c03d80590019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29665 : (runProg 6 (evenMask 217) (s29665,get4 s29665 0) p29665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h103 h108 h116 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u115 := (R u120 (R u116 (R u84 Z2661 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2667 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2672 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2673 84) 116) 120)
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,Z7643,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4808,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z5616 u100 100) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),Z6719,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z130 65),(R Z4040 u124 124),(R Z7828 u108 108),(R u65 Z130 65)⟩,⟨Z1114,Z5096,Z1114,Z1114⟩,⟨Z1937,(R Z5754 u100 100),Z1937,Z1937⟩,⟨(R u120 (R u116 Z2878 116) 120),Z6951,(R u120 (R u116 Z2878 116) 120),(R u120 (R u116 Z2878 116) 120)⟩⟩,⟨⟨Z353,Z4362,Z353,Z353⟩,⟨(R u29 Z1261 29),(R Z5237 u100 100),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2090 45),Z6012,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u64 Z3216 64),(R Z7121 u108 108),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4588 u100 100) u127 127),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u76 Z1442 76),(R (R Z5472 u100 100) u127 127),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2298 45),Z6382,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3527,Z7489,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R Z7670 u108 108),(R u65 Z27 65)⟩,⟨(R u84 Z923 84),Z4838,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5652 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z6808,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4147,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1154,(R Z5126 u127 127),Z1154,Z1154⟩,⟨Z1966,(R Z5799 u124 124),Z1966,Z1966⟩,⟨Z2962,Z6979,Z2962,Z2962⟩⟩,⟨⟨(R u80 Z381 80),Z4422,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1321,(R Z5272 u100 100),Z1321,Z1321⟩,⟨Z2160,(R Z6074 u108 108),Z2160,Z2160⟩,⟨Z3325,Z7227,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4663 u124 124),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1487 93),(R (R Z5507 u124 124) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z6451,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3574,Z7517,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R Z7715 u108 108),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1019 84) 116),(R Z4861 u100 100),(R u116 (R u84 Z1019 84) 116),(R u116 (R u84 Z1019 84) 116)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5700,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u113 Z2713 113),Z6840,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z276,Z4202,Z276,Z276⟩,⟨Z1193,Z5159,Z1193,Z1193⟩,⟨(R u103 Z2015 103),(R Z5846 u127 127),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z3012,Z7007,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z408 1),(R Z4515 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1362,(R Z5306 u127 127),Z1362,Z1362⟩,⟨Z2197,Z6150,Z2197,Z2197⟩,⟨Z3392,(R Z7258 u108 108),Z3392,Z3392⟩⟩,⟨⟨Z696,(R Z4707 u127 127),Z696,Z696⟩,⟨(R u29 Z1505 29),(R Z5542 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),Z6514,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3632,(R Z7550 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4007,(R Z7769 u108 108),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),(R Z4891 u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,(R Z5724 u127 127),Z1831,Z1831⟩,⟨(R u120 Z2775 120),Z6890,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z303,Z4316,Z303,Z303⟩,⟨Z1229,(R Z5190 u124 124),Z1229,Z1229⟩,⟨Z2045,Z5962,Z2045,Z2045⟩,⟨Z3068,Z7095,Z3068,Z3068⟩⟩,⟨⟨Z491,Z4548,Z491,Z491⟩,⟨Z1408,(R Z5442 u127 127),Z1408,Z1408⟩,⟨(R Z2240 u108 108),Z6246,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3463,Z7335,Z3463,Z3463⟩⟩,⟨⟨Z776,(R Z4765 u124 124),Z776,Z776⟩,⟨Z1553,Z5579,Z1553,Z1553⟩,⟨(R u45 Z2394 45),(R Z6576 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3707,(R Z7598 u108 108),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3773,Z7652,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4819,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1624 64),Z5623,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2495 49),(R Z6724 u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z154,(R Z4047 u127 127),Z154,Z154⟩,⟨Z1120,(R Z5101 u127 127),Z1120,Z1120⟩,⟨Z1946,(R (R Z5760 u100 100) u127 127),Z1946,Z1946⟩,⟨(R (R u120 Z2890 120) u128 128),Z6959,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z359,(R Z4368 u127 127),Z359,Z359⟩,⟨(R u93 Z1281 93),Z5245,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6034,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z3268 64),Z7129,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u76 Z545 76),Z4603,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u84 Z1450 84),Z5479,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2303 45),Z6412,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3538,Z7501,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3847,Z7689,(R u65 Z31 65)⟩,⟨(R Z957 u20 20),Z4844,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1723,Z5661,Z1723,Z1723⟩,⟨(R u49 Z2531 49),Z6819,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4163,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1161,(R Z5138 u100 100),Z1161,Z1161⟩,⟨Z1971,Z5805,Z1971,Z1971⟩,⟨Z2979,Z6984,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z387 80),Z4451,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1328,(R Z5282 u124 124),Z1328,Z1328⟩,⟨Z2171,Z6102,Z2171,Z2171⟩,⟨Z3335,(R Z7231 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z618,(R Z4672 u127 127),Z618,Z618⟩,⟨(R u93 Z1491 93),(R Z5518 u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6460,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3585,Z7531,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,Z7736,(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1028 84) 116),(R Z4866 u100 100),(R u116 (R u84 Z1028 84) 116),(R u116 (R u84 Z1028 84) 116)⟩,⟨(R Z1788 u39 39),(R Z5707 u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2744,Z6848,Z2744,Z2744⟩⟩,⟨⟨Z286,(R Z4215 u100 100),Z286,Z286⟩,⟨Z1198,(R Z5164 u127 127),Z1198,Z1198⟩,⟨(R u103 Z2021 103),(R Z5854 u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z3041,(R Z7017 u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u65 Z446 65),Z4527,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,Z5418,Z1369,Z1369⟩,⟨Z2210,Z6182,Z2210,Z2210⟩,⟨Z3417,Z7285,Z3417,Z3417⟩⟩,⟨⟨(R u80 Z713 80),(R Z4724 u124 124),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1509 29),(R Z5549 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2359 109),Z6536,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3639,Z7569,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4014,(R Z7777 u108 108),(R u1 Z102 1)⟩,⟨(R u93 Z1088 93),Z4896,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨Z2787,Z6909,Z2787,Z2787⟩⟩,⟨⟨Z317,Z4328,Z317,Z317⟩,⟨(R u120 Z1236 120),Z5211,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5980,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7100 u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4554 u100 100),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1412,Z5449,Z1412,Z1412⟩,⟨Z2245,Z6288,Z2245,Z2245⟩,⟨Z3488,Z7343,Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4770,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1557 29),(R Z5586 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6602 u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3715,(R Z7613 u108 108),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,Z7658,(R u65 Z19 65)⟩,⟨Z900,Z4826,Z900,Z900⟩,⟨(R u80 Z1644 80),Z5636,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2501 49),Z6737,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z4130,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1140,Z5108,Z1140,Z1140⟩,⟨Z1950,(R (R Z5780 u100 100) u124 124),Z1950,Z1950⟩,⟨(R u113 Z2921 113),(R Z6964 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z366,Z4388,Z366,Z366⟩,⟨(R u93 Z1293 93),(R Z5255 u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2145,Z6053,Z2145,Z2145⟩,⟨(R u64 Z3276 64),(R Z7145 u108 108),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z551,Z4615,Z551,Z551⟩,⟨(R u29 Z1469 29),(R Z5491 u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),Z6420,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3547,(R Z7505 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3856,Z7697,(R u1 Z37 1)⟩,⟨Z962,Z4850,Z962,Z962⟩,⟨Z1734,(R (R Z5671 u100 100) u127 127),Z1734,Z1734⟩,⟨(R u49 Z2588 49),Z6826,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,(R Z4179 u124 124),Z247,Z247⟩,⟨Z1172,Z5146,Z1172,Z1172⟩,⟨Z1975,(R Z5810 u127 127),Z1975,Z1975⟩,⟨(R (R Z2994 u114 114) u124 124),Z6989,(R (R Z2994 u114 114) u124 124),(R (R Z2994 u114 114) u124 124)⟩⟩,⟨⟨Z392,(R Z4466 u127 127),Z392,Z392⟩,⟨Z1349,(R Z5295 u124 124),Z1349,Z1349⟩,⟨Z2182,Z6121,Z2182,Z2182⟩,⟨Z3353,Z7239,Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4697 u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z5527,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z6474,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3594,(R Z7539 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3983,Z7743,(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1034 84) 116),(R Z4873 u124 124),(R u116 (R u84 Z1034 84) 116),(R u116 (R u84 Z1034 84) 116)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5712 u100 100),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R Z2756 u56 56),Z6858,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z294,Z4234,Z294,Z294⟩,⟨Z1203,Z5176,Z1203,Z1203⟩,⟨(R u103 Z2025 103),(R (R Z5861 u124 124) u127 127),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R (R Z3050 u115 115) u124 124) u127 127),Z7042,(R (R (R Z3050 u115 115) u124 124) u127 127),(R (R (R Z3050 u115 115) u124 124) u127 127)⟩⟩,⟨⟨Z465,Z4534,Z465,Z465⟩,⟨Z1380,Z5426,Z1380,Z1380⟩,⟨Z2231,Z6198,Z2231,Z2231⟩,⟨Z3451,Z7315,Z3451,Z3451⟩⟩,⟨⟨Z724,(R Z4730 u127 127),Z724,Z724⟩,⟨(R u93 Z1529 93),(R Z5556 u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2363 109),(R Z6544 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3647,Z7576,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4023,(R Z7798 u108 108),(R u65 Z116 65)⟩,⟨Z1098,(R Z4903 u127 127),Z1098,Z1098⟩,⟨(R u109 Z1906 109),Z5741,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6922,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u103 Z333 103),Z4334,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R Z5219 u124 124),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u120 (R u103 Z2059 103) 120),Z5990,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨Z3158,Z7109,Z3158,Z3158⟩⟩,⟨⟨Z512,(R Z4568 u100 100),Z512,Z512⟩,⟨Z1420,(R Z5461 u124 124),Z1420,Z1420⟩,⟨Z2253,Z6358,Z2253,Z2253⟩,⟨Z3495,(R Z7355 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4781 u124 124),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1567 29),Z5599,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,(R Z6638 u108 108),Z2435,Z2435⟩,⟨Z3729,Z7633,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,Z7664,(R u65 Z23 65)⟩,⟨(R Z906 u20 20),Z4833,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5645,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z6771,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4136,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1145,Z5116,Z1145,Z1145⟩,⟨Z1960,(R (R (R Z5787 u100 100) u124 124) u127 127),Z1960,Z1960⟩,⟨Z2942,Z6973,Z2942,Z2942⟩⟩,⟨⟨(R Z375 u16 16),(R Z4410 u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1310,(R Z5265 u124 124),Z1310,Z1310⟩,⟨Z2156,Z6058,Z2156,Z2156⟩,⟨Z3317,Z7165,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4620 u127 127),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1483 29),(R Z5500 u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),Z6442,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3563,Z7512,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,Z7709,(R u1 Z41 1)⟩,⟨Z979,(R Z4856 u124 124),Z979,Z979⟩,⟨Z1756,(R Z5692 u127 127),Z1756,Z1756⟩,⟨(R Z2600 u52 52),(R Z6832 u108 108),(R Z2600 u52 52),(R Z2600 u52 52)⟩⟩,⟨⟨Z262,(R Z4187 u127 127),Z262,Z262⟩,⟨Z1184,(R (R Z5154 u100 100) u124 124),Z1184,Z1184⟩,⟨(R u103 Z2009 103),(R Z5840 u124 124),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2999,(R Z6994 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z397 80),Z4494,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1357,Z5301,Z1357,Z1357⟩,⟨(R Z2186 u108 108),Z6130,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3373,Z7249,Z3373,Z3373⟩⟩,⟨⟨(R Z692 u16 16),Z4702,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),Z5535,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2335 45),Z6498,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3614,Z7544,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3994,(R Z7751 u108 108),Z88⟩,⟨(R u29 Z1044 29),(R Z4886 u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1823,Z5718,Z1823,Z1823⟩,⟨(R u120 Z2764 120),(R Z6865 u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z298,Z4248,Z298,Z298⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5182 u127 127),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u103 Z2029 103),(R Z5868 u127 127),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u64 Z3059 64),Z7059,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4542 u124 124),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1385,Z5434,Z1385,Z1385⟩,⟨(R Z2236 u108 108),Z6218,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3456,Z7324,Z3456,Z3456⟩⟩,⟨⟨(R Z749 u16 16),Z4757,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1533 93),(R Z5571 u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,Z6562,Z2382,Z2382⟩,⟨Z3671,Z7588,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,Z7810,(R u65 Z126 65)⟩,⟨Z1106,Z5088,Z1106,Z1106⟩,⟨Z1924,(R Z5746 u127 127),Z1924,Z1924⟩,⟨(R u103 Z2829 103),Z6927,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z344 103),Z4351,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u120 (R u84 Z1246 84) 120),(R Z5225 u100 100),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u120 Z2072 120),Z5998,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3206 u128 128),Z7114,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4580 u100 100) u124 124),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5467 u100 100),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R Z2265 u12 12),Z6369,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3501,Z7375,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4802,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1581 93),Z5606,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2470 80),Z6682,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3738,Z7638,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,Z7644,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4810 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1604 u127 127),Z5619,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2492 49),Z6720,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z139,Z4042,Z7844,Z139⟩,⟨Z1116,Z5097,Z1116,Z1116⟩,⟨Z1940,(R Z5756 u100 100),Z1940,Z1940⟩,⟨(R u120 (R u116 Z2879 116) 120),(R Z6952 u108 108),(R u120 (R u116 Z2879 116) 120),(R u120 (R u116 Z2879 116) 120)⟩⟩,⟨⟨Z354,Z4364,Z354,Z354⟩,⟨(R u29 Z1266 29),Z5240,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2110 109),Z6014,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3237,Z7123,Z3237,Z3237⟩⟩,⟨⟨(R u76 Z542 76),Z4595,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u84 Z1444 84),Z5474,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2299 45),Z6386,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3528,Z7493,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,(R Z7671 u108 108),(R u65 Z28 65)⟩,⟨Z926,(R Z4839 u100 100),Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5656,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z6810,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z194,(R Z4150 u100 100),Z194,Z194⟩,⟨Z1155,Z5127,Z1155,Z1155⟩,⟨Z1967,Z5800,Z1967,Z1967⟩,⟨Z2965,Z6980,Z2965,Z2965⟩⟩,⟨⟨Z382,Z4426,Z382,Z382⟩,⟨Z1322,(R (R Z5274 u100 100) u124 124),Z1322,Z1322⟩,⟨Z2161,(R Z6075 u108 108),Z2161,Z2161⟩,⟨Z3327,Z7228,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4664 u124 124),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1488 93),(R Z5508 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z6452,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3575,Z7522,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,Z7725,(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1022 84) 116),(R Z4862 u100 100),(R u116 (R u84 Z1022 84) 116),(R u116 (R u84 Z1022 84) 116)⟩,⟨(R Z1763 u114 114),(R Z5701 u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u113 Z2714 113),(R Z6841 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z277,Z4206,Z277,Z277⟩,⟨Z1195,Z5160,Z1195,Z1195⟩,⟨(R u103 Z2016 103),(R Z5850 u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z3017,(R Z7009 u108 108),Z3017,Z3017⟩⟩,⟨⟨(R u1 Z420 1),Z4518,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1363,(R Z5310 u124 124),Z1363,Z1363⟩,⟨Z2198,Z6154,Z2198,Z2198⟩,⟨Z3393,(R Z7265 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u80 Z708 80),(R Z4708 u127 127),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1506 29),(R Z5545 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z6518,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3633,Z7559,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4009 u100 100),Z7771,(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z4892,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z5732,Z1833,Z1833⟩,⟨(R u120 Z2776 120),Z6893,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z306,Z4318,Z306,Z306⟩,⟨(R u120 Z1231 120),(R (R Z5191 u124 124) u127 127),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2048,Z5966,Z2048,Z2048⟩,⟨(R u64 Z3071 64),Z7096,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4550 u127 127),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1409,Z5445,Z1409,Z1409⟩,⟨Z2241,Z6254,Z2241,Z2241⟩,⟨Z3464,(R Z7336 u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4766,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1554 29),(R Z5580 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z6582,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3708,(R Z7605 u108 108),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3774,(R Z7653 u108 108),(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4821,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1627 u16 16),(R Z5624 u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2497 49),Z6728,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R Z4048 u127 127),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1121,Z5104,Z1121,Z1121⟩,⟨Z1947,(R (R Z5773 u100 100) u127 127),Z1947,Z1947⟩,⟨Z2893,Z6960,Z2893,Z2893⟩⟩,⟨⟨Z360,Z4370,Z360,Z360⟩,⟨(R u93 Z1286 93),(R Z5246 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6038,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z3270 64),Z7133,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u76 Z546 76),Z4604,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u76 Z1451 76),(R Z5480 u127 127),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2304 45),Z6414,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3540,Z7502,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3850,(R Z7690 u108 108),(R u65 Z34 65)⟩,⟨(R Z958 u20 20),(R Z4846 u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1725,(R Z5662 u127 127),Z1725,Z1725⟩,⟨(R u49 Z2532 49),Z6820,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4170,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z5141,Z1167,Z1167⟩,⟨Z1972,(R Z5806 u127 127),Z1972,Z1972⟩,⟨Z2982,(R Z6985 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u80 Z388 80),Z4452,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1329,(R Z5284 u127 127),Z1329,Z1329⟩,⟨Z2179,Z6106,Z2179,Z2179⟩,⟨Z3337,Z7233,Z3337,Z3337⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4674,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5520 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6462,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3586,(R Z7532 u108 108),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3978,Z7737,(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1030 84) 116),(R (R Z4867 u100 100) u127 127),(R u116 (R u84 Z1030 84) 116),(R u116 (R u84 Z1030 84) 116)⟩,⟨Z1789,(R Z5708 u100 100),Z1789,Z1789⟩,⟨Z2753,(R Z6849 u108 108),Z2753,Z2753⟩⟩,⟨⟨Z289,(R Z4216 u100 100),Z289,Z289⟩,⟨Z1199,Z5172,Z1199,Z1199⟩,⟨(R u103 Z2022 103),Z5855,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R (R Z3046 u115 115) u124 124) u127 127),(R Z7020 u108 108),(R (R (R Z3046 u115 115) u124 124) u127 127),(R (R (R Z3046 u115 115) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4530,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R Z5421 u100 100),Z1370,Z1370⟩,⟨Z2212,Z6186,Z2212,Z2212⟩,⟨Z3422,Z7311,Z3422,Z3422⟩⟩,⟨⟨Z714,(R (R Z4726 u124 124) u127 127),Z714,Z714⟩,⟨(R u29 Z1510 29),(R (R Z5550 u100 100) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2360 109),Z6538,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3641,Z7570,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4015,(R Z7778 u108 108),(R u1 Z103 1)⟩,⟨Z1091,(R Z4897 u127 127),Z1091,Z1091⟩,⟨(R u45 Z1879 45),(R Z5737 u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2802,Z6912,Z2802,Z2802⟩⟩,⟨⟨Z321,(R Z4330 u100 100),Z321,Z321⟩,⟨(R u120 Z1237 120),(R Z5212 u100 100),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R (R Z2055 u39 39) u56 56),Z5982,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7103,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4555 u100 100),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1413,Z5455,Z1413,Z1413⟩,⟨Z2247,Z6350,Z2247,Z2247⟩,⟨Z3489,Z7345,Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4773,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1564 29),Z5589,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6610,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3716,(R Z7614 u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,(R Z7660 u108 108),(R u65 Z20 65)⟩,⟨Z901,Z4827,Z901,Z901⟩,⟨(R u80 Z1646 80),(R Z5640 u124 124),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2505 49),Z6740,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z4132,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1142,Z5110,Z1142,Z1142⟩,⟨Z1951,(R Z5781 u100 100),Z1951,Z1951⟩,⟨(R u113 Z2927 113),Z6966,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z369,Z4402,Z369,Z369⟩,⟨Z1304,(R Z5257 u127 127),Z1304,Z1304⟩,⟨Z2150,Z6054,Z2150,Z2150⟩,⟨(R u64 Z3277 64),Z7149,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z554,Z4616,Z554,Z554⟩,⟨(R u29 Z1470 29),(R Z5493 u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),(R Z6422 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3550,Z7507,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3857,(R Z7698 u108 108),(R u1 Z38 1)⟩,⟨(R u84 Z967 84),Z4852,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1735,Z5674,Z1735,Z1735⟩,⟨(R u49 Z2589 49),Z6829,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z249,(R Z4180 u124 124),Z249,Z249⟩,⟨Z1177,(R Z5147 u127 127),Z1177,Z1177⟩,⟨Z1976,(R Z5814 u124 124),Z1976,Z1976⟩,⟨(R (R Z2996 u114 114) u124 124),Z6990,(R (R Z2996 u114 114) u124 124),(R (R Z2996 u114 114) u124 124)⟩⟩,⟨⟨(R u80 Z393 80),(R Z4467 u127 127),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1354,Z5296,Z1354,Z1354⟩,⟨(R Z2183 u108 108),Z6122,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3355,Z7240,Z3355,Z3355⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4698 u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5529 u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6478,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3595,Z7541,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,Z7745,(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1035 84) 116),Z4874,(R u116 (R u84 Z1035 84) 116),(R u116 (R u84 Z1035 84) 116)⟩,⟨Z1819,(R (R Z5714 u100 100) u124 124),Z1819,Z1819⟩,⟨(R Z2757 u56 56),Z6860,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z295,Z4235,Z295,Z295⟩,⟨Z1204,(R Z5177 u127 127),Z1204,Z1204⟩,⟨(R u103 Z2026 103),(R Z5862 u127 127),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R Z3051 u115 115) u127 127),Z7051,(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨Z466,Z4535,Z466,Z466⟩,⟨Z1382,(R Z5428 u124 124),Z1382,Z1382⟩,⟨Z2232,Z6202,Z2232,Z2232⟩,⟨Z3452,Z7318,Z3452,Z3452⟩⟩,⟨⟨(R Z745 u16 16),(R Z4731 u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1530 93),(R Z5558 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2364 109),Z6550,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3649,Z7578,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4026,(R Z7799 u108 108),(R u65 Z117 65)⟩,⟨Z1099,Z5068,Z1099,Z1099⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5742 u127 127),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6923,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u103 Z336 103),Z4336,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u120 Z1242 120),Z5220,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u103 Z2060 103),Z5992,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u64 Z3169 64),Z7110,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z524,(R Z4570 u100 100),Z524,Z524⟩,⟨Z1426,(R Z5463 u127 127),Z1426,Z1426⟩,⟨Z2254,Z6362,Z2254,Z2254⟩,⟨Z3496,Z7362,Z3496,Z3496⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4783 u127 127),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1568 29),Z5601,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u64 Z2441 64),Z6674,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3732,Z7634,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,Z7665,(R u65 Z24 65)⟩,⟨(R Z907 u20 20),(R Z4835 u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5646 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z6798,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z4138,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1146,Z5122,Z1146,Z1146⟩,⟨Z1961,(R (R Z5788 u100 100) u127 127),Z1961,Z1961⟩,⟨Z2946,Z6974,Z2946,Z2946⟩⟩,⟨⟨(R Z377 u16 16),(R Z4412 u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1315,Z5266,Z1315,Z1315⟩,⟨Z2157,Z6062,Z2157,Z2157⟩,⟨Z3318,Z7207,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z593 76),Z4654,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1484 93),Z5501,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z6444,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3564,Z7513,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,Z7710,(R u1 Z42 1)⟩,⟨(R Z988 u115 115),Z4857,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5693,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u49 Z2682 49),Z6835,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z263,(R Z4188 u127 127),Z263,Z263⟩,⟨Z1186,(R Z5155 u100 100),Z1186,Z1186⟩,⟨(R u103 Z2010 103),(R Z5842 u127 127),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z3005,Z7001,Z3005,Z3005⟩⟩,⟨⟨(R u80 Z399 80),(R Z4502 u124 124),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1358,(R Z5302 u127 127),Z1358,Z1358⟩,⟨Z2187,Z6134,Z2187,Z2187⟩,⟨Z3375,(R Z7250 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z693 u16 16),Z4703,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),Z5537,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2336 45),Z6500,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3615,(R Z7547 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3998,(R Z7752 u108 108),(R u1 Z89 1)⟩,⟨(R u29 Z1050 29),Z4887,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1825,Z5720,Z1825,Z1825⟩,⟨Z2769,(R Z6866 u108 108),Z2769,Z2769⟩⟩,⟨⟨Z299,(R Z4250 u127 127),Z299,Z299⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5184 u124 124),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2030,(R (R Z5872 u124 124) u127 127),Z2030,Z2030⟩,⟨Z3062,Z7060,Z3062,Z3062⟩⟩,⟨⟨(R Z483 u12 12),(R Z4543 u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1404,Z5438,Z1404,Z1404⟩,⟨(R Z2237 u108 108),Z6222,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3458,Z7332,Z3458,Z3458⟩⟩,⟨⟨(R u80 Z755 80),(R Z4758 u100 100),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1534 93),(R Z5574 u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),Z6564,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3672,Z7589,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4037 u124 124),(R Z7823 u108 108),(R u65 Z127 65)⟩,⟨Z1107,Z5091,Z1107,Z1107⟩,⟨Z1925,(R Z5750 u124 124),Z1925,Z1925⟩,⟨(R u120 (R u116 Z2867 116) 120),Z6947,(R u120 (R u116 Z2867 116) 120),(R u120 (R u116 Z2867 116) 120)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4358 u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1254,Z5230,Z1254,Z1254⟩,⟨(R u120 Z2076 120),(R Z6002 u108 108),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3207 u128 128),Z7116,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4582 u100 100),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z5468 u100 100),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R Z2266 u12 12),Z6370,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3503,(R Z7380 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4803 u100 100),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1582 93),(R Z5607 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2476 80),Z6683,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3741,Z7639,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R Z7645 u108 108),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4812 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,Z5620,Z1606,Z1606⟩,⟨(R u49 Z2493 49),Z6722,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z141,Z4043,Z7846,Z141⟩,⟨Z1118,(R Z5099 u124 124),Z1118,Z1118⟩,⟨Z1943,(R (R Z5758 u100 100) u124 124),Z1943,Z1943⟩,⟨(R u120 Z2882 120),Z6954,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z356,(R Z4366 u127 127),Z356,Z356⟩,⟨(R u29 Z1267 29),Z5242,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2115 109),Z6024,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z3265 64),Z7125,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u76 Z543 76),Z4599,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u76 Z1445 76),Z5476,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2300 45),Z6402,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3531,(R Z7494 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,Z7680,(R u65 Z29 65)⟩,⟨(R Z934 u114 114),Z4842,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5658,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6811 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4154,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1156,Z5132,Z1156,Z1156⟩,⟨Z1968,(R Z5801 u127 127),Z1968,Z1968⟩,⟨Z2968,Z6982,Z2968,Z2968⟩⟩,⟨⟨Z383,(R Z4430 u100 100),Z383,Z383⟩,⟨Z1323,(R (R Z5276 u100 100) u127 127),Z1323,Z1323⟩,⟨Z2162,Z6082,Z2162,Z2162⟩,⟨Z3328,Z7229,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4667,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1489 93),Z5514,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z6454,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3581,Z7523,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,Z7733,(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1024 84) 116),(R Z4863 u100 100),(R u116 (R u84 Z1024 84) 116),(R u116 (R u84 Z1024 84) 116)⟩,⟨Z1765,(R Z5705 u124 124),Z1765,Z1765⟩,⟨Z2731,Z6843,Z2731,Z2731⟩⟩,⟨⟨Z281,Z4210,Z281,Z281⟩,⟨Z1196,(R Z5162 u124 124),Z1196,Z1196⟩,⟨(R u103 Z2019 103),(R (R Z5851 u124 124) u127 127),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z3018,Z7011,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),Z4519,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1367,(R (R Z5311 u124 124) u127 127),Z1367,Z1367⟩,⟨Z2199,Z6156,Z2199,Z2199⟩,⟨Z3395,Z7269,Z3395,Z3395⟩⟩,⟨⟨(R u80 Z711 80),(R Z4722 u124 124),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1507 29),(R Z5546 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),Z6528,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3635,Z7567,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4011 u100 100),Z7773,(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),(R Z4893 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,Z5733,Z1836,Z1836⟩,⟨Z2780,Z6905,Z2780,Z2780⟩⟩,⟨⟨Z308,Z4319,Z308,Z308⟩,⟨(R u84 Z1232 84),(R Z5192 u127 127),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R Z2051 u39 39) u56 56),Z5974,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7097,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4551 u127 127),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1410,Z5447,Z1410,Z1410⟩,⟨Z2243,Z6262,Z2243,Z2243⟩,⟨Z3465,Z7338,Z3465,Z3465⟩⟩,⟨⟨(R u80 Z806 80),(R Z4767 u127 127),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1555 29),(R Z5584 u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z6586,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3710,Z7609,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3792,Z7655,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4823 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1638 80),Z5633,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2498 49),Z6735,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z163 u12 12),Z4122,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1131,(R Z5105 u100 100),Z1131,Z1131⟩,⟨Z1948,(R Z5774 u100 100),Z1948,Z1948⟩,⟨(R u49 Z2895 49),Z6961,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z363,Z4378,Z363,Z363⟩,⟨(R u93 Z1287 93),Z5252,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z6046,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z3271 64),Z7135,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4610 u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5488,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2306 45),Z6416,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3545,Z7503,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z7692,Z35⟩,⟨(R Z959 u20 20),Z4847,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1729,(R Z5667 u100 100),Z1729,Z1729⟩,⟨(R u49 Z2586 49),Z6821,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4171,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1169,Z5143,Z1169,Z1169⟩,⟨Z1973,(R Z5808 u124 124),Z1973,Z1973⟩,⟨Z2991,Z6987,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z390 80),(R Z4458 u124 124),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1330,Z5292,Z1330,Z1330⟩,⟨Z2180,Z6114,Z2180,Z2180⟩,⟨Z3351,Z7235,Z3351,Z3351⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4676,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),(R Z5522 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z6464,Z2329,Z2329⟩,⟨Z3589,Z7534,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3979,Z7738,(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1031 84) 116),Z4869,(R u116 (R u84 Z1031 84) 116),(R u116 (R u84 Z1031 84) 116)⟩,⟨(R Z1791 u39 39),(R Z5710 u100 100),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2754,Z6851,Z2754,Z2754⟩⟩,⟨⟨Z290,Z4219,Z290,Z290⟩,⟨Z1200,Z5173,Z1200,Z1200⟩,⟨(R u103 Z2023 103),(R Z5856 u127 127),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R (R Z3047 u115 115) u124 124) u127 127),Z7029,(R (R (R Z3047 u115 115) u124 124) u127 127),(R (R (R Z3047 u115 115) u124 124) u127 127)⟩⟩,⟨⟨Z455,Z4531,Z455,Z455⟩,⟨Z1374,Z5422,Z1374,Z1374⟩,⟨Z2229,Z6190,Z2229,Z2229⟩,⟨Z3424,Z7312,Z3424,Z3424⟩⟩,⟨⟨Z715,(R (R Z4727 u124 124) u127 127),Z715,Z715⟩,⟨(R u93 Z1527 93),Z5552,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),(R Z6542 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3642,(R Z7571 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4016,(R Z7779 u108 108),(R u1 Z104 1)⟩,⟨Z1095,(R Z4901 u124 124),Z1095,Z1095⟩,⟨(R u45 Z1880 45),Z5738,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2805,Z6920,Z2805,Z2805⟩⟩,⟨⟨(R Z323 u39 39),(R Z4331 u100 100),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u84 Z1238 84),Z5213,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2056 u56 56),Z5986,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7105,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z502,(R Z4556 u100 100),Z502,Z502⟩,⟨Z1414,Z5457,Z1414,Z1414⟩,⟨Z2248,Z6354,Z2248,Z2248⟩,⟨Z3491,Z7353,Z3491,Z3491⟩⟩,⟨⟨(R u80 Z811 80),(R Z4774 u100 100),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1565 29),Z5593,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),Z6614,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3719,(R Z7615 u108 108),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,Z7662,(R u65 Z21 65)⟩,⟨(R Z904 u20 20),(R Z4828 u100 100),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1654 u128 128),(R Z5642 u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2515 113),Z6745,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z4134,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1143,(R Z5112 u124 124),Z1143,Z1143⟩,⟨Z1956,(R (R Z5782 u100 100) u127 127),Z1956,Z1956⟩,⟨(R u113 Z2928 113),Z6971,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z372,Z4403,Z372,Z372⟩,⟨Z1307,(R Z5258 u100 100),Z1307,Z1307⟩,⟨Z2151,Z6055,Z2151,Z2151⟩,⟨(R u64 Z3280 64),(R Z7155 u108 108),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z557,(R Z4618 u127 127),Z557,Z557⟩,⟨(R u29 Z1473 29),Z5494,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z6430,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3553,Z7508,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R Z7705 u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z968 84),Z4853,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1736,(R Z5677 u124 124),Z1736,Z1736⟩,⟨(R u49 Z2590 49),Z6830,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z256,Z4184,Z256,Z256⟩,⟨Z1180,(R Z5150 u100 100),Z1180,Z1180⟩,⟨(R u103 Z2004 103),(R (R Z5815 u124 124) u127 127),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2997 u114 114),Z6992,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u80 Z394 80),Z4470,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1355,(R Z5297 u127 127),Z1355,Z1355⟩,⟨(R Z2184 u108 108),Z6123,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3357,(R Z7241 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4699 u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5531 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2333 45),Z6494,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3596,Z7542,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R Z7749 u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z1036 84),(R Z4875 u127 127),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1820,(R Z5715 u100 100),Z1820,Z1820⟩,⟨(R u120 Z2762 120),Z6861,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z296,(R Z4242 u124 124),Z296,Z296⟩,⟨Z1209,(R Z5180 u124 124),Z1209,Z1209⟩,⟨(R u103 Z2027 103),(R Z5866 u124 124),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z3056,Z7055,Z3056,Z3056⟩⟩,⟨⟨Z478,Z4536,Z478,Z478⟩,⟨Z1383,(R Z5430 u127 127),Z1383,Z1383⟩,⟨Z2233,(R Z6206 u108 108),Z2233,Z2233⟩,⟨Z3454,Z7320,Z3454,Z3454⟩⟩,⟨⟨(R Z747 u16 16),(R Z4732 u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),Z5567,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),Z6554,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3651,Z7580,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4030,(R Z7800 u108 108),(R u65 Z118 65)⟩,⟨Z1101,(R Z5070 u124 124),Z1101,Z1101⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5744 u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2817 120),Z6924,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4343,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u120 Z1243 120),(R Z5221 u127 127),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5994,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z3183,(R Z7111 u108 108),Z3183,Z3183⟩⟩,⟨⟨Z525,(R Z4572 u100 100),Z525,Z525⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5464 u100 100),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2256,Z6366,Z2256,Z2256⟩,⟨Z3498,(R Z7363 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u80 Z817 80),Z4799,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u29 Z1569 29),Z5603,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u64 Z2452 64),Z6678,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3733,Z7635,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3822,(R Z7668 u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z920 84),Z4836,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5650 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6799 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u76 Z178 76),Z4142,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1147,(R Z5124 u124 124),Z1147,Z1147⟩,⟨Z1962,Z5796,Z1962,Z1962⟩,⟨Z2958,(R Z6975 u108 108),Z2958,Z2958⟩⟩,⟨⟨(R Z379 u16 16),Z4416,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1316,(R Z5267 u127 127),Z1316,Z1316⟩,⟨Z2158,Z6066,Z2158,Z2158⟩,⟨Z3319,Z7219,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4656,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1485 93),(R Z5502 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z6449,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3566,Z7514,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R Z7713 u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z1016 84),(R Z4858 u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1760 u100 100),(R Z5697 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2705,Z6837,Z2705,Z2705⟩⟩,⟨⟨Z267,Z4194,Z267,Z267⟩,⟨Z1191,(R (R Z5156 u100 100) u127 127),Z1191,Z1191⟩,⟨(R u103 Z2012 103),(R Z5844 u124 124),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z3006,(R Z7002 u108 108),Z3006,Z3006⟩⟩,⟨⟨Z402,(R Z4504 u124 124),Z402,Z402⟩,⟨Z1359,(R Z5304 u124 124),Z1359,Z1359⟩,⟨(R Z2188 u108 108),Z6138,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3382,Z7254,Z3382,Z3382⟩⟩,⟨⟨(R Z694 u16 16),Z4704,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5539 u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2337 45),Z6502,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3617,(R Z7548 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4002,Z7760,(R u1 Z90 1)⟩,⟨(R u29 Z1051 29),(R Z4888 u127 127),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1827,(R Z5722 u124 124),Z1827,Z1827⟩,⟨Z2770,Z6876,Z2770,Z2770⟩⟩,⟨⟨Z300,(R Z4251 u127 127),Z300,Z300⟩,⟨(R (R Z1226 u20 20) u56 56),Z5185,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2041,Z5954,Z2041,Z2041⟩,⟨(R u64 Z3064 64),Z7083,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4544 u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1406,(R Z5440 u124 124),Z1406,Z1406⟩,⟨(R Z2238 u108 108),Z6238,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3460,Z7333,Z3460,Z3460⟩⟩,⟨⟨(R u80 Z758 80),Z4759,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1535 93),Z5575,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2385 45),Z6570,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3675,(R Z7590 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4038 u124 124),(R Z7824 u108 108),(R u65 Z128 65)⟩,⟨Z1108,(R Z5092 u100 100),Z1108,Z1108⟩,⟨Z1935,(R (R Z5751 u124 124) u127 127),Z1935,Z1935⟩,⟨(R u120 (R u116 Z2872 116) 120),Z6948,(R u120 (R u116 Z2872 116) 120),(R u120 (R u116 Z2872 116) 120)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4359 u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1255 29),(R Z5232 u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),(R Z6004 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3208 u128 128),Z7118,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4584 u100 100),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5470 u100 100) u124 124),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R Z2268 u12 12),Z6372,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3505,(R Z7381 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z827 80),Z4804,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u93 Z1590 93),(R (R Z5614 u100 100) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6684,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3756,Z7640,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,Z7649,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4816 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1617,(R Z5622 u124 124),Z1617,Z1617⟩,⟨(R u49 Z2494 49),Z6723,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z148,(R Z4046 u127 127),Z148,Z148⟩,⟨Z1119,Z5100,Z1119,Z1119⟩,⟨Z1945,(R Z5759 u100 100),Z1945,Z1945⟩,⟨(R u120 (R u116 Z2885 116) 120),Z6956,(R u120 (R u116 Z2885 116) 120),(R u120 (R u116 Z2885 116) 120)⟩⟩,⟨⟨Z357,(R Z4367 u127 127),Z357,Z357⟩,⟨Z1278,(R Z5244 u124 124),Z1278,Z1278⟩,⟨(R u109 Z2116 109),Z6030,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z3267 64),Z7126,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u76 Z544 76),Z4602,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z5478 u124 124),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u45 Z2302 45),Z6410,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3536,Z7496,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,Z7688,(R u65 Z30 65)⟩,⟨Z936,Z4843,Z936,Z936⟩,⟨Z1712,(R Z5660 u124 124),Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z6818,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4155,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1158,Z5133,Z1158,Z1158⟩,⟨Z1969,(R Z5804 u124 124),Z1969,Z1969⟩,⟨Z2978,Z6983,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z384 80),Z4450,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1327,Z5280,Z1327,Z1327⟩,⟨Z2170,Z6086,Z2170,Z2170⟩,⟨Z3333,Z7230,Z3333,Z3333⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4671 u127 127),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1490 93),Z5516,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z6458,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3582,(R Z7524 u108 108),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R Z7734 u108 108),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1025 84) 116),(R (R Z4865 u100 100) u124 124),(R u116 (R u84 Z1025 84) 116),(R u116 (R u84 Z1025 84) 116)⟩,⟨(R Z1787 u39 39),(R (R Z5706 u124 124) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2734,Z6845,Z2734,Z2734⟩⟩,⟨⟨Z285,Z4211,Z285,Z285⟩,⟨Z1197,Z5163,Z1197,Z1197⟩,⟨(R u103 Z2020 103),(R Z5852 u127 127),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z3023,Z7013,Z3023,Z3023⟩⟩,⟨⟨(R u65 Z441 65),Z4526,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,(R Z5312 u127 127),Z1368,Z1368⟩,⟨Z2209,Z6178,Z2209,Z2209⟩,⟨Z3413,(R Z7275 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z712 80),(R Z4723 u124 124),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1508 29),(R (R Z5548 u100 100) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),Z6534,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3637,Z7568,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4012 u100 100),Z7774,(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),(R Z4895 u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1840,(R Z5735 u124 124),Z1840,Z1840⟩,⟨(R Z2785 u114 114),Z6906,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z314,Z4326,Z314,Z314⟩,⟨(R u120 (R u84 Z1234 84) 120),Z5208,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R Z2052 u39 39),Z5978,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7099,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4552 u127 127),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1411,Z5448,Z1411,Z1411⟩,⟨Z2244,Z6274,Z2244,Z2244⟩,⟨Z3467,Z7341,Z3467,Z3467⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4769,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1556 29),(R (R Z5585 u124 124) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z6596,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3712,Z7610,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,Z7657,(R u1 Z18 1)⟩,⟨Z883,(R Z4825 u127 127),Z883,Z883⟩,⟨(R u80 Z1640 80),(R Z5635 u124 124),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2499 49),Z6736,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z164 u20 20),Z4123,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1133,Z5106,Z1133,Z1133⟩,⟨Z1949,(R (R Z5776 u100 100) u124 124),Z1949,Z1949⟩,⟨Z2916,Z6963,Z2916,Z2916⟩⟩,⟨⟨Z365,(R Z4384 u100 100),Z365,Z365⟩,⟨(R u93 Z1292 93),Z5253,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z6050,Z2136,Z2136⟩,⟨(R u64 Z3274 64),Z7137,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4611 u124 124),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5489,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u45 Z2307 45),Z6418,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3546,Z7504,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3855,Z7694,(R u1 Z36 1)⟩,⟨(R Z960 u20 20),(R Z4848 u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1730,(R (R Z5669 u100 100) u124 124),Z1730,Z1730⟩,⟨(R u49 Z2587 49),(R Z6822 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z244,(R Z4178 u124 124),Z244,Z244⟩,⟨Z1170,(R Z5145 u124 124),Z1170,Z1170⟩,⟨Z1974,Z5809,Z1974,Z1974⟩,⟨(R (R Z2993 u114 114) u124 124),Z6988,(R (R Z2993 u114 114) u124 124),(R (R Z2993 u114 114) u124 124)⟩⟩,⟨⟨Z391,(R Z4459 u124 124),Z391,Z391⟩,⟨Z1342,Z5293,Z1342,Z1342⟩,⟨Z2181,Z6118,Z2181,Z2181⟩,⟨Z3352,Z7238,Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4684 u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z5526,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),(R Z6466 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3591,Z7537,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3982,(R Z7741 u108 108),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1033 84) 116),Z4871,(R u116 (R u84 Z1033 84) 116),(R u116 (R u84 Z1033 84) 116)⟩,⟨(R u103 Z1809 103),(R Z5711 u100 100),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2755 u56 56),(R Z6856 u108 108),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z293,Z4227,Z293,Z293⟩,⟨Z1201,(R Z5175 u124 124),Z1201,Z1201⟩,⟨(R u103 Z2024 103),(R Z5860 u124 124),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R Z3049 u115 115) u124 124),Z7041,(R (R Z3049 u115 115) u124 124),(R (R Z3049 u115 115) u124 124)⟩⟩,⟨⟨Z459,Z4533,Z459,Z459⟩,⟨Z1376,Z5424,Z1376,Z1376⟩,⟨Z2230,Z6194,Z2230,Z2230⟩,⟨Z3427,(R Z7313 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z722,(R (R Z4728 u124 124) u127 127),Z722,Z722⟩,⟨(R u93 Z1528 93),Z5554,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),(R Z6543 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3644,Z7573,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4022,Z7789,(R u65 Z115 65)⟩,⟨Z1096,(R (R Z4902 u124 124) u127 127),Z1096,Z1096⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5740 u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2808 u39 39) u56 56),Z6921,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4332 u100 100),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u84 Z1239 84),Z5217,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u103 Z2058 103),Z5988,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7107,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z510,(R Z4562 u100 100),Z510,Z510⟩,⟨Z1417,Z5459,Z1417,Z1417⟩,⟨Z2250,Z6356,Z2250,Z2250⟩,⟨Z3493,Z7354,Z3493,Z3493⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4779,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u29 Z1566 29),Z5596,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6634 u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3726,Z7625,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,Z7663,(R u65 Z22 65)⟩,⟨(R Z905 u20 20),Z4831,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5644 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z6746,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u76 Z172 76),Z4135,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1144,(R Z5114 u127 127),Z1144,Z1144⟩,⟨Z1957,(R (R Z5786 u100 100) u124 124),Z1957,Z1957⟩,⟨(R u113 Z2934 113),Z6972,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4404,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1309,Z5263,Z1309,Z1309⟩,⟨Z2152,Z6056,Z2152,Z2152⟩,⟨(R u64 Z3283 64),(R Z7156 u108 108),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z564,(R Z4619 u127 127),Z564,Z564⟩,⟨(R u29 Z1477 29),(R Z5496 u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z6434,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3555,Z7509,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,Z7707,(R u1 Z40 1)⟩,⟨(R u84 Z970 84),Z4854,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1737,(R Z5690 u124 124),Z1737,Z1737⟩,⟨(R u49 Z2591 49),Z6831,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z261,(R Z4186 u127 127),Z261,Z261⟩,⟨Z1182,(R Z5152 u100 100),Z1182,Z1182⟩,⟨(R u103 Z2007 103),(R Z5816 u127 127),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2998 u114 114) u124 124),Z6993,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨Z395,(R Z4476 u100 100),Z395,Z395⟩,⟨Z1356,(R Z5300 u124 124),Z1356,Z1356⟩,⟨(R Z2185 u108 108),Z6126,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3359,Z7248,Z3359,Z3359⟩⟩,⟨⟨Z671,(R Z4700 u124 124),Z671,Z671⟩,⟨Z1500,Z5533,Z1500,Z1500⟩,⟨(R u45 Z2334 45),Z6496,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3613,Z7543,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z87,Z3992,(R Z7750 u108 108),Z87⟩,⟨Z1042,Z4884,Z1042,Z1042⟩,⟨Z1822,(R (R Z5716 u100 100) u127 127),Z1822,Z1822⟩,⟨(R u120 Z2763 120),(R Z6864 u108 108),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z297,(R Z4243 u124 124),Z297,Z297⟩,⟨Z1215,Z5181,Z1215,Z1215⟩,⟨(R u103 Z2028 103),(R (R Z5867 u124 124) u127 127),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u64 Z3058 64),Z7056,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4541 u124 124),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1384,Z5432,Z1384,Z1384⟩,⟨Z2235,Z6214,Z2235,Z2235⟩,⟨Z3455,Z7323,Z3455,Z3455⟩⟩,⟨⟨(R Z748 u16 16),Z4754,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5569 u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2381,Z6558,Z2381,Z2381⟩,⟨Z3656,(R Z7581 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4031,(R Z7801 u108 108),(R u65 Z125 65)⟩,⟨Z1102,(R Z5072 u127 127),Z1102,Z1102⟩,⟨(R u109 Z1917 109),Z5745,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6925 u108 108),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u103 Z342 103),Z4350,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5224,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u120 (R u103 Z2066 103) 120),Z5996,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R Z3205 u128 128),Z7113,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z531,(R (R Z4578 u100 100) u124 124),Z531,Z531⟩,⟨(R Z1435 u20 20),(R Z5466 u100 100),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2259,Z6368,Z2259,Z2259⟩,⟨Z3500,(R Z7370 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4800,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1580 93),(R Z5605 u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2457 u16 16),Z6681,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3735,(R Z7636 u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R Z7669 u108 108),(R u65 Z26 65)⟩,⟨(R u84 Z921 84),(R Z4837 u127 127),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5651 u124 124) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z6807,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4146,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1148,Z5125,Z1148,Z1148⟩,⟨Z1963,Z5797,Z1963,Z1963⟩,⟨Z2959,Z6977,Z2959,Z2959⟩⟩,⟨⟨Z380,(R Z4418 u127 127),Z380,Z380⟩,⟨Z1319,(R Z5271 u100 100),Z1319,Z1319⟩,⟨Z2159,Z6070,Z2159,Z2159⟩,⟨Z3320,(R Z7220 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4662 u124 124),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1486 93),(R Z5506 u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z6450,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3572,(R Z7515 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R Z7714 u108 108),(R u1 Z44 1)⟩,⟨(R u84 Z1018 84),(R Z4859 u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5699 u124 124),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u113 Z2708 113),Z6839,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z270,Z4198,Z270,Z270⟩,⟨Z1192,Z5158,Z1192,Z1192⟩,⟨(R u103 Z2013 103),Z5845,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z3009,Z7004,Z3009,Z3009⟩⟩,⟨⟨Z406,(R Z4510 u127 127),Z406,Z406⟩,⟨Z1360,Z5305,Z1360,Z1360⟩,⟨Z2189,(R Z6142 u108 108),Z2189,Z2189⟩,⟨Z3385,Z7257,Z3385,Z3385⟩⟩,⟨⟨(R Z695 u16 16),(R Z4706 u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),(R Z5541 u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2338 45),(R Z6506 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3620,(R Z7549 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4006,Z7761,(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),Z4889,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,Z5723,Z1829,Z1829⟩,⟨(R u120 Z2774 120),Z6889,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z302,Z4314,Z302,Z302⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z5186 u127 127),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2043,Z5958,Z2043,Z2043⟩,⟨(R u64 Z3065 64),Z7087,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u76 Z489 76),Z4546,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1407,Z5441,Z1407,Z1407⟩,⟨(R Z2239 u108 108),Z6242,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3462,Z7334,Z3462,Z3462⟩⟩,⟨⟨(R u80 Z759 80),Z4763,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1536 93),(R Z5578 u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2386 45),(R Z6574 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3691,Z7597,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4039 u124 124),(R Z7825 u108 108),(R u65 Z129 65)⟩,⟨Z1111,Z5093,Z1111,Z1111⟩,⟨Z1936,(R Z5752 u127 127),Z1936,Z1936⟩,⟨(R u120 (R u116 Z2873 116) 120),Z6950,(R u120 (R u116 Z2873 116) 120),(R u120 (R u116 Z2873 116) 120)⟩⟩,⟨⟨Z347,(R Z4360 u124 124),Z347,Z347⟩,⟨(R u29 Z1260 29),(R Z5234 u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2089 45),Z6010,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z3209,Z7120,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4587 u100 100) u127 127),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u84 Z1441 84),(R Z5471 u100 100),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2297 45),(R Z6374 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3506,Z7390,Z3506,Z3506⟩⟩,⟨⟨Z830,Z4806,Z830,Z830⟩,⟨(R u93 Z1591 93),(R Z5615 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),Z6713,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3758,Z7641,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29665 ok29665)
