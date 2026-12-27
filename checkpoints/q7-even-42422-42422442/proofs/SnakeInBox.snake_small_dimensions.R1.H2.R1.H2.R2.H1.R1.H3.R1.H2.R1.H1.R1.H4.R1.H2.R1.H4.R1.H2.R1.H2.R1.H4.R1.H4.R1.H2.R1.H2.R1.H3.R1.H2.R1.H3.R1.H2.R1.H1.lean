import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s39831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 891803996086911014) (lf 57349)) (node (lf 7449468967) (lf 963880284506996808) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 1008898686111711262) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773452463) (lf 864791189248278582) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11476770955) (lf 3391869) (lf 1130538759688732742) (lf 11476770955)) (node (lf 1107989974220161190) (lf 1134992877669023772) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827037) (lf 9371954882630858309662) (lf 1827037) (lf 1827037)) (node (lf 140204444672183) (lf 138551887888456) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 46732801122323) (lf 963877533244899358) (lf 140751447654408) (lf 46732801122323)) (node (lf 8523341855) (lf 918834389206007862) (lf 8523341855) (lf 8523341855)) (node (lf 15101305041) (lf 1117015864165466208) (lf 15101305041) (lf 15101305041)) (node (lf 9445881521099734106302) (lf 16844783624) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229469349) (lf 11678277678) (lf 1153051260938453072) (lf 125906229469349)) (node (lf 128106595147973) (lf 1134999475544096796) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 7896026214343152943150) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 90170355646484) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597575) (lf 3440987) (lf 107762541953080) (lf 1597575)) (node (lf 167130062766124) (lf 1597518) (lf 167130062766124) (lf 167130062766124)) (node (lf 46734814781461) (lf 7379481342685233922078) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 1116992771199713334) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112709673787531) (lf 94568939913260) (lf 140751448006736) (lf 112709673787531)) (node (lf 516123) (lf 94569275457580) (lf 516123) (lf 516123)) (node (lf 6510321749) (lf 819750800967778350) (lf 6510321749) (lf 6510321749)) (node (lf 66528440393833) (lf 1144031961552699470) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1286299) (lf 109962437656643) (lf 140751447654420) (lf 1286299)) (node (lf 581699) (lf 13422952520) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 98967589650476) (lf 1925349) (lf 1925349)) (node (lf 1157564759124213952) (lf 134148673929224) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 127005338443943) (lf 954862082686738484) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980235) (lf 7822203199355556839452) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 954858784151945262) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326251) (lf 134150821412884) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 17181139000) (lf 11074117765)) (node (lf 1482805) (lf 1117010368419266646) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 8264961087021922041886) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706483601589) (lf 9298059838636526469184) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7527046286980976582788) (lf 117660831580246) (lf 1108015258624950299) (lf 7527046286980976582788)) (node (lf 2056363) (lf 900814493138354220) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 1116992774421282870) (lf 16980353229) (lf 16980353229)) (node (lf 1153058410315284712) (lf 139652339056726) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 86441664369572064459407374) (lf 878300894926897196) (lf 9002947946860493013028) (lf 86441664369572064459407374)) (node (lf 117111478853765) (lf 1135023663994601556) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 9298023798844391161900) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 882790748511567884) (lf 3547567) (lf 3547567))) (node (node (lf 15570641062) (lf 954863182198366262) (lf 15570641062) (lf 15570641062)) (node (lf 130306155323589) (lf 105563585773596) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 7822239241346715402292) (lf 15906726091) (lf 15906726091)) (node (lf 3309881) (lf 129752774836246) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13355835527) (lf 3178869) (lf 1130538759554515012) (lf 13355835527)) (node (lf 1499191) (lf 1144050653250650179) (lf 1499191) (lf 1499191)) (node (lf 16711868617) (lf 918821190637289502) (lf 16711868617) (lf 16711868617)) (node (lf 69827109511283) (lf 9150548936441364922432) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 783713206245908618) (lf 954870333855924252) (lf 140753998143606) (lf 783713206245908618)) (node (lf 16980123837) (lf 11678122030) (lf 16980123837) (lf 16980123837)) (node (lf 17114587351) (lf 13691584588) (lf 17114587351) (lf 17114587351)) (node (lf 139104664527069) (lf 130852286586990) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 319523) (lf 878300895061114926) (lf 8560181070686570725444) (lf 319523)) (node (lf 1035945575395639430) (lf 7084261378811794538524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 117659287601196) (lf 16443547813) (lf 16443547813)) (node (lf 3195157) (lf 85221680791566) (lf 3195157) (lf 3195157))) (node (node (lf 7315234829) (lf 954870336271843392) (lf 7315234829) (lf 7315234829)) (node (lf 61028331806735) (lf 9371900838335818137628) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127393965) (lf 112162266251316) (lf 139104127393965) (lf 139104127393965)) (node (lf 3293509) (lf 936838892849070116) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548871) (lf 3277139) (lf 1044926383417786406) (lf 548871)) (node (lf 91277957943849737030778894) (lf 1117002671837872200) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123159329702032) (lf 6641602572536254922782) (lf 123159329702032) (lf 123159329702032)) (node (lf 139654017663150) (lf 9150449851752004452406) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1155085) (lf 3359103) (lf 1044949473161969744) (lf 1155085)) (node (lf 1107989974220161190) (lf 783713206245113886) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810587) (lf 9298275992726942973982) (lf 1810587) (lf 1810587)) (node (lf 140204310421687) (lf 116561923440716) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10182836931262867980292) (lf 13087522846) (lf 7674584201973245181964) (lf 10182836931262867980292)) (node (lf 12819292335) (lf 1116992772810670134) (lf 12819292335) (lf 12819292335)) (node (lf 2105569) (lf 16912810108) (lf 2105569) (lf 2105569)) (node (lf 141304359002361) (lf 108859906113544) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125906229436549) (lf 1135002771930857507) (lf 9076861061328427384936) (lf 125906229436549)) (node (lf 14027399365) (lf 7084324429206577840156) (lf 14027399365) (lf 14027399365)) (node (lf 16577781959) (lf 9371765740242601426990) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 16844783636) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 114359611818040) (lf 7158066364012550996100)) (node (lf 20401618988) (lf 963886881576763476) (lf 20401618988) (lf 20401618988)) (node (lf 12544308438262509879364) (lf 9371729702649489375262) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867093) (lf 117659958689846) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112709673787525) (lf 95667175841838) (lf 1071984265065775208) (lf 112709673787525)) (node (lf 1548467) (lf 109962438246472) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 900818892795478068) (lf 6241820749) (lf 6241820749)) (node (lf 1693419988264583272) (lf 16912449614) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1286173) (lf 123158389915744) (lf 891803990382395414) (lf 1286173)) (node (lf 1630403) (lf 13691387980) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 819749695416352812) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 17181138952) (lf 3187075) (lf 3187075))) (node (node (lf 100617059360903) (lf 1008913530995081268) (lf 100617059360903) (lf 100617059360903)) (node (lf 42336231399437) (lf 98966515908636) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108474212521) (lf 116559910174766) (lf 128108474212521) (lf 128108474212521)) (node (lf 3244337) (lf 17181925396) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3260777) (lf 1130512371275055172) (lf 1105927)) (node (lf 64325255864341) (lf 15033172003) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134471) (lf 9371765731446508404766) (lf 14430134471) (lf 14430134471)) (node (lf 136905641205941) (lf 112163071557696) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 25840603750407) (lf 1597584) (lf 140753327317100) (lf 25840603750407)) (node (lf 4362575925) (lf 11543904300) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 12886278208) (lf 1826911) (lf 1826911)) (node (lf 1007731) (lf 139653010145376) (lf 1007731) (lf 1007731))) (node (node (lf 1581215) (lf 918828892922937388) (lf 8560181054193896308774) (lf 1581215)) (node (lf 8412634141899923931268) (lf 1135030261064368224) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 109962706092076) (lf 7315693605) (lf 7315693605)) (node (lf 3227913) (lf 1044920335097200652) (lf 3227913) (lf 3227913))) (node (node (lf 11745468587) (lf 1008913531129298998) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629957) (lf 7527172387765978988572) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 7379562419573154644020) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 134150821412886) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188989884648439812) (lf 3211639) (lf 140754334285892) (lf 1188989884648439812)) (node (lf 65425170178103) (lf 774704907478728732) (lf 65425170178103) (lf 65425170178103)) (node (lf 16711950549) (lf 963857187447881758) (lf 16711950549) (lf 16711950549)) (node (lf 69826975260759) (lf 136352327729216) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 114908697059469) (lf 1116999920441557020) (lf 108856348950536) (lf 114908697059469)) (node (lf 12684992669) (lf 819754097892048948) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 117659019165774) (lf 1843297) (lf 1843297)) (node (lf 9445872513899808129212) (lf 85221546491912) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368227) (lf 878307492130979886) (lf 1153035866970128452) (lf 1368227)) (node (lf 40136939708425) (lf 9150296715071022415900) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 136350985551916) (lf 7986815079) (lf 7986815079)) (node (lf 3211543) (lf 85221681070094) (lf 3211543) (lf 3211543))) (node (node (lf 130303739076749) (lf 1008913531800387648) (lf 130303739076749) (lf 130303739076749)) (node (lf 61029271330887) (lf 9371954881531346681884) (lf 61029271330887) (lf 61029271330887)) (node (lf 1135037413930401964) (lf 9371900851529957670964) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3227975) (lf 1130531060825522212) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1071947981182058534) (lf 1106053)) (node (lf 855780147877691534) (lf 963882483530252364) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438002440724053245970) (lf 7527046288075924013086) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986913395) (lf 109963377180726) (lf 7986913395) (lf 7986913395))) (node (node (lf 24740957888517) (lf 3506559) (lf 1071971070926241872) (lf 24740957888517)) (node (lf 66524816023605) (lf 900806796556959774) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826971) (lf 900814494748966956) (lf 1826971) (lf 1826971)) (node (lf 135805189939383) (lf 9150548943038434689100) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832446984211) (lf 94569275613228) (lf 9076861010750892507148) (lf 47832446984211)) (node (lf 17114325167) (lf 918839886764146752) (lf 17114325167) (lf 17114325167)) (node (lf 942181) (lf 1144052855092527228) (lf 942181) (lf 942181)) (node (lf 141304358969537) (lf 127553751547912) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 8412526040113556504708) (lf 878301994975412276) (lf 9076897092324469669996) (lf 8412526040113556504708)) (node (lf 1044949476249747652) (lf 7822194192156302082076) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1908841) (lf 9150449847353957941294) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 114359611818004) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3473761) (lf 129752774836280) (lf 2483101701)) (node (lf 92487031301390908245950482) (lf 1117009268907638868) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832804037) (lf 7822230222052832739358) (lf 14832804037) (lf 14832804037)) (node (lf 68727329169461) (lf 138550679928886) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112710479093893) (lf 100065222246435) (lf 1108013062084804712) (lf 112710479093893)) (node (lf 1564851) (lf 117659019640918) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 1135006073419169844) (lf 6241755165) (lf 6241755165)) (node (lf 16712130805) (lf 136353669906516) (lf 16712130805) (lf 16712130805))) (node (node (lf 10478164998020038606860) (lf 136350717116483) (lf 7674593222366639472676) (lf 10478164998020038606860)) (node (lf 46734412161093) (lf 116557896908878) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 9297978762848117375020) (lf 1925315) (lf 1925315)) (node (lf 3260675) (lf 1130481581190922252) (lf 3260675) (lf 3260675))) (node (node (lf 8486322024707362447522) (lf 1135014320561684532) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928551661581) (lf 7822239228152575868956) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 123156980039726) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3277107) (lf 16844783638) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764803079) (lf 3195245) (lf 1130531062973005892) (lf 4764803079)) (node (lf 134702322573477) (lf 1117015865977405536) (lf 134702322573477) (lf 134702322573477)) (node (lf 16577650887) (lf 7822284265248361283614) (lf 16577650887) (lf 16577650887)) (node (lf 139104664330421) (lf 12885540928) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9961593105863866925062) (lf 878296495806578716) (lf 1108016360619688046) (lf 9961593105863866925062)) (node (lf 4094074925) (lf 810743600102408238) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 963880282695057480) (lf 6510338079) (lf 6510338079)) (node (lf 2056435) (lf 10402881544) (lf 2056435) (lf 2056435))) (node (node (lf 1581213) (lf 954857684640038947) (lf 936857579513495608) (lf 1581213)) (node (lf 47834058006599) (lf 1135043455203901560) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709733) (lf 9150503889449974857772) (lf 15906709733) (lf 15906709733)) (node (lf 3178765) (lf 1071941932861472780) (lf 3178765) (lf 3178765))) (node (node (lf 15772016811) (lf 1116999922186387510) (lf 15772016811) (lf 15772016811)) (node (lf 8707800064226900869260) (lf 9150503880653881835548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429788191944845590572) (lf 105565196386356) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3440961) (lf 17181925398) (lf 3440961) (lf 3440961)))) (node (node (node (lf 145140366778372) (lf 3342711) (lf 1130531063107223622) (lf 145140366778372)) (node (lf 65424633258007) (lf 864776900026302492) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843401) (lf 1144001175227056158) (lf 1843401) (lf 1843401)) (node (lf 113039213253971786519593014) (lf 9372062987713613070400) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1204243) (lf 878296495940796446) (lf 936856480001851400) (lf 1204243)) (node (lf 4362592303) (lf 98965710815284) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 139649252048974) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902398014) (lf 10402037768) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10773132750418740527108) (lf 900827139535339566) (lf 1153055658179723332) (lf 10773132750418740527108)) (node (lf 57729796874309) (lf 810740302372831260) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 9372062976718496792620) (lf 7449927751) (lf 7449927751)) (node (lf 3391773) (lf 1130517865209397262) (lf 3391773) (lf 3391773))) (node (node (lf 1062952877763674252) (lf 1135012667535654947) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929465358) (lf 9298275991627431346204) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438324303) (lf 9150593965840568942644) (lf 69826438324303) (lf 69826438324303)) (node (lf 3457353) (lf 1130537657895387172) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1107976778201088038) (lf 1597573)) (node (lf 1071961176664227982) (lf 1117004870861127756) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 94568603549726) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 9150503894947532996662) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887797112474035109892) (lf 107214463729699) (lf 1107999867945271376) (lf 9887797112474035109892)) (node (lf 499763) (lf 10604380190) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 1116987276863143980) (lf 2056395) (lf 2056395)) (node (lf 9150697582724241866934) (lf 139651667968076) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10256777044238822162438) (lf 98967321337908) (lf 9076861011850404134926) (lf 10256777044238822162438)) (node (lf 1441187619047702584) (lf 1116998270368809024) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843811) (lf 95669054717996) (lf 843811) (lf 843811)) (node (lf 141303956119745) (lf 138004547862536) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 10847144912192639614982) (lf 900818886352986164) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7181295691) (lf 9297933718055750565916) (lf 7181295691) (lf 7181295691)) (node (lf 1621353597059760200) (lf 109962840309806) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3260711) (lf 129752774836244) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 134150821412920) (lf 4630618117)) (node (lf 12282388627) (lf 1008923977362178134) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003847) (lf 9371756724247253647390) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028083) (lf 9372080996614564446262) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7526974222789667537028) (lf 112163273441356) (lf 1071986464089030764) (lf 7526974222789667537028)) (node (lf 1466539) (lf 138549740568700) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 954863187835650102) (lf 15101304989) (lf 15101304989)) (node (lf 141303956283625) (lf 9372081013107238862932) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 34636696838159) (lf 783720897659125804) (lf 1153030367264423972) (lf 34636696838159)) (node (lf 97926681115941660810297348) (lf 138548129792078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 7822284272944942678060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3416479) (lf 738675560435449868) (lf 3416479) (lf 3416479))) (node (node (lf 128104447402149) (lf 864791188510081078) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 9371765730346996776988) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 139649654702126) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 138001997414422) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617434119) (lf 3244399) (lf 1130534361507938372) (lf 2617434119)) (node (lf 134153036538034) (lf 16912449603) (lf 134153036538034) (lf 134153036538034)) (node (lf 16711868629) (lf 9371810767442782191646) (lf 16711868629) (lf 16711868629)) (node (lf 9150688575524852891828) (lf 9150539929242110165056) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 96217938911367) (lf 878301993364799516) (lf 1130538762775740532) (lf 96217938911367)) (node (lf 8389107757) (lf 918829991159496750) (lf 8389107757) (lf 8389107757)) (node (lf 8523604047) (lf 1135017068535447624) (lf 8523604047) (lf 8523604047)) (node (lf 14020088513050675216444) (lf 90170356359204) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1843345) (lf 1116987273641295907) (lf 1108015258624950328) (lf 1843345)) (node (lf 1035945575462789314) (lf 6346391615862070296604) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443613413) (lf 116559775957036) (lf 16443613413) (lf 16443613413)) (node (lf 3211535) (lf 1107970729880502284) (lf 3211535) (lf 3211535))) (node (node (lf 3020201997) (lf 1144021519950659638) (lf 3020201997) (lf 3020201997)) (node (lf 61028331806795) (lf 10469621788) (lf 61028331806795) (lf 61028331806795)) (node (lf 130307900154029) (lf 7527172400960118521908) (lf 130307900154029) (lf 130307900154029)) (node (lf 3178821) (lf 882795697320525860) (lf 3178821) (lf 3178821)))) (node (node (node (lf 5033271307) (lf 3449251) (lf 1130534361642156102) (lf 5033271307)) (node (lf 93696104730989123407855638) (lf 954848892573876252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 117658348077086) (lf 778333) (lf 778333)) (node (lf 136905775538391) (lf 963880277192065096) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14161436819) (lf 878301993499017246) (lf 1044943972181000200) (lf 14161436819)) (node (lf 4228309023) (lf 1135006071808557108) (lf 4228309023) (lf 4228309023)) (node (lf 15101321425) (lf 1008923975550238806) (lf 15101321425) (lf 15101321425)) (node (lf 141304358887647) (lf 90170355646472) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 99517413531813) (lf 107214061289518) (lf 1153049061244076102) (lf 99517413531813)) (node (lf 12101532530700077023300) (lf 954855490448949276) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 6912794663) (lf 98967723868206) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 1071941932995690510) (lf 3522845) (lf 3522845))) (node (node (lf 3154468903) (lf 918844288233209928) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 819747501761806366) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438094895) (lf 139650057355316) (lf 69826438094895) (lf 69826438094895)) (node (lf 3391821) (lf 91269867438118) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 1130512369261789222) (lf 90117)) (node (lf 7449600047) (lf 13422362659) (lf 7449600047) (lf 7449600047)) (node (lf 123159329734856) (lf 11275583518) (lf 123159329734856) (lf 123159329734856)) (node (lf 139654017663206) (lf 7822284278442500816950) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 13624254603) (lf 3416479) (lf 140750777180230) (lf 13624254603)) (node (lf 135252682399922) (lf 1144000076923781148) (lf 135252682399922) (lf 135252682399922)) (node (lf 1810643) (lf 136350046027806) (lf 1810643) (lf 1810643)) (node (lf 136905775440055) (lf 139651399532616) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 29139004465157) (lf 1008893184392323102) (lf 140753058463752) (lf 29139004465157)) (node (lf 12953575607) (lf 100065222443062) (lf 12953575607) (lf 12953575607)) (node (lf 17248821469) (lf 1135030262674980960) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099733975230) (lf 107762541953032) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125905424130181) (lf 11677491246) (lf 1153052360450097232) (lf 125905424130181)) (node (lf 14027399367) (lf 1144006674798854172) (lf 14027399367) (lf 14027399367)) (node (lf 16577847527) (lf 8264961095818015064110) (lf 16577847527) (lf 16577847527)) (node (lf 3490079) (lf 137999715434516) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1204363) (lf 3473755) (lf 138001863180344) (lf 1204363)) (node (lf 20401471532) (lf 136352529055822) (lf 20401471532) (lf 20401471532)) (node (lf 64327135158293) (lf 7822203200455068467230) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 116560447045686) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049483) (lf 94567664214060) (lf 140754334384208) (lf 95118293049483)) (node (lf 1007679) (lf 95668787085358) (lf 1007679) (lf 1007679)) (node (lf 6510321741) (lf 864786797241565230) (lf 6510321741) (lf 6510321741)) (node (lf 66528440393785) (lf 15033172046) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1302683) (lf 109964250382408) (lf 1108015258624950292) (lf 1302683)) (node (lf 614467) (lf 1135017066924834888) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 9371756731943835041836) (lf 1990885) (lf 1990885)) (node (lf 1157564758855778496) (lf 138005084798984) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 100616656707719) (lf 954870335466537012) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053954476615417994) (lf 95667980976156) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835915945) (lf 1008901980485697582) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457327) (lf 138005084798996) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 17180876856) (lf 13221601413)) (node (lf 31339638579221) (lf 1135024766928781398) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248672326) (lf 100066161770526) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104933028069) (lf 9371846814931498893376) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171471) (lf 123158389719136) (lf 1108015261108060268) (lf 1171471)) (node (lf 2056347) (lf 918828891647868972) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 1135007172930797622) (lf 14832738461) (lf 14832738461)) (node (lf 2056315) (lf 9372062999808240975958) (lf 2056315) (lf 2056315))) (node (node (lf 999903581552459918) (lf 878301994438541356) (lf 9076734923155465437220) (lf 999903581552459918)) (node (lf 117111747289221) (lf 1144030863249358932) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 9371810775139363586092) (lf 7047258149) (lf 7047258149)) (node (lf 3383707) (lf 891797947766325260) (lf 3383707) (lf 3383707))) (node (node (lf 15570641060) (lf 954870335600754742) (lf 15570641060) (lf 15570641060)) (node (lf 114912724033677) (lf 9150449837458353291292) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 8264961099116549947444) (lf 15906726059) (lf 15906726059)) (node (lf 3359035) (lf 138004547862550) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3195253) (lf 140750642249755) (lf 13356032135)) (node (lf 31339772796951) (lf 1144050657881211000) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761481) (lf 112160789856286) (lf 1761481) (lf 1761481)) (node (lf 69827109511255) (lf 123158187999296) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 783713206245908614) (lf 963877533110681628) (lf 140754334695542) (lf 783713206245908614)) (node (lf 12685058221) (lf 1116988374764159022) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 1117004869049188428) (lf 14967038111) (lf 14967038111)) (node (lf 9445872513900345131228) (lf 138005084799003) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 352291) (lf 819750793317302307) (lf 1153030369411907652) (lf 352291)) (node (lf 1646665) (lf 7822131141761518780444) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 9150548925446248644652) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 738675560569667598) (lf 3277077) (lf 3277077))) (node (node (lf 59926403915789) (lf 963875879145439267) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556295) (lf 117658213859356) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135037413930598604) (lf 954862082686828596) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3342661) (lf 936838890701586468) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3342675) (lf 1130531060959739942) (lf 286739)) (node (lf 96218744414351) (lf 1144024269602144328) (lf 96218744414351) (lf 96218744414351)) (node (lf 1008921229187940496) (lf 6715389548831227346974) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139654017630382) (lf 9298023804341949300790) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 24740957888523) (lf 3383707) (lf 1130531063778312272) (lf 24740957888523)) (node (lf 35737953558581) (lf 810734804009386014) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 9372080983420424912926) (lf 1827027) (lf 1827027)) (node (lf 140204310323415) (lf 9298113888429124780108) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10182981059645083369476) (lf 1116999920575774750) (lf 1153029266142167052) (lf 10182981059645083369476)) (node (lf 12819292319) (lf 1135007171320184886) (lf 12819292319) (lf 12819292319)) (node (lf 17248821457) (lf 17047027838) (lf 17248821457) (lf 17248821457)) (node (lf 141304359002337) (lf 138001997414408) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8412526040113757855906) (lf 1135014320159031342) (lf 1153055660595642472) (lf 8412526040113757855906)) (node (lf 128107132035269) (lf 7379472334386467536924) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 7379562416274619760686) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 107762541953044) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3375457) (lf 138002668585016) (lf 1089541)) (node (lf 1466419) (lf 1008922877850550356) (lf 1466419) (lf 1466419)) (node (lf 12544200348022960848916) (lf 6715425577628246376478) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727597867061) (lf 123157516910646) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112710479126669) (lf 107214061830190) (lf 1130534363923857512) (lf 112710479126669)) (node (lf 1548459) (lf 112161461502028) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 918833291304992820) (lf 8389369941) (lf 8389369941)) (node (lf 1693419988264583224) (lf 17046683726) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 33537050976269) (lf 1376291) (lf 140750642249750) (lf 33537050976269)) (node (lf 1663171) (lf 1117004867438575692) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 7822239236948668891180) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 17180876808) (lf 3195139) (lf 3195139))) (node (node (lf 127005875364007) (lf 13087703092) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162629) (lf 9371756723147742019612) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835670185) (lf 9150539919346505515054) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309873) (lf 90170355646486) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 936856485035114564) (lf 1006706695)) (node (lf 64324987297813) (lf 15033720928) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650899) (lf 7379562407478526738462) (lf 16577650899) (lf 16577650899)) (node (lf 136905641074869) (lf 9150503900445091135552) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 43432789794823) (lf 136352529252472) (lf 140754334613612) (lf 43432789794823)) (node (lf 4362575917) (lf 1116987275252531244) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 918844286421270600) (lf 6510338135) (lf 6510338135)) (node (lf 1007723) (lf 138555109113976) (lf 1007723) (lf 1007723))) (node (node (lf 1843359) (lf 918841537910636588) (lf 1153035864956862502) (lf 1843359)) (node (lf 8412670170696942895236) (lf 16644178040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 7822338316140471222316) (lf 7852564549) (lf 7852564549)) (node (lf 3260681) (lf 1130531059214909452) (lf 3260681) (lf 3260681))) (node (node (lf 11611234443) (lf 12214255651) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 109961632350236) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 7527136372163099492404) (lf 68726792478797) (lf 68726792478797)) (node (lf 3350935) (lf 135250333057046) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989884648439812) (lf 3252619) (lf 936857584546742342) (lf 1188989884648439812)) (node (lf 31339772698647) (lf 783712106733486108) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711852233) (lf 10603839518) (lf 16711852233) (lf 16711852233)) (node (lf 69826975162455) (lf 138551351017536) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 14026940559) (lf 1135014318951071772) (lf 936838887815544840) (lf 14026940559)) (node (lf 16980091053) (lf 864790094165835828) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348688) (lf 1376334) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9335178535360133824700) (lf 137998104625160) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1400995) (lf 900815587817930787) (lf 1153049061109858372) (lf 1400995)) (node (lf 57729796874311) (lf 9297870667660967264284) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 138550008840236) (lf 7047274567) (lf 7047274567)) (node (lf 3277079) (lf 882790748645785614) (lf 3277079) (lf 3277079))) (node (node (lf 846771849111306380) (lf 12885426211) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232104501263) (lf 136349911810076) (lf 52232104501263) (lf 52232104501263)) (node (lf 9298226494919463764140) (lf 117659824472116) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3260743) (lf 1062939682415673380) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 1130534359494672422) (lf 1138821)) (node (lf 1071961176664260774) (lf 1008918477656555596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 774706002561171486) (lf 16309199059) (lf 16309199059)) (node (lf 7986896979) (lf 9150485880549023481910) (lf 7986896979) (lf 7986896979))) (node (node (lf 42333143932933) (lf 3539327) (lf 1130534362313244752) (lf 42333143932933)) (node (lf 1405158271937331252) (lf 918821195066474526) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1728715) (lf 918828893258481708) (lf 1728715) (lf 1728715)) (node (lf 9372063017957968363734) (lf 123158993305676) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 47832447049751) (lf 107213927809068) (lf 7674584203072756809742) (lf 47832447049751)) (node (lf 17114325151) (lf 105562780581952) (lf 17114325151) (lf 17114325151)) (node (lf 827459) (lf 6641611587432091074604) (lf 827459) (lf 827459)) (node (lf 141304358772929) (lf 127551604064264) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1368103) (lf 864790088998453300) (lf 1153056760375722092) (lf 1368103)) (node (lf 5302231115) (lf 7895981168451274506268) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738633) (lf 9298023799943902789678) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162407) (lf 138002668584980) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 138004547862584) (lf 4630585349)) (node (lf 12282405043) (lf 1135023667417153620) (lf 12282405043) (lf 12282405043)) (node (lf 16443416773) (lf 98966650126366) (lf 16443416773) (lf 16443416773)) (node (lf 112434676557187077582389300) (lf 139650191573046) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 112711552835717) (lf 107214598701110) (lf 1130538761970434152) (lf 112711552835717)) (node (lf 1564843) (lf 123156577779808) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 1144013272673927220) (lf 8389369885) (lf 8389369885)) (node (lf 141303956300009) (lf 138552693194836) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14832345229) (lf 138551552704636) (lf 936838887815708708) (lf 14832345229)) (node (lf 97926681115943860034904130) (lf 117657408553038) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 9371765739143089799212) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 85221546557452) (lf 3318163) (lf 3318163))) (node (node (lf 8486285992611741450374) (lf 1144013269854748707) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114947140) (lf 100066027552796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150634525732254580904) (lf 9150593962542034059310) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391797) (lf 107762541953046) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543626759) (lf 3244397) (lf 1062957274601717828) (lf 1543626759)) (node (lf 134702859460773) (lf 1144037463741677664) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553951430) (lf 105563719991326) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618513108) (lf 1135012667535769664) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 96216999387275) (lf 783712100156727324) (lf 1130538762373087342) (lf 96216999387275)) (node (lf 4094074909) (lf 819750799357165614) (lf 4094074909) (lf 4094074909)) (node (lf 6376054863) (lf 1008916278968844360) (lf 6376054863) (lf 6376054863)) (node (lf 2056427) (lf 85221547401228) (lf 2056427) (lf 2056427))) (node (node (lf 1843357) (lf 954870334929666092) (lf 140750776483896) (lf 1843357)) (node (lf 98530627489893313900199942) (lf 1144050654458658936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443580645) (lf 9298077842039919706156) (lf 16443580645) (lf 16443580645)) (node (lf 3195149) (lf 1130534357749841932) (lf 3195149) (lf 3195149))) (node (node (lf 1417261) (lf 1135007169977434147) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 9298077833243826683932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429720636300764741676) (lf 9150449850652492824628) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3506497) (lf 747687708499165220) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138699) (lf 3375481) (lf 1062958374113345606) (lf 1138699)) (node (lf 65424633159703) (lf 900805697045331996) (lf 65424633159703) (lf 65424633159703)) (node (lf 2040033) (lf 116558836432926) (lf 2040033) (lf 2040033)) (node (lf 113038991888536552793096246) (lf 9372081002112122585152) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1543675923) (lf 783713199668355102) (lf 1044942872669356040) (lf 1543675923)) (node (lf 4362592287) (lf 954862086713409588) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818512) (lf 14228455508) (lf 193520556818512) (lf 193520556818512)) (node (lf 14093884496544365527102) (lf 16844488712) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10773348923200854310916) (lf 918829986595848227) (lf 1153056757691367492) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 819747501627588636) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 9372080991117006307372) (lf 7449927719) (lf 7449927719)) (node (lf 3440925) (lf 1044920335231418382) (lf 3440925) (lf 3440925))) (node (node (lf 8707709974640019669132) (lf 1144019866924613667) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 9372062967922403770396) (lf 1712209) (lf 1712209)) (node (lf 69826438324271) (lf 9371954894725486215220) (lf 69826438324271) (lf 69826438324271)) (node (lf 3162443) (lf 1107975678689460260) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 1130538757541249062) (lf 1138823)) (node (lf 8781505959233624260750) (lf 116561319460942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 9150359766565317345310) (lf 16309182611) (lf 16309182611)) (node (lf 16577880275) (lf 9298077847537477845046) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887797121270128132100) (lf 107212988088350) (lf 1130538760359821392) (lf 9887797121270128132100)) (node (lf 499739) (lf 1116979578671136798) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 1135001675372658732) (lf 1663131) (lf 1663131)) (node (lf 9372063017957162926262) (lf 14227767374) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1269787) (lf 107214464679988) (lf 936838887815544852) (lf 1269787)) (node (lf 140750441922748) (lf 1135012668878323776) (lf 140750441922748) (lf 140750441922748)) (node (lf 942147) (lf 7084360466799689891884) (lf 942147) (lf 942147)) (node (lf 1157564759124410592) (lf 130852286480392) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 88859811120685952352403462) (lf 900827139937992756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214667) (lf 9371720694350722990108) (lf 5302214667) (lf 5302214667)) (node (lf 13282196222757368004680) (lf 7822338317239982850094) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309863) (lf 138004547862548) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 138005084799032) (lf 2483200005)) (node (lf 16308953267) (lf 14362001443) (lf 16308953267) (lf 16308953267)) (node (lf 47834326425623) (lf 7527091324072197799966) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641320629) (lf 900825483825446976) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7527046280383705464964) (lf 9664315427) (lf 1130534364192292972) (lf 7527046280383705464964)) (node (lf 1466523) (lf 139649252196478) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 963870387090407478) (lf 14832804045) (lf 14832804045)) (node (lf 17249018101) (lf 123159664394326) (lf 17249018101) (lf 17249018101))) (node (node (lf 10551960965571011592206) (lf 878297596391964716) (lf 8560226089090658467876) (lf 10551960965571011592206)) (node (lf 97926681115943859833552900) (lf 139647641436238) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 7896071249239915102252) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 747682759690207244) (lf 3449251) (lf 3449251))) (node (node (lf 11342758052) (lf 900819985864613942) (lf 11342758052) (lf 11342758052)) (node (lf 130305886871749) (lf 864776895597117468) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 9298276001523035996206) (lf 7449976939) (lf 7449976939)) (node (lf 3178809) (lf 114359611818006) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 1098986071620747332) (lf 4764917767)) (node (lf 134152566751396) (lf 16913031292) (lf 134152566751396) (lf 134152566751396)) (node (lf 1761493) (lf 109961766567966) (lf 1761493) (lf 1761493)) (node (lf 9298262528114529304756) (lf 9298113881832055013440) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6420178585566483398790) (lf 878307490923020316) (lf 140753864188020) (lf 6420178585566483398790)) (node (lf 8389107741) (lf 95667175931950) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 1144024267790205000) (lf 6375989279) (lf 6375989279)) (node (lf 14020088513050138345532) (lf 91269867986982) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1843393) (lf 1116999921515298860) (lf 140753863868472) (lf 1843393)) (node (lf 963880284776317062) (lf 6420178592157042720796) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676933) (lf 9150539918246993887276) (lf 15906676933) (lf 15906676933)) (node (lf 3244303) (lf 140747891376140) (lf 3244303) (lf 3244303))) (node (node (lf 7315234853) (lf 918841539252813888) (lf 7315234853) (lf 7315234853)) (node (lf 61028331806791) (lf 1144000075715428380) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127590605) (lf 109963242962996) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195205) (lf 891802896575283236) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2885804043) (lf 3187075) (lf 1098987171132375110) (lf 2885804043)) (node (lf 135801968418983) (lf 1008892088102420508) (lf 135801968418983) (lf 135801968418983)) (node (lf 761939) (lf 9298122870339612098590) (lf 761939) (lf 761939)) (node (lf 136905775538359) (lf 13422411848) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 115460667555987) (lf 900827138461597726) (lf 140750776483848) (lf 115460667555987)) (node (lf 8523341879) (lf 1144013271063314484) (lf 8523341879) (lf 8523341879)) (node (lf 17248821471) (lf 14362673238) (lf 17248821471) (lf 17248821471)) (node (lf 141304358887615) (lf 91269867290632) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 95119098552453) (lf 1008901980485435427) (lf 9076861042636729712710) (lf 95119098552453)) (node (lf 12101532526851584983048) (lf 963862689703706652) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040927463) (lf 7379517380278345973806) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 1130534357884059662) (lf 3359007) (lf 3359007))) (node (node (lf 3154468879) (lf 109962102161480) (lf 3154468879) (lf 3154468879)) (node (lf 53331750395977) (lf 864783498035593246) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584176538450182190) (lf 9372062981116543303732) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3457357) (lf 137999849816102) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 936839992360697894) (lf 548869)) (node (lf 7449468943) (lf 13423370312) (lf 7449468943) (lf 7449468943)) (node (lf 1008921229187940496) (lf 1116985077168799774) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1144045712696983726) (lf 8265006136212335362102) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13624270987) (lf 3506557) (lf 140750776918086) (lf 13624270987)) (node (lf 135252212596902) (lf 92369581113374) (lf 135252212596902) (lf 135252212596902)) (node (lf 1810635) (lf 138549069316126) (lf 1810635) (lf 1810635)) (node (lf 136905775308983) (lf 13690847308) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 46731190509573) (lf 1008913529518686238) (lf 1108015258624950280) (lf 46731190509573)) (node (lf 12953575599) (lf 954863186225037366) (lf 12953575599) (lf 12953575599)) (node (lf 17248821457) (lf 1144037461929738336) (lf 17248821457) (lf 17248821457)) (node (lf 9445881521099197104318) (lf 138001863180296) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99517413499013) (lf 13087653934) (lf 1153055658985029712) (lf 99517413499013)) (node (lf 128107132035271) (lf 6641602571436743295004) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 100067235512366) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 91269867290644) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597579) (lf 3490139) (lf 108862053597240) (lf 1597579)) (node (lf 167130062766124) (lf 138546787237923) (lf 167130062766124) (lf 167130062766124)) (node (lf 51132995510293) (lf 8264925058224903012382) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329415253) (lf 9150539923744552026166) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 112711552835723) (lf 107213927612460) (lf 1062977065811017832) (lf 112711552835723)) (node (lf 94905178124558540946620442) (lf 100066833596470) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389402717) (lf 900815594260594734) (lf 8389402717) (lf 8389402717)) (node (lf 66528440295481) (lf 1117015860944044110) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1269907) (lf 112163273637964) (lf 140753863868436) (lf 1269907)) (node (lf 680003) (lf 112159850348620) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 7084369473998944649260) (lf 1876163) (lf 1876163)) (node (lf 1157563659344150720) (lf 135250333057032) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 127005875314855) (lf 963869282075697204) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 9297942725255005323292) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 11677581358) (lf 128108608430249) (lf 128108608430249)) (node (lf 3178801) (lf 135250333057044) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 17181925432) (lf 13221798021)) (node (lf 31339638464533) (lf 1144031961552699459) (lf 31339638464533) (lf 31339638464533)) (node (lf 12617996332616565440534) (lf 9150404802561591132190) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104933028053) (lf 918839882334961728) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 25840603750411) (lf 1179683) (lf 1108015258960576620) (lf 25840603750411)) (node (lf 9224227824150015983770) (lf 94567664304172) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353181) (lf 1144014372185554998) (lf 16980353181) (lf 16980353181)) (node (lf 1024123) (lf 136354475212896) (lf 1024123) (lf 1024123))) (node (node (lf 1302685) (lf 878307491996762156) (lf 1153035864822644772) (lf 1302685)) (node (lf 8412670172896167502018) (lf 14362476630) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 7527172396562072010796) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 1130512367516958732) (lf 3178761) (lf 3178761))) (node (node (lf 3154485291) (lf 963870381587324982) (lf 3154485291) (lf 3154485291)) (node (lf 130306960662733) (lf 9298023790048298139676) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 100067638165556) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 130852286480406) (lf 3391803) (lf 3391803)))) (node (node (node (lf 108862792384647) (lf 3277173) (lf 140750642962500) (lf 108862792384647)) (node (lf 65424767508531) (lf 711654512695427100) (lf 65424767508531) (lf 65424767508531)) (node (lf 2040023) (lf 9298077834343338311710) (lf 2040023) (lf 2040023)) (node (lf 69827109511223) (lf 9150593972437638709312) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 783713206178758790) (lf 10469531676) (lf 936826793187459080) (lf 783713206178758790)) (node (lf 12685058205) (lf 1135002773273673774) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 1135019267558703180) (lf 17114587295) (lf 17114587295)) (node (lf 9445872513900345131196) (lf 135250333098102) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 417827) (lf 878301994572759086) (lf 8560226106682844512324) (lf 417827)) (node (lf 44535120453701) (lf 7895918118056491204636) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 9371909854331165917228) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 747682759824424974) (lf 3293461) (lf 3293461))) (node (node (lf 95119232770189) (lf 963875879145463872) (lf 95119232770189) (lf 95119232770189)) (node (lf 43435743043599) (lf 9298122869240100470812) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135037413930598572) (lf 12080234548) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3162439) (lf 1130517866685792292) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 1062940781927301158) (lf 548883)) (node (lf 131403384971407) (lf 112163272900684) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839167571) (lf 7084324430306089467934) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983726) (lf 9371810780636921724982) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 42333143932939) (lf 3408255) (lf 1062963871671484496) (lf 42333143932939)) (node (lf 66524279136309) (lf 819742003264143390) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827019) (lf 783720904437121068) (lf 1827019) (lf 1827019)) (node (lf 140204310323383) (lf 9371900864724097204300) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 30238650327059) (lf 1135014319085289502) (lf 8707800028486463782924) (lf 30238650327059)) (node (lf 17114325175) (lf 1144014370574942262) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 1135043456814514296) (lf 843877) (lf 843877)) (node (lf 141304359002305) (lf 114359611817992) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8412490009117514285188) (lf 1144021519413788718) (lf 1153056760107286632) (lf 8412490009117514285188)) (node (lf 15638012101) (lf 7527046286976412385308) (lf 15638012101) (lf 15638012101)) (node (lf 15503777959) (lf 864786791201767470) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 138001863180308) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3408225) (lf 127553751547960) (lf 872488965)) (node (lf 3691421747) (lf 14228676692) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509879316) (lf 7527082316872943042590) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528305913909) (lf 9150593966940080570422) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 112711552868493) (lf 98965710725172) (lf 1099005862830047336) (lf 112711552868493)) (node (lf 1548443) (lf 11275468878) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 954862088324022324) (lf 6241820701) (lf 6241820701)) (node (lf 141303956300021) (lf 123159530176596) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 51129237020685) (lf 1376419) (lf 140751447654422) (lf 51129237020685)) (node (lf 1728707) (lf 1135019265948090444) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 100067101294636) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 17181925384) (lf 3219847) (lf 3219847))) (node (node (lf 127005338427527) (lf 1116999922052169780) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535388872717) (lf 7084369465202851627036) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129425608) (lf 8265105211006091182126) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162419) (lf 91269867290646) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1543577607) (lf 3342697) (lf 1130517868833275972) (lf 1543577607)) (node (lf 93091568025198314593337380) (lf 15033172035) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038151) (lf 7527136360068471586846) (lf 14967038151) (lf 14967038151)) (node (lf 139104664461525) (lf 9298077853035035983936) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 43433863667727) (lf 139647641436227) (lf 1099009161364930670) (lf 43433863667727)) (node (lf 4362575901) (lf 1135001673762045996) (lf 4362575901) (lf 4362575901)) (node (lf 6510338127) (lf 109962437705800) (lf 6510338127) (lf 6510338127)) (node (lf 2072827) (lf 139654620758136) (lf 2072827) (lf 2072827))) (node (node (lf 12953313425) (lf 94568939372588) (lf 9076861025044543668262) (lf 12953313425)) (node (lf 8412670172895966150788) (lf 16912613500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 8265060173910305767468) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 1062934733606715404) (lf 3293449) (lf 3293449))) (node (node (lf 15772000427) (lf 13087719478) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 7822338307344378200092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792429613) (lf 7896071253637961613364) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375425) (lf 138005219033110) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188989884648439812) (lf 3277175) (lf 1130517868967493702) (lf 1188989884648439812)) (node (lf 65424767508519) (lf 810733704497758236) (lf 65424767508519) (lf 65424767508519)) (node (lf 1745097) (lf 1116979577060179998) (lf 1745097) (lf 1745097)) (node (lf 69826975162423) (lf 139650862661696) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 14026940557) (lf 1144021518205829148) (lf 891803990382395400) (lf 14026940557)) (node (lf 16980091037) (lf 900818891184865332) (lf 16980091037) (lf 16980091037)) (node (lf 1585320401457348688) (lf 136350717116494) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089087) (lf 85221680726024) (lf 2089087) (lf 2089087))) (node (node (lf 1466531) (lf 900815593925050414) (lf 9076861041537218084932) (lf 1466531)) (node (lf 44535120453641) (lf 9371657643955939688476) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 139649520484396) (lf 7047274535) (lf 7047274535)) (node (lf 3326231) (lf 891797947900542990) (lf 3326231) (lf 3326231))) (node (node (lf 1062952877763674276) (lf 12885450816) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197523471) (lf 138548935098396) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413527748780) (lf 9150548929844295155764) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3293511) (lf 1071946881670430756) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1098969578946330662) (lf 1204357)) (node (lf 1071952929991475342) (lf 1008918479804039244) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 7822194193255813709854) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 9371846809433940754486) (lf 16577896691) (lf 16577896691))) (node (node (lf 42334217805837) (lf 107213926793251) (lf 1098992668690514000) (lf 42334217805837)) (node (lf 1405189058262908980) (lf 86871082909726) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 2056403) (lf 94569274916908) (lf 2056403) (lf 2056403)) (node (lf 9372063017957968363702) (lf 136353133035596) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10256632915856606773254) (lf 107214062026798) (lf 1153029266276384782) (lf 10256632915856606773254)) (node (lf 1581121) (lf 954868683783176256) (lf 1581121) (lf 1581121)) (node (lf 827427) (lf 6715398563727063498796) (lf 827427) (lf 827427)) (node (lf 141304224751841) (lf 138004279394312) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 10846928735012479320070) (lf 878307492533633076) (lf 1153056760912593012) (lf 10846928735012479320070)) (node (lf 7181279307) (lf 94568469331996) (lf 7181279307) (lf 7181279307)) (node (lf 13282196222757368004680) (lf 9371810776238875213870) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211559) (lf 127553751547924) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 130852286480440) (lf 1409392645)) (node (lf 12148170899) (lf 1144030862041055299) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364932) (lf 9150395795362336374814) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434528969722038816768052) (lf 9298276005921082507318) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 112711552966797) (lf 109960827043875) (lf 140753058881640) (lf 112711552966797)) (node (lf 1564827) (lf 1376400) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 900819992307105846) (lf 15101305037) (lf 15101305037)) (node (lf 17249018103) (lf 139652204838996) (lf 17249018103) (lf 17249018103))) (node (node (lf 990895282651873420) (lf 783720896249823267) (lf 7674728330355460833316) (lf 990895282651873420)) (node (lf 97926090784102505085681668) (lf 1179726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 7527136367765052981292) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 137998104690700) (lf 3326211) (lf 3326211))) (node (node (lf 8486322021408760414342) (lf 1144013269854871604) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344237589254090412032012) (lf 9150404801462079504412) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020816129196200) (lf 136351119769646) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3424565) (lf 138001863180310) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3309933) (lf 1130533261996294212) (lf 2617368583)) (node (lf 103366241173668) (lf 16643981379) (lf 103366241173668) (lf 103366241173668)) (node (lf 15101255893) (lf 9150449838557864919070) (lf 15101255893) (lf 15101255893)) (node (lf 9298276040563618513076) (lf 1144019866924728384) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 96216999387271) (lf 878297595318222876) (lf 140753461534830) (lf 96216999387271)) (node (lf 8389107765) (lf 864786795630952494) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 13423149128) (lf 8523604055) (lf 8523604055)) (node (lf 2072701) (lf 85221681618958) (lf 2072701) (lf 2072701))) (node (node (lf 12953297041) (lf 11544059948) (lf 140751447654456) (lf 12953297041)) (node (lf 98531217785703672605851654) (lf 1144052853481914492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 11543363628) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 1098963530625744908) (lf 3244301) (lf 3244301))) (node (node (lf 3020251149) (lf 1135014320695902262) (lf 3020251149) (lf 3020251149)) (node (lf 8707854107422429315212) (lf 9371864809538799108124) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 9298023803242437673012) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522881) (lf 90170355810340) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006739467) (lf 3408249) (lf 1130533262130511942) (lf 1006739467)) (node (lf 93694038668630720082395158) (lf 918820095554846748) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2040009) (lf 9298113863140357341214) (lf 2040009) (lf 2040009)) (node (lf 113039213249465437307715638) (lf 112163608428616) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 3422724115) (lf 878297595452440606) (lf 140750642249736) (lf 3422724115)) (node (lf 8523358271) (lf 12080775220) (lf 8523358271) (lf 8523358271)) (node (lf 193520556802128) (lf 1117009267095699540) (lf 193520556802128) (lf 193520556802128)) (node (lf 141304358953199) (lf 10402054152) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10773348927598900822020) (lf 918829986596020270) (lf 8560226107782356140102) (lf 10773348927598900822020)) (node (lf 57729259970569) (lf 900812294920405020) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 7527082325669036064814) (lf 7986798663) (lf 7986798663)) (node (lf 3473693) (lf 1062934733740933134) (lf 3473693) (lf 3473693))) (node (node (lf 1062952877763625100) (lf 1144019866924638272) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523156041) (lf 9372080982320913285148) (lf 44535523156041) (lf 44535523156041)) (node (lf 61030076637231) (lf 136351522422836) (lf 61030076637231) (lf 61030076637231)) (node (lf 3244363) (lf 140748495478820) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 140748629696550) (lf 1204359)) (node (lf 4362461229) (lf 117660831105102) (lf 4362461229) (lf 4362461229)) (node (lf 8929188018558074372242) (lf 9297933719155262193694) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 9371864823832450269238) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887797121271134789636) (lf 11275624592) (lf 140751447654427) (lf 9887797121271134789636)) (node (lf 1007677) (lf 1134993977180651550) (lf 1007677) (lf 1007677)) (node (lf 9224371956932425629850) (lf 1144008874627416108) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372058511608756486326) (lf 1008923970718318670) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 237595) (lf 100066832859171) (lf 140750642249748) (lf 237595)) (node (lf 1597507) (lf 1144019868133081152) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 7379508371979579588652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157564759124410560) (lf 138004682096648) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 100617059377319) (lf 918841538447507508) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291179273090748661770) (lf 6715398554930970476572) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1621361843598311496) (lf 112161863598126) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3326247) (lf 130852286480404) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3228003) (lf 135250333057080) (lf 4630683653)) (node (lf 16308920467) (lf 14362894422) (lf 16308920467) (lf 16308920467)) (node (lf 65426781003799) (lf 819741998834958366) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576213) (lf 109964048269376) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7527046286980976582794) (lf 13087408206) (lf 1099008061853302892) (lf 7527046286980976582794)) (node (lf 2056371) (lf 819749699845537836) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 1008906383364194358) (lf 16980353237) (lf 16980353237)) (node (lf 16712114409) (lf 136353804124246) (lf 16712114409) (lf 16712114409))) (node (node (lf 10551960982613777399830) (lf 810742494416699427) (lf 8707800041680603316260) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 14228258900) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 105564659515436) (lf 7315726437) (lf 7315726437)) (node (lf 3482023) (lf 85221546852364) (lf 3482023) (lf 3482023))) (node (node (lf 127554691580068) (lf 900827140072210486) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886871693) (lf 7822284264148849655836) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742795) (lf 7084369478396991160372) (lf 7315742795) (lf 7315742795)) (node (lf 3211577) (lf 127553751547926) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4765048839) (lf 3342703) (lf 1130537660042870852) (lf 4765048839)) (node (lf 1098981675319574692) (lf 17046683683) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711950551) (lf 9298059819944828796958) (lf 16711950551) (lf 16711950551)) (node (lf 9298276040562678857908) (lf 9371900858127027437632) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 711647915559436422) (lf 918841536836894748) (lf 140754334679156) (lf 711647915559436422)) (node (lf 12953559221) (lf 954858788178526254) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 954875282463555660) (lf 8523603999) (lf 8523603999)) (node (lf 114852565098911132447113276) (lf 127553751703656) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1008911880251736208) (lf 1135001672419213347) (lf 140753998102584) (lf 1008911880251736208)) (node (lf 1035937878814244998) (lf 6641539521041959993372) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676901) (lf 9298113870836938735660) (lf 15906676901) (lf 15906676901)) (node (lf 3326223) (lf 140754333827084) (lf 3326223) (lf 3326223))) (node (node (lf 4094009357) (lf 105558351282211) (lf 4094009357) (lf 4094009357)) (node (lf 44535523106831) (lf 116558702215196) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127590573) (lf 9150485879449511854132) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227973) (lf 1130512369127571492) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033287691) (lf 3219847) (lf 1130537660177088582) (lf 5033287691)) (node (lf 135802505322663) (lf 10470162460) (lf 135802505322663) (lf 135802505322663)) (node (lf 778323) (lf 9371909846634584522782) (lf 778323) (lf 778323)) (node (lf 140204444672231) (lf 123158724870216) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 29139004465171) (lf 107212987547678) (lf 1044949469739221000) (lf 29139004465171)) (node (lf 4228243487) (lf 864791193677463606) (lf 4228243487) (lf 4228243487)) (node (lf 17248821469) (lf 1144031964371599446) (lf 17248821469) (lf 17248821469)) (node (lf 140204310388959) (lf 137999849668616) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 125905692598437) (lf 1008913530592428078) (lf 1153049061915164752) (lf 125905692598437)) (node (lf 114912455614661) (lf 1008898685977493532) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 819750794927980590) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 1098963530759962638) (lf 3408159) (lf 3408159))) (node (node (lf 7449468971) (lf 109964249645128) (lf 7449468971) (lf 7449468971)) (node (lf 1513254010252525640) (lf 900812295054622750) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 13503516619794991923246) (lf 9372080995515052818484) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359055) (lf 882796796832153638) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 1130517866820010022) (lf 90119)) (node (lf 61026049777679) (lf 1117002666804314147) (lf 61026049777679) (lf 61026049777679)) (node (lf 123159329734800) (lf 1144006674933071902) (lf 123159329734800) (lf 123159329734800)) (node (lf 131407344877742) (lf 105565330604086) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 140754334302278) (lf 7453250302387237781643)) (node (lf 135252682399910) (lf 774706006990356510) (lf 135252682399910) (lf 135252682399910)) (node (lf 2056413) (lf 139648580960286) (lf 2056413) (lf 2056413)) (node (lf 140204310421719) (lf 7896161338824648720460) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 46732801187861) (lf 10603749406) (lf 140753863868424) (lf 46732801187861)) (node (lf 17114341567) (lf 12214992950) (lf 17114341567) (lf 17114341567)) (node (lf 1843409) (lf 16644374648) (lf 1843409) (lf 1843409)) (node (lf 9408965512754617893054) (lf 108862053597192) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229502117) (lf 1116999921649516590) (lf 1153056758496673872) (lf 125906229502117)) (node (lf 15638012103) (lf 6715389547731715719196) (lf 15638012103) (lf 15638012103)) (node (lf 16040911015) (lf 9150404811357684154414) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 10402332692) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3539291) (lf 138001997414456) (lf 1597587)) (node (lf 20401618990) (lf 963886874261880899) (lf 20401618990) (lf 20401618990)) (node (lf 64327135043605) (lf 95668115193886) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415221) (lf 9298113876334496874550) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 95117487743109) (lf 95667175669795) (lf 1130533264412213352) (lf 95117487743109)) (node (lf 1564861) (lf 105564391735360) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 11678318638) (lf 6510321693) (lf 6510321693)) (node (lf 66528306077753) (lf 16643981390) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269899) (lf 13087604814) (lf 936838887815544854) (lf 1269899)) (node (lf 1614019) (lf 954875280852942924) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 7527091331768779194412) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 138005219033096) (lf 3162371) (lf 3162371))) (node (node (lf 127004935774343) (lf 963877534721294388) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928551710789) (lf 9371729701549977747484) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899561) (lf 8265096203806836424750) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211569) (lf 138005219033108) (lf 3211569) (lf 3211569)))) (node (node (node (lf 107763146522757) (lf 3228009) (lf 891820488761327684) (lf 107763146522757)) (node (lf 64325255864357) (lf 1144031966183538774) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672278) (lf 9297978755151535980574) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028021) (lf 7822338327135587500096) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 43432789794827) (lf 1179715) (lf 1130538762238869612) (lf 43432789794827)) (node (lf 1548349) (lf 954857688666898476) (lf 1548349) (lf 1548349)) (node (lf 9298167940976408625308) (lf 900825489865244736) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1040507) (lf 138553498501216) (lf 1040507) (lf 1040507))) (node (node (lf 1302673) (lf 918828887084204067) (lf 9076861023945032040484) (lf 1302673)) (node (lf 7822338331541218279556) (lf 15033565280) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 7822320301741961707564) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 936833944040112140) (lf 3211529) (lf 3211529))) (node (node (lf 90068884478223274941366282) (lf 963877534855512118) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 9371810766343270563868) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 9150404814656219037748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506491) (lf 138004682096662) (lf 3506491) (lf 3506491)))) (node (node (node (lf 145136138895364) (lf 3309941) (lf 140750642700356) (lf 145136138895364)) (node (lf 34638441930775) (lf 92369446895644) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101239497) (lf 954849988058923038) (lf 15101239497) (lf 15101239497)) (node (lf 66528440148023) (lf 9371954901322555981888) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9731956877) (lf 13087506460) (lf 91262015422472) (lf 9731956877)) (node (lf 16980091061) (lf 1144009972528431150) (lf 16980091061) (lf 16980091061)) (node (lf 1144037465621446814) (lf 1144026466813460556) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445872513900345000124) (lf 17181139067) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351843) (lf 864786790262095907) (lf 9002947964452679057476) (lf 1351843)) (node (lf 57729259987013) (lf 86871887822876) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 123156845821996) (lf 7449944167) (lf 7449944167)) (node (lf 3162391) (lf 1130494775464869902) (lf 3162391) (lf 3162391))) (node (node (lf 103915460010125) (lf 1008911876090232867) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197556239) (lf 123155772080156) (lf 61028197556239) (lf 61028197556239)) (node (lf 1067481769849749676) (lf 9298113875234985246772) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3211591) (lf 1044925283906158628) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 1130533259983028262) (lf 77978150488493595035746308)) (node (lf 131403384938639) (lf 954875284275494988) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933395) (lf 7379472335485979164702) (lf 5704933395) (lf 5704933395)) (node (lf 1990771) (lf 7896107283534492270646) (lf 1990771) (lf 1990771))) (node (node (lf 42334217674763) (lf 3441023) (lf 1130533262801600592) (lf 42334217674763)) (node (lf 66524816023607) (lf 864777999537930270) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056415) (lf 810742502201393196) (lf 2056415) (lf 2056415)) (node (lf 140204310192311) (lf 117661435084876) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47830836371475) (lf 1144021518340046878) (lf 1153035863212032012) (lf 47830836371475)) (node (lf 12819226783) (lf 900825488254632000) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 1144050656069271672) (lf 876645) (lf 876645)) (node (lf 141304358969569) (lf 138002668584968) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 8412526037914533249156) (lf 819754092724666420) (lf 9076870070726705397868) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 774704903049543708) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266164902) (lf 105564793733166) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309861) (lf 108862053597204) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 138004279394360) (lf 1409359877)) (node (lf 3557187603) (lf 1117009263874179139) (lf 3557187603) (lf 3557187603)) (node (lf 14295916741) (lf 810734799580200990) (lf 14295916741) (lf 14295916741)) (node (lf 68727329300533) (lf 136351656640566) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 95118293049477) (lf 107214464483380) (lf 1130537662458789992) (lf 95118293049477)) (node (lf 2056381) (lf 116559508013140) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 12080971828) (lf 8389369933) (lf 8389369933)) (node (lf 136905775554793) (lf 9371954912317672259668) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10478164998020038606868) (lf 1597608) (lf 1108015258624950294) (lf 10478164998020038606868)) (node (lf 1613893) (lf 1144026465202847820) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 9150404810258172526636) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 698136016963354636) (lf 3227907) (lf 3227907))) (node (node (lf 127005875298439) (lf 1135006070465789987) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928820162573) (lf 7527091322972686172188) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117020816129425576) (lf 117659421818926) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195187) (lf 137999849668630) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2617319431) (lf 3178861) (lf 1044942876092203076) (lf 2617319431)) (node (lf 93091568025198314593337364) (lf 15033983072) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577716439) (lf 864777995108745246) (lf 16577716439) (lf 16577716439)) (node (lf 139104664461493) (lf 9371864829330008408128) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9961448981879698046982) (lf 878288799225069596) (lf 1130537662861443182) (lf 9961448981879698046982)) (node (lf 8389140541) (lf 1144008873016803372) (lf 8389140541) (lf 8389140541)) (node (lf 8523620447) (lf 954873083440300104) (lf 8523620447) (lf 8523620447)) (node (lf 2089211) (lf 139654889193596) (lf 2089211) (lf 2089211))) (node (node (lf 1286289) (lf 107213927071788) (lf 140750642249784) (lf 1286289)) (node (lf 1630279) (lf 17046831230) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 112161729380396) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 1130533258238197772) (lf 3326217) (lf 3326217))) (node (node (lf 11745452171) (lf 1116992771199623222) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 112160655638556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 8265006135112823734324) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408193) (lf 17181138966) (lf 3408193) (lf 3408193)))) (node (node (node (lf 145140366778374) (lf 3309943) (lf 1044943975603830854) (lf 145140366778374)) (node (lf 65424767508503) (lf 819740903752515612) (lf 65424767508503) (lf 65424767508503)) (node (lf 2040021) (lf 1134993975838097438) (lf 2040021) (lf 2040021)) (node (lf 69826975031351) (lf 9298276011418640646208) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 114358941237388) (lf 774708756708950046) (lf 891820483057057800) (lf 114358941237388)) (node (lf 4362592311) (lf 918833289694380084) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818524) (lf 138549740404814) (lf 193520556818524) (lf 193520556818524)) (node (lf 14093884496544902529118) (lf 137998238859272) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351717) (lf 900815587818102830) (lf 1153051260133146692) (lf 1351717)) (node (lf 57729259986953) (lf 783718704608559132) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 9298276000423524368428) (lf 7986864231) (lf 7986864231)) (node (lf 3375389) (lf 936833944174329870) (lf 3375389) (lf 3375389))) (node (node (lf 1062944631225090188) (lf 13087801408) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100948774286038799349235726) (lf 139648446742556) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 123157382692916) (lf 1957999) (lf 1957999)) (node (lf 3342663) (lf 1098968479434702884) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1130537658029604902) (lf 1335429)) (node (lf 1071961176664260750) (lf 13691805772) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 7895981169550786134046) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 112162400469046) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887652997285959254020) (lf 107214061027363) (lf 1130537660848177232) (lf 9887652997285959254020)) (node (lf 1405189058732695606) (lf 954849992085504030) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1728667) (lf 11544100908) (lf 1728667) (lf 1728667)) (node (lf 9372063017957968232630) (lf 138552156323916) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10256777031044682629126) (lf 98967321215011) (lf 1153035863346249742) (lf 10256777031044682629126)) (node (lf 4362575929) (lf 12886081600) (lf 4362575929) (lf 4362575929)) (node (lf 843843) (lf 7527055302971760164908) (lf 843843) (lf 843843)) (node (lf 141304224751809) (lf 129752774836232) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10847144907794593103878) (lf 900818886352863267) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5167996939) (lf 9150359765465805717532) (lf 5167996939) (lf 5167996939)) (node (lf 1621361843598311524) (lf 900815588220796974) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3227943) (lf 138004279394324) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 138004682096696) (lf 2483134469)) (node (lf 16308936883) (lf 1144030866671910996) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 9297969747952281223198) (lf 1761367) (lf 1761367)) (node (lf 112434676543674628493180980) (lf 9372062982216054931510) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 6346382602072256233604) (lf 112159850332195) (lf 140754334580840) (lf 6346382602072256233604)) (node (lf 2056383) (lf 136350717313144) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 918834390816620598) (lf 16980386013) (lf 16980386013)) (node (lf 16712130793) (lf 9372062998708729348180) (lf 16712130793) (lf 16712130793))) (node (node (lf 1302559) (lf 783720904101576748) (lf 7674737337554715590692) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 136349106503758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 864785691690139692) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 85221546573836) (lf 3350935) (lf 3350935))) (node (node (lf 8486322024707295297670) (lf 864791188308672547) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947084) (lf 9297978754052024352796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020815994978472) (lf 138550143057966) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3359031) (lf 108862053597206) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764852231) (lf 3162479) (lf 1071964473856475204) (lf 4764852231)) (node (lf 1098981675319574692) (lf 16644595832) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14430150857) (lf 9298023791147809767454) (lf 14430150857) (lf 14430150857)) (node (lf 9298276040563618382004) (lf 116561118134336) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 96217938911371) (lf 878300893853155356) (lf 1108019659154571380) (lf 96217938911371)) (node (lf 4094009373) (lf 900815592649981998) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 1117002670025932872) (lf 6376054815) (lf 6376054815)) (node (lf 14020088513050675347548) (lf 16844546070) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1581201) (lf 13087637548) (lf 140753058463800) (lf 1581201)) (node (lf 98531217821732469624815622) (lf 756691609286066204) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 1144008871808450604) (lf 15638241445) (lf 15638241445)) (node (lf 3162383) (lf 1130537656284774412) (lf 3162383) (lf 3162383))) (node (node (lf 7315234859) (lf 1144014369366499382) (lf 7315234859) (lf 7315234859)) (node (lf 8707854109071898083468) (lf 954848888547295260) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 9371810779537410097204) (lf 139104127639725) (lf 139104127639725)) (node (lf 3547567) (lf 137999715598372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2885787659) (lf 3424633) (lf 1071965573368102982) (lf 2885787659)) (node (lf 93696104730989123407855654) (lf 85771571281948) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117015867253227720) (lf 9371900839435329765406) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 140204444672243) (lf 954873077803106376) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 3422740499) (lf 878300893987373086) (lf 936857579513495560) (lf 3422740499)) (node (lf 4228309039) (lf 1116991673299042356) (lf 4228309039) (lf 4228309039)) (node (lf 1843423) (lf 1135023665605214292) (lf 1843423) (lf 1843423)) (node (lf 141304358953151) (lf 16844505096) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88255274414894044026257412) (lf 918841538044854318) (lf 1153035867104346182) (lf 88255274414894044026257412)) (node (lf 57729796874249) (lf 918826693429919772) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 7822230230848925761582) (lf 7986798631) (lf 7986798631)) (node (lf 3490077) (lf 1130533258372415502) (lf 3490077) (lf 3490077))) (node (node (lf 1433647) (lf 918844280247222307) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 774711505488019486) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291503) (lf 138550545711156) (lf 69826438291503) (lf 69826438291503)) (node (lf 3375437) (lf 140754334023716) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 140754334040102) (lf 1335431)) (node (lf 167130062766124) (lf 123158389325902) (lf 167130062766124) (lf 167130062766124)) (node (lf 1744981) (lf 7084333437505344225310) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 1008906378532208694) (lf 16309182643) (lf 16309182643))) (node (node (lf 95117487743115) (lf 94567664025635) (lf 140751448268880) (lf 95117487743115)) (node (lf 516147) (lf 1144001176435408926) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 810743601713020974) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 14362001486) (lf 2039929) (lf 2039929))) (node (node (lf 253979) (lf 109962437656611) (lf 140750776483860) (lf 253979)) (node (lf 565315) (lf 109960827093064) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 7527082324569524437036) (lf 1892581) (lf 1892581)) (node (lf 9482770506747171569856) (lf 134150821412872) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 96218610196615) (lf 107214463942708) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772262603) (lf 7084333436405832597532) (lf 15772262603) (lf 15772262603)) (node (lf 1621361843598295112) (lf 9298077843139431333934) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3244331) (lf 138004682096660) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3260771) (lf 138005219033144) (lf 4630814725)) (node (lf 8929043885775664726162) (lf 1117010363385823299) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 52232641372183) (lf 7822239229252087496734) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104664576181) (lf 9150485886046581620800) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7527046286980775231620) (lf 116561319952468) (lf 1130537662727225452) (lf 7527046286980775231620)) (node (lf 1400987) (lf 864785696119324716) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 12215189558) (lf 14832803997) (lf 14832803997)) (node (lf 17249018089) (lf 138552827412566) (lf 17249018089) (lf 17249018089))) (node (node (lf 10551960982613777399822) (lf 810742495423397932) (lf 8781587017975575740452) (lf 10551960982613777399822)) (node (lf 112713432342661) (lf 1117009265485086804) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 9150449846254446313516) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 137998104985612) (lf 3514795) (lf 3514795))) (node (node (lf 127554691580068) (lf 107214598160438) (lf 127554691580068) (lf 127554691580068)) (node (lf 121510062301381) (lf 7896071240443822080028) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 7379517383576880857140) (lf 16040960235) (lf 16040960235)) (node (lf 3277113) (lf 138004279394326) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 1107993270875504708) (lf 11208351879)) (node (lf 134153036538020) (lf 17047249022) (lf 134153036538020) (lf 134153036538020)) (node (lf 1843415) (lf 9371846796239801221150) (lf 1843415) (lf 1843415)) (node (lf 2023543) (lf 117660629778496) (lf 2023543) (lf 2023543))) (node (node (lf 783705509597364358) (lf 107212853329948) (lf 140753998405750) (lf 783705509597364358)) (node (lf 12953559213) (lf 963865987433283630) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 963882481718313036) (lf 17114603743) (lf 17114603743)) (node (lf 141304224719085) (lf 129752774959212) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 303139) (lf 1144008871808172067) (lf 7674737355146901635140) (lf 303139)) (node (lf 8486466154191170060422) (lf 6715326497336932417564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 9371900847131911159852) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 85221680775182) (lf 3178773) (lf 3178773))) (node (node (lf 7315365933) (lf 954868679756505152) (lf 7315365933) (lf 7315365933)) (node (lf 61029271347279) (lf 9298113862040845713436) (lf 61029271347279) (lf 61029271347279)) (node (lf 130307497500845) (lf 7896125296833490157620) (lf 130307497500845) (lf 130307497500845)) (node (lf 3260741) (lf 936838887815544859) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597722763) (lf 3375485) (lf 1107994370387132486) (lf 9597722763)) (node (lf 104465887019174) (lf 1116978479159509020) (lf 104465887019174) (lf 104465887019174)) (node (lf 104576584825608356753915930) (lf 123155906297886) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204444672215) (lf 136352864600136) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 46731190509587) (lf 954870333990141982) (lf 1071971067906097160) (lf 46731190509587)) (node (lf 8523341871) (lf 900819990696493110) (lf 8523341871) (lf 8523341871)) (node (lf 1843421) (lf 15033761888) (lf 1843421) (lf 1843421)) (node (lf 9445881521099734106334) (lf 10402332680) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517145063557) (lf 11677319203) (lf 9076861048134287851600) (lf 99517145063557)) (node (lf 13490512069) (lf 11275567132) (lf 13490512069) (lf 13490512069)) (node (lf 15638257863) (lf 7822239238048180518958) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 1107970730014720014) (lf 3440927) (lf 3440927))) (node (node (lf 3154436111) (lf 954873085252239432) (lf 3154436111) (lf 3154436111)) (node (lf 114912724066449) (lf 92369580572702) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773485231) (lf 7379562420672666271798) (lf 140203773485231) (lf 140203773485231)) (node (lf 3408207) (lf 1130511269750145062) (lf 3408207) (lf 3408207)))))))
set_option maxRecDepth 524288 in
private def p39831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba98ec6f50af2058419092d10d2e14bc21b860506ae07dc3f69313032d4c6e297860f0c0e14742dd913ea5ff4bfc3ce531984d61a9c12487bb25d94c5e00880210abe10cc1a553158e8a01b2989c8290f354c469448842a61f08040cb530d8bca4c2e2978652a6131a542ff8538a60f018c32d53058c2a157c29c5303863e016c1b384410fd74bec3f581188fab0c9c3ea530184e64bb297fc7cb109a165a97ec031005a44223f5d2e70fd54bee2ba844106ad4be6970805125ef212c036828790521d32142c28505620a1a97ac5530d7a16ca93bc15f24ed4bb60b092eca5e71e5c3adc86b0eb54bc60b0819725df4ad403652ed8ada01640cc435986520d62975c16101e609ac0cc92e982321e64973c85b0ed54b96030835c84bf05fc12dc25f0552096a8fbc06323ed4b8e22883588cbb0e2c2aa85ac8caf1a043b245ed8cba148c32b45e98bda14842f452e18ad6166a96fc56303214b7630a8654a5b70c2413f41e38f9621320b9c15f006e078c0b952d98c2a4b4296bc6cf0d9a1c7a34dc6150cb11a5e34b85290d354b56182920e8f930a943eb87c8a5a709e444787b990f21ee2968c5830dea1a52967c07f01714b36093812101714b2e2098620a59321f443152c780fe03720e5c16b039600a2962c57500a24a7e1aa929f00dd4b0e02892a2a58309b40cc52bf803e14e295ec57906ab0c841aa4865864201741ab46378a9a05dc31b878d10b6219295dc23305894ae615682bf03d54ade0b485870a714526027805122914ad63048744a53b0db494e52b3a5662be43148af2a56718ac3168b40a56301ac3c4c789255f21f43a352ad908e1ea643587a8a55716640cb92a98c12210a953c87b0f494a7694a929d00d54a969448802a5470c841aa92a180d64a7e3f2929d90f61d1291fc01d247d4a6e1bb836b1e154a660e48210a52f40ec1228fa2902321e4408461b8a721b4430d849ca52b0c840b087930fca06643338356a5271a9c350903ca5230e342d648818af616ba39cc8810e724a3e41684ee90ef0b3418c473b8e7621da36bc4a50dad4a3618f8336a5171e1c944c87b0fc94a1e244849b079d4a160af8172a507084430352818af616b293cc6d124f149fe18f854106e20cda93ec7550f1549ee30381c9058949e630b849ca4ef09142a1803b02e91eee14a879310f61eea93ac6510dcd49ce1c984a3076949c62718142818313941898704817b02f400980c0a4df12ec19e83cea4db1b3c270868f0e0549ae08f82fd019a04fa934c64d0c7a14e2933c2d90b9e1b6a932c833106a1f4a931c4a109d5498636684bd0c8a1baa92fc3070e09497622391eb0efd1ba626086e8a4b71b3437386e90c2a156429c5259818e1d1c396c00f0e5a1caa92bc5c50745495636786770e06122c310525389e21bcc928c8891055493e1888706a49b15541a2524b8aae06e42d852498ace1672923c54302e51d9618687008e671ccc3b2524588a20d7a921c4e902b949062a985aea47f008c06e523d84760b1291dc329070a15fc1af523984660a0291bd2290f791c1e36787068f7f216c3df5235864e059c0228028a467156c1e48344a4630e043c8522f90fa1d8242bc87b10ad219e39988669ef73dec7bc849ca45b158c0228348a45720a43f0522990fa1e22913c3850f2315fc91147378e6e1e42043c127010d47b68f6877aa44b0ca41ad522386520d72910c585242b1634109465b8652485230cc2510ac2186432d521f82f600a2908d2110ef548762f782168e871d0c3bd521b8aba179a36bc6c50dad48662df8602a42f1b3c0db85870b161c1a90ac58d06b9484e0b481b6a423222c415520f8392085a906c32906c1482e8f784f0a4130ca42c68360a40f05a42c681b6a40b1f743aac86b0ea91d8e3b1810a8ffb222c3fe5203821648063ef91ff90b61d8a429c86b10a547f630a8652a3f71b3437451f990fa1f6a8fbc58d036947d600480010a8e174c19b885310d61f728f9c82b102b222c40a48018ee220b239ec73d10011d0e3a191f1905613c28f7d1a9105947b6445887ea3d71cec40c51e1a3c231640a88b6ca3c305248f051e98fc220a43c751e789820f528f2c2df2389478e3da88790ee547860a28bc68e031b3c38051df8fb621f442251dd8246049c06e51db85ea0bfc6c551d98c560b5436c51d78392084a8eac1c90bbe05f40f645b78a3e1a522dac5b50a3e16da8e9c5290a5e180a8e8c51f0a42180a8e7c73f1109473604485c92389472e444887ea3830b4c8e051c985120ae410d51c782d605b416251c5839207c28e1c6cd05d6178437548398d8a20e28e0c6c5096618ac36c51bfa35e0c628dec7cf0ee3220c3b851bb82f20b8c0f547b391061eca8dcc32b065a12728dbc0b3030a07ca8dac2332367072417182c4a3630474259812ea35f46a43e751ad963e033454851ab845a09e241cc4b30db11f562af834a8c171e1c304c87b0f25038e30485270c150386070801b01c51d063a087d48e531ca441c851c8f47217c3d141bf82fe06fa8d4c8831101469e3e691a591161dea8d1c8910f0720d43c14889911622228d0c08903e1467e17181eca33b222444587cc8eef13342688c6c8e7f1cfc3bb519b959602545955199823a129c166812e89eb047c26882f3027913ce74a83f71d4d11e627a847909e5465e2e382bf0939) (ReplayFast.packedGroup 6 0x449c3b391310b020c8499492f500d245043a3874f10fa1f2c3ed87ef25f6450c35b85b30a76155489a877b06711d9e2bc931e8ec309ac98d472b8092449c19090eb265201b43a787cb0fde4bec8a186b70e8a21ec3b3874d10521e6c3a3887d0ec21cac899911b01e64a9c085841f25820d5c1a981170a3215e40079131018e017c88952c1809210dc23b814b02b22a440898aff2636068c89852a78d6e15f412491410aa616b2071c0e321d547de0b491f68fc30e9c30886730fc21e721a5c32706951fa6068875b0fd144f62fd913c844f065c1138793a54e1e4a957c87b0ecd3f7e19380431fbd0e9e0b083a6a52b16ec2e9524581e60462296c52b0a5a00a2920c32104e64bec98d9109a6261fb27f2c05100d93f8e3ed887d089d3f86194855100860e047efc3cb06910cde2aa833699eb07dc06f4873865215f41c3924484fb4ca403640e3a27609f4071486f8b0216ba433c79310f61d14037427d940e09f2431c6030fef19dc29c427d84061fda13dc27b04fa0b123fbc5150a1a44dc02887f70b0215ec898913f265201ac3a688290f364c3a3fbd13710c6450c02885130fed218e89b80510a76144c2869329258601ac3a3874f0e9a1d1443e87cb105221ec39587ef0f361d9c1ab843710c644c4991861510cd218e29d85af265214ec4318867a282152c948913490c7145428986150d3209840ce9127266203cc88d47f7a65201ac3a787cb0fde4caa3f0c7cb10e11b8643e883b0a3919d62ba832125f611043f68675105221ba0dac169036917d643387e0889f1d1c03440e3a276080c071443982c2013c1d3c577258101c62df85e680df01bc0008070866f0e042d641b7863e00cc19c40e381c606dc89842698b7e181a0dbc1b7226509962bd8606836f44dc2bc8051263e449a071d13b140e44cc89d858102d2038c2fa913700a20c842a885c91fc63f7c994806b0e8e1d3c3a6887d0f9620a43ed88630fde1eac1d38261036e07dc948913506720cdc20f83a50952113c8a1857504ca09a496183570726134c21c847f104a207441a888b0f8e1fdc1db822303ba0754152444f83ee09847f28fe1089e4504370932522891f060e985e68dc314bc30785e70bc6074c36a821f051618ca227c61510e61a64329832d0656113c370849c874f44dc028932900d61d3441487c10e9e1f2c3f7874710fa1f6c2fa8321074e4cb2439c6150bf61a6434a9309089e0c4438243a7a652154414a8241074e4ccc8a043a78c2a0e9a2fad13722661a7c0288321265201ac3a3874f0e9a1d1443e87cb105221ec41d87ef0f3621cc89881610af24af498d8197252a09848a1857d2646183c28e85f5227e4c748a2487380a24ca4035874710fa1f6c2c093290d3e0c842a89291226a0ce419b841f074a21cc8a186a32282451436f8997a616178a439c58126520c842a8869f252244d419c841f228a17ec8a0877b884e446a2fdc6150dbe194a071d13b0406038a21fc7710ef90a5e0e882c485274abc3ed422f82c215dc1398198840715fc0efc329070e0d72071d13d226e44cc89d8051265201ac3a688290f3633d4130931b2262160414b869f0e9e1f2c3f78321224e4bec8a181df0ae244fc8a286f501c606748e885ae83bf014489d932900d61d3c3e587ef0642449c97d874d10521e6c67a8261263644c414b874510f61d9c3d587c110ba1d1c43e87610e564b0c1ab8437087e44ec2c081690d3e077c0d981f72482450411382912236096c0798ca9266e042a0efd14322761604130869f06423f8c7ef819d228a4cbc4cb91410d521854439869311161bb437a877b0f8644fc1f685fb03fa080c0ef8317054a04fc07b811483bf3f8c7ef8293045209040ef9109054a04dc1178114932f188c999911b04b603cc998810b132e4cde213838d22694cce124911a874f196420f8433074d4426999913f07da08a488981e101ca01fc88453338aa6181c2d6852f26654cbe2dc85bb0c0e44fa98dc1610af2066267ac2970d3e0144994806b0e9a20a43cd874f0f9621743f7874710fa1cac190912725f6450c997913102c215e40cc8357032e04440fb81ff001e444c03980df028e0392503c6bf22890e9e19c9134852f0a5c8a18051265201ac3a787cb0fde0c849954297a63644c4028932900d61d3441487c10e9e1f2c42e87ef0d6e4cbc1309133052e0c541d38571227e451428486f50e450e9e028932900d61d3441487c10e9e1f2c42e931b2262449c3f786b7265e44cc13082950e8a21ec3b3874710fa1cac3ed83211fc63f7c9618357087e10ec5038cd7071a11b4238913519ea340419b84a1074e11fc40f8883266b20b42764a07848244cc13086b7033a446c07982492662450450385530c2a4cce2368658a6630454007813700e6031c0729112a65f16040b481b703ee4514992932f0ae244fc37a91d2a65f0c841ab84370d2e1bb437a913f0b7617ea98dc051265201ac3a787cb0fde0c8498d932da2864cae97d9126a65300bc88d531b8af2058402886b700de1d3498d882904c21e6c0cc531b8afa4c6a98fc16104d6066498f8792a64f07fc0cb532586421a649688437227e15c41ab5323864205842bc819906ae098421b8698a64307dc072531b8af2058419087470e9e1d3443e87cb105220ec3f7879b06ae065c21b81f726361a6298fc87b0e8a)) (q (ReplayFast.packedGroup 6 0xc7c19a433b863e0cea0a0c11f028104f608f813c8277047c09d419b82c2066a0cac16103290d5e1908356832f05840cb46f18d8e1bc2377c6c70ddd1f5e36291d88db31b1436c435386420d4a36dc6c50db51bce36386f28bf71ab42fd47858fae1e123bcc7d70ef11f2e41a88328e631f2c39847358f961cd23aec7cb0eb91d3e3e5874e8fdb20a43f647fb90be1fea3f8c85f0fe11ed643c87b48f8b220c3e247ad91061eb23fcc8830ff11f1e44587c68f6f222c3db47b190b61ec23cfc85b0f3d202e42d886c873b21ac1ce41c790d6071a403c86b100d08c643e82308ea721f43a947af90f61eba3d0c87b0f411c9e43d87268a3b210428e4809907e14723fac83d0a3911fe413847e8fe7208c23f47c7903a11fa3e2c81f08fd104640584108f632024208439d8fea0e723d7c7f307390a963e382a48f5b1f1415242318f5e08c23d0c7ad04611e7e3d88230838f1e7c0e347318f42071a007c731001d1cbe397800e8e4f1c9c00747358e6a003a986c6df0ab24c3298cc57900ba4c461ee83548fb7015c3ed530f80ba4c6a972c32925c94b7e0b392dea5971b4496541738a9205ca95ec05d257949c60919270a4af0cac92b46e98d9a1ba2935c4db24d5497e367925ea4670c9c919524d864e4932925c581249503ee09280fa8c431b4431046ff8d9e1bfa381c6cf0e051c163678704836705a40d941b182d206c21d1c32b074504d609081348323059c0c8418f82ce063a0c5c167031506360b3818c868f0c9c1a3434d864e0d322e3c6d30b8d1b9e36686e68dcb1b3437246e38d9a1b8a1afc32906bd08fe0b6823e883b0cb420e41438246050a375c6cd0dd520e616d883886930c9c1a44345864e0d12936c30d24d9030636780c0a40f018c903522d864e48b28e1c4c123854c0e1e18348a5570ae41598280a267143c2fe41f58e46191439041998ada0584899819883df07bc15581f4904b11fc15292ab10490d6e194843706b54b8e2c292229fbf156c7ef51b5861246d2955c8350f8d1e763e5879c8e9b160c3a6514582c208049555143a55216628a0c4e1249d44fe2c185bf0a71206623f8819088d44d635283a722674aa42cd5131a6221662893c72d0fcd446e1379302a227162497150eb885220b4407c883101d2136019806c904304dc0ae4339863e0ce23b3c16103311d3637a86928bf715642fd4361805e01b213ec161261d038e1b0846506c209f499290eb223611d401791330d3e0ca40719127009a1d341ba91350ece0d7c2c4858d22860a141378cbe8e9b0ca4071806d0e9e1d343e58829109a1e6c9248821227e16141af482181c6018c0309131266e444a1b0c0e306c20d8c13e9325226620842289143224e1a941378cc1260e0a12410d0eb01c60d841ba913506c609f4992911b22660ca407191270ece0d7c2c4858d22860a14352826f19811d9e0718063262e44c498c914086c343ac992827d223644cc071932d224e00bc071804d00da1d3c3e5884d06c2450c352932b19ad0d86017804d00da0ca42c487672262018c1b04819903221e4410476781c615b43a688290f3645143b353378ada4b02996c46308a2335c3529142a28b018490651378a82159c2cc4767a582444a13ed0eb226e09f4893805101c60dbc190876725f6450c35a914484fb09f489b513d8a7e1a84970427da1d60144071836f264a1d9c13e874f0f96213489980e30ad60c8466a846d227a4cb213ec05101c60dbc13e53338b7e4cc637a8602a27b038c2ce85990d4e14ec29e9141227a4512904c06324114cbe8ef92e0a657038c1bf91350a820d8c2b48598a65316fc993c6df0bc5078e3a781e30b314c96071859103851f960f1874e8ecf038c1b787670fc94bae95a8066a277019c0f08a078e9a088c41487aa86bb15fc194835c8f87016497540e3a276281c071435d86c60d72071d327226244cc875804f22764ca42a9914101c6450c992911a81c7038c89d87c30afe0ca41b192e2a6531f0c993913b0afe038c1b181bb0b651f8602785770d461f82993d13b0f8615fc19480e306c6018c1ae5253899e494a005c56f00154c9612486a30f75214643e88508f871f0c503913aa647152c21386348f7709b43dd83a68eaf21ec3ab485990d6216298ec1e10a8e0ec494a529180a203cc94853138f26088a974c0e503ee088a948c27308824ba498d422782c2089a3e1c7c3226d20ee0f083b101351f0e3e190eb226244cc02e80e306c644ec1b481bb226a15542d9857d22864c4c89347c3a1d644ec2c0929101c51db644587c30549002e2dd867310d221c443e87cb10761db428e800b02314c4e13784412652446c07981192617019c3b5c76b10b61d2a948c369226a1cae2aa929081c7038c395806300c2444c8758049226244cc893826b26150cde2bf8336a61705840ff806f256a0652395c0e30e5644ea960c161264d4a9e30a86928fd7154403847df8492109c08547db8ae20fb41aa4763819a4b0a395d0eb226e449c395913300924ca41c6847508c611b489a87db265244cc19080490b02446c07987632286110413787ea8ec7446c89992c1254e1f7c8a0885b0492109c3b152c1a2364a9c8a0854b084e0ce2953c5530c2a1964329869904660b9c12a476790f61d1413e472ba1d644cc89b872b0ecd1f6e898877b80da4ad43b047678092) (q (ReplayFast.packedGroup 6 0x1d14143885710964be42cc916d0a1e14ec9b793e907c245fa078c04102ce44c41f1917b0652171c8c4910500fe018401480f101ce4b1c09b93ed00da1d1430492af27ba10dc08b912ea7db4ed488253dd80c2037c90681f70b1a4f729f5c20725f54fa61be93d6a7cf16649f2c84b27c70a1c03743e3a31e171c8c48567220a0f8c9f193cf25854f8e1f683db223203a48bf53e18a824f7e97b8598a7bb4bec8a652a38a820eda898d3cf22090f8e88293cf07c645b4951913122fd4a8e8828051231e171c8c48567254544c61c48507078610121f4c56707b644c21f1d10500a23f8c2e391890a8244140288089231e159c86090c500da1d14944835506ae0f8c1f483db076d4ef62838404a46315541c593d68b8f4ef48c79105218e430c918917b00a2171c9c48369222245b4016912327aa1d1c3a292290c1209f48a6805f27be451c0ec8171048a45629ead105222200b403345c7a31e48c48bd8571220a01449ea916d0aaa171c8a682012482065c8bf879b07160a1c9eb806b005a44422e3d3d522da463c918917b0ae2441402893bd218e430c02f93df228e4f7401885c722fd4f7e0229384a7bb15541c593d7222244148a3803100d61d1c91481d902e24f6e8ac93d9848a448a9ebc04310814f568c7923122f615c48828051277a43048628033258601ac1f183e907b61d1c3a2917f23f248a43049289255e09f41ab914d27aa451c2a793a3076f0ce494684a9081a0edc3fd87f2a7ab017c2c0910500a2431c86193850372004c0da912304c244bc0798115026e03ac06e5231a20a48c49dac04d225d48c69de806106ba463c8829123005e019c3a2860904fa45343a39229277a4ecc8bf8061218e430c918916d276a44449ea914700824e129eac54f27424562918c06124614e160dc938484fb15cc13e53bda2324ef48ac53d3823210dc90653d18e8a019a9ded105277a4f3e0179122a77b4ef48889105231e012c9e687470e8a48a43049289279e45342c093d122f60e1c9259193228e4f2c9e09190a7a34e243ed53cf8ae620f29e0c24727814f2e2a986b90b594ef6882918f040a012c0168075279a1d143ab80d107c20fb49e593bd22fd4f360339104a7974414025918f07da45ec3c8806300ce45343a285730c1220f29e4c28700cd4f1e1d293c58a9e4a329e1c609273e44ba9d9c57f27654f062a68174a657153c99545c787b64b0a1cfc39f0b8d4efe1198282a46f48dc14a53bd870a45ea3c6c78d02154e26882938906d2010c8b653bb8a0e10229dcc6b923254ede2aa916ca76b44149d6820322f54ece1c292e4a7630e041a453af8b1a06ca9d6c5712757014401692a387b64a8a9c4d10506c60db41b49388a753012c95087daa74f0dac2cc53a58ea2026a898d13106a94e8e01b81d925094e8601e824502e94e7e02c826b0ecd4e762b0818ea7371afc8c9539984660c24141539784464ab42ce53958a3e488a9c9c2e323894e4605683d0a71f155c0c6538da45221142cc538b8fc61cdc0ba5389a2fe45b42aa8840a70f153c94291e906714e162c08557270706d40d9818f236a06329c0c563031d4dfe3aa872ea553158c0c6478da3fe1e32242c56d25510f5e1b1837f25f245b21e8c3d1090a0f5a933c6f524cd49062bc805d04020f6c9204cf58af201743048cf5032d4cbe2a0932f25394df610785872425485e1079216a6374c6c94e537b86160a0a20dc41b0c3a03ea9bcc0f302294dde31c8538a6eb20ac277484989de1f1441647e980ae1f6c10287e8901708cc12a46738ce6202c424537384764b2a9b8c1d10a714a969528354a6df08142fe536d840a2b6a902c54700ea00e40f0809b240a4a329b5c57b0aa216ba9b4c3ab24fd4d9e35c930ca6cb154c2be86af0b5d4d8e18682c4a6c31614906535f82520572939c05524e54aa69549302a6bb1854356874ca6b712d41e653598b7e20d2952d2a507f94d5e29f86a70b354a7601c929ca6ab152c19c5353a3be0cca9a8c7bf001d4d3e1538288a6834d04068534d83fe491a9a5c57d0d5e4a9a9a4cb0702262d129a3caf1166e0a44589534582d2161c0da8029047203ea9a1c50d25194d063ad872e8b3f124c1e7459d8b3e14342ce5127a24e0d5299fc0750e594cf655683f915654cee2bd85b0a67313940a153378742021a7eecfdb1fba1272996d2e7001d472618491c8a6570eb494653258d7a10d298dd1df25f14aa695492f8a6134be42a0803d108a47e419c53058ad60d52981c055266d4bee2b68196a5f315042cc52f38b0a0d7a884d109261d4af60ea82430f594a761d6927ea483490495e52758a7e1a9c2cf45a78b4e1adc35e86210a7149ce98c857903fe4902933d1d30e99491e06892f3032d49063f7879d032d485e2c381b2a3b347fc00751978b1a0d7a8a2c0c50e5944d62bb929c9117129c27748838b064c2243ec04f25e121ee1b792f88c6f057c31b48798ada4512436c53d0b3121ae2b691348f77013c3dd467580b619d242fc169242d216e369919690830c9c981483f80964cda3f0c26d0fc120f602792c0906b0c9c982483380ba4902414c32125f51d8602e8760904f057c92348238d8a499a40fc6cd24e920761fb9272825f0474097413f823e04fa36ec6c50db905de0af817682e3057c0b8417582be05d2098c11d02610cce18f8332866b) (ReplayFast.packedGroup 6 0x17402d90e6a1d34414876805921d14416026804f00a244a267ac54f2745279e9e08247246d0f5e2a993f0862f012c03340f18f324e82039d159062e0f5c89880f10f024fb4039857b220a01b43a392292782279c8c8431787ae44c407883170f024f348bd93ed00e615ec882938906d20db48b6917f0cba1af48ac919127821e3c14393d487af03c418b8781279a45ec039857b220a0f5c1b4836d22da45fc9cd865c87af01cc1eb914722b203c418b8781279a45ec0dc914d22624fb489193f28f0301cc1c687808f4715e40cb4781a20a45b401983170f0245ec67a805f229a44bc9bc87450c121e8a67ad16d0f0245ec882803306c64fb418b9189228e153c1df911100fe4de43a280e7062e33d4078537986c64fb49f94cf599ea037c107914ca31345b43c0917b220a00cc03983d706c64fb40dc93f3229a4564891c7450af24f0a3c0c38700e744149da807322f603c42c2831700c2483423193cc84134f942ce4073a20a4f3c882918906de0c5c07893f30e8e1d141438609255e212c897820925f6453402f820f0f0209842b58321062e448c9bc80f3026e0394070807301d61cb48bf8515274d0826882918906de4fcc3a2912f0c120c5c078820904c21e048a687a38ec245623c0c05f26f90826882918906de4fcc3a292890ad644bc304835706aa4abc3a38321062e03c42f7930f229a017c1049379224508260fb80c3026e49ac08782fd01ca1e0403987a30e5a058c10453f380da441298ac03125624faa3ccd3e30f1d0f5e1eb910501e20c5c90b914d009e1e648a3803100d61d1c9149315279a4fcc88893a327d6153c8c4838122d94fce9f98317262a018403f80e701bd4fd62b685430b314fce1eb910501e20c5c90b914d009e1e648a3803100d61d143049315279a07dc97d838723114c561eb91050f32451c01880f1062e485c8a6804f262a45ec0788317242e45342bc93c322b14fc62bd86b90b5d4fbe26f870287af0c5c078910506c64f348bd836f07ae46229e6c06125c50f5e078857b07ad1e6607891050f324f341b192e322f60dbc8c4857b0aae16c29e6c79901e24f348bd858525c64f6e231920ca6ab109c9aa4799862e01848bd91050f3246241b793cca7b30a1c42593a68fe747e40278161006615043968339251a0e6c25483f10e7b1cf43f953d78ac60e249eb53cd81e20c5c90b914d0af244bc882804f263e45623ccc0f1062e485c8a6806122f644bc0088557031e09048ac876104d61e643df82950d3e220290bc05f242d4ee603a81952623033c952c10d0e59464e3a28609107d45163a7806ea2331d1495786090e8e05849cf826b01e6145c0ca914526f1240e1228170862f448c8829159062e45340179119009607fc03387450c120654135912e8863158c21848178a9a092c033878902e90c5e18b9189223203c42c3881722da45644819147071a492a481d3d91205205e18b9189220a4464025881723224564882803301e24f343a392292782451c2ab924b037211d44404817862e462488c80f10b0e456440b81b9228e240c18b9189102e06e49ed9146902f03c42a98816a18b06e40c750c18d7a16b2481d1050062012c033874724524f048c88745251205d40b8850d0a9e07648b69111246245fc48189e7a796464a481d10500960d8c1c0931122f5205e9dc888088ff1414203431781e2161c18b917b00c648342319222862f446418b916d254a456218bc56b220a0dbc19091190096430486280330a8201ac96187470e8a0a1c1ee83e507d647e4944884b22fe0ce4946835725c212a420683a525461f1c3e2847f00ea464c406882b102e14142758447080e45643538157028e10b4079872d02c6059448189e702720c5c3e452a5a20a012c8c79147008a158c2b5836f27de0e949f8834b071245fc1ee92a4a7e344142199191224614fc353802f10f54fbe882922d071245fc89183dd005e4b0a9f5c54327454ede2b180450699495e0419256a7570e0c911538d8f52088a8c7c56b06de00c42e3c54327bd0f5e882836306d24edc2d843b98a5e148432c40f1a31e171c8c480f122220ee41eb914726df150c2b3938d2745431e016804b00d50f5e9b7828710960ee40789111231e171c8c48567220a4be42cc90c722da14ec29f917f008a46449d5843322f60f5c1a553dd809e09f29b7c3b900de4412863c3b9231e171c8c485670b324be429d853f22da46441c48433086301141a543bf80da1d1c91493a28773171c8c4912f0772451c2a1843087734414897804d01e244441b185c723120ddc8bf836f22f60dd48b6802d218e430c91683b9077e113403392250e8a18249b7443181e24444882802d009a019c88285c723120dd48b6836f22f60ddc8bf836301e2444401690c721861d1c3a292290c1205d49b793dd086211341dc92230a3e149c1a48013074510c61df8431068a157c891824b23214dbe2e39189231e018c030936ea7bb44142e3918906de45ec1b19224a6df45349f59118889b1134224849c81e3171c8c4910501e20d8c1bb836f06ea45fc8bd916d00860f0c9f4922d068e14ec2af9147083e46440189123225e092c079878d8f1a05d2078d105276a171c8c480f1228e150c898918f0ace4f7c88243e3874a4a32078d131220a03c488c804b00da03c488c83e322f6463c2e391890ace)))) (q (q (ReplayFast.packedGroup 6 0x3cf479c815f002e006415682bb0aaa3ccc12a8539048a183c49f8d130e5215bc2fb8f590d12348aa3bc5670b320d8c1b78f43232e481c7998f37086e09840269244a8d7081411154639fda3d4401581730f1e0a1c78d945d893612442448497024e048c18b897781ca3dea42ac8a5055a0afc0f8849b024a04842448127246a0f5442a90571ea23e741d881e1171a2b0c649817f1a3e041c6a5815708de34d46a882912069253e2c081b290ab122424d8127024a48d41ea88a500560ab415f81f110aa25dc7a08ee90a8e253c79d81b30aca1604a2e8f4892ef078464b4855824e049491a802b02fe25dc0f088551e06518c7fe8793840215cc02782230f26065aa31c127024a48d40dc904f0ace518ca33d3e510d9518e15a82bb06c60dbc8239207232e345e228828290ab078409083b10a8e4c7468b8b8d1a3e2154100922b251a0cec0838f851de206e41ba8f9492ef049c092923500563d047748547129e3cec0dc945f1e91253e0938123040215cc02781970f360a1c07288ef862e3cba452c2ad057e07c409282b5024e23bca33816702de48d4a328029114a253c0f094631ea23cec10982011309253e194848909360f5415f8121056a3d3485c905320e6253c109900d040225dc04a88d4929f15c401c81b91e2e42941b4893780a24f82452c2ad057e07c4a338127024a059c0148489093648d41ea88ef056a25244a78f4d2172414c1d688a5211a51ac49b80eb042d51ae10280eb1ee9253e15682bf03e2122424d8127024a519c91a83d502ce00a40b788ef056a518c109894ea8cf23bc15682bf03e2049415a812728d65184a33821302d2255c0145467a8c20494093893728ee253c85c8feb040240340b494670051253e49b812702460394092812728ea05a40148327129d51de49b812702463d4410280e51e5d5186a3b94611e9951ae47782ad057e07c424d8125056a122409383d5064e00a40b4821328de51d449b947728d63d32a3bc1d903c23faaa3ad475040a07fc80854758936124424484971eca08047bd546f824e048c072546b9e763cbc79c81ff03b624daa32c125024e51ba477d46b055a0afc0f89465024a049c47781db03c23ce40b3802903c20ca47a18127024a076c79c92351e823ceca3a805d0af23ba4019836925e151d6298852b28e70afc15a9282a5e3049c09180e503ee4bc2a37c18d02ce149401448ef855a0afc0f8946528d651bc244849b07aa23bc8ee894901d62532a38c2f30631252609281271292252c014494d929a0ebc1d58f40929b3d1c1d8904a91df0afc09282b5024e048c1088937129e00a44a688ef28e225224a7c123129e252c4789471819a3dac1d88f2ea8df0ab415f81f1024a049c1938955005151b607591dca8d704940938f4d28d600a40b38feb03b20ab415f81f112a951ae15682bf03e251947a6900d065241cc02e8579064e414c01c812702463c5c1b4806b0e8a18249609469832e4c847ba5465824a049c0b4858700520c9c19485250a6251947a6905320e600e4a338feb031a06e48188f17214a0dd4028856b0a8201ac143884b0b361a9430190c90dea430aa33c32720a6153c01c832920e63c5c1b49466a8cb5194a31546780a20efaa32c1db12ad518e2928329064e518c0f08956a8c73d047a18f390a8e06340dc8ee91e9200cc1ba8051127715ac9ef4937824a049c49d8937005151860ed8f38a8bf159ca2ec127024a48d47a08ee906ea4f9a40fc4bd05ce207aa2dc095026151660ce81c0a8af12948df86da8fa31ee43e8545582d605a41085453899e1b1c08e84a70f8951460e78216a89f0c9c19583cca89b18fc3278538a897133c8a6925109dd5126294851f0cb1453617d914c9003200427840b18abe0d2c0588134a88f04fca22d21109dd45d626784d118b143f68b290fd06d245d2a21c37306e2440aa20d16921ea0ddc8b5543f85da1b9aa1ed257093950862629420a877067c0dd54398622086633f84e10e05085610c82b30429208e251920b1045384e0ce82849bbb1a3c1414dbf9c2637741478dbe9c270a441458e12a86f0674a1ad2ab042550ce1888704a86346a48c4542f8b1606c2a16c4a50fad50ae18084dd0de550a62ae818ca43b030c90e54278d021c0aa12c22d051a0932a11c18b0ac21574375514d899e4532a10c2ed23f5507e25788228e2b1c54a0ec6470dcd506e2ac8070a83306a496d53f989aa4fe2a0bc2f50de1505616a86310db1504e0bc823504a94ffe25b82eb09be1c2c18691fb0e061c142eb93fea81f029ca07541182f20952a07c09f005150360bc81baa81712341e954098cbe0a12a03c4dd22b150161c983b282830be426b81130cce050413c94038f721dfaa00c58703614ffe2c1925aa7fb222437953fb882a03ea409c77910254fe633186f0a7ef07ac2ae818ea7e70b6c25985c90db54fb60bc8256a7ab188c12c53cf80be00a29e1c0ad03e14ed618086f1234604fa9cdc0890b9207c29c4c5f90de54de644691a90fad48de15c81eca39712ac31486d8a32313648ac51898c5220e28bfd1cb0db145ee355873b111d45b633786f0a2b30bec8a6c6650de1451e1d1849ca26307ac0e685e2a25f197c1415129983202545b35123833a0842888cd190bf235b2882c557031543b66aa8e85012a2f62874cceb019a329a873d10521d2) (q (ReplayFast.packedGroup 6 0x126c2448229081f0f4c78683af1a9d08a600382ad057e07c445282291da23ba40f0802b0936046c090848902460fcc2fb832f063e151c1d883d5128e2e34608850728da353477684d1094e13b403a883b1056026c1b187510eaa4b8c3ee8f0706764304393840f0f8e16f41f287ae8bef229411480071dd200ac2fb8f0302be05cc1c492e31e0e0c84860946d1dda01d442a50c180b63bd242acef10f0e1c9c0798ef483bf154c860400784522294015800710aa3d0c2c281df1e9214f48a293970f1e488c143836300dd45160158125024e48d49268f4106ea3d1c9b4894da28a1f8a0efc229000e21547a1858503bd21560038229114a00ac9ef8f2f12763d242bd885506d23d0439586bf1eb52156015893b1e92014403587470e8a47e49148609129a21540dc8f3b0af24b024a6cf390a924e5a42ac02b024a049c91a8f411e66151c9469355129a21547aa53df805651b47a3836d26394e5ea3092851e714c760288127024603941078f3b193315e4978400784522294015800719324c74028939712763dcca3781f7041e40242bc819725e21e541b49229209e05cc0228fe69277014429e836f12754e5e028802b03c64e5c82780451fce05cc9e4d3c90f1d4e5e1b4883a83c714f41b7856b03c6431a98ec02b249a0784837931d0e8e1e9c11181f728de0c5c7b6531d8a7a126c09284910912125c09391f9245205cc7ee9235208e0ec41ba928ca49b16149d54d51a09e349c7fe4c99800e0784452802b19320ebc4a69089008a038c9f5878b0f1e1ea4143822303ee51bc18b8f6e9933126c24483d3055a0afc0f88c989a4f013c2b692f0993307846a7479986c60ddc9e6906e8ba31e649f540078452229401585d10a924e8c3c78287193249342a493a30f1e0a1c3c5875503c200ac6a8836300ce001c025809b075e349a6a8c54927461e3c143878b0eaa07841df90c7000e026c1d7894d1ede41ac1c093cc9933174411488a5244e32642a493a30f1e0a1c2bd802b1aa2493602880669aa3122415686eb0a924e8c3c7922b03c200ac15f81f120f635446a9c6bf2105354624d84890e560f5482383b1067635443148d52993315249d1878f050e1e2c3aa81e10056326489dc09b000e019a64cc54900560ebc64c913b06c60e2c1c083bf00a241aa89dc3a508664932693cf6f279a41aa64cc3b10a9215ec4a68c992796419264cc363070a0efc02890468ba308a42bd81e1114a00ac15682bf03e2126c0928489024e174464c81bb246a155c0bf83d52276349c1d8894d20423ff402780670e8a18241d3905f0d5e3fd61c785ac9a4f15ec15684891a3e349c8fd93cb06c647d47c28f8b009e3fd28fac121171a041c2368d4a9a4f04845c68d1f1a4e041c6a5846d0d7a4a02693cd1f056a0aec7c386bd1aa2195414686150502349a89dc48909360f541568121092e1bac21a913b1a3e2e346a98d4b0c62041c7d0513b8762408482d8f8b049234827fac5471a473f8c9464c9983c20ab415f81f1192d17460f08229114a0ab415f81f10936049424482bb024e44ec2e88c99246a155c88283d504b2324c9f883b120c932662bd81b303ee06d40f082ad0576348c7fa874907ae47d43d482571932087c1488c8e8ba308a40dc85d12427049c0919205841e03922e8c1e1114a00ac7b185d100ea484c3a3875301360ec47ec838b2409484e0158316a40b0e94201850b1fe947d634f82611a461d2c3df8f81052a09247fa86b91fdd44ee89d81b91fa944ee1148125024e485c7ea923524960d8c7b4902110770ec490245d1855a0afc0f8849b09120f4c07780e3075e2b0a114c22903ee22942e88f1b10763ba2477d2290f4d20ee0f082230f4e2144914931d02e617de78180451df1174615f82b50452084c10b81f7114a00ac2fb94610ba21524942938d0f1517de15f82b50452084c10b88a5055a07c424d81250912049c91a83d5024e049491a81f7005617dc41d91f522763d041b488eea3eb049c092923500d61d1c3a491f90f52088c0f08f411e66151c9aa928d1eaa2534a2f8f490372160442ac38f25e920ee0fb8f5120ae07841d88c9302fe06740dc8d1f1a4e40d4854828d06ea4e5a2fbc127024a48d400385f700de1d1c3a988551ea220ec82b4855809a16ec79b8fb303c20ec48fa45f780a20d8c47788550bee41da477c3630bee3d0a42ac1e104461e9c428931d208e17de2c692e48ba300ac24d84910912125ca3085f704461eac143806f00ce0d8c02888ee845321541148ef9114a518ca3081270246348c3a487a928d61742888c4d1288d348e0158067009a3eaa49fcfd906d23f6a477d2e51fb917de2b2858d0b023f6c7f380510a7a0dbc9ef45d181ca3d8a114c5f7114a2154a3185bb28c215240b9878b10a6174c1d787a928d617441118229040223bc1d29461024e048c49f80e51edd24fe15682bf03e20c5436a812109220ad487691110e0e217c38286810a161c92477c12702463d94802885b81d6036a2fbc2ad057e07c4452885528c6518424484910936125c42d802b1e723ba42a492850f0e18242fb93dd1e7517de2dd8f390a9200ac942878b10a6174c91488450f1e0a1c3c392af02be005c00c82ad057651dc7a4858124263cf42fb8f41129a0c7c47787290c1e14e42a98f5504ae091c69048ef8ae23d0c9d988ee8bef) (ReplayFast.packedGroup 6 0x394a3a8d989dab049c092923520ee411c3ffd3e5226d0ea62e88127024a248491a83a90e7a015c8c7802d000e15743ff924d1daa15942c39001009e4bc403591931ed93b562a085bf005a181c999907f0ad23b543a3828723f2212c946859b074a1a842f186df20f53b5601690c700d63db4027820f20011ffe92690828e7b493482343a9800e16fc02b85d11242463c0168127024a48d42ae856b00a201ac3a387450e920a1c3a992890f52212c994843707521cf429f905b20ca049c09185050d761b7c2f285e30e4a074c1d28315081e087c9908f6a8e7b15ac2cd869f20ca499c82f86a520410ea602b85d11242463c016856b25860144035874525124ca42698437050e212c304874723f2001c2f7855d07e6150419c928d0b36107c254840d074a0ea43ff873d107e16fc2f18ed50b0e180c2f3869f0bde0fcc15f811b055a124415a84891db61b9c77387030c2a1f1c28393dd0cb220ac8dd84eb12513b6e34f92670dbe4a4c7d090391f92435c079911a9dab1a7c80e92670dbe406435090148e7b046c1f88ed50e791ffe2f7811b024e048c06180e525e20fc410787ff1db61f128c7d327000d35462ad945e9243174402b8591000e2484016918f1aa20e0c66a92058cb606f28c7c56b00a2255403582871096166497c853b0a7e3f647f7838907823526219834492433ce42a190c1249a3d4448fc56727cd174602b80070ba2463c9938f390a8601bc143884b0b3215942b48d4927e1174602b85d11242126c2448127024a174491a83cf000e15740b38057065200a448f85bf0bce074c0bd806f0e921ea455a822301de353e0fb946e923f015c2e88127024a059c19480290936122491a83cf000e4dbc82b93e50ace49242cc869f0a7e416c48f8cd508da353c832491f8aba05fc0bd85e70a5e149c32c846d08b60d7a2e8c0570ba2015c9028d51055a0afc0f5859101c64a7448f8feca53b038c02b92051aa201bc3a391f9253a3f641bf8b21279a03ba902c02d024e048c2b5805125864c5407193ad07ba3fb47b192f101ca083c7e94d518936124424484971fba4c545bac04d1f6d24de82389551fb124860168591024a049c09192351242411c825856b25864eb41ee90571ed648146a84921805a2484835856b126d24864a6929c923f159c98d8fd906fe00b4090806f1f023eac0e18745009a03cc490891f19222dd40458726a6df4f9489b92f90aca15a46a490d0a64f463c1948125024e059c2ae923500523d040158f3300de1d1c14391f910964d5489b92f91eaa3d442b4856d0b7e3d6479d8615256d463e09281271e8643042b58051246a3d0401993e0a1833ce47a1895580a2463a02bd0c100ae3c6c2b389551e063ba4993931b1e194c9e1c1946d1e360afc15a8eed042e08146cc50c180ae3c6c78390c11dd244f477683db23ba03ac78650c180ae3c1c4aa8f031e36159c89b8843251243041aa513d80ea1f9e1f687e880af001c79489551e063ba402b8f0d26de4c6a02bc5bf024e048c9268f0728ee3c943f3932701ca3bb402b913ca64f44f402e80571df6083c776513d90523bd23f3c0390a821f9c3f691f92452212c94693eb227a0e9477c8f1f0aba4c9aa3bc58326654dbe2b285690ad63c947838d4988a248324aacee9000e0afc09282ad024e48d40f58ef903b24dbc78d85bf0ab60c9c09281270bce35244aa9469867e00a2a31cf290dbe1792a2fc3c100e14fc67ac8ff3262a4dbc027804b21a240649098f7ea7bf4f7c2c3858320314f7e868858b20214ca60288356a08340d481e93332081437e79293331e51436e86f90cd21ae4ccc86d50df8ab24f74868932921bd4f762ac86150bf6435480e93978b7e4ada986d07f210617ec83d43498ab60d227fad2a11051353e36f82bf055a4c342f68d4d830a07aa693c55b07120d261e08348928f09b44de435d83be0d72296c125024e14b2452c5b90e51215615f82b5024e048c2bd8581042603923c0c5511fe919762df85ad0b4e16c22fbc38d055a12241e0865d03be17a41aec6bf0dcd001e0038f17000e0ab415f81f1114a17dc8298f4d00560d7485283750f0221548398d27217244dc4a388430b1a18249ee900c9a4f51bc1078d272019251e2b3931b211a0e0c972485586ea049c09180510ad601ac14380e525e2212c8069137041e42e23c0c007055a0afc0f888a50bee414c0158f4d0912126c1ea835d214a0dd42a08f750096431c3a38745050e47e4304928910964a74981908d201a44dc85c88550b361a7c8648505249a41cc1ab84370806499c3c088291f8121562b4856b218641cc2288383232d0d76829835d06c60da43c8907286bb414c1ae8feb0aae3e6442a87470e8a1d2c8fc86090f7e4d5485e89471a9a41cc6a7900d037216040c581b5048240c48a2c261052a1a7c2d74d4f824e048c2bc883d28d135362ab857f0d7a0e1c43985b300e606e480683a72061251e0268fc086bb33d43c78287128e42941ae907300a20da4035494799ea1e3c1438375218e01ac9b78f75009e42e4a37820f20190d7667a878f24560a1c1ae90c726563dd49d9908c8bef00ac02294611fd63c5c7cc85f710ab3f043d7c04d00cd17de3a39229120640c22dec2ad02420aec5c68d4b020e095468f440f80ea026a114c49b0912103a003c2ad057e07c40038ee903c2))) (q (ReplayFast.packedGroup 6 0x100491390d71b1e049409082b50576049c0918c27174636944c2898312fe36c44c084db05e600a425384ed0056011c415924b234a09fc87384f5027e3614033810d24b1435e092812728ea05a49259105043a255c86b5105a8ea05a4092812713de435e0238028a1ab2b8458b90cd843a2b227ead07b219a1f6c7be4fc9871e001c2a885e70bd2149c6a94f5b8ae24b0a7aacf5b0e8e48a467a90649aef3cf481290211faa01442a783be8c6f51d465345f78aa20f042f385270bed06ce23f8f1b1dd20afc15a81b31df6084c2b9946f1dda01d402a934d07da489c78341b388fe001c2a88ee90c6e17a42f285271e060afc15a81b3042e25d42d88127024a001c2a885e50a6614c401481b9008d06ce1d28039036651bc0dc8eed1df201d40ec854f274649f404d497587fe477231bcf031e36154415f82b50c6e251c1098551128e3bec1008f290dbe3bfc0b38f030912125c78f89751eaa05fc7788435084e09246bb4f55824a049c4c2802892eb0ab415d82592209251e15682bb0b0206e42d791050c8e096231bcf1b0aa23be44ba8947074a179c2dc854f03b2057c36a8039063e0ab415d8cf50f0e3bfc79486df1eaa3c7c12b8729048e15c431b8f0706620e1468e4f558dbe3c7c3088f250d661e024bacef90aca16042bf8efb1e0e080402e8cf50c16065a4a3c54f2746153c01c878f24563d54946447f928e11fc00385bf0aa217942bd89751eab0d8c6a9c5ad06bb0ab4244835c9aa300c40168f3892eb0e3c00385bf0aa201c42f2897502d215ec15684890b5a354437387090c0535462f28639140a14e24bac57b055a124415a84890c0625d42d687090dce1abc381447f800e251c6a880571e923c44827802d08fe3f9c67a854f0f1e0a1c68983bf218e013c7b992132011344e1b1836925c641ba23fcf110aba11fc68985650b0a161c8a4900900d61d149788d749a2716fc2ae85e500e2344c7aa8d530096484c7b94d538aba01c41d285bf0bca35448278491056a01ac3a3874523f24a24946850d0a9642b436f924d20de4ca421b86030c0e1c0c0ce86151aa61a627aad00912ea013c971806b20de1d14a3685791aeb182441e8f729a27059c15684890576125ca32818b0032513429c86e7266218824a3c00700ae0afc15681d303d6157423f89471a263d240938125246a413c2ae924d20de35d42c18587216240247ca92911f7935d6926906f005a35d4858805100d61d1494488291f7935d6926906f00a200b42df8d531aea0c5485a86f50a0a1c8a6bac051005a01ac134874903ee1ea410f4d53855a122435a86b1215a1b9c2a585e3074a348a689c0070af6344c35b87809a2715ec00385bf09220ad45b787030d7e1e025b7c57b0c0525d615f82b5024e048c1ff860701ba08424a3c057000e0ab415f81eb0aba11fc788857b0aba059c2df82b50576125c3c0838f0d6e16c49258f251dfe0a042d389471df511fe0938125246a0d8c971847f1e2215ec490c5ad0f171afc794447f86c611fc1b4906f0af6354c2d6447f86c6413c2bd85ad0d7e419202bc007057e0494156812700ae11fc3c5873d246a07ac6a8473d86c64b8c450837506de1cf2450cf0706ce3c0a3c5c00708fe16fc02b8363057e049415682bb092e049c49c83270ab648d40f589211dd23be478681d9006e4fac1b5878b1e0e1d542c293cd25e63bb40778451081e22841d28539068a17ac31e86209243049c0928057127248d423f836306ee0dbc7a392fd01c641ac9f593cd0f1e3dbc143831688ff015c092812708fe248491a893992720dd41bb904a92733c341b88f02924311fc02b859112423ba478d8ef91e1a07649f5836b0f163c1c3d4822303ee080477d858d038606ca490c3771e8e4bf407193eb0f1e0a1c477c7af1f7511fe02b8363000e0afc156847f03d624841ba836f11de3ce47a08f430062156c1e083450ba23ccc2198f2f1eaa012c40b48ef857e0ad40168edb0ba2085c4778fed27d61e3c143945c926b092c64748ef8ba224d47ec88ef1ed524d62e882ad0576156c1e083450866097449a8f811ebe23be0ec93eb11de51aa49ac2bf056a174410b802d0b22048449a81d91ec601d4025820512e602546ba8939075125ce9028b6e9273025407e897312ea1cb249ac02d1f921d4c91493eb1ec601d40258205012e24d449c8d1301fa1cb27e4c02d0e8e1e9c3d7946b1ec13b6e016849b0922122424b8fdd27d61e3c1438ed58f5e3eda490c2ad057e11fc0f5805706c6001c15d8ee91e363be40ec93eb0f161ea4a358eed0ba23c1c1b38f030ab60f041a28ef108663c7c12e824b1a4111fe02b8363057e049415a8127246a11fc78d8f0306ce3c1c2e88eed042e0814093812502ce0ca40148ef10242329c5d1817f1af2041c6d4845b244911fe0938125246a059c1b1837506de3d048238329005211fc2e8c2bf056a049c09180e5242a4b9223fcf8b005a415c15f8121056a085c7b58075009608144c18ca7174625fc0bf8d7901fa1cb41d4c74700cd015e0038125024e015c2e88921246a463c01683a91db63b542b5805100d61d1c3a2828723f24a24425946d1dce415c23f85410672166c283869f21aa055c7ce8725084e1b7c8664ee7a26e1f6c7b5447fa0ae150494683a508fe435276dc3a90ba20afc15a812702460e0c911858d0426) (q (ReplayFast.packedGroup 6 0x2760d9805700ee01e4003849b057e0ab42488489092e04540f58fdd00a200b42a893ad00d63fb43a285bf0fd64a242f2928704ce027208ac069005a06cc003805700ee01e424d81250912049c91a83cf022a08940dc9001204a013c03587470e8a1d243a986090f52103c13e821e844b049c09281670242324c6658b77124a00a40c28f8f1956041c2368cdc822b00b402892a100a2126c0d98489024e049491a83cf00d200b402b807700f2001c08a806b275a1d1c3a487530f52103c112821f8372059c0928127084a16fc2bd87eb0c0e05ec0bc81f70052267410f89f9052216ac50c4225893606cc24483cf024e048c55592e901dd045601681150449109624d82bf09220ad42448497024e048c109897687bf4eb482b422580a200b411243d987b60ff2112c127024a48d48108167024201ac6498b77124a1d1c01491f9030a0cd47c381071955045602881b91ff24c642bc92f11ed1027602883d880d301a43a292890c121d1c0ec81d3005a06cc003805700ee01e42a8809d044a4eb408a8fed0b7e1fac2f2928704ce0f667e993190af24bc47b14267864e15ec09282ad09120aec24b812702d24adc014833f0cb616b208ad3ad064247e40e9802d0936049409084910912125c0939235079e1fac82b928d0a1a145496183dd1ef63e74978901103720452112d1f903b2074c24d8125024212240938fdb246a0f3c82387eb063e4a3483b851504fa40040dc8f8f022b2ddc0458114813b01dc04e406980ee01a404ec05116e901a6016806880f3126c09281210912049c7a48f11211241bc016836d0642014403c809d03b23f9c91a83cf0722413c5e489f701163e542278115a3f21cb407f8334813b3d24788908920de01e4028836d005a126c09281210912049c04e8fe702ce48d41e78391209e2f246a289f9005206147ca8dd9020e01a41498334813b01e4028836d005a049c09193ad00d60efc85487470a1a1d4c2078f7325e20394107900880f301441b6802d024a049c09183ad209e48d47f381d900d60efc3a4850d0f524b0c1ee92e91ee501de02b847f04063c4403b8f49024e049491a8fe703b20ca40b480291f2a00ac7de87af0e8e48a4481902c80ef015c0d982032112228c8548f111dba3d240938125065211fc0b480290056163408d904f06e60eb47ca807703ba07547de804d00f201a43a3874923f2201c19a83fd205a109421083df07b2099c131882480f3013407980690e8a4abc9e9407780ae11fc1018f491e2206cc844904f06e60eb40938125065205a4014802b0bee3f9c03c8f95093612241e78edd023635148fa8d1f02fe01da03cc127024a0ca40b480291f2a3b74015811b03a605ec03bd3af23ee07dc1308fbd009a03cc03487470e8a1d248fc8753255e1ea494683350136027408c8115044a144428a84250842041c03c80770256135c17987a11049228e0d9805704063c448448f49024e0494194847f02d200a401580070936122445183cf209e0eb42fb8fe71a92485c0778aaa9a9316fc2ae817b0bcd17de1b985f719e9228e00385bf00ae080c7a48127024a0ca423f8169005206cc15f82ad0ab648d40f58fe702be07642f38f951e223d240158121074a0cfc1a193cd01de3dcc5638a691146012c03a840f01fe4dfa64fc6390c412a8677882ad05763bfc12a82451a4126367868ee9093612241e78f03075a36724bec06b256a09f24b4d00506e63ff24b2c04f25d609f242dd09106e6415a23fc20308fd196e31c86210d661b9a2fbd1e9265511fe1a781b300ae0afc09282ad024e3d247889089201200b4027847f215217dc827923503d63f9c0de81d9154203bc3cc83bf0a1a4bc22fbc04f005a0eb41b9806b0e8e1d148fc8609251a143441e81971a9e3dca23fc04f005a0494093820104fa1e5c3cd87a9050e088c03581d906e63f9c91a904e836717dc02b81b31e9211fc85482bf024a0ab415a81270706174410b8f73040a196c91a81eb1fce07649028c8c8cb7015c0d98f110bee11fc1c185d11e923dcc8548f95209e216c32d900890b70c7c03a804b005a058413e87950e5a03cc7de45f780ae06cc23f82bf056a41bc2fb805703663c4423f90a91e92049c0918965209e0da489e885b1ee525967a48007024a049c2ad9235078225941c48d4892cb3e547f38051005a205c85641b388fe001c15f82ad056a15440d981eb12ca3ba478d896912fa3c1c4c681b904263ca464f836319471afc2d64c9fa27a51bc776498d871e16c24b4c52d02f60e3c3c585b492cb0ab415f81b303d611fc15a946d042e25a41c78965249651d4652498b9e764044800913d1ec925f60b38125024e0ca41c2802902f616c24b4c47f28da0ab415f81b303d6001c1b1924b28ea0ad410b8127024a48d42a882bb12ca16c42da857f0afa14b435f8281030a0c6c4b48ca3193e0a2c6504969a04a0da48104965800e0ab415f81b303d611fca36924b28ea0ad410b81670aa21724092812109220aec093812302f605e429680290b5a235447a896106ba1afc35b82d313161c1418d82810a0e26344b4896512fa0c0414594569b4b084ca3749838aa20ab424485b10b6a149c35e86bf0dce178a4c0c02d00663d020d9c47f057e0ad40d985f7a8da085a0d9c38f0366055c9dd41b39f9251bc23f80070bee06cc1c783f321aa) (ReplayFast.packedGroup 6 0x3c4409685631a4e0e2498b81f104b20642096c34f1e0622841ec403780ae3bd477480491df23bc401b81d902be03cc393878712063bfa04cc0971dd20afc1568123013207ac77c81d917ee033464a412b9dd23be40ec82ad057e07ac0618f0d01de0f7456240998f4e025c1028f1b03ee500402b8ef506423ba403a80c300920264788856b1de203cc01a812b1e1a03bc1ee836b1176449a095c7a7012e081478d81f72802026478882610b0e015c77a834f1dd200840968f03114220ec78b85bf0aba181495b86ed0c1e1a2433a8f248133015c0088021057e0ab49c785bd03e1025e04c809700ae1e9c0cf8ee9025a3c0c01c812a825b3ba402b8011057e0ab415d8d2707124c5c0f88f171de23c7c0f092a91df2097449a412b80ae3ba43d38ef5012e067c15f80c3056a085c04c8049025606b400f8011004204e41ff812c82733c0c283840306c60e3c41d8f111e2e16fc09c87870fb24fac77c855d0bc6063c778944d26aa3c7a09cd2891052437a096cf0300ae3ba41a787a71dea025c0cf804902720c8403a8011093612241d283d5038e11fc20787510e4e14540af928d025a3be223fc1d308fd071e3ec87dd0e4e1d540af809b1df2074ca14413981e63bc2096d24b11423c42095c507055a048415a812302ba0c6c77f8ef101e610241c7838908c611d47888f0324ce446c792409980ae1e9c04b81a91dea0c847748075018601240918f0d01de0f7454a88bb1606034408687590e5a00d477840978186025c78680ef0cb5025e1f980570f4e3bd41908ee900ea3b44024811b0a0e3bfc77880f3006a04b4393800f0e5a1cbc3a892e70eb2034406783eb07ca0fb409c8f1b1b62025c09584a709460262095c4ed038e20aa04bc03503ba04ac04b41c78b0e1f1c21d811904c61db40ea81c70b72181a096c11b0242048c0b1816511a625ec479812b025a134427681390eda20aa3d3c34f01861e8603280568cb70f7456d45f78b0e09a22dec5bf056a0aec2a8936b256e19ec141447f83b250a477c43d984d220ec78b4341a35a2b5a132c5310a4a0ffc2f3421fa08e0f6c82b41b38936124424484971e8607647ee41719fa607fc7b140e58b7e099203cc7090dcd01de15f82b51b4901a61ee81ff12f1015e15f82b5024e048c0d9807700d241ac0b8909100ae084c80280e5040203bc7b783ed15b5015e0d980691e1a01dc835805108fe3d1c02b80e303b240a47c893c91205015e0d9805700ee01e42c080070aa206e40da821f04cf1adc2d7421f856a0aec141417182e2001c2df8057036601dc03c857b0c0e01a4786906b00a211fc15f82b5043e084464c9004843f001c02b81b300ee01e415f82ad04ce087c0f542678b7e15443f585e504ce4a1a10fc1b9249611d49b54171836601dc034906b1e1a015c03c8007057e0494156812706c60da404e904b246a07aa08ac579258501a61ec847f00d2015c0d9807700f2001c08a83f5068214441d68f4302e2087a288d04700a20f6c1ee90571ed616fc2bd8607041e32647fe434180d20f6423f811507ea06cc1d2805700ee01e4003849b057e049415684910912125c093923503d61fac10f85111fba41dc0ec834127c61eaa288c49b0922122424b8127024601441ed83dd1fda3dec0ec80e500d607dc503421f843e3d0a23fc125024e354491a8980822b0f6403b81151e860db40d98069074a001c02b80790aa20ab424492c30aca15c42bc85751ea23cec7ac85bf263a05a499985e301de22f492d411587b201a41d28057036601dc03c8007075a11fc823836d022a01dc03483ad08fe0f64823836d055a0afc0f58167000e015c0d9807700f215440928127166a288473d80ef005221540bd84750b5d11fe03483a5057e04941568121024e48d40f590ec87b301a41d28057036601dc03c8007057e049415681271dd23c1c1d68f03246a07ac77c87eb03b23c6c1ed8d5480d3001c02b81b300ee01e424d81250912049c0348ee908fe3be491a83cf1e060f643f58167024a049c50b802902f633821eccf0706ca00e409381231e360f6c2b8913d07b23bb4402880301ca47e442b81f722664a3223fc069055a0afc0b781eb1dd2076455043df837616c204ec55107bd01a60038057036601dc03c855109360afc09282ad0922122424b812700d20d8c1b683731e86411c91a81eb1fba076404e834120ee0f7e2df857b1aa617921a0c127024651ac11193211ed9027601687a70f561d4c143913a80d306cc02b807700f201a404e8f42843f0f6c7a8409d80a20494093809d1e7248d44c08f4100d61d1c3a491f9100e4a341ec850d1ea24b0c0b8c3dd263a3cba04ec051000e154415f82ad02de00c40f5806b0e8e1d143a491f92512201c9e28f4107b23d442df87eb0bca099c79d93190af24bc4797406980ae06cc03b8079000e126c15f82ad091200b404e816f0bee07ac03483cf208e04563f583de80d306cc034809d055a0afc0b781eb022a01dc0908171171a2b0c4a48d4501de0d046a585bd043e3e3a0b8c32702de04940938171005208960b481ba82e30ab415f816f03d600b40d9807702420cfc1a18ac11716351c077821f1f1e041c037878902e1087e0168127024601449d683bf00d614343a3922902e2039497881071f0a3e740ce937c822b049409389111926244c6489469250d))))) (q (q (q (ReplayFast.packedGroup 6 0x48c42aa8581262e3d347cc90bd005a16c40dc88171fd50f0e4bb905304ce0044034908d057e0ab40918f170ef6017c0318f7520e63f041e180ed03e23d3401690c700ea1d1c3a292890ec6067c28c8c21181e08740ab8c4a8ec7324495494608a330c8402481a3033e22d439685190ec625aa45ac10d021e35ec06683528787099c3bd806320e60c847e0805f1eea3c5c4bb9053009201a4846812307863d3401690c700ea2a4445a8aa90e8e068c396810d15fd1dee78b897720a6099c034908d12f23dd4075806107863f047a6802d0ef525e64bc8fc0931b18240cb4979a01a3c5c133804900d242344bc80ed1e9a07fc01690c700ea228c3a249799e2e25dc8298267009201a4846812307863d3401690c700ea1d148d688a292ef0cbc034908d093612242838409080603b41ea477ba01a3c5c83980490ef640c218bc0ed016d06560ff826b062e4ad40ca43c380860f0c9664913857e0ab40908127017202f402081ec84cf001c034908d01da4eea04bc36906a901a61338f751e2e012c0348feb006225dc03587470e8a40c49149289278242f404b907307ba4b0c3ed83530aea42e421b90c326ba432204bc0691fd63c5c01882671eea012c4bb806b0e8a182404b8f4d057e244c0218327056a2524806821103764c0c0ff8ca5070242924bbc2671eea012c0348feb0062025c7a6891300860d8c1bb90a50aaa0d2c7cc8433102e42f24a4c125024e05a40318028922701a47f590530a9e3c5c1b98f9901e240c2488c54f007e234e958928484cf01a404b8f4d07e60afc15681ed01ce126c0908489024e02f405b8043079901a604b8f4d024a049c0b3804104ce40344698911246a00a4829832920e601742bc80691e2e00cc9784069812e3d340938041024a24440b38029065241cc133900d057e0ad47ba821100d1244648882671292244c7ba49499e2e099c806891120e615e402488d3012e3d34091806f0e8a18240cb81f7126b039c070491381860192488c04911a6099c80680611e2e3dd47e0891120a600cc0ff806b0e8a18240ca826b206124460308f1700923f044698267201a2444852856d263e40c2488cfc11eea403415f82b505760e04108903104fe07fc1358d7a91a7099c80688d300923c5c1b690731f8201847ba8f99005e1ebc88c903091a7025c7a6804102ce0494093923511a600a2133c2671e2d234e194905306ca41ca133c267024a049c1b6837320e6414c031923484cf234c024805f00c63dd478b907307ba244448985810aae3dd478b907307ba4b1413390c2922741cc852856b1e2e0f74961802f1f3124460dc90a50ad64a7a469c0971e9a01040b383f3024a049c91a8029065241cc4698f7507ba27f448881b907212446093812502ce025c7a6804100520ca48398f7507ba249a469c0971e9a049c02083f30912126c0929235079a196e07392cc812f022432d8f7511a63c5c32d8f7507e60224003804f0326018404b48f388da4eda469d00d00be015a32dcf1701860fcc24d848901120f4c15f82ad0242234c02b81f101de018c32d907291a7022446983f3093612241e9836d06ee0dcc83990a520a615549d88011000d234e03a804b201a3f0401690c70e8a07fc45148bb840e15cc1f09246914705843ab8609032e06540678517021a1c9a42bc47108be0d6242ac1ff15b1196e1ee865a904b137409f480580c251ba3ccc36d0f31200e49c93e120951fae848827d20091eae4b290008f4f12cc16d86da8ec3044c3378fca8eb3469c18c472f8c1e1cae1f083dd20ed19d603193ae8cbb12cc36d465b94ee2b1404a8b248c1f126c2488489092e3dbc7bd83db1ed916f6090812302b916e618a815c8a2b43047a4422986da4eb204bd00d1f8241cc818908d0af20db498f403780ae00dc776805f1df63bd477f826b1dd2025c78b81e1055a0afc0f882bb056a09fc55e80eb1dd23c5c0f0822888ff4ccc92d409780ae00dc776805f1df63bd415a82bb1dfe09fc135809701333bec15f82b51e36084c1008d84812f025c02b81c706c60e3c04c43d984024c4c13e41c78aa2007c01082bb092e15ec32e40999e1a025c02b80371dda3bd402f8efb00c23c1c774849b091220cc9208f251e3615f435b85bf0e563c0c1e783ad16520354303409780ae00dc77680611e0e017c77d85791dea3ba400f8f11012e080478d80991e1a0dac419931b1e4a3c0c2c181c70b7e20d478f853f274e210c30487611dfd071e02b80371dda0264786805f1dd2126c15f82ad091207c478b83d303c20ebc0e08c928133015c01b8eed1dd2025c0fb81c6812f3bb402f81c100be3bec02480611e0e15e40cb87970f52026478b8011012d071e091813981d6038204bc47f044500de02b80371e0e018c15a80c3057e084477d81ff012e3bd477d82b505763bfc13f826b194104b68ec810a812f015c01b8f0700c63bec0ff82b501860afc1088ee9055a025c0f88f1703c2346204bc0371e0e025c02b80631df607fc15a80c3057e0844096838507022632096c0970aa200dc783857f124104ae2c2826881330784111409780ae00dc7838063038100de061805702461e9c77a8099034600dc78680ef02560f740dc8a9516063c44089836b1666118c58f403781321e9c04b82051e36161c0fb83211dd201d402b8011057e0ab415d80370372) (ReplayFast.packedGroup 6 0x6cc4c6906e83670dbc1f541118c6e015c0088069036604444bc897707d641ba088c0cf00d216fc02b805f0c6e01241f281111e8640047db802d00d61d1430492fb260207dc047907e8223015c0248637019e017c03485bf03660f94008856b02223cdc79d931f1e7904462b580c3024600b403592c30e8e1d14304928902223eb497d81f7027104462b5835709a60c841f980690b7e17bc08d8829087617dc97d930f03ee04440478ee50fe6349c82f45f78bde01a49ef9019266640721f2d06f1e9240247de802d0af220cc03590b10e8a1d8c04741b380d216fc02b80cf00be18dc1f285f7036641bc8048fbd1066023c85841b38c6e033c1f288670c6e033c2fb80690b7e015c02f8269011e06cc8008fb7260241fa0d9c057019e017c0248011036517de02b805f01aa070455a43e58f3242241b7906a836701a40d9802d07ca26348048fbd106642c21f2c36f00d61d141439289109616741f28fad1f7644d47e543e58aca20a480c931f207906ce7a48f371e763d641b78832819f18dc02b804900d2033c0d9906f1eda3d0c03a83eb218e1d143048757260640041f280d103ee08142fb90768ea7124415a82bb092e188436f870287cb3db47a1806907d6431c3a28609260640043a38753005a01d42ae8057003e004401082bb092e0f942df8587256e181c301819f031e06340e9809b074a178c48e90828e5746b4554819f15ad0fae1bb83eb20d50f967a18f6d00d241dc395906b07ca0fae1b183750f1a411a1f2c069218e0a1c42591371a4e411a0d9c069019e18dc02b8049002206cc1b7856b0f420f94016806b25861d1c3a2828723f21d4c944884b140e0fac3078f791a4e3b9a1f5c0491ec220a47bf856b00d2157401085ef0b7e0fac95b880d274d281e02b80690aba007c00880210576125c03a83dd07da0fac7e285bf0b0e4adc3038603033e063c0c681d301360e942f18fcf123b513437a862087d7012400f882907d624740c993df0ad601a48259091213216fc41a909526ae40a248ec19327be00440348d2720ae417c999906487d7064c9ef856b00d200842a0928d06720e9420f904127be01a49ab90da87cb15ac1b7806902363b4c797806f0e8e1d148fc928906aa0d5c1f283eb07ba3d1c693898125463d023bdc541251906ce7de8f731e92015c067863700ca01a4008898d227a42a42c385bf0092157400f80210366074c0c68515833e181a0d9c0690b7e01d401682ad091201ac3a387450ea64a2404d8829074a42c423f85e2819f18dc02b804900d20afc15a8123257235444bc806b0e8e1d14914928903660c8428a81f7042206a40cf80cf1fce3d247b98fbd02be0efc0ec80750e5a14345fb810f06ad033e19080570092354403587450eae4a242b5835712aa3d8c79c8fab00ea033c0878113123a1c9a0d9d06f0366209c7ed451580ae14540de81a700923544034863712f201ac3a29289140e1dec4aa8974940f015c0de81a700923544034863712f201ac3a292890e8e48a400f8fe71e923dcc7de8cf5077e44f4414904f0a9a42a485889f7a6b242b24bcc057002225e41b7898d92ee0db48444979a0de3b6c7a1497786de0da4693904e92eb3d8c3ed8fec927f0fb496145158c6e4ae40918515192e300c0ec90e91ec522d6347845286fb0df41a4463780ae018c0e086369147402480891371ff921061be878c901b14fc30a8f7c8ef709a4034463780ae0ad403082bf00c608443bd86368f1b0f04916477b856a015c03082bf00c6084409580688beb0afc15a805f042e06c21e1c041078514ce2fa93228a3324fc77c43c38aba07a40c64267878e4b32080c125024e14c42998028811f160c30340699e2e0f0c82985191fd6153c01f815f063e099c1b18069211a3b7c08d877b20e601443c687470e8a0a1c8fc92292512212c19c928d09520e3c852856b25c24b0c1ab891102ea134c1c9840d0c5a1f1c1db880d011e10b4080872c8f1b1dec83980510786414c28c8feb007e099c1b1806a8ef701a4846838304cd146628c80110082001a28cc26700d2423428c838f2149146678b826700d2423428c838320e51466028856b0786414c019854104ce0d8c28c877b218e4b0c3a2828707da4a2442590b92652166c21b869f21923f04933882900e51dee0448267078601442b5905300660c7c1b180691dbe046c7ba806b2586015c3a38745050e017c304928910963f048069329226e4bb421d84d302221fca28cc0510786414c019826706c601a48468121024e048c7a685191eea03a405c8975074a017c94680e1201a1f643b1c1f7131914661e1905304ce0d8c0348edf02360144019806b25861d1c3a283eb07ca47e494483b726510f0e034908d0712099e034908d04ce00444bb9053078614647ba806120e63c5c7e0836f214a48c42aa93171e9a0d2c7cc90bd0ec600b420f80f31fd61534125878c8a3314647e04763a4620afc15682bb03e2096496f451992ee414c133801100d2423428c8f17006200b47f58f4d0ac6210228cc7630a3240344bb905304ce01240088069211a3c5c4518f4d00ea07fc3bd48a3a46221042b181bc8ef7228c9e8476381861464806897720a6099c0088069211a0afc15682b5042207fc55180ed03e24aa4a308c8c8a330f0c4bb905304ce0124034908d00c641cc78b836f214a)) (q (ReplayFast.packedGroup 6 0xdf4034879906522524909804300823dac7c58fd9009601ac3a38817245201c482d43b7819e046c0b88329076e252402180410d350ede067811b036605c41be8069024a049c1db923507d6038c84890050a861b221dbcffd0bf6013c1db806a87d7156c9f443b7a8ea1ca21bec06900220124031806107d60df40358ffd23263daa0b8c1b30236033c03482bf02420ad4093832f089e0edc008804900c208441f583c7025602fc0e981e900d624440b8872887d70fac80243b7889e06cc08d80cf00d20edc287c50f200a013c3b1450f857e0ad4095850f04211d8e2b6876287d70fac7b7476380d20afc15a812b25e208421dbc44f0a820cbc0d980cf0bf651d41db804b00d61ca63a282870c12212c97d88a2876f3d941db86c9809e21e22fdc0c323ba0edc0748567200a013c401444f8236018c0d993e5089e3e4489b924d1f39113e08d83291292033c02093e500c606cc034806f0e8e47e4914872926aa113c2df924d01c6425441385590f8101c6413855903a601c2227c0630652252402082bf056a113c10b81c30ce9113e0619137076f126c2488489092e3dec28790908367046c06783b7036600440218041089e17ec909869b0a824f9489b8fed1f3a03c481a469b9fb2150c48f90568bf7010c020832900d217ec7ec8f8b1ed6150c025806b0e8e0a1c914884b02ea166412585690ace416c82f876320ad17ee0208017129a1b249f292290a820ce420f806925f216742b4869f0bf63e047d28175048218b47d085590d3517ee2ce869f25f215a489b854106720ca403493550bf63fb47f98fef0ec716fc30a8559256d17ee914841f0a8216341948069055a12240ba80f1048240d481c903d0b7e17b42fd925a8d97039c09192c6889f01bc06781b30082010c00b83b702360a1c425844f0d960a1c425874723f20ca40348ffd11463e142df858526aa4be480a85690ab2406430a85388d970a1c42593f4889f3f647e985410ada16620d9c3b702360ca40678069024a049c4a481b3074a0f2c22786cb00d61d1c3a291f90c1249fc7ec8ffd02ce20fc01480610c6d1b2e09281270092013c01481671fa5113e06783b70366046c194894902de06f4365806b0096113c03546cb80d20f2c1d28747050e47e4425927f27ea3ff2227c125024e012402780291eca039c44e41b382360ca44a483b7019e048409380bf259a074c0d988270f1e0a1c035804f0096039c7b241b380d2049c09080bf03d20ca44a48fd3009e15b40358745050e1824425883f25f64be40d943b78236033c0348033005e3e2c1bf8fde836718dc0fb88048237033c03481b3023600ac0198031005e0edc1e58f8a876f048409380bf03d23e0208dc44f076e01a4365805100d61d1c8fc811b0e530e943bd8798823701440358747245247e403480890242049c05f81d303d2209c08d80e31a4e3f62365c0690242049c83583c704ce03a405f8f6d03a607a40258fdb00d61e24413444f876e113c3a3806b0092014406dc04b01b6039c7b6444f811201a424d81210922122424b812723f248a4365844f24fe0e9405f81d303d2209c08d8fdc8d9701a424d81210922122424b81270ab60f2c1a680bf0866074c0f488271fba3fbc028856b0a7e4f64035444f80d204840938937208e05bc0f4856b016e4b0c07383dd0c6d0ede03485bf0022010c02086cb076e0e94054844f23f21dec49b46cb8082010c008808909361244244849703a6029c22791f92452209c7ee811b1fb1113e22780db824e048c028804f009640047b6820f01b50ede020804301120edc364c74700dd0ede0349229076e3e2c7ec854302ea179c125855920b50ede8fc806902363e3c9aa907b0ab2179a08dc541063e046c028856b00d64b0c3a282872512212c1ab83b70d921b2c76c815f0e51171e413928b06a906ce06781b302d21e343b190770ace1ffc0348125024e411c19380430052109402485c68ec70224034811b0242049c028856b258601ac3a38745050e47e4914928910960d5c3f38ee10fe60edc82b87630796209c0e980be876f134c2b58541274e0edc94647f39dc2134c2b580890236010c02090571fda15049e293a7076f0e4c1db47e780d20fb41ed913712aa1f9c0218041126d1f9e3cc8121024e18dc05c80bf01d21e860f480e28f330f1c1e5904a8f1b05a40348125024e00ac0018033006200bc3b184250fce18dc02f8029064e3e2a212c49b024212442448497024e3f7421290468ec704840939057084a3fb231bc121024e3dac2128f628a1f03a48ee442587960f960f480be843f013c008802b25e106ce0d9804f057e0ad410980cf043e0f94008802b00d6464c21243e5843e013c0348121024e0f941e38267017e03a40f48f791fda00c41f5d19300d50f9610f90770936124424484970246424493989351ef5087e2b6804f00d20484093820104fa21e41ec87970f36143c2a081d310b20a1c2fe806b005602fc1e383cb043e412a0d9c0cf00d240044aa8fd3022307041e140cf80d2015c00880490c6e033c02f811103660f9479d9001202200b49d6806b200a0a1c4258d2711450f9602b80cf00be0444034863703660f941f585f7805a00bc79943eb80ae012403587450c124bec1008057009215b47e2931f20690f9602b80491e924024854802d12f906ce02b801112f2) (q (ReplayFast.packedGroup 6 0x2dc1e587991ffa49cc0738f6a83bf00c40198121024e033c4c08fd9078e0f9208ac051002e01c40348121024e045411181df019e0f1c13380e9017e074c0f4806b0e8a4a244ba89111ed61f6c82b41df84460454028834f002e01c403481df06a60f8c0358745251225d423f860f0e5e1f6c848447f80a201ac3a391f900d2048409392c30bf615c40e980bf074a0f2c9e2905687c7048c02f869a86a706e41e141df857e0ad40918213126a077c1a792c30c1e1cbc2e890048447045403480710aa216fc2bd82230bc617941d283c70796074c0f480ad06a601a41e583c70af616fc028860703ee0f8c10785151222067c8258f6b07ba2ab21f1c0690796014403589110e8a3ff430487a286a701440718fd900d61d1c3a291f90c124a3428692c307ba181c7b181f7041e1e8c7e9422380e215ec03485bf022a014400b8551057e048415a8127071601ac3a391f90c0e07dc23f8211256e088c05f8947074a0f1c1a993c5251a3d8c071850d07c50d4e193805100d61d1494480690aa216fc2bd83bf069e412c28892c306a627f44938575086e16ac82f874d20c9088e028806b0e921ea40e982228a2b0144035874724520d3c0349285122214348258511258511fe034801701ce048409380b90bc202da1dfc021257d0e2e2bd85bf0a6a14dc305435d8b7e0ab4244847e822b015c0348071002e045409c805f0af616fc028806b0e8a4a2430486070c0607dc3d18fad1052406437a901c827315ec2df82bf056a4a0c02b801f0aa215ec01085bf0a720aec24b813926d60d74310863b0c72431495c85e486bb007c2a8857b004216fc43141b180ea4c4209cc57b0b7e145402b411582720144035874b0f7e1d149448609002e01a40388551057e0ad408a8217071616041ae850d0ae23d441df8975037243140d88241228a40d21aec49b0922122424b92c306ba3dec1ee838f21210d761ed83ed071e3dba08ac05100d61d14304805700be04541ae83db04fa0e3c802435d80a201ac3a2805700be15320efc5710af2404209cc05100d61d14304805700e201a40e3813903be017c3f5835d0a9b18248088fc50af24e7c81a41df869e015c09180ef07161cac3078b1e827301a40388057038e014403587450c12005c067813907161604028806b0e8a4a2492589750e8e48a41a78d772782077c7ea438b869e262ca3a87a28273015c15f82b50246017c09c4115822a4b0c2b890108693124415a82bb092e19dc38193cb0c4104e610981388407141c20140cf87160d2203bc1e90375005e00880570082010c015807100d2033c00b80770406153439480510ea61d8c3c0806d0e7a1d1494489748f03415c9d48f6a8ec700ac7ce93a91ebd1d4e81a93a91ed11cf695881b28e53411c7c78fdb01e2409234dc0e7258d17ee3a3874524524a241aa850d0ae24a147f6454d80221b2c02b435d87b63d6a101c5810022015c0218363076e1e041e3835d0bd2029c9de407780e2005c2c0801100ae006403485510b7e080c95b40178a9a033c0088057002e006403480710aa21a6c008805700863ff480083690056404403b8571127e3d922a6c193019e004402b8017003201a403885510a9a143c2fd869b8b7e15ec29c8203840616fc00b80190c170ab4244860308ff11fc3a945fb832600ac00880770ba23db47b792411ef11746027819300d61d14304928904fa1fac98c90768a1f004402b8041078e0e3c287454d8022015c020804306c60edc1e3850f8376260a1dbc3b706d20dcc83543b7a08e0db4825437d84fa065c2bb90d0843f154415682bb0c2a1abc12a86588407178c05985e481e3153c07841b38a9e4e82088c0110f21033e0388011040501c603482bf02420ad4067807106c63f7c088836f06ee0dd449c8799208e06cc008802b00821cf47c58fd920ae174410b85431ed6012c102897300ce25943a387451ffa48a49579197240e05d421b826101fa04647d941b3865201a409081271292099c05f8ffd01d2074c0f4856d1ed63f6441e80310c16209a088c071019e01a41b18fdf209e0dcc8448111023703b4133411186d241bc0198363057e0ad40088d131f2a42a42e88f73042e012c03389650e8a40249579197240e10dc13092451f7901c606780710236413c019837d20120edc83781110af2013c035821f1aea1d12088c07106fa402402780cf00d206cc0888fe6876f01c41be9009009e033c08d904f006601a40908127076e004403081b31ee601ac7f387470e8a07a48fc8609017e4b04227c3a526850ede1948071019e049409383b71fce0fae0b3804100510ede0678071076d0df603880cf0236413c1f58329129201041be8fe687d7046c827803300d20484093906f00a20edc7f381e9008202fc05b83a5078e01ac844874723f24a34073850d1ee60f8e1ee92c2876f046c827837d9f2a153c078902c8367046c82781718a9e00cc090812700d624443a381d323f20f8c05f411b80d204940908127064e156c02183cb069a02fc0e981e91fce00c408d900902d22524014906f0092017c0358f731f7a1d1c3a2922925124a143ed88290a9a42a485893df13ed046e018804f00d61d1c91492850a9a10cc8564071819e01a40908127023606cc038802b006600c401787991f1602fc1f587a080e306cc08d80cf00d205c41be83b70a1e) (ReplayFast.packedGroup 6 0x1e3c91593551de101c619080031e4a15d4001838d1e0601a401b83531df200fc2a7858102d20d8c2a88eff0f1601c479486df00ee1f8c39b81b31de101de01f854f278a0ce41d2841f132d01c677f8f251df2057c15682bb092e095c78f86210d46184412393c1135a1e1c4528538803f01a42a88003003e1604490401f80d2154403b801f0022012400180690242049c01b8f1b1df63f7c13e8f03002e1e541e39229017e074c0f48ef900cf00fc2a79284803f000c03480571fbe007c2878016803f01a402b8fdf0aa2000c080852d1aa6178c1e380179e0e3c3478d8f031df60d94920400380d2005c00f800300e204542c083630aa20ab415a924b0b6216b46a986bf0636046c024805f033e04e46a892b921aa03bc06785191eaa019a09cc3631fbe0edc095c3c70405046e1b180570202178c7ef83c7076d04560348071003e0d8c2a8811500ef15ec0e3809d0b6201dc02b411580d2005c00f8003022a0d8c08d83b71fbe015c02481390f360a1c2fb812a827309f43f5836d200104ae477836d1da9046e00f800300d201c400b80cf022a077c08d83690f55046e4b28ffc822b41dc1b4836d20ae349c8484003803e0d8c00b807100d20afc15a83290afe25240018057009201841088337022a03bc1ac947515b6046c45388a9056a0aec228828915a60df43ca87970eb604ac24d84910912125c7a88f7b1f8a00b40d8412b8afe04840918573044e0c5442b815c823740147b283e1202104561948017129201a4038857f003e0d8c2a885ad022a1afc80e411580e2007c19480171292000c02b806100d20ad415f8211066e077c2a8857f06c616b4a3a805700921adc975837c8007007c1b18071000601243c840038006036e03086ca800701a41948017129201c415f82b504220cdc19480171292007c1b180691fbe01c406d8069000600cc0ef8ffd20963dac45d905681b70ca400b894928ea0ad415f8211003e0d8c0348fdf0576036c4b4885b22260a2411783731ed63ecc82f83e101d309cc6be40db80d2005c08d401f802e01a403882bf024a0ad409380db03be007c1948949070a4ecc108812b28ea25b4014804902360ad415f821128ea25ac4b782bb00d61d1c3a286090eae03a413e8f3b1eca3eb40d8827f1af503a624d84910912125c7a890111ef64ee47e2401f80d201c400b80db03be033c08a8551208e03a402b8021003e012403587470e8a47e4304813900be400413e90770b7e15ec30185390c0e0d740fb85e3089e065a09cc491022a122424d849700d201c400b80db019e411c0748f4303be015c024806b0e8e48a467a8fdd0e961efc3a286090aa204e483b827d200216040dc90c50bea16bc12082610d3e0a5481240e980d2048409383c704ce03a405f8f6d03d2012c0b88fda81b7045400b807100d2048c0ca8223066a0d4c7ed803101b641dc1a4904702e20124025869b1ed90d260b48069024a04840938327079600a405f804900be074c0358f6d0e9208149c640db844604540348071032a0cd41a98fdb0b0205a400b85510b7e036c8238327079614e41c585e281b705c402480da866b04541118195002e01a409081272002013c1a4816f03d2109405f8033204a0e9403587470e8a47e43048335251a0e9c20f854b26190d2611181152002013c0ca801700d201c47ed803100d61d14304827d20ee16fc2bd8171208e0f2c32d9472844706541a486cb0652005c4a48223009e012c7b24223856a0ca400b8949057e08440938125069200a40b38101032a01c40348fe10afe181c1114349832a01c40348fe10652005c4a482bf02420ad4093804900c2084419b9475044607a405f83a5070200cc03587470e8a47e43048335251a0d2420f850d26ce065c80e43819f663ff482b90210ae64c7a1a4c033251a14342a5819720290cde2bf826884470cdc111904b0fd600cc97743378242049c7f690570062244403581d30e8e02fc8fc93c684470484093822303a602fc1d2833704fa1e5c3cd8807050e0ff403583e100663daa19bcfd31ffa00c47f193c484470f647e989111ff906560ca8017022a015c19b82230092007c010806900e215447a1802d00d61d14304834900be400413e90770b7e15ec1f14349857e0ad47b680ef027241dc397821726d9065600b811500ae0cdc1118049004201a40388551057e0ad44a4806127620844077898100d61d1c1a48f3b1e6e3cbc0ca8f3c86930aec15a827f02460d247fe8fad1eca0c7c1d68075116e2a4c9528b0086930f941a48fb307023d821f2d0211ed20e061d6885486930ad415d826b032a09fc7b583ad16010cde024802120d63d1c4a48061005a4014117cfbb1ede06548144223a50e0e9402b801f0042005c03480710aa20afc15a822f044615fc4a48061042203bc56b94750b7e181429c8349066d088e02b8049022a01c40348f43038e00b403587450e9218244038222845f4a1c1d280570092045400b807100d20e047a1802d00d61d143a48609100e088c2bd813900be40047db9083266608bc83f4223809241dc13e83fd2002017c3974115822a00b40178f3300d201c400b811503be00c401980030aa2088c0718fd9064e0f2c96680e70c6e49cc1ee87e91fa63fb40b485810b7e0f8e30185e306ba14e2111c06900e2005c08a80330242049c0f48353017e)))) (q (q (ReplayFast.packedGroup 6 0x50ac90e8824907b1b6c8e78114905346a43b884b3022a1b6c413c0890b924e4a40bc481281520368d4877105c612cc1ac81150db60ae49cd48078da60734162480585c6061c3248256900721fc44387f784ce18da3f9c62304b514de05a85368fd7188c24247e9824a08d48d947c189660b6c3e0812e8f3303643cc47e7830a096a3edd14b225a09ac8aa47c1a39e20e23d8c7b11a0104ce09980b528791efe32982588f630a3c65e47ab8572084a3d4c85f00be036a3d1c08902291e8615c82ab057e1d323cfc2b90556095a3ccc0d700511e4615c82ab04b11e3606c819f0435188611b86208a6714cc1f5478b9496293c29c4789846e18ec92a478187aa0e241e9476389b6287a33fc67f22811d6e11a80288eaf0b8c8d991c7046e14e23a9d1a5027d1a2634686888e9b471c9b882c48e930bcc1778c408e63017c0da472f846e0b12395c5230a3e1a6212ec1f304b91ca6021834c811f06cc04780c08dc3139418987068d97180429c46898d1214e2341c1cd073d196e17791be8c6f1d0418c460f8bfe0e7a305c2e9016a4712302c30b058917ee08984d7027917de0c081c28beb14e42e381ab050107ce15c81f28ba3189437045c78cf61a0c29c457184664dea2b4c179038515360e481ec8a6f130c09a452d8d8e494a038c6bb00e10fa61b583e88a330dac99745158ad64e9a288c371263502c62af80b0812f014404b450f861a377202cc0591141126e26e93b4890b0b9412c447f85c64fb201dc03b1205015602a92c0889f0c943d84411864a1042223c1650f3d08c60b28230884b058c398439d86460e721c6c2d707190d7626e835c866f0bec19b419785ce065a08ac2db0229017602e87a287fb12aca0a43eb807a4d521f2c55721890f8e02d882887bf011495443d9898a50fa1e4c063232d0eee02292de876f0c1c92f913f0e050e36258945a871712c418c91bd28b50e1e9168fdf03d50e1611982588703137443f91a5111204fc1bec20528550d7618086f086b346a49ea883886a70b9c32882588693067496d433789aa45b219ac4df061a1c0a058c345098602c2133c4dd234a222409e826f0de108be26784ee844f1344089844709ea11eca2242238996222a10fd25d0279080e15982a703d904b603a80350259077e27781c7a4a21bc20dec309224506ce27283130e0506c693284f083330c2c13f41978c8e1b920cac2b9055205e40f641718426085c03f93ce82730b8c91b825682570b8c0bc923727d9046e16791ca822b12cc09841118bc21ba2080c67d0fed03a696b90a281b70c4c99c40cf87760f2424e40a98ab24e5a04ec0310a8621ea04cc125024e0faa03bc5850c0501c636f80678a0a1c6a02cc36f06ea411a01bd143032d007e1358198802f19143734003802e0ca40018069024200dc00f836307060e1c1bf8f0d1e223c0c2a08059129200ac0208ef11df2033c78f855900e2019c42291370b323c6c2b485bf256e18547924067a3f248a493f8067074a074c05e40718006007c1b1801706fe3c0c1c38f11065201644a480371de2010477c80711e3644dc4229229027101c60018037002e0ca400f8059129202a4092806302d2503c034836306fe3c0c1c38f110a8200ac77880411df2033ca0d8f1e80b30dfc78183871e220d8c77d856d090a4be477688430c1220140fb819700b23bd200fc003006e01a415a82bb003e3c4477a80711df20d4c0f48efb013a3bfc13f826b013101c60018071006e039c0018069002e01c400f8f1102023c3477a803706520afc15a82bb1dda01dc04e8f1b042e0f8410287912226018c792828901d23bea03bcef500a601a47ef8f03007e153c19481d3014e4a144a487871df61824960827d0aee3c6c79281c710e5007e0018071006e01a47ef801f01da24e2038c01f000600dc0348fdf002e01c4788812b127101c601b83290aa215fc088894900e20f7a00fc003006e005c034801f1e22036c0888eed006e04ac7868329057e049415a812712923bec10881ff12da00a40e38f1b07c2365a00fc00300d200dc7ef8f03002e0ca42c880771292007c77d80e7090a3bb203bc541002205c442291370b323c6c2b492f308a23c9200fc003006e0ca403489490235005e0018069003e00dc0958003003e01dc03480371fbe228478185411e0e15ac00b8f0d274e21144219289022a05c691480411de23be409cd2771dfd0456001803700d20454024835507ba3bb402f80e7023701c40de8cd4822b04541ee86cb1dd90456092812713f627f40144077802e000c78840718242049c0f480b6803f0d8c00b800300d200dc7838f1100ee0e44786801f00860f2c77d92cd24e601c203bc56b000600dc1b183891e0601dc001810181da00da067d35504964e2a03bc54100d20f1c0908267017a00ac02081d31de23be403393870f1e48a4213922b108a3c7c2cd85590d3e3ca436f807680e3039c776401f9e223c1c2b5816906c601a40928121024e0e44786832700860f2c01480bf0092017c0e981e91dda3bc477c83dd0076171a00bc003003e0e341c7806900e2005c2df857b28e615ec03485bf00060e34781803706c604840938101019e07a402080e7016d040601b85510d7a16bc0dd81e928c501c6001801f071a3c0c783803706c601a41a98071019e11b410f40cf9dfe3be401f8f1f2782) (q (ReplayFast.packedGroup 6 0x34fc1c68bc29fbb1564329455b8ab60d12394c55b0e512fee5fd8c05051e2fe27edc11b15713f6616682cb059e2e627eac1131f9d3f4e908813c9f9f1344a22813c9f971a243834fc98d9e08cc9b14fc585c6010c12e4fc1950e2a3a7dec1870aa604e27ddc55d04b52b6602f896495872b6410e8ac29f6f17ec57e475ba38e1d6c1624fb38a52147c3294a87950e08745444fad89a20bcc7d5c4f1242204fa49dc02d12753e963ac813e9f43302c1478c1a9d17129425184a11d153e7626882f3288d1efe12c861515821efa7ccc7cb08f1110e2658442907f22248d281c9061220fa7c5c5a31f1510fe6ee843f0bf53be625e8ef89eb312f493486e68cbb0b6c3b891a9022a19740448f589a9718b46a54f958c461b9a7c8c1a905093e3e96381348d8315442ac86c09f1706940e04f87860e0c6a39ec0330e793bd60ce92ab0379004e0098ef481bb004c00880dc9f0b08fc1624f818bba190c3724f7f89c250ca7bec17f03753de630e823e9eeb08b413cc2f904f13dce32582589dbb044c76e4ed386123b4a7b7c2e106063cba7b6c22d1a953dae17080169ed3168c0d081c08a6f0ba429b4f65859e1b6a13ac3ab1ce907e60fc82748c37162430d411185d604427b1ce2b0bf63aea3e8c22d05de37643e8827682f705ec7a84f6185d618e43734f5b85d60b121e9c4bb07aa3d6c1e94f5f8aba178a6a5c2d31a963772042c0850745260618986cf0246471c4c091fa81bf008c00e80de9eb70cf420449818bae26027acc5c903dd3d5622d8eba9ea302cc0f54f11860e1c4418d4ed19b4a1f3a732c61f083208fa702c2eb0bc235248e14c0198022df46e7c30505be3b426e1ce051b9e37c46e14e059c0a37c47884e059cca0a347024f4d84760a027a4c19d061224e27a3c19d0612475a42dc2f510b53d0e79986f2847b1b4411e82c49e8305ec0dd4f3d8046005405c4f3ba34a222441f4f3985923c7a322c64523853cde6ee91cf07f93cce16d8f32908f211c2e94f33911a224c31bcd750c6d005e25e80169e5f1c5c18d4d4b820e352a794c23905053c7e17a8f1b85220c6278bc7cd11124fe26f8c28b051e37c2788c2911c59086e8d28889104a50ac061821a9e1b3c0c0804f0786c61022781c4c11e05086e2f7821a9e07176c32186e2923f0c3448f4eff89821ba437385d50bb64dda127c1070c5a093a77dc57f0a713be632286e2926f1c2449b4ef58022037a778c30b24e13bb60ce91c89dd316ac0e04ee786120674773878311220d74a15865f0bde50d2773c82501863b9677081bc8f57384c1a486f50f553b8615c83489aeb0b6c6ba4edf84720d2276ec2fb0cde4b4c19b4edb8352084276cd1d1031d3b5611c82c49da746944448857057220fa768c1c91b4a22343be883e9bbb0b4c2568107025d376617783189b4b0b6c25987712352369241fc301107d17ee17c85fa9b4b04548e686da9afb12cc9bc94069af71dc40974d77808a4e026bac771235246c4124883884f3044c26b8279280604f26a9c5530ca9354604483d09a9f0c1418d4d4ba3c6093a36ec4b305b61b7408a4d4983e207b4020939c9a8f191c67a4d4580820952555caab0f991b2e2ff86ca9a3f161c3014d138cca45ea67ac2e704b132f6119834899330bec133876e992b1374180813c99270b9c32884bd0dd532461808266904b0c044124c8d89760f54625c4930869310642b87cc9843155c2a9825a981f17bc061821497ef14bc29386989793162c34c485b90b61bca0b5c16b02d2084a5c6c2170426017c9634b8b8aba17925bbc5ef0ddd17d611986490c7617d214bc6d3052d09c617d84dd06ba09c409e472f8da21cba5bac04104b52cce10b82110b0e06d203cc2e70c8e01e2592c6470e120f622dbc6150b6e194a450c2e511412c7e12c8ac124f2194a493c30b124d284e5098a1500512b6e8d491ca90af222442b4ad7861a509a560c2550ac20962302c2330c092aae444835c95471a041414aa1a35e20e2525c4bb0799287e34793be940f162c34a49fb8466143a36ec7790db927de0bc825a932f13948dc49558af625524c6d1bd0631262e333840d043f135c10f484790a6211a4c1c2b904a207b24c0c6cd036603042728583114525f617181e9026925e643381ec92ef05e4433817905c6065412a493585c6061449a49758a5614c430149738e1a0c6a4b7c2e30c9e1774372496d85b646c233cc4170cf218ec310496b85c614da42cc30109ba2164a15496986ce43da49cc301127120a616d882892cb08cc13f483d85b612cc41e46dd910e1b724aac57d0e0d25262be8694883b107424e494789ae0c0419b811310b124fe17f93f8901b0b6c4064939839208448eb80c30bde20948d1942a916f0c4445b49378d0206ca49ac0af03d5249e3428282897f12fc09a43af895e0ebc36d4903846620148da86d112051ea627283130f51248616786d8923f1a3c383491d8af6070a481c233236a0c2436985f491df192c12d41f385c607cc12a48bb82f207ba45bc6010bfe1d5a454c649114f060412d48a587da287a105c30902460664162820b01b5228e8dc925a914305fc12a489d86221804109887b8b161b82433c6df04b5218e0ce819889b313649c4485f833a0a0242dc637112521668d1813c90af44bc1ae4855846a4fea0b6c16d0eb5200e17a8802907f) (ReplayFast.packedGroup 6 0x1d1449d92891f7e0f8c87390b29277406c85b47558da61b3c68f4355874a17aa022c5ab0ad60dbc3aa90df0b1601141aa93570b3a1a9489390d886ab0dbc9f240458b561d5486f858b0da61b442b18327256e01141b7856b00a240dc81f91130b3a210c944835507b640ac9eb8d271e7e24ec8194faf80664bda3aacfaf06de01443aa4faf86de15ac02891411f5e4ca28a0c7ef0e9e01b40178f8c9f5f3ebc82e85ab06de3ed421b86d10d9e0f8c83086b122813ebe1b7856b1f5e408c7fdd3e526ad3ebe1b780511f5e3fea8a1c6d10d9e45027fdc53f0ad64b849ab869f1ff545062c58692a27f16242288692a27715041ba81b6a26b0e942ae913383d217aa7b8d30304fa3dc2849cdff07753dc6849906d279a3dc26ffc04505820abc6ff47e58a7a14fc85f9097108241f22ccc5990fca2192884c6d305820adc3678585279a08443064dffa7ae349c0f84793a1be161485581d30f25372633190e29b7f36fc6ff8dc9051a38fa0bbd10902ed3bee36986d106523bea897c6d309320b0c247848720c24124194861aa24f158c36886cd0866194c35d90e2a2471a9497f8438a23715fc0e051138d9a1a7c350903b08663eca7fdd01b20893f3636686cf0d3e019a7d7c84b050e21326c4d04108610d6e0088f9706b61f0a6c3d0071ffe400c420900e90d7013c4354d818da61b3c03b484d86ea213200fc04f06521b4c36886cf02ce437c29c853b0ac236046c3869d1f9a4364353801e9b0f1b443678d869b031b443678d811b0f1a748594d818da21b3c1ba90610d3b114434e4a0186de0dd482449c78a7a165a2d5c2bd056e09fc2478495038244642d585a30af615fc22989c72036438a4e3c2b7057a09fc4e38a0105820adc10986cf200641e41368d8094030b0415b82131b0e3ebc1378a009b0f1b3c1368ffb1f8e36061008d871b02198c6c44ffb84da28062208e28938f0b0415b8213057a09fc7fd8fb1204e40dc1398441222520ce84387e1a0d20da479645ab82ce0af415b827f0382155c88c86d30da2123c24a90df0a720ca422988330d7a1afc2d58a012236449c84389c706d23ed4811905d08821f824e3cf011dee09b422089c69067123c24a832908a60af415b827f1066280488d9123224f3c9c840836920c1448e36789d904da09cc7d8511b9dfa400c1b48ffe90670ca415e82b704fe0d8c419901b203e123c24a832908a61b3c871826d13b327644e3866313a1406e3668a0b8d9e142438d48339ff63ec48138833207d280624784950652114c15e82b704fe1b3c4de8a01141619bc81f901b04d63f3288cc6d10d9e15f435b8694a22708046c0510da08a1a9487151059ad236d410e8e68a1db1b4c36785850c1943a636986d102ce437c29c90510ac20fac85750e78d6a42da86fc6d30da2059c19385630a71436e0fb860ca1af1b4c36790d7204644dc03b9036a1af0ca436984990da20b0c247848702ce435c30d85390aca161486d905920c21a9492450db8a8244dc2cd86a521a5435e2ae856121a215b493a9016a1a321b49ab90bea19341c482883691e29431e2a0853f20b943165a685cf1651430e1b283ab0a8e0d54000928c8a670924299459f8976167c21a40378ada00da860c22f24ca3762852c2f5094a429285ec4a1045d22de36788b69f970c247e5471585ce12dc38a50b98f96222a469c28f1bb11e5e0ed88d28eab00cc2b593e080ab015420787550f2d2196027806a82ef15e4432403f807e05da856cb2107f62ca20e3c4cf038d42a625984eb23de20e2852c2cf045e077c416883723521d0449086a306313c3632390309df31c2477c81b30baa3c3284ccf990fa53dae38b8f6a8e030c44380509588f2499478f5091894e29f21cfc5d5073d42362ed864d0dd5422618093f8a0f70b2478d5077899613ba839c2d3025d41be17f81de8f1b0c3c3c65019859a40627c0c2eb1f01183e35692d889b3074430742bf85fe13620b8c2bf0006172415681f082d705ac0b845a78b46169a113c667044d2636166898c847b049411e438185e20e02816c4cf205a13ba835c2d90db1417e16b8130a0af507c5c4501985ae4062829cd43289634924c6c98d0261413e47088eb0c5223a263ec4cf09a2132c63e504786fe11da820c43304b140f626784d1153d40e68e7941e9fa71dc408a808905c607c415c835895bf0d6408a82b9234121de179887695132b7c5444fc59fa613c2394c58d0a710f2e1e58728868f3f141a3503585ae04ba818c2e70dd5071e0e384f0a05b4ff44155029899e505a00ac023002a02ea812c2372595408626286eaa03b0bd4296501985b6350225fc2e5097d190611b86408c0b048c302438b85ae0e2a80ac1e904b54046044900d859a04c26cdc4a30942366a7f3c4191fcd40263b58116964f128c2508b26a00b076c0ec910c868b48b41a2855f04b540062a9855704ad2b0e5618b109ffb12942508e5a9ff32b3c573821d16392f3625384a309422f327e2c0451f89260e17189829fe7128c2508a0e9fdf0b9ca2686ea83bf133c0ef4b1f883a2c7a3a1c4c10799107611a82bd046e1072112c167044904ee268874302753fb60bf80469fd708cc186827e9fcf08d407d4adf95a617ec56f4bd3894a129c2518bd28c8319049654b2d894a128c5964fe1901e10a25efc4a5094e12845ef4e4b9c96))) (q (ReplayFast.packedGroup 6 0x14e20b0c363040e0824916816106ae09cc3f0435b8da61b342f1435786ae0db41b4904c86af3c3c1b28f0482c30d8c104922d02c2081c785904906e641b4199d08704e714141394209840e05841b1820908620a24283883304e71b3436782728513000424c8487079e0f0c1e642738d7e1c6a104c20706c600042da82070002121c24a82091aee4c92104c2af057a3dca103c20702c20d8c00082af057a43246c48d76840f05841b18001033635dc218819b055e0af4820419b94023c2c1b38f0482c3066c0b08355040e41441aa81670ac6143480580010f260f7a103c16106c60ddc103820904e6437c14486a522250a26247832902ce121c36984990586158c30d800107be37fc84d42738d3e1b443678273227e4182139c6a520450826194834f00021b4c24c82c3091e121c0b3820907be158c6bb90df245a10c40e9850d0c3609042b28585074a107c139828921a610cc86786110c6a218430493011f8d0a2686f85650b2e013c91683a500020f7c0e98845108621443049295069e3dc4247832902ce121c36984990586158c30d884100e64c047e142739b0e404c2dd8847138d0826000820920ba09cc7ff91f700c60f2413092e3086e114482c90610ace165c308867284e715b40278597108618243b3826100b63ed4139906084130ca41a780010da61264161848f056e121c15e81670ac2143430d912f0502408c7ff826d19821aec834420782c20d3c1b186cf0a7a081c8268071a18e41540389068840f10c421987e4833705841aa836300023c547828d770862066c29f85931e46192c683419b82ce05847828563091e0ca424386d309320b0c30d8f2706aa3c541b18431083e437c2b280011aee09042198f230d42184431a92c9108a165a0b0c20906ea059c0b0850d1dfa1b4436983290a721614247848709320b0c30d8f2700020adc15e8ef7051209cc78e8efd05820adc109833282c308241ba83630ac2157428f8541063e0adc15e92e5272a01240318ef71dfa3c647918eef0ada442478e85bb040e0584793827f00b505860b0861104e614743ce819a84130d541048f1486ab059c2ab8efa86670804650420986c640bc00086d1056e1b3436782bd1f7e0114805827f04d6331402d90b30aee0d6c104869f0d46198c8578cbb0ac2116c32942098d9a00046618cc10f7611bc1208cb9273a18c4857405b8da21b3c2c4869c808b47dc68b83c8800316ac0228363260e011400085ab03723c2c838837706ea41b41c49048808b08242d581b90002016c83880450eaa1ffc83c42759f7201be026884c80b7059c2d5850d0ac2082402d8045037209d403785ab03720114104858d065200cc7df804d00d61d1c8fc90e91f2d01be031806f1f6201347d79137249a40da037c35500de0a1c4259137249a433a13ad08b20560d5484b42098412011400085ab0372059c824902320a214342b083568413016c00085ab02ce158c286838920d9016e02280010b5606e40b383330ac21434813907100b6412486f858b21021a94104405b82ce16ac19985610a1a000413a9075037241c402286d30d9a016c1d283ad0bd607a47a2405b8a8200cc02d42758b5606e400081670666158428683f30932121c2e483e9079a0e4413a904887d301142d5800102ce0ccc2b0850d037241c486f856528cd0cce02285ab0372059c19983e90c1a163428690df0a764f9c8288fbf00660eac0268d228a6742bc82890b31f2e1844299460d87d217241998045000216ac0dc90270c1a41c228ac03326d10fa61998045000216ac0b383e90a2a158c28690271ff641f228ac3e90666011428a855d206618369f290d08a2b0fa41998045000216ac36986cd02ce1434813907d20924d5c0198511108a3d148fc927f074a44cc83a450d8da61b44194872887d300042d581b90da61b440b39071214e0ca42c6850c8667011400085ab03721b4c36881670aca437c19983e920e2429c194850d8aba14e21f4c5ab037201142b290df02ce0ccc1f986d30da20fa42ae853906520e4450243e9a0660d5485f43338666408c8288357a0ba0d5635382088667143401983ab00b725349464045800216ac0dc86d30da2059c78a8f011e160ca42c6806321be14e429d855d0ac2060479186a70b3a21148fc8f191e0a126424386cd27563c3c1e683ab1bc23a5c3188332800324ec2d581b9008a3c542b58f010d9e1fbc78280011e1e016c3f6884b10da4d5c78c8f2300e23cb202dc0451dee24ec2d581b9008a3c542b5805b07c60d5c793843722861ad479640018b5606e40228f150a8224ec2b585150a2221144218eeb23f24a241f48f1d06aa430c000855d1e310d562c386d30d9e0f74306820f1ddd00062b586d30d9a4c1486180011e320d543bd43e98b5606e40228f150a8214544219289108a47e42b585111dd624ec36986cd07b60fa486180011e3244d43bd435583d20d523f7c93b0b5606e40228f151e02437c2c58f270d4a1674421928907c63bda1c4c2af057a0e243f7493b8b5606e40228f15069e0abc15e836306ce4a6c7828f0f0fdf24ec2184045869e16ac0dc82af057a01143f7836306da4324218908b127710cc12c90928fdf16ac0dc804500a224ec3f7874f00da00bc7cb493b808a16ac0dc893b21be162c85983e31f7d24ee2d581b9008a0144828803300da) (q (ReplayFast.packedGroup 6 0x41d41e18f45075a332a039c02d2092019c00f83f307220a240b080010756332a033c039005a4124019801f02c200042ab804520ea151c1d5928d0fba214c03381d3252a41e444086bf210d019e0169049003e011483a83ab007200cc0b08547251a1f64304855700021b4c3688167271e006429c857d0b0242048018439204d00e600f83f3051200e41b08f18808b007c1f9828906c100e600f8f0507560fcc144800119c1007e016801f00723c541aa8f0a8073007c033802d007241c4016833280730d5400f8d8120a200cc033816102ee42ac8058573040221f200fc073003e00b478586d30d9e01dc78e401f80ce007c0168357210d00de0278036803f01cc03380390a7a0e0c04b83830b22058400082b7057a40dc0db804504fe3f1c8098cb504de007a0dbc58d0b12404c43590d282ef163403193aa80e700043678d0b00020584033807307060b0415b8ccd0bde17e49838213194901ce0168161209244dc425828704ea3c2a01cc02d00e6412483a8f0b00020f0c7a2803902ee41c40b086d30d9e06dc89b907906c2347c1d290030ef6081e1498864836f05849f241778aba058436986d102ce0d6c785817720061604925853907fe23220bbc6d30d9e013c43287450c1209f45b79078812f4c1c884407382c200041c18cd480cf00b48368355211601cc84b8067209a05842ce884523f20fac7c94073805a41b41aa908b0652413436984990da20b0c247848702ce1584286861b0a72159484d90070a8240ac8918f0e80cf1a9c815402d80ce0004016816119aa0d3c1c8406780ce00b40b080010da61b440b38557012e01cc830857d125e14e204bd04d0da61b4449185390af641641ed8ccc80e7155c00086d30da2059c039800102c2019c2ab86cf0d3e342c43786650cc605dc7ff4073925e081c6834067805a0a240008073036e025c2ab80730a8e019c01e802d02c200041148389083e0ce43f1874f1fca3c3a1c4c6d10d9a1af43294229890e125421a9097084e33ca04bc07300ce00f4016828902c200042438495012e158421a82290ad60e241f1909687134da48ef83888453422c85783ab084e337204bc073005a0a240008097036e422a04bc073005a0a240008097036f0eac67040978ad6019c01681610da21b34984841f084e025a039c02d05121b4c36680731ebe423a04bd0970ca61aec851407380ce00b4144807307920fa404b82290a96109c1b081b7214d025e00083ad19ba109c04b90ae87d315ac288806700e60f242b5816104520f8e213930887931b4436685610ca61a7c35d86bd216e1464865800107863d72039c067005a0a240b08001090e125421a83c907c601cc1f48ccb08d6338a1f4c00102c20f8c039846907ee0fa2234c4d319ae11a466944d388d6119c68043e999da11ac66643e388ae11546658cd307ee3332039c16100021b3c03983e307d233442338cf907ee33a21f4c6cf0cc6336c2338d0507ee33c21f1cce70cc6337a039c5610da61b342f186cf214e4d2c03943c9883e15ac98443898ad64be2114c001217e0f0c7ab41b782c2000411483c31e3201440198fe3036d0d8636986cd1ebd08a62ab86d30d9a178c7a74097a076000449286d30da20adc15e81670aae14e42c0857d0502405c86c826d196d019e033802d1f260d8414481610002121c24a841f086a08a404b8f9686c300041d583ad1f360f0c79a42298d7a1b3c6658ce319ce115c66f934b0cc63e9a04bc56b012e144479a40978a82058400083c31f360eac9a9886c80cf00b41448f9300ce1b4436680970ca61aec7d44097805a3e4c1a7816100021b4c36882af0d9a0af40b38fa304b20f240c78019008214e477983911e6a08a42bd8f9e80cf000415784870d9a0af424a855d0ac22b047cd8fa3086a0eac66e8ce50c6232aa02ac5f112561744679402d805a019c02a816106ae3cb4822853f0ad64d5c4228843109647e49449069050e1b0c0378ed7012d01c636686cf0e3500b60168067205e41443118001055e121c15e849504b210d47cb8249084e32b2033c067005a0e2485740678d9e019c2a0853d00e1019e02a81610d86019c4228843109647e4944828706c23b8c82e8f23012f15ac01981b700de4ca404b928d081a134c1c984a910310d8602a816107c63e34782805106c10f8e2b081610da21b341f18653083e0ce489d803d1de50f8e35d86b121c5019e2b581610da21b341f185610b361a7c0338653083e41a47d4803d06721f8c3a78f2d00a221321f1c1610b361a7c03390dc879333646678631195109ce805865f056e0af4817828104da32fa02ac05500020f241398d0687931a7c02a83570aea058483485410b2a210c94483e31fa10d5e0338161000211d466a40558cbe00b40b090b700ce0d5c34f8054871342dc1abc6bb00cd09ce32f8fcd2219082615e825880cf1b34367806680ab14cc817402d871e00b40b08b20805b03ac07680010aae4cec15b82c1042e05840168f531e6208141f68d96805b00042ab933b056e0b0410b820902c21264157848f090e125401681f1271e00444a782731ef6416441d90ba805b00b4000855726760adc160821702c21b4c24c848f090e1b3424a835b0b622e2c92583a50aca074c139901300aa3dea139d13d1ece08046524209800208241c785b484131afc79642078b42) (ReplayFast.packedGroup 6 0xce44ce817903c2252a19cc62b06710d56193809b06aa45a4194915f02c20d8c295852521e20dbc651916486ab0584194832706ae0d548b0837721dd0d56194832706ae0d548b1435782c20c9c1b690f502c20dac1b6832721e60d560b083630a56149465142298136058411483630a561494194832706aa43c488090f706ce0d5a1aac3630a561494194836106ca0dc487d835521f10d861b1852b0a4a0ca419390f521de0dac1aa90f28453026c0b083630a5614941948327125208a4416847906e60db41bb916306aa4582114c3270ee246a411481150f4e02242e483d112490d6e3e987cb09dd08a60b083630a561494194832704520cec8b4915f06de0d5e87e83558d7e16ca144c23305c6504204dc09b05110d3e81c838c8137026c7838160813705841b1809b08050ce62378a1881370d3c41691a90f4e172404d80ed0ee20ce441c896d106e1d0416d832b064e0f5425d895306aa3f4c4d143558492051c0ab88ff28e2278219cc8390c461b542988525064e074c2f2838d06710d3e1f9847886730d5450b420782c605943d6409b94420fcc0b0828908f220b43b8896d235220e421180ff10563cdc1b184b3023a1b1426687c707260e6c103840907e611e441691a90f4e17243b8811512da00d4259814702ae0784044831d01361d441a7939311ee226419c8994869f0c744788895128a0ce639380cb1f39081e4c283f302c20a2423c882b234a0d8c9358409028e24220b0c1610512081c149c5070a1213dc27f909f214646e20b0c207140a12cc1a7833905260584193882d0ee246a4100811510721e9c04486230b920d566468a2c8673058419c882d06771dc48d4811507621e9a19cc207140a12cc1a74293840e11e40b08a05105a08041ab416182c2078e23a8a0482c3081c0b0828903c604543b8882d08f1078e04481e3040e05841448a050daa14941958535064e0ce419d8355141a49bc329829314350d5610381610512078c044833906760c9c50282db09661334278882d23521e9c8e5835a867712cc1938a1914460f4426685c909e247bc3d3433994ae081c0b0828908f20254259882d23521f5c8d487a70b92255c7e989aa83c7081c0b08289140a12cc36a81e306760d54044833907fe1c9450b809512ae288416f84cd238a13c44c2882b234a49ac0a6890886ab081c0b08289140a12cc08a8771105a0d3e27884cb099a118c50e4339840e058414481e3067612cc04488cb067222e445e84cd09e220b41a7882312ad0d3e8d484b30fae3f4c457433986560f4c45e8339117d0cee10384b30daa14c429285c90f4e178c38d8885078a1b3c3e584f10992134426691b9024623f219cc629099a42a2143cf991109078e193832922c6281436a85310a4a0a1c1ff80ed01d6178c88590f5222a45bc0f1838f22d50a1e193820702c20a24502838f08f245ac41691a91072232c353914e82c30a1c285850102c10a1e1939169209a412c14342938c52459a103ca05040e11c416d829308ea0cec1f9817714a22b6c19c433b84520a4c19c846d08e228aa19cc29308c61b542928535083e194c19c847114a10ce643a882d064e18a48b8905d20b6142419d429389660a4c114882d08c609d2149c4b3052620b443a835504ea118419c429387e60c9c3b891a9022a1e9c04485c907a20d5c16d91cb08ea2862103ca05040e0fcc1a7829302ee12cc1aa882d23521e9c1938771022a02241adc5c907a20d5e2368a0e86ab13bc13a84cd08ae286a149c3f308ce0a4c50741779456285425d8176869f081c5028201105a21d423a833988e2107c25986d50a4a14d4329833914a213bc2668a22867311c41f982db064e472c442873f022a022419c8177250e121c231833b8c523cdc1f984b30652008400c832704ea26a451c83910b221aa432f86630cce096c52989c9270a0c3491c427584ea13ba19cc027004200640128a130446118c508433385ea0c62149c4b502ed0a26298852b0a4a14d43c5428789f6140c8dc4275899a132c50e422985b61dc48d483af0229082651083f7142d081e1d683ab107908063b891a912da109c41c41b78d9e137c8dc417786560c9ca2783cf0b92022441e4161864e419483484f92371025e213833a80ef15243cb40738b7e170c10b406d8a3e149c2f3406b809a00c40364067884e0fac124920280ab01347fa404b8ca20e12022c6a713cd00e61fd83f91d0900de26f8408805b0af49ea401f85b646fc3d34001806e11d400f8037005a00046bb849905860abc24784870d9a00e419e8b1e8073007c4798037855e007c2188433000208246bb402d803e118c22d8430803f00b400f80630b1a4f6c983401f808a00b41aa8039003e0584025853d00aa3ffc027803710f207dc876905880ab007c0228161007200b41aa804b0a2a47e442290d68097414480580330a8e0eac103928c808b00b41aa803902c2011482a90a700661504025900f0ada1662025c04502ce1b44369802d0652015485d85850a72158485f803920aa00cc0b08001242e3ddc025806b0e8e47e41f58f9a80ab011482a802d06aa429c2a0831f02c2000436686cf02ce159c033900f0a1a158485f92f919aa342c6848845241233ac22b805480cf011482a802d06aa429c2a0803902c21b22016c01f07e60a24016816100024124033839100e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ca05bc5250a6a194c295869311da238c474904f0cc6465202cc059216902ae45580cd113501a62ba89d914c619bc5204055a8561bcc26a8900806f00dc50683fb13f900de1fb83f913f1009e87a836721f5001e195832712ea001c1f98019149e00dc02a84c10e8611841e785e1119202240558499004e239a02ac3c3006e001c1f988c9004a239a01bc019149e08240034027894e13bc416877102620b5c4ab402586560c9c218402181ce015a00cc1591191001e0038055004e25d400c832b064e00940108355006e01a405b80bf08024d6a01bc4b7036e0ab48fd402180aa009c527802112ae0d9400c832b064e009407884c107aa0c5c1e64021949e25d41ed800700aa009c3678525065614d419394210042130c1ea83cd08e202ac37e8037071e11b43298a5703230644132918d0d46455a132c6a10d4e45720c8d15b232a1a948c54021a84208a42339180800f015427f802712ea1bec37a86f9000e13f4527854707b61c9425e84c1149e0f6c23c882d106e1dc43a0802101e223444ad8953059a4664469810712864efc25a40f188f220b43b888e7071a285a010c8db128a0e344ed40078d9e008400c80252372048407880bf000d03c6090802100320cac193802507aa0f3419d80b680ab009c4ba86cf0b9213b402a86f9000646e202ac975004e14c429285e509da01541ed851909be293a02ac975004e13b429885250bca179c367832900aa11c417684e10dfa04d41e39177225a461c2208a3c80ab009c29885250bca17244ba8055149e000c0db405592ea009c27684610a6214942f285c909fe1b3c295832900320c9c274815d000646e427086fd04ca16b423b881f032203c4895916321ea44748b5836f005e01548b940f1865214f48bc915321f644e488f837501e114f6502836906cf0d9c881426586520c9c1b18265230e44848b49177225a440401e805489ff055c46444ed8a62149429e85e687e30c1c2a040698d9e137c27f85310a4a1794195832723720f5411480688787026c52d4027804e054401383c312ea0d540a78537080d0f0e4ba802706aa151c1e184e10dfa461c1949177147a110489643c38a6214ac4ba80270c0e14fc17481210d9e149419683ad0bc604cc8e24293811203ba0dbc4b7036d009e46489750526293c47385ef0a6214ac3038a21004e133418884a7013613b452d882b105a0f0c3fe8771142e0e4c1f880c301de022409882cd0a8227ba013c1c90622239c367852b0a4a009c01080190a6a15dc04d80eb01da296c10882eb058a07ac9c181bd237608fa2bbc021067515d64ec86650cce291a2b9c00103d915b6a2194408acf0b9ca0e419b833643221b2c36514b5158e16b81e10261158626784d1121d152600082c1055e07b22a3ca4f07b61be41d687248a830b844b9453f86560c9c26180b5079d14f626085e48863130c218435786560c9c1f983568a7720046ee4467829e101a1edc8c9029e0f6c464814708ea11bc23284668a6723ac6ee89b088cf119c51e8a2d140a24244738a1709960fec276882b105a46943b885fb1bba14cc4e645198e121b3c8dc82b5055a1c0c35886e687b723240a7814708ea0f6c502846987f228821edc46f0a2a119424c84ed105a1dc42348a2911c637744d3809b07b6290a234c46f0a2a1264276882b234a2054416877108d217ec28c88e709da20b43b8846f145a3774299c3d31355146623788d9138637744c8809b07b62752234c49908ea11bc19488fd11fe23ec4678351081a11a46ee8445088623dc1e988f904de454a28ac4a709422382234c70908d1144606086b50dc1142e1b790f08a0f1afc35b81b28a0b1c2408845038ff620c2280c23308fe24ca27dd265063113e62708329065a22d227bc3f709e1134e194832d1486275427088b488c3048c23044b99446242c9358986896b26744a0838d11ad126626684d111f911c609084c3237111a604d890c88cf129c25188dc88c31b3c4cb442d9bba204c216443181560f3a213d1af28e10f1617a83c487d70bb409a43e989c2114a1f1c2dd07090f6e260807887a708cc1868aa287930c9c1968651097a10d21e2c2c91e2e3c7a13cc22d051a199c13c43c386560c9c2f080ad23cd0eb63668121098a46e21d5d1bd025d0e6e119830304fd0e26519809b11c10dde17a81de86e728c43678a370a5614d451486931b910db616e8f8686d720b48d483fc86cb026c4734361829e239a1abc3cd04110d5609084b9036d08a61148a5a867703b402b4229942e173c4ab4177860a4a62068c85d0eba03420b9c4e10939058626882f91f89026e0b0809b02e60ca4195832d0526142427b84ff06ca420c843849c82e70c9c28484f709fe41a483291b8813705841b1852b0a4a0ca41aa809b06e60d941b890fb194643e204dc3550452026c0b9809b02c20d8c2928329064e05dc19c90fd06760da488086bf250243fc46180e7114a439219dc089022a1de444387a70b9220e4311822901360b6c2598129065200641958327004a45dc35f8a5123961f5c51589a9149604ac05f433986ea25a20bbc09b02ee1df4461814702ae24144f482f301de030c3b1813e840305e417191bb057209520bbc201067605da0b9c32708f220b43b891a904020cec4b6811510721e9c01a80890a9617241e88097141e1f8c39b817301c6) (ReplayFast.packedGroup 6 0x32ec70781a70fc20dbc1df8555216d09d603190871e5a00047fb86d10d9e162c34a86b70d3e027485b40498092438c13a805b80b6421a13ad01f208a15e413a879b053109d680f85790092438c82280011fee3cb4018922b04ea43749e087870c120a669cf8fd084eb1b3436786b10b6e4c5c122841f20d244ec85b4049a08a00047fb8f2d0062407c02492eb074d099600086d1055e1b3415e826484cf00047fb86d10d9a090412390dd0d7a354a132c2551aa5091636886cf1291082612a92dc83ff00047fb82451f5101fe00381f103da01fc90f40f1800e0c240e48233236a1fa409381711a8a00a456c8eda816f0ae415582548157001c2ae939680af001c04c805680ab00e473a402587f60fdc73d4019850a1bd435a8722800f13f448488c90032293c1ea802500aa0d8425382cd1f3a234c0618007130a2734772892e800f006452784a7000e09d441591a524d6288202ac019149e13443e987cb09de129c1b040258032293c01283db14ad001e00c8a4f004a0f6c52b805507aa0a3c0034055804a13e44e64007804a138422d80550a620cb432f8019149e134427788370e8220ac3db83d505e613e421b831905320b34167800704ee23641d684d2800f0064527802509c2116c02a8531000e0f547ce80c30a560f6c29284630b5a064c0ff82150382245204dc2990631015601286cf0032293c7f984710a29009601282650032293c0a78055094222fa02ac025041203c432f814f14be015433280b70032293c1ea8f9d117a13f40559399116501560128055029e232a012c20901e2099432f80b700aa0f5452f82f50032293c27e85610a2a13bc4158837234a1d0401284b911d24e641f4826713a10096104865f016e0f5400c8a4f14be03c413285151f3a0bd427e856109de20dc3a088310fe220b43b8882b111240b408f809b0d8e1994012939911b226f41ab89bf23320fa41fc83e707da1a943e3842106f1009601280b707aa00645278a5f04ca14547ce82f51f9e13f42b084ef105a1dc4415888900a640b421b831d062e0b348cc813101e600d403a82050232225c996426588b60092104c02507aa297c17a8019149e077c464845b04c903c6012845b0cbe0824078805514be006452783d513a228c44d684a1055b0b2414590c081e3197c104809b14be19944de80f11321082605b80250136297c22d8209055a0c9c19489fd01e2267a194c2bf234649aa193c2ad013625c40788960855b01541ea8a5f05ea00645278a311446261c25084608413009422d80b700aa297c00c8a4f09fa15841048a310942078c2774209804a116c05b809b07aa297c17a8019149e08244ff89fd13361284164902d1f3a0f8484a4209804a116c05b83d50032293c00380f1133e268c1fc84a11f5a030c776891a81e3006452783d514be0b241489095006e0fe446f814f117902de012809b00aa0f5452f82f50032293c27e890b11f6116c47f84a1217a077c415865f016e222447e83f9057e23d49cc88f700d30b2484a40258136015452f8019149e13f41ea8025121624041e290a511ee24341e48476804b026c1ea8a5f05ea006452784fd0ac201a4a0b849b111e22448f587cb01e2077c1118479119211ec22183dd004a237a078ca5f0032293c1ea82f503be03c4460406980d228f2078c019149e129c2a0406980aa006452783d514be198c46580691f3a129c0a788e880d3015452f866300d20064527809b141203c41fc80cd08f2261c0f1ced3105503c602a8a5f1446198c50e409b813603c400c8a4f094213fc02a872309fa11b4231851506e6139c23840f18032293c2368ff2816f015452f84fd1216199447c409b8032293c27e856101360fcc278882b1112118c51e83d50032293c52f805509fa15842438a56813701541ea8a5f05ea006452784fd08da118c11781df1056222404d80b71f3a242c3318900816f13fc00c80550e46293c1ea8a5f09fa158451e8209090e0ca4511409b94be0f5400c8a4f045e20b43b8882b1112015419384ff0e4613f42b0809b016e03c42738a3d08e2126205bc0550a7e044405b409b89fe006402a872307aa149429a8129059a026c0988089055a04441c485330ca6140202ac05503c5099600c8a4f029e145202ac8c908ca0f5452f82f50032293c27e85610a62099423c882b234a222409f80550a7a151c4e6883f040a26122a3c3d514be0bd400c8a4f111240a43378267006e15060a788e28a7b0f5400c8a4f14be1194132847910562224814853d0cde28f2132c01904c914f652f83d50032293c23c882b111240a432f8957139a08741428985033a24ba298c4fd12111466118876c89fb051c46444ed8e8212d616688d28933121c474432787aa0bd419344878cc6505a234c23310ad119e391881e806f129c117926507d100961f98025006d0ca6003832922ee0fb48c144618bf240b2218c6851c2510067ce820520590fa6166833287ab13fc4f7432d86520cb41f443cd8e2e04421e3c303277d0f0e18291d686cf1c3492f4365894a41aa1abca37229a270a1aad20b0fad0cee79d91f0865718ac854432780d2077a18bc8df11da0afc46a42ad86560c9c1e784ed07a109962348a4e84530da48bb40f1890e1b3429885250bca513c07841b78e721b6a078c5310d9a14942f5848706ae08a484740bf8582)) (q (ReplayFast.packedGroup 6 0x1c8c8fd416785163dd20aac1d90ec905361458f6c817f0c240e4821702420ba4162823904760ecc05180af005102e659083f9166902a60ce923881334314564406382ae07dc18a81d3017205c405483050fd2072416e82bb1a8a05ac18d825904aa05e41eb809900c6059c078860f02aa07a405f871119f632fc3338ab6817f183c09084910576125c09182dd017e05346038cc519fa17ec333877d1a1e0d6438b8d1083d3124424b8452829b183c091814d17f2199435d8c0482ab000c79290b120fe0dbc2b5886d255a08820a6c491092e114c5588761154902fe5c18b5716e6251c2298b7a817302a418287e9039246cc05f80b9233e260c0c3804102d6091c0a680ad016a470c0a48a9914fa2d3c6e78b4c829b055c0e480a9236a02fc18291b3017206548cf804102a2055205cc30505ba0c6c05f81e904b607243978559029a13a412284b90172052434d44b983d2096c2ac86df048e1aec38d4245842e072c108414d817e0c1416e831b029a09140f48866848b0c1416e814d017e02a48da91b30392467c0ca89830dd601048e184c502ae05569678011166505360ad8155029a2d1a0aac305039202a48d980bf048a06548cf81870fd201040b5824702b62d1c0aa8d051802340a122c0bf060a072416e80a90fd20c6c0f4825b0ab212e405680b30bb205ac122891d0a122aca25cc0bf03d2096c2ac86230b92022418280a903921fa42f185bf00e605ac07380af02b62d2436e8a7a817f02a48da81c923760c1405f8b3305ba07ac8d9818502da034c55a44ab8bc21c6a15eca9507ee2a4a05fc2dd039207ac0c2830501524e4c2ae872f238e1fa405c83b30156091c12580d5060a07248dd8c0312722aea05cd2d500be0f0a031c06100c60842054c2dd057a000412a401b846603c43688001017e02a412b40118036004405c449982260a3433382f92355123e3ac813c88e31b1425587c486f30de43b7439f83a20e7a230c14f160d0fae26283ea8873469c935442d8aa647f2210c05d0e050fb6265831c87b71a2c343804e87ab178430543c9899e128439c83fc876707241d943b78392483c1d9c211238a02ac0f540d181a217f21d5c2cd07560fa21d6d1a509e90e9e28183b287131c2c17386e686f34694935437389be12dc381805d0e090d86256810708590d5e373848109121c0c8e38100869b096c1ef8c8c866b0bac7b08f8123f6175c027405d8b0647ec2df805c865b1a0419a432781ee098c118876902310c7625084ee862f223444887710f0604fc096c96d025a045215bc6991f921a4a157c04307960d342af86ea8107170404183a2800f001c77c4299800e3f2a13ec0071fdd05b6003816c84eb001c3ad4273800e3d62135c0071dfd099e00385f484cb001c365424b800e1e62123c007116d091600387568413001c3a641ff800e1e820edc00712050766003868882d7001c0b54101800e040204cc0070131072e00393968153001c05441b7800e171a0dac007076d06be003944c834f001ca07419b800e4ffa0bac007268905a60038882813b001c0e54077800e4ada035c00724d10176003925a809f001c29c4029800e00a2024c04d01e640240354045894a133c0db4031808a00c42c880010386013c00082bd055e1aec12b8049195d016e3a0805185163762018c031008a1afc80d404f8d9a282c0224049800201247eb8ff104923e0a024d297048e092c7c44031808a00047f4902f055e0af478a81c30062014412b90af048e4f0465487870c12013c0249307033501260008fe90092323c0ed81d900b5013e78a902f0da61b3c805804f074e09f485990ab013a160c83890db00b901460b480011fd23c54817907102ea014403b90510e7a3e5a0b4cf15056e0af40b49307013a0a020b4c00103863c548fb809d201605a4859417580ee066a0b4c0010386064c139409da01600047f48031205e1b4415b86cf057a16247df827f04d61a5434f86ad13ce42ba03bc0010da20abc36682bd0abe095435d865480b73d2c7ef90a68093000416082af03d63f7c05f40459e5a011403b8049216e05a402d8001013a3fda0b4c0011fee012485b804500ee3cb40b49307013a421a0b4c04921c642dc82280011fee3cb480f84390f2a48a493b8fa880930114024911921c501260038045009241140008ff71e5a00c436982bd092a05d435e90dd27821e1c3048439203e05a42c085a7036905d68228267008a01dc00082af057a099412b8dc704de3f4203bd0450d3e01dc12290e30d46099486e40778d3e411400086d1055e1b3436782bd216e1a9c88690dd0d2a147c10440459e5a06bc85b81a702d205d4843850d00023fdc822803104c2011486e855f20d20dd42ac90cb1fa2013403b41af82ea421c02482b7057a21cc1414175800e069c0b4904500023fdc36982c10da20abc15e8175216e160429c85530aaa154480090dd0fc2432c0f6824703b634720bad04500023fdc796803106de150c7e8806b0e8e48a40ff8174834f0adc15e827e80930adc15e804904fe01240008ff71e5a00c436986d1091e0adc367805f0346018c0d781a90286421c1df81a7216e0dbc2b58cdb194a2ff419492c2834f41140008ff7055e0af42a98555200243743f08247195101268228f2d0da61b4424784950092018c8438fd104ea438c229826f0882) (q (ReplayFast.packedGroup 6 0x129c2f8860d0c6b055c466460d897a0c7c386860d0866419a191c5cf0b8e129c08e832506461b1c26788488c5f12f403586e28c5b483403080da8c5308ec64f4627944e2694215c5c70b9e37740838773102210aa310c6230709186e2e7832506c1183e25e86e70dc60aa42ed85d503b2055496582648c1b0b8438686e68aef0b3408984d7091d154e20b8620856b1b3c38282b5054e15dc24e85c123f50a36116828d1a950976175868b07b606bc2ee818704b90f2e17680b107960faa02ec6f500b915462a98551058d182e315850c88570c7c19284a108550f2e1e582c68c130a3c14889c5009626922fec313143d17d639281b28be30c94191811f09a221222f5c4512109174618992708b9f23940a788c68b8f16a452645bf946a0a86265831f064a128418e85bf053620b43518fe085370c9419184ef054220ac14e829b0f8d140625285010fad170e18f83250646419c831884885430c9419184fb05420a8c42442af85da131415783ea8b7f0c94190844323e60fb22d8d42b07c220921d4c00d00120014085922f075116ae32891c286c318b41b045a982b2231a2d3c2cf28e1111619283210226111440d87850bf5087e33382f90226087a1b9c30d06e5168626684fa83cb092c0a140bb83ca02ea1bac309033a3b84109436986ea45ac1b4917886eb0dd41b7916282eb05d45ae4573a34a22241be455b846633d21e0c309286d04e62d18179233e15cc09c81cd0c76013a1b3c3c10ab50c1e18382e109820d9a2c9c31123ad15f62be86b30b5908861108592817f088405f436784420d9a210c221084115ae110856a82ab08840aa43db84420f6a02ec22100b90cd6110833486e708841b940f1844203c203fc22100fd001e11080068533088414c427d844209f2139c22104e509ae110826a84cf0884133426584420992125c2210495076e11081da83b308840ec4577844215da080c221020106de11081b6836b08840da41af844206ba0d3c221034d066e110819a82d308840b4459d844220d2035c22100d5013e110804e80530884014459b894a13341fc8354856b0ad424887048adb51042b6917d06ea44022a6c8890a991666252920b07f9165e8bf90888a9b50241ae417d82fa1532264c4c10dd51056a00942f0dfd0f7607980530e4d0ede0298075268109a62c3820f04d10c5e33d823b05050b1e176902083cf03cc137811882eb2dac1fe8b62817f04940d38170813f0bd42678f428037051c1849455039208440d483b70b2a027c0b882c505be06f466481e7058e006c18494550392164c0de8d0880370c24a2a81c9042206a41db81bd00360a0c3408d0680370c24a2a81c9042206a41db8595017e164c0de801b17060a0c32f81750aaa0dda00dc30928aa0724108920f003606a41db85ef037a0c5c179826110b250ac42b88911e661dbc3e68783122e246408a896d07d2209403a80f3006a0a540299350862f07240de8d0a858f07240de8c0283cf07240de81e718060c24a2a81c9042206a41db8595013e05c416282c7017e483c00d85ef0b2606f417983dd082a1324659891712322dc426e86f310b2215c25988910ede21fc0978783023603cc4128053062d1326179862b052251c427e87cd1da62e0a20accb11a22310479c43dd85e60c24a2a81c9042206a41db8595013e05c416282c7017e483c00d81ab0b2606f420a8cb119de0a4426d94710f9a1f4c8d287cb050604fc34786f5241a454c1ee847902b2340a20accaf05e618ac14884fd16fd079e1849455039208440d483b70b2a027c0b882c505be06f4664417582b22df204fc30928aa072410881a9076e16540d38125058a0b7c0f382c7014e027c0568089017e483c00d85ef0b2606f40ba8c0301b60a0c0a1865f099234245bf865d111a1bbc6854175999205d46728cb1170212c4098876f05e60c2429a8ed3052234445518d0c82eb06a45bf8caf1e6e33cc20a81748b2b0c2436886cf241e1b4c0e4821123a201da1dbc309055208e411d81a7076d164e18481c9042206a436682eb0b26069c0928ed48b270bac3668309039205c491e83b680370b8c00d4575852213ea27cc1070755121e164857480ab0be427c4025804a01521b8c4cf090d025e01e809686730dc419c45918b5217da2c6c2df1a9d012e173804a8a9f1304846403f8a9e00fa0ffc2b303fd0ef62308bb2865b1c3c1964083877a020a2c2c5d90d0515de36688a282670484099457585161f42133c30904cd082e367820a868f156c1a3441d857610722b9c5511f790b06175898083ff0b040ff456b89c2493c1cf83da884313841ed870286cf1c3421083668ac31c2400b4555894a155455c4219860e1c4410c4555894a129c0a78b8089f713ec277454784724b6a1b9c70b06e5150e17585e1278515063668f5a8a7f0c44162453d81ce07aa292c52528e10df61be88248a7308b476e453589622632299c6e90dd61ae43914531859a12c4097451d8c5e189c28e452b8d62096a292c7cd234a2224269451585161436167865b0db114262528427859e0a4421387d68a07129427f8501a3de41da27fc4a5124113f6550831889f3044c4c544b9859a12e2269c825181e50aa25cc4d1094e0c644c687cd0fa602248d287cb027e13c406183f301dd089625284ee83fb22243b681fd0de50886112892c83d3) (ReplayFast.packedGroup 6 0x2ba4581835f07f9143654b8a8d0a1a2a2a2f6cb1516360ff457541e7899a2cea005c45b08c613a438f8537165a10dc0a2903d0df613bc415882d106e469444491a90e821bbc380835d192a197c029800b0dfe19d495985ed224a441c8ad802f03cd19d6058867480172224a158b1900162d4233ac14505d20e149cc8233050a1a8c7d9867525ea009c1a0472785d23f9c09a4701963a2d545a9811b16851bfea258afd214a2c2a37ecaf707fa2cfa37dd03d09de20ac41691a523521bbc7ce882516391bbe54b8a8f1536046c54e46b986020ddc54745df88120f3a2ecc5df0bb2013a04ec09d0051142e5688f3915c5106625284a116810d1e32391c281630ba4058834686d31aec12c4339a1fa0ce4285915e83cb0c3c0f2402786d2009a04ec09d266d06b698393cd23ad008e0118419228d02be1f580a31fce02bc01484e90d7206b436ec723284106b644491a50bae06bc0d684d28c2307248dd86d3126a1842369c179287501461648050855b30d41568c448d97128c339c4a11d1104d609a80a30ce51b26174812103920c242f8872307b250842ee86588d87128472b46bf84721502308c0a3005117ae0b685ea801722241ae91a509ea13fc7b285a70c221514648800a8b430bbc2d046b98e460f62359d44b1c15143614586310a191aa623190ac8d4f13341fb92628d470ba4a0846a18cbe2ddc10a469d816e25e200ac4c500291a6e0ce8f4c8d2b17540db468983560822342c2eb002d04067c081008d070404380467d8942128c7434673815e00a2333c4c50c8e3c3480a83ea8cab1c2406081b31e06195200ac33506220bb409086cd164a1c2433383d9284218e4321806d04ca082432b823f002a0faa333c2ed0e120f64781826b0c72199a338c19d1fd50cd63848f81066a3d84333c2650cfa1c0232ec1190cb74b9c00746558cee099231ac5dd0bae013a319caab0969016e41b82c900b518761678d7528e109ee13d861d179118b6253862785a604c2008c011258d186e8e98f84876b0cc41da460989a21822306c77115bd18262668c688be31b4491e45eb81f600a21eec2e303e1001600283dc876f00141db451d800a1472096c0050259003e002800e8b9f001439a45c7800a1c9a005c0050015170e00287f48b7f001440445a9800a1cb22c4c5ef10b50ade39782b681bf201c0a180df047d146e6d2882c8a2f08cc1ac4513833a1eaa0fcc77d0efe1eb43dc81f8888b05e4405437b894a0dea221d1cb23de0c72215c3f70bf24072214c82d06431dc48d48320875f030c3a983a9905608921bdd41f06bf47bc27b427186021b1c08f91a5111209c43b64325859e45648ce88d2864712cc3b7887f0643158c3d3431f89620c0429a8c9920190a76153885685370014315805323821f0444280f302061cfc08c8115267e1da20d1c88d06ba197c1e3400d8b1218b2002c005028e231a004c76f105621fc08a83af09e1001648385cf0b8e129c2f886c514b2068c22d85cf0b8e129c0048005053a17c2004c5cf0b8e129c15185f0800b173c2e384a709a213bc41b87411f9e0d7c0d183a906461c2452a800513be234c78d89c113f62682002c5c709a2173c2538005053627b2002c9ed0b8e13442e784a709de20b44078325063e10a43538623085620dc3a088310fe2068c21b800d0012001419088d302324b9c3a587af06f6118c4dd855b13310c8e2e385cf094e13bc41b8741105a203c191831f064a27d451a842b085226d431182e7070a275c25a846514c10ea6191870d0c690d7e0d184370b8e13442e784a7064217c427785eb05460a7441690e11f9e1dc40978009000a410c79581e783ce1dac3d742a18c8e156a0d1c2a10752068c2378a3e83470ea42e785c7094e17c426884ef05463f3c415881505420c8c28d8005064a145c19084450886197c33888710e9e11bc4e7828512621ebc0d181a51e1211b41af43a98b9e171c25385f1053a1344277882d0ee204bc407882b102a0a8436a83230a360c9428b832107521114221865f0ce221a491792c90a26377451a8a2f13821c242e19085050a0dfc98345138b9e171c253851b063e003400283250a26042c319842887530c8c2e785c7094e0c845228627147e1c2403c81970b8642141bf92328543171c26885cf094e0c7c19283a90be213bc14e882d106e203c3a085a90b7e0a8431389e5144e234c214860913890a862e785c7094e17c414e84d109de20b415188370e82203c4158815064a0c8422284430cbe0a844ef89c11e360c349df89a08543173c2e384a7063e0c94150861b085226e44c986098c46156a2dfc5c7064627d42df8a448b53171c268869f0752173c25385f10b5213bc415881506460c94190870d148a1114221865f0c1116a62e385cf094e16a419085c3208e4212304c323146a275c30d83c713690ea62e384d10b9e129c30683a913ca182414d43a98c1a107c2e384d10b9e129c1928321088a41dc2f8882b105a20dc151829d102a1dc43a08443025e19544dc83191e361a8c4c783a90ca23c8232ac60d0b8e173c25385f105460a7483b88370e8220b43b8812f06420c94415881508863f3c0989111083e012c32a8f1b13d91956044865f01860a74151800d000a0c844c9810b063248bc3528747050a24643d788ad03463c4c784923b01dd18362e785c70646)))) (q (q (ReplayFast.packedGroup 6 0x21424b82c4810b114c23181ac803b4b54031801d0e3647448e991c308b6196200ec17725aa0c1416f801d0352143c11d823908920eca00ec2df060a4b540bb80850b0e00742ec841723ee0e1a042c1c902f6021200ed2d502ee161c3688063060a072416f91e503da02cc0428b3323ee063c00e8387092e1542042c1c923aa067c132823d01090e1e27086f508a5017e11f852923a60f0c02f83e508c607241c392230672116c23c8bcd1056316c8888f3b05f23852348c1ab0d210abe0e482df055d1ca610782848e4f172448946ff8f7e0f1a0b9c6cf02e51bf6270891e8d231a44142469d82f21a7237dd30722360efe1df81c08def0704377c1bb0aae4a02157d1e5055e07b22acc5590ad91b4636885d90a911b263d386db05aa2ea22f1c05f038116f60e482df27ee47922d6cc850f4e2d9a2c2c4cf09a2321a2bfd1a51056222a039c30503920b7c8f2849500e6178a2bcc4a717d915b689881ee8a7705e43cf91ba892b07c42ae81ea87bb125473282c487af12942518e96857f129c29d400b80162c5a114c56d220245a42d6857f04510976066850a83e7138c0f241cd8fce0792074d0b9112100ce19f804680330b8c8db401389c2175c2ee824707b6493a005c00b09d20574009801903920b8c7f384e303ca06147a880328027004c0058033212203a432f8377169d03a6274800b00320574848846508c61c8c2b88111017210248969155230e2d2c13786ff1619004e274800b02ba00644fd87a90ba200cc22d843708ca004c23182c7017210240e686870d161764074912d229644848aa91770af21f0a0e6c4e30366114c39284930bc20afa074c7250dea16141f7403388b600ca052cb2f07ee2cea019c46509d2002c0ae80191fce138c2de9091080e00cc0f28023030a03a48da846308f20d144168837008e1dc43fc8741011202948068a7314ee29d4198881c80671194274800b02ba04dc00c843708c642b41a281cd220244848969169009a00cc079930b022d0736231815d0e4a1c8c2e882c700264b3c0f986870d16097431a81cd07b907ce27186e108a6120c0f980e50dbe0ce412d8179155107ce0f9903102f20f5c19c8aa88d530bd41778c4888fb11f418e43ef898209f2143c4cd07260fdc1f7426984ca15aa00cc4630016424400c8b0f15d629c458983f9099a13c441687711bba116c58a41338b8e1d4200cc0b9003101a653983f914ed006600584e91042002c848846500322bd403480a309e220b43b88ddd08b62a5a034caf50016119400c813308b6002c84884e908f220b441b87710e82377480680a5167e02240348f39168504ce8488269099a13c4416845b026509a659b8b39050e4702034c2eb1de2138c134926c803342442748a6d14ca29fc53b82c90522138c26684fb00d20bbc1788a8314de29ac2e8801924d914368d3907a889b12942538bc48897129c2508bbc889302cc04244159cba375c6ee8bc6881737f475c8ddd17e90f2e6fd8eb71bba2fca00cc91f041e00621dfc5ad0aae06ea163c451082909a648f850f00320ae413481f0857f470c3ea8742856b2c2c25a8b50855f01049674135905a20dc3a0861c813b02745a141338ee246a42f686c915022d046ee8af8816329c46ee8aea814b2c5453c8b3f096a2c1204eca8315f63cdc5aa4085813a0294014400b88b6002a011cb3507ee2ca2005c00b004627ec186926d09c2247c23282e9024213a439280850162181c0e485f1009e18d40be8d49058d02c62c38018814713442668a94805f2b549358b128047118c005802312d600bc26282af08ca1384174812101461a1c345805d089618d415a82c704fa1bdc20540a3801605144b584c50e4e0fac35484e10242028c229841701620afc92740b189d225ac20380e100ca02c438382b10d4616d405ac339164102c6a0085870d4627dc31a898281471384367844902661c1c15886a3156900be23184e908ca1c94005802312d6101c270812103a602e401780b12866091c8b48187184244b488080e30ada0134488402388c60484232800b028a143404284e1098a1b3c2748409079602d40118b2701720ba4051849d089a105c11f853f01c204d403283bf06722c3c54883411f3914fe36781c90a7d028e05183a2816b02d42f083d08147028c1f546dd85e641ea286c4190a1a13442778419105a20dc8d487410bda0bcc3648b5120f62be2364c6fd2566248209ac2e9026900be274800b12d642b42328725005d1436547850d153917160668f9c8aa3147c2918521047e49ea285c4d11f55105637093cd01b50efe2a88581077d102e4c18806857f17fc12386010bba09f2042c5d707720b1a037c24702d500fe2e28084805f090493684e10252074c21b8463081602c48969101224245a4079804d005e04243af922f0e664abc3a3878f023201bc01f87db22fa038c0dc8414855b134463040af899a110a005cb4f08b6119429b8b27162e002c274822f106e1d040a280af055a1bbc364850b164e08bc41b87411056222415f8af11e722cda156c377045e098433282ad15ee0b2433a40af828a2c5c29b8b2706ee08bc415800b098a13a417486fb015e08cc12a897d0db902be0058a8d160602bc1948ad28df719945a546ef96123ce457443a787260e9a33ac2f510561fdc41b400b88ca002a1afcb01160a) (q (ReplayFast.packedGroup 6 0x3b1c17986cf01e237bc1d98ec50d02384c67f41419d463b1c258926b234a1f343be91a91eca18742e48fd31bdd01de6b3834f1d8d004e73186431d92051c1fa8c7f1d46004c3848685066a3ab46f78ddd0ede46949358db1004250e4715843f1d75004e0a38c7f0d9a3b1403b83110042039c71582f3059a1b3418c84a90f9e3aec3b880131bde03966ee845b1d5901de7628c7f1d4636c493580cd0efa46943b887cd0e9a02242108cff040237bc1488ddd00ee3ab4715822d02823d5203bc2eb1bba3ab425e8cff23f61b9c2eb85dd0c7a055403b80e50381108617582cd09360a4467f869d1bdd0cd617583570c8e0ac412c410186220cd424094330e0617fc08040e78392370c3d887e9003b1b4c00e402183920c44175822101ce035401091c5092a17c431a82650356164a1fac14707ea359c63f8ea3071a1dbc8d2926b1b6210847629439085a3d8a210c38d0ede46949358db10622136c179813f01861dd43fd80950a6a38ac2fd8ebb1efe33fc2ff842108b63ab414682771bde164473e45359dca33fa1fac1470e12359c63f8ec5012a0fd4179853506220a3c67f85131c55190e0a78be6885b2b5c34086570916120430085ff085a013c32186c10dc514961fa8d668a3b360c6d98c2509530a3c276449ba8e20c641788c24888f10341b0417782ee042a0b2c16302ca1db21facdb1043a398a16ac62b05aa165a0c2c18500510ed6223800e84ef12a41c983f50769064e76885a6813713741798665051e126ca0b80c3111e224c10a87b90e82064c04d8276890f15cc3b74425927e1d2a03dc2cf03ee0a2c02885250f9a064c8d28271090e209403d866d084a14723a6c4b120191d2e64a882506ba03cc06486650cb918ce33286328d7f072418486be825b03cc09643b38c560a441d9474785de08f2335c4a51ec916fe36382ff20de1f24334866b0b7d08ee11d8bba8e8b17bc1e0473d843a3062399c2eb0e651cde25e85c90dbe1cdca024041808205aa399c233100e1cca39bc32f0869060e0c182648e6b0fdc5ec435785c61b3c3848647032e3e042eb835681bb0fdc06e473384660c3423f81af0d1a069491c430b839e1a9a0dbc2330616048c1718807036d1cb631184fe8b7f111c2df412ba3520b3c27f86db0c4617240958fd316e51ca655f838d14e11a860ce86a11de906de40281b7277d1c9e19b8b5e8e2f132c2668ea08deb0c8c167880304e2075c3d342c383b60b0c07842ad899a0ab219fc33f11a51abe38b85668537470443f91a5192a0a6c41246a9899a133c72a46a786124aea34dc3f718d519ee069862981aa00a230dc19d1dd1178e1658d7280df0a9c6d2401385d60c440e487e90026122400181710b92029c8cf86eb02d6061c31f826480270c440e480132726467c053818700dd002616d84a3001116f6689914c8ab315645e9457785b2110a2accf6b1799152e2fc83f90a59152626684cf18e1069e0bc81a71176156429d450f97720e3469944fd87f63a0a27bca83012a2b3a263c4cd098d10ae251842a89db0be42bb44c7894613da01ec03d0fbd0406384810089570c2434d449785c6504a248c2f30d51123e0058b44885b19ec31443e5839206f21eec6af085902a618480a8812f152c04b43578e120d5a1d9c2cd09f90e46179848e81e30b8c0784067807a019a1c3c2f105ea0bcc614435f85e20bcc613433fa33a4532157c4a5055d0c6e0669110855f0b3c27d425d810e00a211ec4a7059a13ea11dc38d1a6d072e17381af0dcd06c672483f71ca106a62668c6a82ef47fc0074173899a134462740dd85fa0972059c1b10631028e2768836810b415c5e2405f823647bc353401d834e46ea008d0190261002e00582df07ca0c1418d800b07ca072416f84e90292018c008805f08ca007491f80730e3612ac70291d51c2601fc2f184630af901ce270891f0d1e1ca202fc3e500160044348815100c6052418281c905be13a402f86d10be2119438d863523ca0abc0f68b8d037a010476c4061847a2a5a02fc00b07ca00440a8909100c6052418282df09c21c3422d891f0d1e143c05180231c2608ec27881a9076620b40448771067e04541c8401187ca002c2748061002211940318149060a072416f871b0956007436691e5247e2e3402f91d3092202ca02fc30503920b7c8f285490c362e32008c06100160f940318149060a072416f84e902a2101c01184650e3601cc06182af01ba48fc008817103d6017c2a04073860a0b7c96a817723a2474c0e583b312261bd2030c00b04320f940a48305039213a4039801d010a125c0b891dd171a01841c340858016052491f84e107ca018c18281c905be0f7429f8f79010901ce00583e500c61c340a8814901460864011909109e220b48d485bd08b6008c848800b07ca0c140e482df09d2131c1af82f90a16030c96a807324ae05cc393800282e70f740b946f5860a072416f91e50a923cf47c246d180061c9c0b8460d905a11268d484488b7b2a6c545942d1539161e54d944b15190d7e20c835f1615154657180cd166d14a6571926b166d0f9600581512122052405184ef105646941f24449a7e618321f2cb3515c249ac54c43918c4e2be219fca6d1502166453c423d9516377453241ad8b0218d20d4c0dd0022018c2de418f867e0e420bdc3030be102ce0e492d1047e) (ReplayFast.packedGroup 6 0x3964bb89f7281a15a4072863f035912c64fd845b09a2363c6da8da91b0a0bcc250828f047a13ec5d182cb12d63462257c4cd047911a61818468895b00d41db423f89821aba06fc61f047d023e09180df011d04ae0a3812a893700349b086e0825705240958b16892f20b41f64429885213ba244c00b21a911662fc8e50888b0cdc7034439899a10b61fc84ea869b46a43b882db022a1b6c04485c9069903d617f86c7038a0b5c253811d044640b48378045105620b441b85f30cde17343b68771040e16fc07a812e8257051c09542478d3e0c542748247063a119c5d04421a13212d2209c28f0b790fd610e8b9887b7133c2668bda83d313042f081e8864b08745ca412b82562b82123cba5214a2e9a095caf50256091c1ed832483cf133c0f343db80162d1426581452122048c277882b106e22243a08b4b06e22ad453e8b4f096a0c4c3998b06873f0a3c552437d8cc6077a095c145048e2d3484882f1219a123c17184cb169641dc41682af23520a3c27f862102550d5e22d8700848f2b841ab832515ea199c0db824721220bc42478b07169e19bc0ef435795ea0c9424782e3028a2d3453e8ab502f223bc59e860d07d90c9618a90d484930b3c2f1424786260d5a118c4c10acd080e0ff8212829b0aa49a740e592de05e417591fb0dca06541018481091218fc40387050e06160c02740bf8d9a08848da80d5017d004e0a680e505d6004c05685e1238a051c123414d8026053411880e502221c34731423182ae399a009c157002505360a3839f01ca0bac124814f04620d1c05685e12386044493091c50c461c247578c8117d205346f94249873e08c463f8643059a039417580ad0bc247141928e2d1d4a36cc1248df111761ec2192c2cd01ca0bac05685e1238a0e943a481d306fa368c4bd8d830a3a136c14784b5064a0e443e687cf234a1dc409f80c708b6369c256900d025e041400293a486fb0b3407282eb015a17848e2837d11761ec41248ea286fb039417580ad0bc247141be439f828e0e7c072823102221c24764439f873e3b121bcc6fd13f6116c1bc439f8c8608c463f80e502221a7c18a8723004236c407281110d3e0c5439180210bc202b41be88bb19fd0df61668ea304920a446f74379a8920ee43034231862a004a07bc0f70602137484486f1023219841188768869322343be837c863f034ca28423984724fea18bc4ad09f1039607281571cc50a36a3b902504c906ee1ff80ee81cb0fd40728e2b03763b244a38ebb051a0a3c2328ec4851b359c0dd80e51c56053c5f38ec9128e3aec22d8ead095a0bd41658dd9131a1f340ea827081cb051c18f80e5197a33fa072cc7f06f23a4c18f81bb1d92359c6f780e5052233fc7628f8b28b2130418a834906ea0aa430185d50a6503960a78be70596039476284dd061221dc42d87cd0f9e17bc42b854d0ee20e7c18b82a903563774027854f1d5903961e28f391d761f3c3b880e483770c7c1bc8e93037638ac1fa84c10826053c5f3887704d63b143e691a50bf63aec134845b1bde0a3475641bb86f23a4c18f81bb19fd05561ed860f0baa176c31e826502a9104e145828f1bde01e476243f5828e31fa18fc31f1b6107a61738f0d03d107661198cf505ce0c4432781d887df197c9cc43db89b2183c317864d0c02055214cc4e50baa176c1fa82990366099436f937284d30fbc2ea85db04d20f6c31f855287df130481884d907de193c300856a857703fc32e41d98c7e07641329239073e06ac0d742738a9e130436685ff0c020174132827300d6104c96586f9099210d415d80ce83770d24154819d1c2607040dd855703b3130402e839f03b109ae18887091e06108413582a9085a09941cf804e885b1c2431c92548843149c300868287eb17542ed81d887630c4427083b10e0e18042ff83ef035e176c2a9826887630bb426286870d160174134839f0703176c1f74379862a0e940094325826e36b41248e9c863f08746b3414d829a37746c183791c3d092621c849a81370ac403dc2b9046e091203bc6c7023e22243b6835d0cc20c9a009ce931cc6051c63f814f0026026c124807703a607245248ec717ce33fc16784af1e9238ac18f880301121b6c41c91bb0b9601ec6f7427d892e007203bc07717cd092600986ed01361c84292827d19fe053c5f384b11d8e36c41c0848712423d9408a896d0c4617241d8808913ee11d40f78def245a09248a7427d99fe13740a78be709623b1c7628427064a37bc1448e2a8137398c67f814f028e004c13e83f5028231fc5f38e2b059a026c2108def051614e42328eba8137137404d8ec48843191c4fb43f585ea051c0a78d6718fe2f9c04a84dd0962417c3b791a5027e030c772831f1c55026e04d828f0b1109f60a38013048f31fc6d883291d45061e175844482031c24080416b85d607240f691c506221b3c3f4818702d618042ff8247091209f21f2c4630805093e169824e834f1c242164141833a3b7c0a083e4827304e42b441838d023e4477a819d1dbe06ec25583c101a6060c014414181aa034c7a08028803b072400e40e7900e1a340d740139cc6004c0a3814f17ce12c403b8ec918fe05046d883f51c560c443678ec701ce10846f782e30fd233fc36981a688430a2c79b84ed1d5a116475d40e79d8a039c213819305c637ba1fac14718fe))) (q (ReplayFast.packedGroup 6 0x50c032848d07060dfc1e746198c32082213dc30f02460ae413d8212856b20b441b91a90e821b5c58d82b51501190e6638cd919ae046c667444185ae129c09742b7a25a11048bb4065833e0192106c30f024603040d9820d0c020ada31ec771212217cc53e463987da088c5ee4213857208dc13282128c3f2a9419b8aba8c1f0c3c0918297035e09622d2c1a10b4a0702306c1ab254d178e27485e28c070c1c2f9c11520be2b322f1d33d1551176e13286e08b97083c43d87308b7f06840df45bd85ba353a2c9c1c905c635322c8c1cf266d1626386881e8433002410c8157168915e65c3944b172d15ae5a88529a8962c2a10cc3e10ad6002410c815709c3128c06e8b34890f2f545e8944b175d0c1e540830714f108660048157043111265f7832917b1086659480090ad60f840a8821908b61124234421984320f82183ca690aee29fa10cc4e1060e086422d8a7d090e2cf416d84d10afe110c294448785fa121c2bc911088d30bf423491108ad70024095856782ae2a622a9cc6b0bf2321a2a7c3f918b50aee16d84d122220aec7e7454d957e15dc58a451d85c61832243c0cd16710fd625284a707e9112625384a117c20ca45eb4263843a3e7406682fd0802355a0fdc44d05fa134488884ef1f9e03344168bbb1ca627743b890190259039625384a116c5002607283e1025614745a28e5f18f20bc408f84d10a9a3a3c25184871d7e1b14167821d1ac20b8c0a78be3001246942b98449027e13d476087cf03f60f4c43b876d04c638a2243c647029e2f8c166821d1ac20cd47608487026233ec044853a8a9b08746b080ad040233ea29cc14f16890c9e193876c8a6b1cd45e745258afe49aa28ec46501c9146625284a11d6511a60668b3483d3080460141ada4d63942072c1ad07c2053c0f484d105fa146472f8be31d7a28ec25382cd01ca11a475f40e5894e0bf4200821d1d8233ec0728d608a330f840f481ad029e147428c82fd09a214942538f9d043a033475484891aa914965f68beb055e42941478bef13f60ef228cc3e11cd6129428c451d83d20f840d6814f0a4a1472299c1190ed216a44e589fb14b914c6253852789422f72292c52717b214940668bcf09463e72293c2fd094e3e74200821d019a3aac67580e51aa914965ec80cd1f3a128410e8bdd0b562e5228ec1e907c206b40a78bc1094e146617e84afa222033472841e9825631e409581ad029e13a40f4872518a6320c5b38c85214a321c9368c43096a1f4c3e584ae89ff318c2638c6a895f06a411241e982560f840d6814f08b613fc17884ad190631cc5b384a1059a07a46318c6b05e2133421584fb190e0a3c4fd8c4283d313a405685e1238607a445d837918d62fec25744ff8256314a27ccc5b09db0fe463544ad8e7a314a242c31d1cad0f860748d7881770b3425382f309a20c742588f9d09f63f3c41680cb018e0a3c3b880bb02610db6a258c95104a014c0c341a585e6129c268831d1f3a08f47e7882d00a60a3c3b8818681d312b407441958e220db2074c1a502560254276851901d206541f0846f1b510f861f0814f09122e8a1f0c48f09f20fb41198489105a46a427f8623090a29aa0cac5190256069427680e91852133c0ca814f048e2d6a0cac4cf059e091c0228a8516b617240ca86a281d3307c8ba8d9515aa053c5cf80e928560b8c25284490efa20b441284f107c2363228cc095034a04ac6138d8f07a6361417984a508ca3f546d744f9891e0bcc2528fcf02262b4a123c2e3048d13b604a846f09f2025427681a4852b0bcc16784d1023e129436283ed055e3f3c415882d0226043c8d4829509fe19ac3de862503ae1462276cd8f05e612946d484651b5e13b41f68233105a1dc48d484ff0cd6188c2428d190ac62e8a27cc12b184d12c625382f309a220ac41691a50ee212c2099c133081d12c627a813f09f246620d2c09508de04ac04a84b1184e06946db44f9a01a041407f83b6834b363c0d284651b5d06960d282f3054213b67e781131b0912c60a7812b2486435404a866715c9025604a84ad82ae2b8204ac0951b69122617184d1048f129430684ee812b04ac04a8c2709a21294123897f1b1e2e8c17982cf08d30ea422191a509ea04fc15dc12d0ee220b4112412d80a604b40974247829e2b820d6c48f21a902560958095184e36dc0ab83f1035a05445d184d1094e13bc41591a515ce11a454441ad87e236d40a8845b02ae069426884ef105a1dc441591a5086e002c57383012896077c4128c950cbe014c1e38b9d1afe258c0c38d14821b13448d28889192213d409f942b131a0eac08683e1095905de01a8176834b129c2508ba0830f0b5c82f808b017704bc01a82ba812b04ac0d28c271b6e13a4570814f1b1e36d46d78ba3094e12a416682231f3a361441680c300961dc46538131011203bc0c384771a320ffc04a8d9c810308cc173812107d63f2412a8d45010202ea0d2c12b184e36dc0d6845b09a206946cd84ef105620b48d287710912053c4bf8d8f1b3a36e45d182f31f3a13d4298874d01260234816838d000a1e94a3541a589d206b4391845b05ce134426081e90dd21b9c2ea81af21aa053c6c78db51b5236e412384a1289620ac6c2854d034a329a123c88b048d06b622d84b11b3627ec26884ef106e1d04244814f1b1e36d46c284b51745) (q (ReplayFast.packedGroup 6 0x2d142658bf701b61c942f2820d007a094c2aa8cc9079e13bc679882d23523f6c55b4043804e036c2e584e9029200ac2fa830f00d21a1c345818904ca080a019c5e308f20ce441691a90c8500ae01386cf05ce00ac019825504b608dc327826504f61b82019c02705ce019c01580db09d2010c01940678466082a021c2e701b2035c0bf846b02da11dc2d2860e80670524013802b168a0b9c06d80d901ae172c02186230ca2193c31f863904ca20bc370873b0cbe00cc55b40438d9e0c3c091879104b209d40c4821280671aac1cf8aa680570b9c06d830f0bfa09a422d846300d202f41638345008e010c0c485cb0b6a084c307868b0c02163a013c145006608cc431802b25b6249c904857108ea1ac429586b70d6a0f7c013402b80560524274871f006608cc96d81ab0ae2218c036825b07be019c34985230b5e00cc015814909d21c7c036823310c6096c96d81ab0ae20f7c03386930a4606342979209006600ac0a484e90e3e08cc2b8865f10c600f42f2818f079e11e441691a917be33cc66483771a1e046c5aa406784b608cc96d81ab10c615c4231806908a206242d98027804e13a405c840922aa45a48969121230a03cc033406d84664b6c0d588630ae24a9c231845b08a24bd48fe855f004e3352021c45b08c601a41a28fec806700cc015803d029200ac036403d8bd213a40118407007702648c04033808600ec12f8033074a00ac0a484e908ea11bc454834b0e4202e4204918522aa4484896916901e6025c900803c807700cc237803a808700cc021802b08ea00c4084864b0c920c3c0918f69052d042635e81c281f7389c19b8eb880db13a439040438066192c01dc4650af62d140158108806700ec015814909d21c7c187803304be01a434b857b00da2154236864104b611ac0c080fb0322019408b8043017213c208bc19f005103ee0dc81fe80db2d145ef857b09de20ac44481dd169e14a41b8854c80d33f9c0f940438b2202240214065894a129c5f840438c7a20b2019c03309762154015803b008615ec0a48b4509d210cc034846d08f2424403280891fda079424685de80cb20b43b8882b111217cc541833714dd00ce015803b008615ec274806d011211dc019806501ae0364125816d01f6120c24986171fba1e02032c30f02861644245848100ca17aa019c17f006501b65ef84ef105a1dc43014043861e138c9388fe708b607cc2db8fb302fe118c9728453082e194c61081c2807701b402183f3007600ac12d83df022e215425d859f086a2dd424581e4822f15ec5a2810997be045c277406d808600ec01581491fce07cc22d8bdf07e6096c5ba81e7060e0f7c1e884ef0b9220b48d483570f4e15aa021c02b0086116c5a2857b00d9010e01d802b029213a438f8bdf02122d142bd84f1105622240ee869709d211dc021838f032107765a9833716110426015814908f220b48d4882b11122ab41ab8ab723222a9201dc02b029200ec084845b0af601a61f9862308da10cc848806909de20b415a87710b9235442f9410980760fcc311802b02922f7c0ee8b450af60424277804d105a0ad419787710b920f4418380890be5077623185e280db155408b84f08087010c8c391f7056d00ae173802b04664b6c0d5860e805700ac55a81dd017a191c12f8d47046a07942408f0d00da4864323825f1a8e22a415c82350bce1e3412585c104b907760158ab50c8e0b9c26485d5070208c41b482371ed2013a0afc33706e22c2208bc82b1112187a084d091167e2c14a258b42809b12841f6840d21d501263948b10807711e44158889156e2aec8a68aa480570524274872300562d1455a803b0d2e13a40118407230e010c90482b680770b9c26086e70c7e0e0437485d5009e0684274803b0086169405c40438d2e461c8a5915504da0e7201dc63f0702175402785a5081100ae0a484e90e4604dc120843709c63f9c0f2802b03ba097c0bf864f08c6102405c9155224244b488080e301e601340af8049022e08a43b48043245e48a42d4910f0212022c01d41dd82920c3c93884e90e46207c17386cd024609440118407017a2f34850909d221e0dbc39782c5045615941ed848709e213dc537882b0af20bec0ea81dd0ed915968aa919b0aca281c3988581230e1a948be45658fb62a921b7c2b9158216ea128c30f09d21c8c17386cd024613041c086e90dce17540d785bb058a09441b7846301710dbe1879221086e04dc2b2886f08c61024890912d220245dc071917d06de01222b2c565086e118c2049155224244b43e1914a8b7713a405b83df08c6178c20482291551063e1f9818f01710e765848663161901ee36783110fd20b8c056807b02e214fa03dc2e3039202b4043859303e2125403d802880fb047c277882b234a20b4180902d03be209464a82070b7615bc334843d0b8621241f3807d07390e862668c1281ab2f844a38bb081432eb42208d24810f073c06983a10142021a03dc0d500f519365f285fb176d182626586088c33512c5f545219ada34b4a258d688a3f321c621944b19050e0628f85210701176e6bd882c8af7133c38b446b90aa092a1e7c34316ea32321c1c46b01710dfe324837e833f067c0e041978e12065a1bfc37f04ca030214bc63b04a61862133c29704cd07fe10a82110af607fa1bfc6490c761ab42ed4065861e) (ReplayFast.packedGroup 6 0x15a055c8370e8220ac8d280c3008602ac69684b50bf6358a055c043013207dc1348315086e049c4168771094e403404484e907ca03ba03bc2cd09a2129c27788370e8251c441687712332403401a8f9d00ea20ac8d284f501e6014c1798241031201dc21b80ab0a4101de08c87690b52058c4af807712b1062616688370e8212d433a8d7080b3026402184d1094e13bc4158059031e062482980990086016426884a709de20ac0ab8305156a0644567418984660c240c488571939063e69f8d7102ae0c140c88ab480b3010c04c818f1a79010e013804316ce009c02180e50132016401382a1032e119463e84ef1056222463c8c87066e310a07bc56718a5016607b8315004e010c072809905ce1b3427481b90e46147c1c2803300b206fc0d592a7273106fe119941906120a042a3865f269600a41bb81bf180d016617386cd070a18fc1198ac1101600cca0c8309004e3f9c0c49399246a4d94348865f08c60824228837700b2317a0dcc0f7004e010c0728099035e310c4fd81d9037206ee83b8c78837320b43b8838d18c506be0138c8301ff0bbc147823d071618241348c6281ef009c02180e5013203dc07f81af099e13bc4168771071a009c184823305ce13a40dc81570e46313437484c10baa072c0d5827e83730c240c48ab4835f009c64340ff8132010c01380e50a3e03de013818f18a502ae1198309070a4e64306827e8087026407f804301562f740dc82a1059613445f783bd0cea0c72055c04301fe026405580f6821b1344253867509e20bcc086816304e102ae32384a709a20b9c2778f9d105620b40618771071a351c12d8791056208dc10b82111e7602ac2648e9881ef010c07f84a705e60b2c268811f048213bc7ce84fb1f9e20ac41680c300a622243b8905f03aa06a436386751da61db407b8e2e83533b34685828f1dca38ca021c0431782055c53e41919112469479d84d303a206840d787908087010c72b81571679010e07f80990086191c25384d109de20ac4168771071a351c3c882b10322055c79d8e6c83232c5c11f8b28808703fc01380431696055c7344043894e010c0ab8e6d0602512c1be81908087134425384ef105a1dc44158889234a2d3c462804306d9064626884a709de20b43b882d7023e44447e78053030e06444f940ff8132065c07f81a903732f7425081b5859613442778f9d106e030c3a08beb16fe3b9446983bc835302640c780ff177a03fc04c84a1032e1344277882d0ee206a40ab8bc081ff02640cb81b501fe129c26884ef1f3a20dc06187411d6233cc25a8ee51c4503fe0da809905e60b5c253819709a213bc7ce8fcf105620b441b80c300a646943b8874120be40d41c680890122022c07f81b90376234c2fd8ebd04d23a520ddc6ed09d2070c0dd8e17197a33820ddc1bb08ed070e21b853283732ad45a58ee5096a2c1a0dac099036a06e20cbc311032d06e60dc81571cad07060348e028373063c58a41b5862202640da81978e12191c03c81970f1212043828fbb04c906d604c81b502ae1344242882d0ee220ac8d28099036a055c0dc81c11c9639840ec85fb1c1107064168771071a055c7248e5f03b2015470341b9905a1dc41c681b502ae09a472441b589a206d43b8882d063906d6188838d03521c24323807904d6065c3c4825b09022c442ae81b48353063c0248b1904d207645a2805515f9063e38685bc8133063c04c818f172a06a40c78bdf03ee09040dc810585e60b6c36284d1023e13bc7ce8fcf105a1dc48d48207025e04c409686d90db612c408280750a8a108c0028471109e0e641c985d28373063c56481571a7906a66b5818f804e063c5b38027031e06e45ef81a9085106e60c780271909067e26884ef105a20ac08f8fcf2222081c3b68053076906463638206831f063c5f6818f17be2d340ab81911cd6134427788370e823e740618ecb1a1212d47728e3083231344277882d0ee2417c16b882b032207547678ed304e238c20c8c4d109de20ac8d284651d7e0f4c2fd8e30831f2f7c26884ef105a46a441591a5023e090436282d920d61b6c0c88a7d031e2f740ab869f0c4a2f041798f9d055e13d414a81d700a60c9a0c8c4d10851063e5f5844317b905fe0bf8028831b151403e4189833a25920b6c4d109de20b408f86c505b6110c10382ba828730545ac8c1d18360b6c1d08442824f2afc5348ac71596227c05d41178a6213ba084c22307da2e4205bc4a5094e2e62036d1a9069a188c0364099804e306204bcc51181a15dc62a406d907241ac5ac406985f2044c10f847b1f9d015e13283110d9e015c344821480cf143c70e4043953242245a74033824e0c2a015cb190a9a2c6a013c1470056009c01e80db04b6051401985110caa065c2ff921a807b18ec1bf4033804e00ac27480d908ca141c2888475168a126c10780b90812132c0e08aa915722dfc19c90a907be1fca015c14500560524274802701b600cc11992db041e1c94060403389d20524013802b0bea13941878033007a010c12f86150d3225542df40438bea036c06c80d7049605b4235841b0f7e1a64155889c807b116c034825f23fa0f742fb403389d20524013802b0bea00f412d80b70c2a00cc44e8698806713a42fa846308b61a2c22892f523fa157c2048032807b13a40a48027005617d4021872b031a))))) (q (q (q (ReplayFast.packedGroup 6 0x129c013802b01d20bf40ab821d095d01c6120802701d20bf42539111019a3552024c241004e086407482fd094e3f3c0899111019a34a2015c1290482009c10c84cb02560124015807105ae2a6c54b8443153901c612080270256050a015c0490482009c10c84cb01d201c41198083043a00ac16e86fe810704a4084882d158e2b2ca188acc80e30bf425382231f9e20b408991a916162c148c48b08809304a41208027025613a40ae80490482009c10c843707360f1c1f8858b254e156a024c241004e086409580e900922a62036c241004e04ac60c4049894e0bf40249111019a2c0a024c4a71fa9010e17e81be804f010c2378049004e01c40a78b67008601c404c845b01a602dc04184a7029e01240138c85069e318c036882d037502660248027190602dc04180710132012401384a7029e310c25a87cf0ee246a42b185ac816f020c04c84a7008601c40a78049004e307405b80d308b6305c83b882d0ee201b48069129182102de22d80b68107009c021804b0092020c622809908b602dc40f831509d206bc3914083804e012404c80430096116c05b881f00e20c5427480830e4603fc5fc40b7982e3e8460584cb0e8d0266024802701ed01c6024802715310126021846f0091019643f8885234a1cfc04c40498092053c0328b7f00860904024814f00ca05fc038804b016e134420f84a709de3f644168771025a342205bcb95016e1344120841f09de02dc7ec882b105a46943b884f519360bcc2688067075101c60bf807100ca01240a784d1031e1f343e988150f9613bc25383bd17c6089c5f5418f96fe341c25a8cbe82ff010c024814f02ae13440bf804b089a13bc021804902ae053c032817f009634f4226882d235239ac8358623283e2f041a68e4882ff01c4024814f02ae13440c084a702fd06065e18bad00d22efa085c13f027a014c079810b0ebe171c4db811313c504b625282f309a20c8c03383ac813304f4033d1a50d8a047c09f81650259019612080430092053c0ab84d103ee13a4038808301a606040328099044a134403387cd234a222c3264099905a20dc3b891a90e82019c2528f650ac606d2032c4d1016e13bc41b874100ca041404c8b9681a708cc0ce8edf28323df401480d3039e06f20c0c44d09a205fe277882b234a381c2fd8e5e8107055c328881f19260d4c12f825b0f221c8c1588237046a06041328245063e18a2038c45b0085019e5f68e31096a3b2a032cb991ade12d46984049808611bc55a804909a2010c0328067031e01c404182cb08b62d140dc84a51c62044c1c8828f16a1020e0218049156a0194033818f08b62d1483b84a51ade01a4698407182a2116c5a28e6920ee12940348e0a80cf0b940418001101501960c78ab50092010c274806700e21c9416e845b168a0194405803304663b7ca0c817e80cb41dc25284a700ca01a45db4067804e13a4033418f956a32f441591a500862c1c2fd816388b62d12033c5bd02b90126021846f00862ad41a986510f22012445384bf05620544649881f004e13a4391828d17190126021802709d2046c2dc8ab50086194412d879106a60ac411b818108b62d140258c93105646942fd80490baa013c0d0821b1c66162457e40498086116c5a2882b234a17ec41687710ca21e441a982b10096019c2c4804880cf3cec033411b88f202e623680b880af008c23c40438086053c02b40a9988e322c19b8c7a80af009c02b8a9881070b941198edf00665064450802881030bcc7ea40578086053c02180570152020c0c784e9004e02045a2851902520bcc7e78113077902a6172812104660c2413383848107119402b4081898a2c941f58d471e1a020c23284e70839015e021814f0322015c08d804305ca2ad405481c280af046c0c8819700ae010c094814f01022d140dc84a1077a01a459f411b83220bcc0cb805709a2010c0e0816309de3f3c41691a9029e2ad45a281130ce234c4695811b1a5d07060c8819700ae010c0a78081168a07042508d5b00d234aa0e0c2f3037f3f3c0898abc8323010c0a781bf032102a611987bf015106fe0cb8057008604a40a78151168a02040df84a1038239620dfc4d1037e13ba040c14f010106fe41591a50bf60ef2040c1d90101065e02b804313f6063c0cb81bf029e070e20c81b8837f27ec0a783b10d9606e616584d109de20dc3a0846111a62d2a0cbc043029e2b220c8c4d100860544015418f8086053c0c4c151162d049e26884ef03c6062202cc6b31cdd015e02b80430252053c55a80590596049c65e81890942118419f8eb083130b2c26884ef0cea0ef2093c12709423ad2093c2f3059613447ce84fb018606a202cc151029e39b465e86c315fa512c734405789a213a402b871b0b7a0164093816306ee0fbc2904163894a12846ae41279abe35cc6b88249088501666a18ffd060201641f781de80af010c274814f02a22ad439183d90c46015c6b68cbd0a4212846ad84131a55015e021814f156a054469c8cbd09420162021c0270086015c60c4119804613c2055cd5f12be02ec6b84099972601a45c3407786020df202cd0531a7d015e0218b9509a2010c04c84a709de20ac8d280570c8e065c1508d470f220ac479d8d330bf611946b2405789a2129c277804301320b9c02c8f9d018601dc055823328320e144058ac10c7e) (ReplayFast.packedGroup 6 0x43c587407d82460d0c21780cf0866079403e84c8821f2bb40288afe821708a42be83388213051c84884cb09e220dc3a090d501421b840a380db00e6001c300820f04e611b40a683bf156e2a9c55284b514cd028603981470142058a07fc3c5165503de58d8079161503d616886c705ea4af419940e9a122132c5368a7f06aa2a02050c149028e02840088b4f15ea035658b83c5169503267728c96814311bc039409180222ea2042c38d1bc101f615493fa80e705140488147014201f40398085018a05242328b1880e701f40a380a100e604ac2328ddd0ee21f3c062808381062b8a062cddd0ee220b4062408385e2087483d8aca80e701f40508147010617442328072818b11f41b04073859a019c6ee87730ee21ed43e7805100e60c6414f824f1612031455b4073852201cc58440c58d1e384a05bc0111a4102860a38b4507da20b43b8801114fa377457a4083810602460a38b3c8107051c0418149162d02160a4801115d5020e03e84a1028e020c0958ddd0ee220b411783151ff1020e03e8147010a020c0338ddd0ede2224814865f1c262ad2041c01101061dc441681e706390216250808500ce37743b8882d045d021600880830ee21f3c0428051161902160088afa8107377457d407d828e29f203cc337233a0142038ce5d004e380a036c28b05222ed2033c01115e900ae1928ba2804f0cdc72f40118482009c0338011025600aa033c15700220904013804382562a62015c4ad01d10046120802701d20124008802b094a054407b402b8056019c120801105ca012401380e905fa08642658fcf09de044c41691a9043a053c58d8afd0c420d92015c06d0022090401380e9005608641e9814f008501b61208011004e03a410c84cb09de20ac0a78573159d019e0a88011809200ac008846f17bd0046033801100da090401380e905fa00ac10c91111f9e033408983d3043a3802033c071002301b40248241004e03a410c80790142098426584ef105a46a410e8011178a2f1c04286c505b201142e6807c8023132c277821d105a46a43b8882b05fa3f3c0879111019203140e290190022019c04880831ce61b1441c8625033d020e17e8fcf021e444406286c7010641ba050c241004e0864074804900da01e417e8fcf022608747068bad01ea382a03cc049004e01e4181823305ba090410c84cb09de20ac416885702ae2a0c28b8b5480f301b40248241004e03a417e82191f9e044c0ab8b0b14de03d4586406d805601b41e9806d00f20124120802701d2086426584ef04c620b441582331a822e246a1829d0a2d01e61198049048200ac013821905ba3dcc084830305ba08cc415882d10ae35cc28b8b9a80db090401380e900da0862038c195005501b617e8fcf022634b2024c02b0482009c10c80e9009205440a782a108de02dc250812d158d01260158049093e129c250807900da012c298406d80560904013821908de0352024c06d009200ac1208027043201c40744097888a2f1a038c2fd22223f3c0668113043a0a84700406d8482009c10c80e905fa3f3c089802b054234b2024c157159200ac11f85590482009c07482191ede132c277882d0ee20bf47e7811316020e3404b402b80920904013812b005603a410e8c5302ae0904013812b00562a62024c06d005701c40248241004e03a401584a5014203de0a78acd043a2c6a050c02b00e20124120802701d20fd4226402b80e20124120802701d20bf410c84cb09de3f3c4168113235200ac172814f0142087458d8afd0c4241aa050cabd157e2b343968384805709040138219099613bc416877101d20bf47e7810f1056444406480c5019a01c4024802b083e028407b4067a032019c81a905f13e205da07bc2fd04822e3c80c8067025e04c44ae8176814308740fd407182a201c40ab909080e3055c12080270432132c277882d235203a417e9111019a0b7401581510092107c03883850c4602848358b3881432b34534889f057501c617e8fcf02262c2c04b88b1057501260248241005603dc0a780710096009c0748219086e129c0c0821d170e01a45cb4049848200ac07b814f00e2012c01380e905fa107c10c84cb086e44442778fcf018a20ac4168113234a1dc4024821d175a028482f80910215012601580f7029e012c0248b8681ef00ac0388241004e086407480f7043a03fc0348b1881ff012c57e40f780560904013821901ee01a456540f780962af205bc2fd1f9e044c57e821d157901c60ab824100560544025802701d2086484882fd086e4d247e7402b8482009c10c84cb025600ac07f80f7028602dc038814f150d050e5b18b6916b215dc5b540ff80560904013812b01d203dc07f8143029e2d8410e8b58828703fc07b8241004e04ac7e040ff8482009c10c812b01ee00ac074815116c62da41f6882b111224fc1f88b6c81ef00ac120802701d202dc07b814f01fe1284225821d172103fe1208027005603dc0a780b701d20bf488880cd01fe08745dd40ff8482009c01580f7029e03a417e9111019a2e3a07bc0b70482009c07480f7094203fc096c21d162903fe07b84a1158d03de120802701d202dc17e9111019a2b1410e8b12816f055c015809982a229f204bc2fd1f9e044c5374071812e315a015c241004e04ac03880e9095a055c01540838cd2067a038c24100e2)) (q (ReplayFast.packedGroup 6 0x20ac3db846f08b639a472f84991c0e05540508cc8801f032404881f7007e00a420f84a709a213bc4168771105646940088dd113d634f4736862720e6040c07e8301205a077c64a88250116014c1db800f07ce514c21e8613089d032601f8bc081430c442894091800e00fc629407d800e314a033c4c717b1017609a842c807f00a401f805d014202e417984d100fa13bc11e882d0ee2019c148809108de35a202ec03f0052017405cc4a709462f3a02ec05d05e61344277882d106e1dc43a0807d00ce014483d8091019234b2048c38d08de3a52033c01100cd01f603e809080bb001c0388c1918c60e343b8882d0446116c63c403f80ba033c014805d01720bcc26884ef106e00fc3a0907b08de4412067c4a7005502e602e80a1800e00ea02ec029002202e405084a71752017423c80cf08da2f2a067c4a707f22f62050c2f309a213bc415882d106e1f2c44487710e8200fc164807d00a241ec27d861d2332403412180a1019e35b469686a1192d033e16482f3023e075423782a50d8e3b3201fc82b111200445d48d21007e11bc22d8df91bea0dc46f540b9805202e400380bd88da316a05cc00709da001c05c84a716cd02e623c88370e8220b41b18771000e00446198c1916ce014408e9199201a310c60180f5033a321ca2c821503061bba05ac2fd019a0fe428540ab843a0f82050c0a11a0e3b9471740a184d634240c18e30810f11245d1405d906e1d04028805c80d7131c631403b895a309a014c03b00522f34003801118a61344277882d0ee201ac042c0851a72377468d4085871a110472381071b9501ae5e0803b80522f3401d84d105e613bc41688370ee21d04035807d1bba014483d861d010a02d46ac4085807600a45e684d100d601f4277882d0ee2377441b8741023e35643b882c9026204bc1c680f51d1901ae5e684ef105a1dc4008809100cf0214690403b80522f34003806700e201cc27784790d360ab2014c0290896001c62984d109de20b43b8803b00d6028201dcbc1005300a401d80ab05e613441d28087094e08f47ce84ef1f9e0a44145882d00a61dc46ba9199201a377408180fd00ea02d44a88132816b08747118eb31d62069c6d440ab805200ec00380e500e201cc2778c73099a0314304846518d901ce41687711bba31ca038c00716cd00ee01d82f309a20e940088091094e3e742778fcf105a014c3b89199201a03cc01a8075007e24f4099403f89a2129c277882d23521dc4179823d043a158c1f08caf0d923b946fb8dc504d60a3c6fa403b800e019a014c029000e00ec01f844b22ea13bc416877100e100fe1f9807309a2021c25384ef105a1dc401f40878a4e01f617984d1059213ec145805c80e7001c0728b67190e0bd41bb902d006e12b432f85ef0516309c62183c1180500ee008802907e637440038091094e019c26884ef105a1dc401d4067802230ca01fc2930c4d00a60148479105a1dc401f8071005200fc23c88370e8220b43b8805101de0224316805d80562dfc023cee5077900fe0088dd108f220b43b880111752129c01dc293201900a627483ff005211dc21b8479105a1dc4023807108f220dc3a0882d0ee220ac008803f00ba0bcc01d907b079600ac2b98ddd1b5501760038479105a1dc441b8741007e0394256805d16b63b945ab405d8ee204746ee862720e6305407a8c76808f00446e88479105620b4003801118662ea403391a509ea1dc416684d105e604fc029811f002207dc02386c7021a081c76984a70a42061c6e04047815637a44d981a5079500ee179907b1da60f2a014c00701da11e4415882d106e1dc43a0802900ce01c401584a71bba00ec1318da8807712b46114029800e11948d288890ee200ec0088ee5005202d45ef91a9000e0044050807300fa3b4c6fc403b8076011c01fc051077a3774711403b802200fc6f54029810e0ffc184805d1dca00a414182a9007502d66798ddd16fd02860088dd080fb004461b8321181101ce5ef801102ea2e140938baa80e32f04035cddd1cad019e23c882b234a00441f084ad24d6379202ec4c10d6a1ac478186950dc5011e0388ddd178100fe0088c330bf63712014cf9106123ca4014403b8982508c02383670dd21aec26440078292001a006c23b1c89001e003800d00e6051c236846f09d2101401185e90e4a00ea006c00d00e612f4050845b08de11b406d8007028e036424d803f00ce030402e85830bfe083c154862f0bce0664395406780e6051c050800701b611b423784e5028a116c06c849b007e008c06b80bd097a13a420286cf0246004403383bb085e10cc071849d07462fdc2e086eb0552218c8028c9680cf01cc22d846f0142036c06c849b000e051c01180bd09d211b420280670472092c023806b0aae02d2035c0110afa51640c540678e56042c590403f804612f4274840509ca1b3c09186e1041e1bdc01f85b5093a10bc05a4007829201cc0a2845b028e01cc05c8006801b051c86a4007814201ac0068007028e2d1400881472122132c03984e908da11bc275840901d21c94416806722aa45dc9a38d7506a22c8a035c007014206cc03984e908de1c92003c14700e602e403980a1028e2d14008810921aa132c84884f1106e1d0400680070976139436784e908da102403e80cf05321a3426c874300d6312a067c72b0216) (q (ReplayFast.packedGroup 6 0x341f88011000e01cc04c80cf15ea134416b84a7169601c42778103105620b48d288890ee2417c04588c5169e45342128b071dce2b82067c073156902ae055800d1ed601cc5a64099801a01cc04c40b788de02aa003c00700e62a62055c0cf1ab2035c07280cf016e2e5416980aa81cb033c08740d782a20032067c0cf00e62cf2067c073001a0544003801115322bd41688a7d015712840838070810b2bdc8448afa810747841e48b6a810347843938b6480e7055c006407189a2176c27740479e764dd2006c11b00e62b2400680ab019e128c039808500222bd417984d1169641ec3e987cb0231003603980ab002200340238af500e21f4c3e584c7166901c610e805115c22ad42188460809b132c2ba40478156128c023800d0022053c067804d15e9011e04180ab001a01c4023808100e613440428b4d104611d485640ab810a01cc5944083801a14e4003800d00e2011c2658083010202140398a9d057a208a041c085000e01cc549408185da1582026c2f309a20b2c7ce84ef09f6030c41b82910e82020a023c00d0a72011c25180cf001a013404080ab029e0bcc26882cb1f3a13ec14885508103011c25180cf001a04a40a78081077a128c7ce80c31dca2ad2023c04d019e0bcc26882cb010a0044023867d1d2215d46ef4047801a0214023800d010a053c5614047825219cc1798f9d1f9e030c089804719c101360678071001a035c29c800d009a004409780e5029e2cf2072c69f01ca053c086412f89a204bc6f3837b1bc504be34f80e51bed013600680070e1204bc026814f043a2b72026c4c505da1b9c31184a31f3a0134198814f08ea0d02097c14f0029035e0678071001a14e434f808501ae3a2c74482f301ca3e747e780c3043a044c6728d9f1dca386a06bc085001a053c00a8ac2817b2a5c07a8a9c80e302140088073168a01c405e846f01ae04bc09380ff81fe2bba097cb2f024f128c83b407180e62d140038c7d00e20214593800d024e2d3c0688b3c824f2c9c094812680e30214593800700222a7c54582f500f22a348168377150e01c454240d18d8e0bcc08f83ed081a20ac3e384011f3a40b41bb8fcf07260e541cb80530ade0342093c21d1d32049c6ce412d98ca0fdc6374085810a046e0398b16821f001c60c4085810a01cc5644085821e02140678073025a046a087c085019e01cc087812d85e61344008882b106e46943a0813f0186020c83d8af48107004457b8ab700a2004457b8b091dca020a06bc0d71055043e59e84d10639035e41b821d0e82222417980d72112057c7698ae281af2d4c83d8afa810b11940678011001a01cc06b8af50986001c86a8ab5021e1a040428ef51f220aa47c7410f89a20b2c230934905160e42086c2f309a20b2c20c84fb1f3a087414580c315722b947728b0a81cb03d414a40d780e6035c5a2801115ea2d3c86a845b01ca033c039800d08322d3459e863107fa145443f8ed308c103d61b583ec81af039406784d100e6003409480d7169e43544a384611da620ac5a684a5070613c2072c0e500e609ac86a40e588de01cc59e800d00e6033c09484a121aa049c5a740d7843a2cf45a78ae10942049a067c073017b001c54c408586221a0442f407d87f21662039c14f001900ee6e98dcd00d236f2015ce731cba3cdc6eb40299bae0c04888400f86020bf46ca400d8076129c08e802b001e030c003801102e601cc03e81b10a1613c409d82a3105620b43fe8771001a02140148d3507260a1c22d87c5087634ea03ec0bd007600ac0088dd11ca239ac79b8e5700fa00ac01d80111ba202f47358f371cae001c0b984a709e220b48d491c101ad02f605e80730056001c0b9803b001e030c0088dd11ca2033c1fc8e3d01ca03ae2368e5681cb03146ee8e690ede09ac8d2926b1b1d033e253850b09e20bf44168d8f0ee237740678e5680fb0fe403e40bd80e600ac00381730076129c00780c3002237447288e6d060203942858ddd07f2395c03ec46d1c7901ce015807c80772f04015c00709d20574015800f0076030c01fc4a71f3900ee015800f000e00ec0038c19000e31ac25384cd09de004400380f5186602f4039846d1906300c62d829108b61bec63c80eb007d02f600880071866129c08687cf0fa61dc43e58ddd18d6133405e84f0821b00440038c33000e01446218183180503d62538007002230cc2a480f5190e0bd41ad810c817b0fe405e8c72821b41ec64140f5800e15240088c33094e0d6c028854918d6321c6218c0301ea186c2a740718cbe1d12015c007248600ac038410b976e0ff45d8402b89a2003c06182f3027e1e0c44891a50f9a00445d4805120f600ac5bf810b077a060c5f5410b80560ef45f7942b0bde0dd2007c00709d2003c0ae4109826a131a072c76f0ee2039499a40f5894e0474278882d106e1dc43a0919901ea4032079c0f31b1638fc93591ed285903ce25384d1016a0fe41958d9081db394c6c980b51c8103a617f854a81cb469444485b081bb3eb4102901c8193128c06e4091985a131c617403f86a20fe48a8400f801e0244268803f0192038e25384ef105646940d68d8e801f0324253809109a200fc277882d0ee2003c69e8029871a3922007c00f0192129c04884d109de20b48d4803f005200446e880cf1cd650b406bc46f1cd1033e25384d109de) (ReplayFast.packedGroup 6 0x13bc41b874100e2001c087812f0fd20072099c12500b2039401c806700e2001c0a0812f894e1344277882d03ee04bc73588291ba104be25381051a110496072803900ce129c26884ef106e1d0441691a923821b74735403980a601640728067094e134427788370e8201c401080030072043e6e884b51b8900e603882eb0392150c01c80030042019c25384d109de20dc3a0882d0ff21ecc3b8831105a60314313808902e247140f5854102de026436e810d9c9239447038e57284a12f439b8f9481cb055c038814700ce0434072810e8237315c2108c46821f30cc6358c85099a091a086c053028e019c25380e5021a043c2cd862b189e145461e410f85a6129c62b8c6f188e0a442d0410d89d21c9407ec14724da03b6642850118f10396029807100b2051c01080e480b3055c03380ed00b2129c6da80b51d4d03b602c80dd828e320a02cc067094e01641208009012a088c416877101fa037417e816d01da041e03384a704820bf40b68071201a02241008d0881fb019c111882d0ee2014c25380fd00d202d4081ce5101cf019c253807105c640340448171040232fc1868233070a039c9df40fd80ce088c416877101bb051c629808780e2051c03384a7201a02240f4405980ce051c06e808701f2374403384a700b103e625384d109de20dc3a082cd28e20bcc148816d1bed021e6298c8506be021c61940dd80ce037407e80f9094e134427788370e820b34a3884b50522371207ec0dd028e039603380fd106e1d040728c5281fb019c253843918d5039625a8c4281bb037407280f980ce129c6c780b51ca1039603384a709a213bc41b8741059a51c414883e1016a379206ec14718a630cc1488067059a014c253807101ba470c1bc860906be13ea06ec03908f220dc3a0835f20f5016626884ef105a46a48e080ec80a7055c02c8e8300b239fc274872300b20374038814700ce38f462d82cd067e429417a8e111d0202fc02940dd82ae016474180591cfe01648ed84e90e46019c253807101ba0df40558053894e0df45018e3d1bb600340298e81022239d206ec0590117051c62d405982ae0164045814700ce129c7368c871f3a134417980c3035208f202cc15700b1033e26784a70675011e26784a7008d0166045805900ce01c40a384cf094e39a464182cd01ba033c27840dd905619d441f8e2e80b3022c2678071028e019c253944b09de20ac416883723521d04053805901760c0441f816d1c6102ee62990a51909029e03384a7099e01c40a384ef106e1d044158889289607dc053883f2112272c7038e290176116c71140a798a6147c79c8093817e30ca045c15701263b34049808b00ce01c40a38e6d094e0e1c06e80a702da3b3a06ec3870522021c11e84d11909024e04580670126051c73484a7190603741f080e91d4d037607280cf87f23a9a049c4cf00ce129c277882b019e051c1f085730125033e25384cf09de20dc3a0882d23523ce48e08e6a8117022c766807109d21c8c088808b019e11e441688370ee21d040a38e6d0137019c2538071013640340448d0b040237e2045c07109d21c8c08880670116051c06384a7190639a406e8db4818f0fec74a408b899e019c253814709de20ac41688890ee2024c0078fcf2222422405580c701163742063c88906ba50ac8d284cf0d8e129c08e82d3018a189c839816500ea00d407e8425018e0eda049c4cf09de20dc3a0882b1112314c04d8371011b086461940538c66129c1be82cd099e1b1c08e82911e7226341d583911f4a1f34046809301fa014c92281650cb5029e61c80a7099602aa072c4cf094e037427881351b75022e1f084a70115037e64488291869032e64588291871031e1f380cb018e1f1c2e7843d0c26104202cc14700ce470402c8e730dba322a02cc071028e019c2538f3900b220fc62b40b39c9e09dc72e40a79916091c61c409b870e41ea02ccf3900b1021e83d91af285901f617f86c703f901b61fd926306620e9a033c157029e2f0404d814716ce019c5f6850917d601b42378bdc80db2f6407a807d17c6118c5e54067828e2d9c04d807109d20bac03384a30a622f3c05691c30bc204448e281f5010e2e8a033c07100ce01b45d1808701ca2f3a043c2f302221c245ec8beb0a1a49aa033cbef010e0b240e48543179e019c4158675107e0ef2036c2f309a20b240e481010042150c03685350165026e04d80df179e03e404d82f3014e2fb45d4807102062fac852810717dd040e0388ba90206041e36783110fd200745bf410380e22ea416183bd01be2f3c04d82f3014e2fb41678bef0cea019a06fc09b05e6029c5f684a5175201c405680df0156140c311853b16fd037e05682cf05c6072403d91c502e207ac5f785c900023d9435388030779029e5d48071014e2f3c06f80f987c203960648bd881bf128c0388003017e2fbc1de894717c6119430c40a785c602b42f083470b56471404a853106362f6204dc14716cd000e3678311014e1fa40b5867b0b92177404d8003236501f6266807c81af0c24a1a40cf89fa3a62007c2f3001d029e0538592812b090404a40b7824a1afa003c1d3000d02ae1208218813303e406f408b85e21002039c2f703f101c60398007159100366be829a800f001c04c807309a2004400680b7094e2bd45a587392381003603980ab169a)))) (q (q (ReplayFast.packedGroup 6 0x1c4004801d00ce0004010807b00750086001800f0062134403380710012129c27984f1105a00841718da51d9500860078031005200e400180671cd200846fa4029801201c40a0800f1a0d0006001800f00ce00c40388009003a129c01480ad07fe03bc061803b000200e4888403b80b237d2014c00f006201c400481c900ce00a42798309019e3b32010c4b90516388470c81091c69000e0ab8071001207242a1800f00621344033801d094e008401d800309e613c4415882d106e46943b8874108da016c6e385fb08c637b202dcddd1c4a014472c403b804201c400481c90a8600a6007803109a2019c25384f309e238bc73480311056469403385fb001e007416684630cea3b0a010c071001207242a1800f0062019c25380210612088427980c3019e3eb4738400f82ae003c014803109a2019c00e8e6b05b6110c07540298062019c038800905e612e4147805b007600a202dc067006201c400482f3018e003c26881410002006c1d78cb0807709f465f400f806201c4004801d001e000c010805b00be118c01d405f80ce00c425384d1001201c400781c90a86016c0d884f1105a1fe43d987710042000c17582d3018a189c044817103d6471429f816f0132043202dc0710012003c0108003005300c403382f3018e12e41478dc4801f01c400481c90a8600a401884d100ce129c00781b109e220ac4448e07229a39b2007c0710012003c014805b04fa00c403382f30972017c1478cc480bf029c004405b80ce016c0184029801e00c403380710012129c05f822101863e74014405b9bf237443198dc48063055c0a38c83028e314c02d80710012051c03382cd012a0244018808705c601ec000805f096a1f3c6d2812d0235017e61f8c47187a017c61d40318122019c02d80710012051c01882e3011a000617181c901e2000429e85948123019c02d80710012051c0e48543012600840018091014630aa049c06700b601c40048147012612442c28c43051e08f2049c14701250256236801c811b023425a8c49214a311a046c7cd0f9e22246d280cb229a311a02dc14718a6051c03384a709d20a44062805b011a1c9407e809518ea182c61f409580b6051c00e845701d9023602d81470176321a02dc0710012051c0e48543011a00846358c4300b601aa046c067018a051c00e8c8718e60f1422b8c7880b33b2c2368f371d6100260ab80091cd202340048ea7012a019c02c84a70b8902360048df50012023473480091d4e019c02c8009003a129c03880cd00ba49ac0648fad1d961df474a83f30ee217846ee9391067a3ac2046c0091b69022e169882d0c6e20da02cc0dd0013055c004405385fa129c88880cd1bc90026004805307c2016404580ab05fa134400e8071011a378405683ff01de030c04d813f234a0ea46fb409b803a0ffc03880ad001211b42f091c30a86205c9c883b928920acc2ce86070e0d02360648de481170bf403384a720ee05b4888882d019a1dc46f2808b020e394a045c06705fa129c88880cd1bca41dc416877100d2040a02cc15700b1021e6178c37015e30c202cc053028e314c0a3808d028e019c2539077105a1dc40438c3280a7055c007c00f003a019c06280c701d5003e00e814700ce03142368c72801b0bc4026400982ae002400683e1001e02ac6fc83291bc9003e0078067026e129c1be9077105a20dc3b887410136014a006c009001e01647368009001e022c02c806709d21c8c038800f094e003408881b10a5a11646c7405980b2019a045c009001e019c25380e500a50026045814707c203cc00480df070e0bfc62c40f3828e30ca06fc14700ce129c1be8c868117022c06f814718a5037e06f80670766039e0a38c8481cb0b4c253804c81bf037c045c0e701160bfc07240e7828e0e1a06fc4e90e4601c40888067094e037c35481b109e220ac444808b0de61164072c147183d037e83d87d30f96051c27f408b828e3162006c08b065227740068e528117259c0068d9280a7003c1be91111b2a033472a4031986e429461c401d803a39fc00e803100a6055c04580df1c7a07dc03384a7000e041474040df811638f403380c785e6016614884b880a7014c00e80310116134403881c900ce129c01080030a86009427888370e82055c6df88771c7900c600e8e7f0062019c00e80c702ae01641f082fd094e05b4740405981be016472040df848203e2063c1570062007402980c71c7a037c0558dda81bf019c25384a920ee20b43b880e71bb5031e00e8d991c7a00c417e8067018a0b4c268801d094e0a440268fa5019a39e422d8e7680bb0b3417e84d124d603343be8d751f4901660798e3a8063022c00ec15700ce00c40a3801d0eee0164734805d00e2051c3bb8067094e37d4765851d09dd01762538ecb00ba3a9a02cc01d0062037c01c806700e201640a380530eee072425384e90006150c063840309de142c41680c30ee203bc044900d0c4e374a06fc067006201c402c814700a600743bb81f7000e008406f84a71cd2041476540df9cd23b2c09a822480730be41798e088063055c029807100b2051c00e8c6d07f21ddc03384a709e220b40188c350006037a018c059003a01c40a3877700ce129c63683f909e220dc3a08c5500a231140a08c02803b055c072805300b20c440188039024a04cc03384a709a2) (q (ReplayFast.packedGroup 6 0x18e2017c0b920ed009641591a50bf62a6200ec12309ca1cbc00e803d0399008600d800f0002003400886cf06221fa4274861102b900660e485e1003205aa00ec7250bea03043958168802b0b8c0198233101650640c2400f800a0082006c005001a04ac54c80710042003c00a896b169a122453e40158042003c005801d001a0f8400a82f1165a3f3c1e993488043003457a400f803a00341f0812b09d21c2428280e10046101c88b8335001d00760068043001a0054095801b00e200740108af512d6490a010c071091e00841eb907680430f84038848f15ea0bc441591a50bf62d345a58b070042140c11987eb14f90076038802f001a0094253801d0a6e2ea200ec01d212100be0068071091e009425384a31bc21b2c74a8a7d009601a42304025801a11a41f04015800a0034095801b09d24d7c00a801b00a62f0200ec96b00910056006812b003606c40178478801b0054120800d00e2006c000801d169a01c424780f508de2cf200ec3130e1224dc1758101036619dc00e4015800a00fc0028145001a11bc01c8b45004a00345a28015009a2d3200ac015169a009607a8b3c802b003400a802480b32c6c07a8b14809b1414038402f90564694017400d800a0032014c771092d00365a5800500ba017c02d802900b2019c03891c30c46123c2f082eb05220b24848800d009a41dc14f882d105e1dc43d9873b049a1aac0b7865f03de1b840448273201a29aa033c0710052017c01c8b4500b20b2402e805b212241dc006804d105a0bbc3b887f915c212f4011909105820bac09182410a7e019c1de8b031602026431380890e6e4712033c1c9113a0bac189812301b602dc2f880d90c6a1bac03f8d4880bf001402e8a7d018a2cf202ec14500b7001401f805300b22a6436e87d30f96015a02cc01b162d014e29b8070807f006c921403b85e6128c0264039801601c201ac2d3234204c2018c0b1162900be0178a8e805301c400d8001005100ae28084cb094a29fc57182f1011613ba00dc00500e2006c0318af5003600ac386858d00e100ae03882df1e2201c4014c48f169a14045a5401b8292001400d4027891e01c200dc01b004b2b8459484e11531006e00d870d022201c200ec4e5011d006e0a4815100e2006c00e82df1e2200140058b4507c214046da4021894a05b200ec071000a29f4002800b168a132c0028b350a4a2a6200dc0051699003e0668af0800f17ec089811f05920a2c1168072800b055c000c02900e2006c0e4800500ce003c00080ad0a86001c1ff80ef0186007403d8e6b1cae3cdc6e8401d9cda13442bf8824800f01c400d81c90002150c0148005001e1344033801d004201ec003402189a2129c278882d1cd60084414802a8043072426884a709e2033c037882c8003000423a800f09a2019c2538005036213c4416802900e2006c0008021020200946d282e3000d009625384f1105a1fe472d8e4d1ca6390415f8331103a01b44138dd48043003c2688067094e00140d884f1105a1fe43b8802900e2006c09480211caa390c72e80b31c9e1054413806c8043003c2688067094e00140d884f110562224038801b000220fc7038465004d00760108e5080370014007806709a2038a003c01d1ba1001600784d100ce00042538071006200941d280ad0a0a00fc03d800507e6511417984d1007204fa002c1f709a2019c2538071000e3eb427880c3105620b441b803b234a1dc43a084f5201a466443b803500ea103c3a88005135e0a2c00d89d2807f001c033800f006200941d280710002141401f802908ea0164029805b086e01740558e9b1e6e379202cc3e11b6e016479b8da080a7016c02e82f31d3e088c045851d00a5017625380b500ba49ac6ed880d0ef9016e75484a7016a3a0202cc3f91b3100fe17982cd09a2129c08e8fad09e220ac41691a50ee213d48069199006a01d42078751000a081c362898924d6289201dc2f3094e022c0824031801e009401883f300e202b4033803f0073030c0774031874a0bcc03382cd09a2129c08e80071f5a13c4415882d234a1dc427a900d233201d401a840f0ea2001410386c714b90096018800108ea0092018c00108ea019c25384d109e220b43b8900d01123eb406184e9080603ba010c3f91c79003e0a38c5300e2003c0a381c900ce00842a180e7005200c46338f37185e09f45ff4031805201c40e4854301ce000423a84cd00ce01c40a384a709f213c44168da505c630cc03381471e6e31ca014c46f000100860338071001e051c000802108de31ac035882d1b4a0b8c6398f37186500860108475000100860338071028e0004253802508de00846378c6518ba31d4266806b00da0afc41685c9186e1dc480893928043051c635807105d6019c2538025028e0004080858509e220b43b8900d011247142e48c7318b601b4631400f801e051c629800100ce01c401085050052132c26680ab18de11bc6178f3718cd00a60388001004214140338c27005211d427c4029894e13c40148c850a3a30ca014c2f1094e13c40458c848043019c00084a700e2309c1788c6b00d620b43b88c03201a02241008c33011637746428c730e121a1200ece6b0b32395a007c14718a6051c03384a7070e309c2a9902d190d0026416883701161dc43a08ddd00a2389a001c24300f900060ab8003001e) (ReplayFast.packedGroup 6 0x20ac41b91a50e8217ec02891e08043000c24782df0a36088a00ac01500060c2400780710036072416f81490042088c4168da50046011c54e402380022d52010c0030292006c265800d00420074252802709dd00760068a80802b00240078015003a006c111846f00460bd41e2808b16a1008e58d85011631007600a800d0006424453882f506ee40b432f85ef0782299a00ac009001e006c0008b550a0211bc5a9400f80120054007801d00060c14038801b0392008c11180471056222419b81491519008e7b58023003500760048015001e006c267800d212213bc4158889066e2bf4237815e801f000c00a800900e2006c17581c9003a129c111882d0ee2189c044800f08de035400d401d8012006c00a801d1ed6008e0a48022804f20ac7698b66804700348488a7f00ee299200ec01b002a002400e83c508de00345f5401d801a2f02007d1e50b1a05c424a85d702f6013c0d583c328ee0a12004c00d000600040048bdf003a003c26784ef105620b441b88890ee21d0401182d30036189c6ee8337011203ec03880451aea17241f491e51c05008e006800917be003c26784ef105a46a44158889003a042c19b801a803b00340048bdf001e133c277882d0ee200746ee800300e2009c01182f5205a022c2f78f4719ed009e0018071039200345ef84cf09de20b418482df008e36940a48c74804700340048bdf001e133c277882d235217b200ec00f001200345ef800300e2006c00e82f5205a17bc7a3802c803b00345ef84cf09de20ac001801d177a3b4c0a48b62803b0034001800107922f1476981490105003e0048001001e006c0148eb4801f00340008be117ea03d400d400980120074011801b001e01e401380291c45009e03c83bc801f000c01384a70052088c415882d11121dc419b86271c0602240078070804f133c0158027105500ae0068116804f000c03881c9086e00340008889012e0c1479d81490101008e00d8003001210dc01180712386044400181c9000213a439186ad1c263812012c00d24850076013800d003a132c277882d0ee20024001807105d607242f080350041008e170800100e207241e691c30bc251246a4817d254e12ac32c4009801a000c01c8bcd00462d1426584ef105620b444487712352009419b807100560bd481685ef00623d1c004810a806300b4014808b19ed00b60068b7901ea2e02015c003004600345e68039168a132c277882d0ee2009403881c91056222419b91a9000200b4182802b05be042c79d8da5005f0524054402d801a00c2015c771004a00340154025801a0004024840a804700345e68023099e13bc4158889004a0bd41bb902d0cbe17bc00d8337160e000c06b81ab061201c479482eb03921b442f8863503e201040f64025801a2f3401184cf09de20b43b8802500620b8400183051e5e000c03881c9001a2f3426784ef10560c1479d81490b0d00960118025001a2f3401184cf09de20b43b8882b0057000c0a48ed300c100960068bcd099e13bc41687710061008e006803d003500860068042801f17848f2400d800a0034090800300e2006c0a28151001e008c012802b05ea00845458a9d12d6076c2528a8d0cde0af40e3402188de006c012894700060484038814502a2003c015802309961064010896b03b62c040688b048043106401091a90d8e132c57c8af3059e1b6c36c80d1031900ae5758a8f03b6251c57e40258046000c0388151001e006c0a2812100022bec5aa8a9f12d6076c2528b0d022602940b0402380e20544007866715e9003e0a28025001e008c237801b017a006c03c8071000600ac07a8b051e922aba015c01b00e2000c07b8f4915710096007801b08de0162011c00f003600045aa80f508de2d0a007c18908de051454c807100060f54593801b002a01e4265802309e220ac7698b06801b0014006800f02a2006c0a2802500a62cb45a586630d720df2012c00300e205140e482e9003604840008afb16aa2c74015802d0a050036002802502a20bb43668121000600042748071003607240a283d500560034415802f08ce049c577402f964e08ba006c00300024694444800d236a0214545402b8006000457d8b53153e1a9c0348b0c804b0014007c15100360354120800116a62c7400d814500a60b24007803b153d00360af800c803701c4002848e80070014570802f004a00fc00d812b0096006c095803f00e20014247800301ea00ac2378a79166217e404f4003803604ac01f8003000a01c424783c50099000e0029091099e015c001811880af29dc2158a74809700140259091162603a42368b0e809b123c5a68a7d169600a43228b3c8007047416482ff105620b441b87710e8241cc001831880970014038848f14e200a458a40498002001436a809c808700045f7403f800a005201ec00116862a0c014c0291bb900be0a4801a804b051400dc00500350086268928e803b000425384a117c1006e54c8ae1002a00661948b34802b00045a7400f81fe2cba006cfb7151d000600d86cf09d20034188800f00221fa417181c90002002c00a8019003a006c000802115690066367800d001e004418887e9002a006c000848f066a00940a28019005e20dc3a08b07162e00ce53e84b51695009600780110d9e003418887e9002a006c000848f160e009402b896b0b56))) (q (ReplayFast.packedGroup 5 0x4c5a6403b801200ec0ad8b168077002400e803d00762d3201ec4b7071100ee01d8008802b00740048715169a005458b803b82a6004c53e401980322b82019cb17002b056c004401380260bcc79b83b3167a11bc5a5401389660b6c00e803d003a0bcc18a801302521df43e7803f027a04fc0618033169e01049a48ab505120052019c2f302521f3c01f888d062a00ec1a486f100662b8432f9399160d0106004926d160e1174019403f89b62cd2009c4b305b600240098b4f0e1e1c4c5a58b17084e007401f87cf11a62c1c55a80a10512435201fc00900262d3c3878b4b09661c4c58b8427003a0b6c01ec7712352045436d81e1101a2b22009c6d50012004c38c803b88de2cf479b801d162e00ec5648ab521aa1bd465e8b0680770b8c01d85a703261f342b98ae080770c0426e880d111a1df41a486f1192a2b8413782c3160d004e3768b4d09660b6c004871d169600ec59e8455168a165c16a89470c46004c1f18b0680770b6c79b91cb003a21fc8d488890346501c583402f801a49ac0174039829e008a007c001001d00860a380348027056c01040018002004a01bc0011d7500d60008c7e806300046b3402f80023a8a016c0011d5900ae0008e2a80530004762401d803a2bd2013c31127dd00960008e63003700040ac80131d8e000400d815917ce37bc79b8eac803711bc00d402380022f9a010c0011bdd006e000801b02b23b1200dc001003600840ac8ec6804300740108159028e000414891c1110e1d0443b8c7e804300040ac8be6803b00040ac8dee803700040ac8012802b3b9486a4011800233fa007c0011d8d00360008db08017054c004c001168d00160008ec88007398c000c0150012129c01f80010022000c0e480050036002c19b888d0ee2403404491bb1569002e000801100060724002800b001a0c3c0078b0680130014004401580020044001800500c62c5a007c2e3036e18142b8914312c9003600080050022000c0318024800300140008af48013003453e4001800a0024007801500060004038801b0016072400e8223105622240118027060a008479d802e804f006c00e8223105622240118337105a009c2808d75006e11bc704402780360074111882b1112008c19b8e308047007400d8223105622248d280710016000401180211c7217ec0174023803a006c11188370e82008c280846f000238dc0288e708047000473980511c71007600d84cb000601c40e4800d0046009c182801d094a13bc41588891e760cdc0a48b5e804f008c00d84cb001a009c25284ef1056222419b83bc804f2f1403c8bb68047006c265800d00022ee45fa84a509de) (q (ReplayFast.packedGroup 4 0xdc26a8009005619bc0019417001e053c0118889064600c2005c005000e00640a78003028e00d4004802b004618cc232802880130064010800b0072006400481290049002600380390032000c1198021006a0bcc01380150012001426e882506ba1bcc32f9399040a003200ac007001e22344448014804f001c013800e80130f4c00440278efa469400ac35906460b8c0184009800e003c0a780230966051c01a89fb006e135c00c800305e60b3c11982410052002420f80651072004431180d308fe0052010c147000d00660ab8006802f1df4017400b80160572009c2e3046e18ec12b400982b2004c0048023005a0154223802b003a00440698289002b003410e80308027056401040098252056401c4007800e2a640a58008800f00240ad801300122c5c0038b4f001629f400a8b4b05220f1418b8b4508aa2cf200ac4730011001e0038b4508be0022003c009162e0bcc009800b14fa001c5a583b3052209e42238b4d160e2cf4385819b159243540aa838b1651001e0058a7d0012137c009832d0e1e2c1c0b3843f0cbe2cf43818027054e2b8400b80070d8a2d32009c03300262d3c00a8b4b001629f43198b07003a2ad465e8018802700240ad8153162e29f40098009003a00ec00a8b4b05ce19441b98b3d160e015422f8b448027) (ReplayFast.packedGroup 3 0x702b2001c0a3800f029e008c259800b003a006400182cf001200ac1778017000200a4469801f131a1f3c0f0880d0061000600880050002053c01a8023001600744548014800300640a780350046002c00e800f0002000c0068011043a00c4454813905c605e42b4802f0026168c3be85d90ee21e8c2b640178032053c01a8023001600740078003000a0024015828f005200444548015001a0874018880d002d00560078009005609f40188323234a17ec01b867f0cf20992005c0190072000c1208129003500160038157000a002c01b84d5001200ac3378003282e2234007814f0046006c40680050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39831 : (runProg 6 (evenMask 217) (s39831,get4 s39831 0) p39831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h56 h64 h76 h80 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,Z6414,(R u1 Z3 1)⟩,⟨(R u24 Z1155 24),Z4568,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2071,(R Z5203 u20 20),Z2071,Z2071⟩,⟨Z2831,(R Z5655 u103 103),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z226 65),Z3874,Z6596,(R u65 Z226 65)⟩,⟨(R Z1408 u92 92),(R Z4766 u8 8),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2313 109),Z5306,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3032,(R (R Z5784 u56 56) u120 120),Z3032,Z3032⟩⟩,⟨⟨Z469,Z4232,(R (R Z6862 u64 64) u68 68),Z469⟩,⟨(R u29 Z1569 29),(R Z4840 u8 8),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2476 80),(R Z5409 u20 20),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3259,(R (R Z5988 u68 68) u92 92),Z3259,Z3259⟩⟩,⟨⟨Z924,(R (R Z4406 u56 56) u120 120),(R Z7811 u64 64),Z924⟩,⟨Z1847,(R Z5086 u20 20),Z1847,Z1847⟩,⟨(R u113 Z2605 113),Z5526,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3464,(R Z6178 u74 74),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R Z6494 u92 92),(R u65 Z27 65)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R (R Z4636 u56 56) u103 103) u120 120),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z2145,Z5225,Z2145,Z2145⟩,⟨Z2942,(R Z5684 u103 103),Z2942,Z2942⟩⟩,⟨⟨Z277,(R Z3990 u8 8),(R Z6627 u64 64),Z277⟩,⟨(R u29 Z1475 29),(R (R Z4784 u8 8) u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2330 45),(R Z5328 u20 20),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3054,(R Z5827 u103 103),Z3054,Z3054⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4275 u20 20),(R (R Z7271 u64 64) u74 74),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z4864 u8 8) u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z5439 u56 56) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3314 u120 120),(R Z6019 u68 68),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z969,Z4443,Z969,Z969⟩,⟨(R u109 Z1906 109),Z5108,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2662,(R Z5559 u103 103),Z2662,Z2662⟩,⟨Z3525,(R Z6222 u74 74),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R (R Z6530 u64 64) u92 92),(R u65 Z67 65)⟩,⟨Z1307,Z4684,Z1307,Z1307⟩,⟨Z2209,Z5253,Z2209,Z2209⟩,⟨Z2982,Z5715,Z2982,Z2982⟩⟩,⟨⟨Z299,(R Z4028 u8 8),Z6681,Z299⟩,⟨(R u93 Z1497 93),(R Z4803 u8 8),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),(R Z5360 u20 20),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3100 u92 92),(R (R Z5859 u56 56) u120 120),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z750,Z4320,Z7543,Z750⟩,⟨Z1753,(R Z4887 u8 8),Z1753,Z1753⟩,⟨(R u49 Z2525 49),Z5462,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3339,Z6062,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4487,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1962,(R (R Z5144 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z5591,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3586,(R Z6274 u75 75),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,Z6564,(R u65 Z127 65)⟩,⟨Z1360,Z4727,Z1360,Z1360⟩,⟨(R u108 Z2276 108),(R Z5277 u103 103),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3000,Z5740,Z3000,Z3000⟩⟩,⟨⟨(R Z350 u103 103),Z4164,(R Z6711 u64 64),(R Z350 u103 103)⟩,⟨(R u93 Z1530 93),(R (R (R Z4822 u8 8) u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2420 109),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3201,Z5939,Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4372,Z7735,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1817 u103 103),Z5062,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),(R (R Z5495 u56 56) u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3413,(R Z6106 u75 75),Z3413,Z3413⟩⟩,⟨⟨(R u24 Z1111 24),Z4528,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1987,Z5177,Z1987,Z1987⟩,⟨Z2780,(R (R Z5621 u56 56) u120 120),Z2780,Z2780⟩,⟨Z3639,Z6370,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3703,Z6426,(R u1 Z11 1)⟩,⟨Z1174,Z4580,Z1174,Z1174⟩,⟨(R (R Z2081 u103 103) u120 120),Z5209,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R Z2837 u103 103) u120 120),Z5660,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z247,Z3880,Z6606,Z247⟩,⟨(R Z1412 u75 75),(R Z4770 u8 8),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2317 109),Z5310,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3038,(R (R Z5798 u56 56) u120 120),Z3038,Z3038⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4240 u56 56) u120 120),Z6951,(R Z480 u12 12)⟩,⟨(R u93 Z1590 93),(R Z4846 u8 8),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3291,(R Z5995 u68 68),Z3291,Z3291⟩⟩,⟨⟨Z929,Z4413,Z7835,Z929⟩,⟨(R u108 Z1855 108),Z5091,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2615 113),Z5531,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3489,(R (R Z6192 u74 74) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R Z6502 u92 92),(R u65 Z34 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),Z4652,(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨(R Z2157 u44 44),Z5234,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2958,(R (R Z5694 u56 56) u120 120),Z2958,Z2958⟩⟩,⟨⟨Z286,(R Z3995 u8 8),Z6658,Z286⟩,⟨(R u93 Z1485 93),(R (R Z4789 u8 8) u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R Z5342 u20 20),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R (R Z5833 u56 56) u103 103) u120 120),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z671,(R Z4296 u20 20),(R Z7323 u75 75),Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z4872 u8 8) u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),(R Z5446 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3318,(R (R Z6026 u64 64) u68 68),Z3318,Z3318⟩⟩,⟨⟨Z979,Z4452,Z979,Z979⟩,⟨Z1931,(R (R Z5123 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2670,(R (R Z5568 u56 56) u120 120),Z2670,Z2670⟩,⟨Z3547,(R (R Z6232 u64 64) u74 74),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3797,Z6536,Z88⟩,⟨Z1323,(R (R Z4693 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u108 Z2217 108),Z5257,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2987,(R (R Z5721 u56 56) u120 120),Z2987,Z2987⟩⟩,⟨⟨Z317,(R (R (R Z4036 u8 8) u56 56) u120 120),(R Z6686 u64 64),Z317⟩,⟨(R u29 Z1501 29),(R (R (R Z4809 u8 8) u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,(R (R (R Z5369 u20 20) u56 56) u120 120),Z2382,Z2382⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z5865 u56 56) u120 120),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4334,Z7599,(R u80 (R u76 Z809 76) 80)⟩,⟨Z1761,(R Z4896 u8 8),Z1761,Z1761⟩,⟨(R u49 Z2529 49),(R (R Z5469 u56 56) u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3353,Z6078,Z3353,Z3353⟩⟩,⟨⟨(R u93 Z1070 93),Z4496,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1967,Z5148,Z1967,Z1967⟩,⟨Z2734,Z5598,Z2734,Z2734⟩,⟨Z3596,(R Z6282 u75 75),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3852,(R Z6568 u64 64),(R (R Z163 u8 8) u12 12)⟩,⟨Z1367,(R Z4753 u8 8),Z1367,Z1367⟩,⟨(R u108 Z2280 108),(R Z5286 u103 103),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3011,(R (R Z5747 u56 56) u120 120),Z3011,Z3011⟩⟩,⟨⟨Z383,Z4180,(R (R Z6770 u68 68) u75 75),Z383⟩,⟨(R u93 Z1534 93),(R Z4826 u8 8),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,(R (R Z5391 u20 20) u103 103),Z2435,Z2435⟩,⟨Z3208,(R Z5954 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4380,(R Z7747 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1822,Z5070,Z1822,Z1822⟩,⟨(R u49 Z2577 49),(R (R Z5503 u56 56) u120 120),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3424,(R Z6126 u92 92),Z3424,Z3424⟩⟩,⟨⟨Z1140,Z4536,Z1140,Z1140⟩,⟨Z1994,Z5186,Z1994,Z1994⟩,⟨(R Z2784 u120 120),Z5637,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3645,Z6380,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,Z6434,(R u65 Z19 65)⟩,⟨(R Z1195 u88 88),Z4600,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2107,Z5213,Z2107,Z2107⟩,⟨(R u49 Z2895 49),(R (R Z5668 u56 56) u120 120),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z264,Z3885,Z6614,Z264⟩,⟨Z1426,(R Z4774 u8 8),Z1426,Z1426⟩,⟨(R u109 Z2321 109),(R Z5317 u20 20),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3045,Z5804,Z3045,Z3045⟩⟩,⟨⟨Z528,(R Z4254 u20 20),Z7029,Z528⟩,⟨(R u93 Z1594 93),(R Z4850 u8 8),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2492 49),(R Z5417 u20 20),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3297,(R Z6006 u68 68),Z3297,Z3297⟩⟩,⟨⟨Z934,Z4424,Z7846,Z934⟩,⟨(R Z1867 u68 68),Z5095,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2628,Z5539,Z2628,Z2628⟩,⟨Z3496,(R Z6202 u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R Z6514 u92 92),(R u1 Z38 1)⟩,⟨Z1278,Z4664,Z1278,Z1278⟩,⟨(R u108 Z2173 108),Z5240,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2965,(R (R Z5703 u56 56) u120 120),Z2965,Z2965⟩⟩,⟨⟨Z291,(R Z4001 u8 8),Z6666,Z291⟩,⟨(R u93 Z1489 93),(R (R Z4793 u8 8) u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),(R Z5350 u20 20),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u108 Z3081 108),(R (R Z5847 u56 56) u120 120),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4303 u20 20),Z7493,(R Z695 u16 16)⟩,⟨Z1723,(R (R Z4876 u8 8) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2516 113),Z5452,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3323,Z6032,Z3323,Z3323⟩⟩,⟨⟨Z984,Z4464,Z984,Z984⟩,⟨Z1943,Z5131,Z1943,Z1943⟩,⟨(R Z2677 u120 120),(R (R Z5577 u56 56) u120 120),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3559,(R (R Z6252 u75 75) u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,Z6548,(R u1 Z92 1)⟩,⟨Z1342,Z4700,Z1342,Z1342⟩,⟨(R u108 Z2223 108),Z5261,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2991,(R (R (R Z5728 u56 56) u103 103) u120 120),Z2991,Z2991⟩⟩,⟨⟨(R Z323 u8 8),Z4132,Z6694,(R Z323 u8 8)⟩,⟨(R u29 Z1505 29),(R Z4813 u8 8),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),(R Z5376 u20 20),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z5875 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4341,(R Z7697 u92 92),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1770,(R Z4901 u8 8),Z1770,Z1770⟩,⟨(R u113 Z2549 113),Z5478,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3372,Z6086,Z3372,Z3372⟩⟩,⟨⟨(R u93 Z1083 93),Z4504,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1973,Z5162,Z1973,Z1973⟩,⟨(R Z2756 u56 56),(R (R Z5604 u56 56) u120 120),(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3616,(R (R Z6292 u64 64) u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3857,Z6580,(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1376,(R Z4757 u8 8),Z1376,Z1376⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5291 u103 103),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3021,Z5751,Z3021,Z3021⟩⟩,⟨⟨Z406,Z4196,(R Z6840 u68 68),Z406⟩,⟨(R u29 Z1555 29),(R (R Z4830 u8 8) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5396 u20 20) u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),(R (R Z5962 u68 68) u74 74),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z904 u20 20),Z4384,(R Z7767 u64 64),(R Z904 u20 20)⟩,⟨Z1830,(R Z5075 u20 20),Z1830,Z1830⟩,⟨(R u49 Z2587 49),Z5507,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3452,Z6140,Z3452,Z3452⟩⟩,⟨⟨(R Z1145 u88 88),Z4545,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2001,Z5190,Z2001,Z2001⟩,⟨Z2801,Z5644,Z2801,Z2801⟩,⟨Z3656,Z6392,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,Z6442,(R u65 Z23 65)⟩,⟨(R Z1199 u88 88),Z4612,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5218 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),Z5677,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3922,Z6622,(R Z269 u8 8)⟩,⟨(R u29 Z1469 29),(R (R (R Z4780 u8 8) u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),(R Z5324 u20 20),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3049,(R (R Z5813 u56 56) u120 120),Z3049,Z3049⟩⟩,⟨⟨(R Z536 u12 12),(R Z4263 u20 20),Z7165,(R Z536 u12 12)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4856 u8 8),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2498 49),(R (R Z5427 u56 56) u120 120),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3309,(R Z6012 u68 68),Z3309,Z3309⟩⟩,⟨⟨(R Z960 u20 20),Z4431,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u45 Z1885 45),Z5100,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z5547 u56 56) u120 120),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3503,(R Z6214 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R Z6522 u92 92),(R u1 Z42 1)⟩,⟨(R u93 Z1292 93),Z4676,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2203,Z5246,Z2203,Z2203⟩,⟨Z2973,Z5707,Z2973,Z2973⟩⟩,⟨⟨Z295,(R Z4016 u8 8),Z6674,Z295⟩,⟨(R u93 Z1493 93),(R (R Z4797 u8 8) u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),(R Z5356 u20 20),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3089,Z5852,Z3089,Z3089⟩⟩,⟨⟨Z741,Z4315,(R Z7538 u64 64),Z741⟩,⟨Z1736,(R (R Z4881 u8 8) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2521 113),Z5457,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3331,Z6046,Z3331,Z3331⟩⟩,⟨⟨Z1019,Z4471,Z1019,Z1019⟩,⟨Z1951,Z5137,Z1951,Z1951⟩,⟨Z2681,(R (R Z5583 u56 56) u120 120),Z2681,Z2681⟩,⟨Z3575,(R Z6260 u75 75),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3821,Z6556,(R u1 Z102 1)⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R Z4715 u56 56) u120 120),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 Z2271 108),Z5267,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2996,Z5735,Z2996,Z2996⟩⟩,⟨⟨Z343,Z4144,Z6704,Z343⟩,⟨(R u29 Z1509 29),(R Z4817 u8 8),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2396 45),(R Z5380 u20 20),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3181 u64 64),Z5899,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4357,(R Z7725 u92 92),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1812 u103 103),Z5058,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2553 113),(R (R Z5490 u56 56) u120 120),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3384,Z6094,Z3384,Z3384⟩⟩,⟨⟨(R u24 Z1107 24),Z4512,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1980,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1980,Z1980⟩,⟨Z2770,Z5608,Z2770,Z2770⟩,⟨Z3632,Z6362,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3861,Z6588,(R u1 Z201 1)⟩,⟨Z1383,(R Z4761 u8 8),Z1383,Z1383⟩,⟨(R u45 Z2297 45),(R (R Z5299 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3028,(R Z5762 u103 103),Z3028,Z3028⟩⟩,⟨⟨(R u65 Z452 65),Z4208,(R Z6850 u68 68),(R u65 Z452 65)⟩,⟨(R u29 Z1565 29),(R Z4836 u8 8),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2470 80),(R Z5403 u20 20),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3245,(R Z5974 u68 68),Z3245,Z3245⟩⟩,⟨⟨Z920,(R Z4392 u103 103),(R Z7786 u64 64),Z920⟩,⟨(R Z1839 u44 44),(R Z5081 u20 20),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2591 49),(R (R Z5517 u56 56) u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3458,Z6154,Z3458,Z3458⟩⟩,⟨⟨(R u24 Z1149 24),Z4556,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2035,(R Z5196 u20 20),Z2035,Z2035⟩,⟨Z2807,(R (R Z5649 u56 56) u120 120),Z2807,Z2807⟩,⟨Z3672,(R Z6406 u92 92),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,Z6416,(R u1 Z4 1)⟩,⟨(R u24 Z1157 24),(R (R Z4573 u56 56) u120 120),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z5204 u20 20) u56 56) u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z2834 u103 103) u120 120),Z5656,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R Z6598 u64 64),(R u65 Z227 65)⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z4767 u8 8),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2314 109),(R (R Z5307 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3034,(R (R Z5785 u56 56) u120 120),Z3034,Z3034⟩⟩,⟨⟨Z476,Z4233,(R (R Z6873 u64 64) u68 68),Z476⟩,⟨(R u93 Z1580 93),(R (R Z4841 u8 8) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2477 80),(R Z5410 u20 20),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3260,(R Z5990 u68 68),Z3260,Z3260⟩⟩,⟨⟨Z925,(R (R Z4407 u56 56) u120 120),(R Z7814 u64 64),Z925⟩,⟨(R u108 Z1849 108),(R Z5087 u20 20),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2612 113),Z5527,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3465,(R Z6180 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,(R Z6496 u92 92),(R u65 Z28 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R Z4640 u103 103),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨Z2146,Z5228,Z2146,Z2146⟩,⟨Z2946,(R (R Z5689 u56 56) u120 120),Z2946,Z2946⟩⟩,⟨⟨Z281,(R Z3991 u8 8),(R Z6628 u64 64),Z281⟩,⟨(R u29 Z1476 29),(R (R Z4785 u8 8) u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2331 45),(R Z5329 u20 20),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3056,(R (R (R Z5828 u56 56) u103 103) u120 120),Z3056,Z3056⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4276 u20 20),(R Z7285 u74 74),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4866 u8 8),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z5442,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3315 u120 120),(R Z6020 u68 68),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z970,Z4444,Z970,Z970⟩,⟨(R Z1920 u103 103),(R (R Z5111 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2663,(R Z5561 u103 103),Z2663,Z2663⟩,⟨Z3540,(R Z6224 u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R (R Z6531 u64 64) u92 92),(R u65 Z68 65)⟩,⟨Z1310,Z4688,Z1310,Z1310⟩,⟨(R Z2210 u44 44),(R (R Z5254 u56 56) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2983,Z5716,Z2983,Z2983⟩⟩,⟨⟨Z300,(R Z4032 u8 8),Z6682,Z300⟩,⟨(R u93 Z1498 93),(R Z4804 u8 8),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),(R Z5361 u20 20),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3105,Z5861,Z3105,Z3105⟩⟩,⟨⟨(R Z776 u75 75),Z4324,Z7544,(R Z776 u75 75)⟩,⟨Z1756,(R Z4888 u8 8),Z1756,Z1756⟩,⟨(R u49 Z2526 49),Z5463,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3341,Z6066,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4488,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1963,Z5145,Z1963,Z1963⟩,⟨(R u113 Z2714 113),Z5593,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3589,(R Z6276 u75 75),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3843,(R Z6565 u64 64),(R u65 Z130 65)⟩,⟨Z1363,Z4728,Z1363,Z1363⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z5281 u56 56) u120 120),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3005,(R (R Z5743 u56 56) u120 120),Z3005,Z3005⟩⟩,⟨⟨(R Z351 u103 103),Z4168,(R Z6712 u64 64),(R Z351 u103 103)⟩,⟨(R u93 Z1531 93),(R Z4823 u8 8),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),(R Z5387 u20 20),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3205,Z5942,Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4373,(R Z7740 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1818,Z5066,Z1818,Z1818⟩,⟨(R u113 Z2558 113),Z5496,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3417,Z6114,Z3417,Z3417⟩⟩,⟨⟨Z1114,Z4529,Z1114,Z1114⟩,⟨Z1989,(R (R Z5179 u56 56) u120 120),Z1989,Z1989⟩,⟨(R Z2781 u120 120),(R Z5625 u103 103),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3641,Z6371,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3706,Z6428,(R u1 Z15 1)⟩,⟨Z1186,Z4588,Z1186,Z1186⟩,⟨(R Z2082 u120 120),Z5210,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z2838 u103 103) u120 120),Z5661,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z255,Z3881,Z6608,Z255⟩,⟨Z1414,(R Z4771 u8 8),Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z5312,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3042,Z5800,Z3042,Z3042⟩⟩,⟨⟨(R Z483 u12 12),Z4244,(R Z7000 u64 64),(R Z483 u12 12)⟩,⟨(R u93 Z1591 93),(R Z4847 u8 8),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2481 80),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3293,(R Z5996 u68 68),Z3293,Z3293⟩⟩,⟨⟨Z931,Z4416,(R Z7841 u64 64),Z931⟩,⟨Z1856,Z5092,Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z5532,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3491,(R Z6194 u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3758,(R Z6504 u92 92),Z35⟩,⟨Z1254,Z4656,Z1254,Z1254⟩,⟨(R Z2158 u44 44),Z5235,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2959,(R (R Z5698 u56 56) u120 120),Z2959,Z2959⟩⟩,⟨⟨Z288,(R Z3996 u8 8),Z6660,Z288⟩,⟨(R u93 Z1486 93),(R (R Z4790 u8 8) u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),(R Z5343 u20 20),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R (R Z5834 u56 56) u103 103) u120 120),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z688,(R (R (R Z4297 u20 20) u56 56) u120 120),(R (R Z7361 u64 64) u75 75),Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4873 u8 8),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),Z5447,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3319,(R (R Z6027 u64 64) u68 68),Z3319,Z3319⟩⟩,⟨⟨Z980,(R (R Z4456 u56 56) u120 120),Z980,Z980⟩,⟨Z1936,Z5126,Z1936,Z1936⟩,⟨Z2674,Z5569,Z2674,Z2674⟩,⟨Z3550,(R Z6238 u75 75),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,Z6538,(R u1 Z89 1)⟩,⟨Z1327,(R (R Z4694 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u108 Z2218 108),Z5258,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2988,Z5722,Z2988,Z2988⟩⟩,⟨⟨Z318,(R Z4040 u8 8),(R Z6688 u64 64),Z318⟩,⟨(R u29 Z1502 29),(R Z4810 u8 8),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),(R Z5373 u20 20),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z5869 u56 56) u120 120),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4336,(R Z7611 u64 64),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1762,(R (R (R Z4898 u8 8) u56 56) u120 120),Z1762,Z1762⟩,⟨(R u49 Z2530 49),Z5474,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3355,Z6080,Z3355,Z3355⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4497 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,(R (R Z5153 u56 56) u120 120),Z1969,Z1969⟩,⟨Z2742,Z5599,Z2742,Z2742⟩,⟨Z3613,(R Z6286 u75 75),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3854,Z6570,(R (R Z164 u8 8) u20 20)⟩,⟨Z1368,(R Z4754 u8 8),Z1368,Z1368⟩,⟨(R u108 Z2282 108),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3016,(R (R Z5748 u56 56) u120 120),Z3016,Z3016⟩⟩,⟨⟨(R u80 Z388 80),Z4184,(R Z6798 u68 68),(R u80 Z388 80)⟩,⟨(R u93 Z1535 93),(R Z4827 u8 8),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3209,(R Z5956 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4381,(R Z7758 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1824,Z5071,Z1824,Z1824⟩,⟨(R u49 Z2578 49),(R (R Z5504 u56 56) u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3427,Z6130,Z3427,Z3427⟩⟩,⟨⟨(R Z1142 u88 88),(R (R Z4537 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1995,(R (R Z5187 u56 56) u120 120),Z1995,Z1995⟩,⟨Z2785,(R (R Z5639 u56 56) u120 120),Z2785,Z2785⟩,⟨Z3647,Z6382,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,Z6436,(R u65 Z20 65)⟩,⟨(R Z1196 u88 88),Z4602,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),(R Z5214 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2907 49),Z5669,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z265,Z3886,Z6616,Z265⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z4775 u8 8),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2322 109),(R Z5318 u20 20),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3046,(R (R Z5807 u56 56) u120 120),Z3046,Z3046⟩⟩,⟨⟨Z531,(R Z4256 u20 20),Z7087,Z531⟩,⟨(R u93 Z1595 93),(R (R Z4851 u8 8) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2493 49),Z5418,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3300,(R Z6007 u68 68),Z3300,Z3300⟩⟩,⟨⟨Z936,Z4427,(R Z7848 u64 64),Z936⟩,⟨(R u45 Z1873 45),Z5096,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2642,Z5540,Z2642,Z2642⟩,⟨Z3498,(R Z6204 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R Z6516 u92 92),(R u1 Z39 1)⟩,⟨(R u93 Z1281 93),Z4668,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2176 108),(R (R Z5243 u56 56) u120 120),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2968,(R (R Z5704 u56 56) u120 120),Z2968,Z2968⟩⟩,⟨⟨Z292,(R Z4004 u8 8),Z6668,Z292⟩,⟨(R u93 Z1490 93),(R (R Z4794 u8 8) u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),(R Z5351 u20 20),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3083,(R (R Z5848 u56 56) u120 120),Z3083,Z3083⟩⟩,⟨⟨(R u80 Z712 80),(R Z4308 u20 20),(R Z7514 u92 92),(R u80 Z712 80)⟩,⟨Z1733,(R (R Z4877 u8 8) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2517 113),Z5453,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3326,(R Z6034 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z985,Z4465,Z985,Z985⟩,⟨Z1945,(R (R Z5134 u56 56) u120 120),Z1945,Z1945⟩,⟨Z2678,Z5578,Z2678,Z2678⟩,⟨Z3564,(R Z6254 u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,Z6550,(R u1 Z99 1)⟩,⟨Z1351,Z4708,Z1351,Z1351⟩,⟨(R Z2241 u75 75),(R (R Z5264 u56 56) u120 120),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2993,(R Z5730 u103 103),Z2993,Z2993⟩⟩,⟨⟨Z329,Z4133,Z6696,Z329⟩,⟨(R u29 Z1506 29),(R Z4814 u8 8),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2393 45),(R Z5377 u20 20),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z5879,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4344,(R (R Z7704 u64 64) u92 92),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1787,(R Z4902 u8 8),Z1787,Z1787⟩,⟨(R u113 Z2550 113),Z5479,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3373,Z6088,Z3373,Z3373⟩⟩,⟨⟨Z1095,Z4505,Z1095,Z1095⟩,⟨Z1974,Z5163,Z1974,Z1974⟩,⟨(R Z2757 u56 56),Z5605,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3618,Z6350,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z194,Z3858,Z6582,Z194⟩,⟨Z1380,(R Z4758 u8 8),Z1380,Z1380⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z5294 u56 56) u120 120),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3023,Z5752,Z3023,Z3023⟩⟩,⟨⟨(R u1 Z408 1),Z4197,(R Z6842 u68 68),(R u1 Z408 1)⟩,⟨(R u29 Z1556 29),(R Z4831 u8 8),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z5399 u20 20) u56 56) u120 120),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R Z3235 u64 64),(R (R Z5964 u68 68) u74 74),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4385,(R Z7768 u64 64),(R Z906 u20 20)⟩,⟨Z1831,(R Z5076 u20 20),Z1831,Z1831⟩,⟨(R u49 Z2588 49),Z5508,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3454,Z6146,Z3454,Z3454⟩⟩,⟨⟨Z1146,Z4549,Z1146,Z1146⟩,⟨Z2030,Z5191,Z2030,Z2030⟩,⟨Z2802,Z5646,Z2802,Z2802⟩,⟨Z3661,Z6394,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,Z6444,(R u65 Z24 65)⟩,⟨Z1200,(R Z4624 u103 103),Z1200,Z1200⟩,⟨(R u109 Z2128 109),Z5219,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2933 113),Z5678,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z3984 u8 8),Z6624,(R Z270 u8 8)⟩,⟨(R u29 Z1471 29),(R Z4781 u8 8),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),(R Z5325 u20 20),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3050,(R (R (R Z5819 u56 56) u103 103) u120 120),Z3050,Z3050⟩⟩,⟨⟨Z618,(R Z4264 u20 20),(R Z7207 u74 74),Z618⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z4857 u8 8),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2502 49),Z5432,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3311 u120 120),(R Z6014 u68 68),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z962,Z4432,Z962,Z962⟩,⟨(R u45 Z1886 45),Z5101,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2652 u20 20),Z5552,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3505,(R Z6216 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R Z6524 u92 92),(R u1 Z43 1)⟩,⟨(R u93 Z1293 93),(R (R Z4677 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2204,Z5249,Z2204,Z2204⟩,⟨Z2976,(R Z5709 u103 103),Z2976,Z2976⟩⟩,⟨⟨Z296,(R (R Z4017 u8 8) u103 103),Z6676,Z296⟩,⟨(R u93 Z1494 93),(R (R Z4798 u8 8) u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),(R Z5357 u20 20),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u108 Z3090 108),(R (R Z5853 u56 56) u120 120),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z746 u16 16),Z4316,Z7540,(R Z746 u16 16)⟩,⟨Z1737,(R (R Z4882 u8 8) u103 103),Z1737,Z1737⟩,⟨Z2522,Z5458,Z2522,Z2522⟩,⟨Z3333,Z6050,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4475,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1956,(R Z5140 u103 103),Z1956,Z1956⟩,⟨(R u49 Z2682 49),Z5584,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3581,(R Z6262 u75 75),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,Z6558,(R u1 Z103 1)⟩,⟨(R (R Z1357 u74 74) u92 92),(R (R Z4716 u56 56) u120 120),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5273 u56 56) u120 120),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2997,Z5736,Z2997,Z2997⟩⟩,⟨⟨Z347,Z4148,(R Z6706 u64 64),Z347⟩,⟨(R u29 Z1510 29),(R (R Z4818 u8 8) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2397 45),(R Z5381 u20 20),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3182 u64 64),Z5903,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4360,(R (R Z7731 u64 64) u92 92),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1813 u103 103),Z5059,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2554 113),Z5491,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3385,(R Z6098 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u24 Z1108 24),Z4520,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1983,(R Z5171 u103 103),Z1983,Z1983⟩,⟨Z2777,(R (R Z5613 u56 56) u120 120),Z2777,Z2777⟩,⟨Z3633,Z6366,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3866,Z6590,(R u1 Z206 1)⟩,⟨Z1401,(R Z4763 u8 8),Z1401,Z1401⟩,⟨(R u45 Z2298 45),Z5301,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3029,(R (R (R Z5764 u56 56) u103 103) u120 120),Z3029,Z3029⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4216,(R (R Z6855 u64 64) u68 68),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1566 29),(R Z4837 u8 8),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2471 80),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3246,(R Z5978 u68 68),Z3246,Z3246⟩⟩,⟨⟨Z921,Z4401,Z7789,Z921⟩,⟨(R Z1842 u44 44),(R Z5082 u20 20),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2602 113),Z5522,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3460,Z6156,Z3460,Z3460⟩⟩,⟨⟨(R u24 Z1151 24),(R Z4558 u103 103),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2041,(R Z5197 u20 20),Z2041,Z2041⟩,⟨(R Z2809 u56 56),Z5651,(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3675,(R Z6408 u92 92),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,Z6418,(R u1 Z7 1)⟩,⟨(R u24 Z1158 24),(R (R Z4576 u56 56) u120 120),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2078 u103 103),(R Z5205 u20 20),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2835 u120 120),Z5658,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R Z6599 u64 64),(R u65 Z233 65)⟩,⟨(R (R Z1410 u75 75) u92 92),(R (R Z4768 u8 8) u20 20),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2315 109),(R (R Z5308 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3035,(R (R (R Z5792 u56 56) u103 103) u120 120),Z3035,Z3035⟩⟩,⟨⟨Z477,Z4236,(R Z6876 u68 68),Z477⟩,⟨(R u93 Z1581 93),(R Z4842 u8 8),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2478 108),(R Z5411 u20 20),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3261,(R Z5992 u68 68),Z3261,Z3261⟩⟩,⟨⟨Z926,(R (R Z4408 u56 56) u120 120),(R Z7816 u64 64),Z926⟩,⟨Z1850,Z5089,Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R (R Z5528 u56 56) u120 120),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3467,(R Z6182 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R Z6498 u92 92),(R u65 Z30 65)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z4641 u103 103),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2154,Z5230,Z2154,Z2154⟩,⟨Z2952,Z5690,Z2952,Z2952⟩⟩,⟨⟨Z283,(R Z3992 u8 8),Z6654,Z283⟩,⟨(R u29 Z1483 29),(R (R Z4787 u8 8) u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2332 45),(R Z5330 u20 20),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3061,(R Z5829 u103 103),Z3061,Z3061⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4280 u20 20),(R (R Z7291 u64 64) u74 74),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4868 u8 8) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),Z5443,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3316 u120 120),(R Z6022 u68 68),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z971,Z4447,Z971,Z971⟩,⟨Z1924,Z5113,Z1924,Z1924⟩,⟨Z2664,(R (R (R Z5562 u56 56) u103 103) u120 120),Z2664,Z2664⟩,⟨Z3545,(R Z6226 u74 74),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R (R Z6532 u64 64) u92 92),(R u65 Z71 65)⟩,⟨Z1321,Z4691,Z1321,Z1321⟩,⟨(R Z2211 u44 44),Z5255,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2984,(R Z5717 u103 103),Z2984,Z2984⟩⟩,⟨⟨Z314,(R (R (R Z4033 u8 8) u56 56) u120 120),Z6683,Z314⟩,⟨(R u93 Z1499 93),(R (R Z4805 u8 8) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2365 109),(R Z5362 u20 20),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z5863 u56 56) u120 120),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4328,(R Z7545 u64 64),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1759,(R (R (R Z4890 u8 8) u56 56) u120 120),Z1759,Z1759⟩,⟨(R u49 Z2527 49),Z5464,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3351,Z6068,Z3351,Z3351⟩⟩,⟨⟨(R u29 Z1044 29),Z4491,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1964,Z5146,Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R (R Z5594 u56 56) u120 120),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3591,(R Z6278 u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3847,(R Z6566 u64 64),(R (R Z139 u68 68) u75 75)⟩,⟨Z1364,(R Z4751 u8 8),Z1364,Z1364⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5283,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3006,Z5744,Z3006,Z3006⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4175 u56 56) u120 120),(R Z6740 u68 68),(R Z352 u103 103)⟩,⟨(R u93 Z1532 93),(R Z4824 u8 8),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2424 109),(R Z5388 u20 20),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3206,Z5947,Z3206,Z3206⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4376,Z7742,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1819,Z5067,Z1819,Z1819⟩,⟨Z2575,Z5498,Z2575,Z2575⟩,⟨Z3418,Z6118,Z3418,Z3418⟩⟩,⟨⟨Z1127,Z4531,Z1127,Z1127⟩,⟨Z1990,Z5181,Z1990,Z1990⟩,⟨(R Z2782 u120 120),(R (R (R Z5628 u56 56) u103 103) u120 120),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3642,Z6372,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,Z6430,(R u1 Z16 1)⟩,⟨Z1190,(R Z4592 u103 103),Z1190,Z1190⟩,⟨(R u45 Z2084 45),Z5211,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2839 u103 103),Z5662,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z256,Z3882,Z6610,Z256⟩,⟨Z1417,(R Z4772 u8 8),Z1417,Z1417⟩,⟨(R u109 Z2319 109),(R Z5313 u20 20),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3043,Z5801,Z3043,Z3043⟩⟩,⟨⟨Z524,Z4248,Z7011,Z524⟩,⟨(R u93 Z1592 93),(R Z4848 u8 8),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),(R Z5415 u20 20),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3294,(R Z5998 u68 68),Z3294,Z3294⟩⟩,⟨⟨Z932,Z4420,(R Z7842 u64 64),Z932⟩,⟨(R u108 Z1858 108),Z5093,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2617 113),(R Z5534 u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3493,(R Z6196 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R Z6510 u92 92),(R u1 Z36 1)⟩,⟨(R u29 Z1255 29),(R (R Z4660 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2159 u44 44),Z5238,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2962,Z5699,Z2962,Z2962⟩⟩,⟨⟨Z289,(R Z3999 u8 8),Z6662,Z289⟩,⟨(R u93 Z1487 93),(R (R (R Z4791 u8 8) u20 20) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),(R Z5345 u20 20),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3079,(R (R Z5843 u56 56) u120 120),Z3079,Z3079⟩⟩,⟨⟨Z689,(R (R (R Z4298 u20 20) u56 56) u120 120),(R (R Z7376 u64 64) u75 75),Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4874 u8 8),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z5450 u56 56) u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3320,(R (R Z6028 u64 64) u68 68),Z3320,Z3320⟩⟩,⟨⟨Z981,Z4460,Z981,Z981⟩,⟨Z1937,Z5127,Z1937,Z1937⟩,⟨(R Z2675 u120 120),Z5572,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3553,(R Z6242 u75 75),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,Z6540,(R u1 Z90 1)⟩,⟨Z1329,(R (R Z4695 u56 56) u120 120),Z1329,Z1329⟩,⟨(R u108 Z2220 108),Z5259,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2989,Z5723,Z2989,Z2989⟩⟩,⟨⟨Z320,(R Z4047 u8 8),Z6690,Z320⟩,⟨(R u29 Z1503 29),(R Z4811 u8 8),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2384 45),(R (R Z5374 u20 20) u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z5870 u56 56) u120 120),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z811 80),(R Z4338 u103 103),Z7625,(R u80 Z811 80)⟩,⟨Z1763,(R (R (R Z4899 u8 8) u56 56) u120 120),Z1763,Z1763⟩,⟨(R u49 Z2531 49),Z5476,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3357,Z6082,Z3357,Z3357⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4500 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1971,Z5158,Z1971,Z1971⟩,⟨Z2752,Z5602,Z2752,Z2752⟩,⟨Z3614,(R Z6288 u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3855,Z6572,(R (R Z165 u12 12) u20 20)⟩,⟨Z1369,(R Z4755 u8 8),Z1369,Z1369⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z5289 u103 103),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3017,(R (R Z5749 u56 56) u120 120),Z3017,Z3017⟩⟩,⟨⟨(R u80 Z394 80),Z4188,(R Z6809 u68 68),(R u80 Z394 80)⟩,⟨(R u93 Z1536 93),(R Z4828 u8 8),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z5394 u20 20) u103 103),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3211,(R Z5958 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4382,Z7761,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1825,Z5072,Z1825,Z1825⟩,⟨(R u49 Z2579 49),(R (R Z5505 u56 56) u120 120),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3430,Z6134,Z3430,Z3430⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z4539 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1996,(R (R Z5188 u56 56) u120 120),Z1996,Z1996⟩,⟨(R Z2786 u120 120),Z5640,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3649,Z6386,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,Z6438,(R u65 Z21 65)⟩,⟨(R Z1197 u88 88),Z4604,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),Z5215,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),Z5671,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z267,Z3914,Z6618,Z267⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z4776 u8 8) u103 103),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2323 109),(R (R Z5319 u20 20) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3047,(R (R Z5811 u56 56) u120 120),Z3047,Z3047⟩⟩,⟨⟨(R Z533 u12 12),(R Z4260 u20 20),(R Z7136 u64 64),(R Z533 u12 12)⟩,⟨Z1606,(R Z4852 u8 8),Z1606,Z1606⟩,⟨(R u49 Z2494 49),Z5419,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3302,(R Z6008 u68 68),Z3302,Z3302⟩⟩,⟨⟨(R Z957 u20 20),Z4428,(R Z7852 u64 64),(R Z957 u20 20)⟩,⟨(R u45 Z1879 45),(R (R Z5098 u56 56) u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2649 u56 56),Z5541,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3500,(R Z6210 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R Z6518 u92 92),(R u1 Z40 1)⟩,⟨(R u93 Z1286 93),Z4671,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2187 u74 74),Z5244,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2970,Z5705,Z2970,Z2970⟩⟩,⟨⟨Z293,(R Z4009 u8 8),(R Z6670 u64 64),Z293⟩,⟨(R u93 Z1491 93),(R (R (R (R Z4795 u8 8) u20 20) u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),(R Z5353 u20 20),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u108 Z3084 108),(R (R Z5849 u56 56) u120 120),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨(R Z722 u74 74),Z4313,Z7523,(R Z722 u74 74)⟩,⟨Z1734,(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),Z1734,Z1734⟩,⟨(R u113 Z2518 113),Z5455,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3327,(R Z6036 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z986,Z4467,Z986,Z986⟩,⟨Z1946,Z5135,Z1946,Z1946⟩,⟨(R Z2679 u120 120),(R (R Z5581 u56 56) u120 120),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3566,(R Z6256 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,Z6552,(R u1 Z100 1)⟩,⟨(R (R Z1354 u74 74) u92 92),(R (R Z4711 u56 56) u120 120),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2269 108),Z5265,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2994,(R Z5731 u103 103),Z2994,Z2994⟩⟩,⟨⟨Z332,Z4136,(R Z6698 u64 64),Z332⟩,⟨(R u29 Z1507 29),(R Z4815 u8 8),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3158,Z5883,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z817 80),(R (R Z4354 u56 56) u120 120),(R (R Z7711 u64 64) u92 92),(R u80 Z817 80)⟩,⟨Z1788,(R Z4903 u8 8),Z1788,Z1788⟩,⟨(R u113 Z2551 113),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3375,Z6090,Z3375,Z3375⟩⟩,⟨⟨(R u24 Z1098 24),Z4508,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1975,Z5164,Z1975,Z1975⟩,⟨Z2768,Z5606,Z2768,Z2768⟩,⟨Z3619,(R Z6358 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3859,Z6584,(R u1 Z195 1)⟩,⟨Z1381,(R Z4759 u8 8),Z1381,Z1381⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5296,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3025,(R (R Z5757 u56 56) u120 120),Z3025,Z3025⟩⟩,⟨⟨(R u1 Z414 1),Z4200,(R (R Z6847 u64 64) u68 68),(R u1 Z414 1)⟩,⟨(R u29 Z1557 29),(R (R (R Z4834 u8 8) u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5400 u20 20),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3242,(R (R Z5966 u68 68) u75 75),Z3242,Z3242⟩⟩,⟨⟨(R Z907 u20 20),Z4387,Z7770,(R Z907 u20 20)⟩,⟨Z1834,(R Z5078 u20 20),Z1834,Z1834⟩,⟨(R u49 Z2589 49),Z5512,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3455,Z6150,Z3455,Z3455⟩⟩,⟨⟨(R Z1147 u88 88),Z4551,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2031,Z5192,Z2031,Z2031⟩,⟨Z2803,(R (R Z5647 u56 56) u120 120),Z2803,Z2803⟩,⟨Z3665,(R Z6398 u64 64),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R Z6446 u64 64),(R u65 Z25 65)⟩,⟨(R u24 Z1203 24),(R Z4628 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2133,Z5220,Z2133,Z2133⟩,⟨(R u113 Z2934 113),Z5679,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z3986 u8 8) u20 20),(R Z6625 u64 64),(R Z273 u8 8)⟩,⟨(R u29 Z1472 29),(R Z4782 u8 8),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2328 109),(R Z5326 u20 20),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3051,(R Z5823 u103 103),Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4265 u20 20),(R (R Z7256 u64 64) u74 74),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1659,(R Z4858 u8 8),Z1659,Z1659⟩,⟨(R u49 Z2505 49),Z5433,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3312 u120 120),(R Z6016 u68 68),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z967,Z4436,Z967,Z967⟩,⟨Z1894,Z5103,Z1894,Z1894⟩,⟨(R (R Z2653 u20 20) u56 56),(R (R Z5555 u56 56) u120 120),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,⟨Z3506,(R Z6218 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R Z6526 u92 92),(R u1 Z44 1)⟩,⟨(R u93 Z1299 93),(R (R Z4680 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2205,(R Z5250 u103 103),Z2205,Z2205⟩,⟨Z2978,(R (R Z5713 u56 56) u120 120),Z2978,Z2978⟩⟩,⟨⟨Z297,(R (R Z4020 u8 8) u103 103),Z6678,Z297⟩,⟨(R u93 Z1495 93),(R Z4801 u8 8),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),(R Z5358 u20 20),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u108 Z3092 108),(R (R Z5857 u56 56) u120 120),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R Z747 u16 16),Z4317,Z7541,(R Z747 u16 16)⟩,⟨Z1749,(R (R (R Z4885 u8 8) u56 56) u120 120),Z1749,Z1749⟩,⟨(R u49 Z2523 49),(R (R Z5460 u56 56) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3335,(R Z6058 u92 92),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4476,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1960,Z5141,Z1960,Z1960⟩,⟨(R u49 Z2687 49),Z5587,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3582,(R Z6270 u75 75),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3825,Z6560,(R u1 Z104 1)⟩,⟨(R Z1358 u74 74),(R (R Z4717 u56 56) u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2274 108),Z5275,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2998,Z5737,Z2998,Z2998⟩⟩,⟨⟨(R Z348 u103 103),Z4156,(R Z6708 u64 64),(R Z348 u103 103)⟩,⟨(R u93 Z1527 93),(R Z4819 u8 8),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),(R Z5383 u20 20),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3183,Z5931,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z827 80),Z4361,(R (R Z7732 u64 64) u92 92),(R u80 Z827 80)⟩,⟨(R Z1814 u103 103),Z5060,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2555 113),Z5492,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3390,(R Z6100 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u24 Z1109 24),(R Z4521 u103 103),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1984,(R (R Z5174 u56 56) u120 120),Z1984,Z1984⟩,⟨Z2778,Z5614,Z2778,Z2778⟩,⟨Z3635,Z6368,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3868,Z6592,(R u1 Z207 1)⟩,⟨Z1404,(R (R (R Z4764 u8 8) u56 56) u120 120),Z1404,Z1404⟩,⟨(R u45 Z2302 45),Z5302,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3030,(R (R Z5779 u56 56) u120 120),Z3030,Z3030⟩⟩,⟨⟨Z465,(R Z4224 u103 103),(R Z6857 u68 68),Z465⟩,⟨(R u29 Z1567 29),(R Z4838 u8 8),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 Z2473 108),(R Z5407 u20 20),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3254,(R Z5980 u68 68),Z3254,Z3254⟩⟩,⟨⟨Z922,Z4404,(R Z7807 u64 64),Z922⟩,⟨Z1845,(R Z5083 u20 20),Z1845,Z1845⟩,⟨(R u113 Z2603 113),(R Z5524 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3462,Z6158,Z3462,Z3462⟩⟩,⟨⟨(R u24 Z1152 24),(R Z4560 u103 103),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5198 u20 20),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z2810 u56 56),Z5652,(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3680,Z6410,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,Z6420,(R u1 Z8 1)⟩,⟨Z1167,Z4577,Z1167,Z1167⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5207 u20 20),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z5659 u56 56) u120 120),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z244,Z3879,(R Z6600 u64 64),Z244⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z4769 u8 8),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z5309 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3037,Z5796,Z3037,Z3037⟩⟩,⟨⟨Z478,(R (R Z4239 u56 56) u120 120),(R (R Z6882 u64 64) u68 68),Z478⟩,⟨(R u93 Z1583 93),(R (R (R Z4845 u8 8) u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R (R Z5412 u20 20) u56 56) u120 120),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3263,(R Z5994 u68 68),Z3263,Z3263⟩⟩,⟨⟨Z927,Z4412,(R Z7817 u64 64),Z927⟩,⟨(R u108 Z1852 108),Z5090,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2614 113),Z5529,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3488,(R (R Z6190 u74 74) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R Z6500 u92 92),(R u65 Z32 65)⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),Z4651,(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨Z2156,(R (R Z5231 u56 56) u120 120),Z2156,Z2156⟩,⟨Z2953,Z5691,Z2953,Z2953⟩⟩,⟨⟨Z285,(R Z3993 u8 8),Z6656,Z285⟩,⟨(R u93 Z1484 93),(R (R Z4788 u8 8) u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3067,(R (R (R Z5832 u56 56) u103 103) u120 120),Z3067,Z3067⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4284 u20 20) u103 103),(R Z7312 u75 75),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4869 u8 8),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),Z5445,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3317,(R Z6024 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z972,Z4448,Z972,Z972⟩,⟨Z1930,Z5114,Z1930,Z1930⟩,⟨Z2669,Z5567,Z2669,Z2669⟩,⟨Z3546,(R Z6228 u74 74),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3795,Z6534,(R (R Z87 u68 68) u74 74)⟩,⟨Z1322,Z4692,Z1322,Z1322⟩,⟨(R Z2212 u44 44),Z5256,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2985,Z5718,Z2985,Z2985⟩⟩,⟨⟨Z315,(R (R (R Z4035 u8 8) u56 56) u120 120),Z6684,Z315⟩,⟨Z1500,(R Z4806 u8 8),Z1500,Z1500⟩,⟨Z2381,(R Z5363 u20 20),Z2381,Z2381⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z5864 u56 56) u120 120),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4333,Z7559,(R u80 (R u76 Z808 76) 80)⟩,⟨Z1760,(R (R (R Z4894 u8 8) u56 56) u120 120),Z1760,Z1760⟩,⟨(R u49 Z2528 49),Z5466,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3352,Z6070,Z3352,Z3352⟩⟩,⟨⟨Z1065,Z4492,Z1065,Z1065⟩,⟨Z1966,Z5147,Z1966,Z1966⟩,⟨Z2731,Z5595,Z2731,Z2731⟩,⟨Z3595,(R Z6280 u75 75),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3848,(R Z6567 u64 64),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1366,(R (R Z4752 u8 8) u20 20),Z1366,Z1366⟩,⟨(R u108 Z2279 108),(R Z5285 u103 103),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3009,Z5746,Z3009,Z3009⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4176 u56 56) u120 120),(R (R Z6766 u68 68) u75 75),(R u80 Z381 80)⟩,⟨(R u93 Z1533 93),(R Z4825 u8 8),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2433 u103 103),(R Z5389 u20 20),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3207,(R Z5951 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4377,Z7745,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,(R (R Z5069 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2576 49),(R (R Z5499 u56 56) u120 120),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3422,Z6120,Z3422,Z3422⟩⟩,⟨⟨Z1138,Z4533,Z1138,Z1138⟩,⟨Z1993,(R (R Z5183 u56 56) u120 120),Z1993,Z1993⟩,⟨(R Z2783 u120 120),Z5636,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3644,Z6378,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,Z6432,(R u1 Z18 1)⟩,⟨Z1193,Z4596,Z1193,Z1193⟩,⟨(R u45 Z2090 45),Z5212,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2893,Z5666,Z2893,Z2893⟩⟩,⟨⟨Z257,Z3883,Z6612,Z257⟩,⟨Z1420,(R Z4773 u8 8),Z1420,Z1420⟩,⟨(R u109 Z2320 109),(R Z5314 u20 20),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3044,(R (R Z5803 u56 56) u120 120),Z3044,Z3044⟩⟩,⟨⟨Z525,Z4252,(R Z7015 u64 64),Z525⟩,⟨(R u93 Z1593 93),(R Z4849 u8 8),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),(R Z5416 u20 20),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3296,(R Z6000 u68 68),Z3296,Z3296⟩⟩,⟨⟨Z933,Z4423,Z7844,Z933⟩,⟨(R u108 Z1861 108),(R Z5094 u103 103),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2626,(R (R Z5538 u56 56) u120 120),Z2626,Z2626⟩,⟨Z3495,(R Z6198 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R Z6512 u92 92),(R u1 Z37 1)⟩,⟨(R u29 Z1260 29),Z4663,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u108 Z2164 108),(R Z5239 u103 103),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2964,(R (R Z5702 u56 56) u120 120),Z2964,Z2964⟩⟩,⟨⟨Z290,(R Z4000 u8 8),Z6664,Z290⟩,⟨(R u93 Z1488 93),(R (R Z4792 u8 8) u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3080,Z5846,Z3080,Z3080⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4300 u20 20) u56 56) u120 120),(R Z7390 u75 75),(R Z694 u16 16)⟩,⟨Z1712,(R Z4875 u8 8),Z1712,Z1712⟩,⟨(R u113 Z2515 113),Z5451,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,Z6030,Z3321,Z3321⟩⟩,⟨⟨Z982,Z4461,Z982,Z982⟩,⟨Z1940,Z5129,Z1940,Z1940⟩,⟨(R Z2676 u120 120),(R (R Z5573 u56 56) u120 120),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3555,(R Z6244 u75 75),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,Z6546,(R u1 Z91 1)⟩,⟨Z1330,(R (R Z4696 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u108 Z2221 108),(R Z5260 u103 103),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z2990,Z5724,Z2990,Z2990⟩⟩,⟨⟨(R Z321 u8 8),Z4124,Z6692,(R Z321 u8 8)⟩,⟨(R u29 Z1504 29),(R Z4812 u8 8),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2385 45),(R Z5375 u20 20),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z5871 u56 56) u120 120),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4340 u103 103),(R (R Z7696 u64 64) u92 92),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1765,(R (R (R Z4900 u8 8) u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2532 49),(R (R Z5477 u56 56) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3359,Z6084,Z3359,Z3359⟩⟩,⟨⟨(R u93 Z1082 93),Z4503,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1972,(R (R Z5161 u56 56) u120 120),Z1972,Z1972⟩,⟨Z2754,Z5603,Z2754,Z2754⟩,⟨Z3615,(R (R Z6290 u64 64) u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3856,Z6578,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1370,(R Z4756 u8 8),Z1370,Z1370⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5290 u103 103),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3018,Z5750,Z3018,Z3018⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4194,(R Z6839 u68 68),(R (R Z402 u68 68) u88 88)⟩,⟨(R u29 Z1554 29),(R Z4829 u8 8),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5395 u20 20) u103 103),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3232 u64 64),(R Z5960 u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z883,Z4383,(R Z7762 u64 64),Z883⟩,⟨Z1828,(R Z5074 u20 20),Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z5506,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3451,Z6138,Z3451,Z3451⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z4540 u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1999,(R (R Z5189 u56 56) u120 120),Z1999,Z1999⟩,⟨Z2787,(R (R Z5643 u56 56) u120 120),Z2787,Z2787⟩,⟨Z3651,Z6390,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,Z6440,(R u65 Z22 65)⟩,⟨(R Z1198 u88 88),(R (R Z4608 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),Z5216,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),(R (R Z5676 u56 56) u120 120),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3918,Z6620,(R Z268 u8 8)⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z4777 u8 8),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2324 109),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3048,(R (R Z5812 u56 56) u120 120),Z3048,Z3048⟩⟩,⟨⟨(R Z534 u12 12),(R Z4261 u20 20),(R Z7151 u64 64),(R Z534 u12 12)⟩,⟨(R u24 Z1617 24),(R (R (R Z4855 u8 8) u56 56) u120 120),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2497 49),Z5422,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3303,(R Z6010 u68 68),Z3303,Z3303⟩⟩,⟨⟨(R Z959 u20 20),Z4429,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u45 Z1880 45),Z5099,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z5543 u103 103),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,⟨Z3501,(R Z6212 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R Z6520 u92 92),(R u1 Z41 1)⟩,⟨(R u93 Z1287 93),Z4672,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z5245,Z2189,Z2189⟩,⟨Z2971,Z5706,Z2971,Z2971⟩⟩,⟨⟨Z294,(R Z4013 u8 8),(R Z6672 u64 64),Z294⟩,⟨(R u93 Z1492 93),(R (R Z4796 u8 8) u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),(R Z5354 u20 20),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u108 Z3086 108),Z5851,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z724,Z4314,Z7531,Z724⟩,⟨Z1735,(R (R Z4880 u8 8) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2519 113),(R Z5456 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,(R Z6038 u75 75),Z3328,Z3328⟩⟩,⟨⟨Z988,Z4469,Z988,Z988⟩,⟨Z1948,Z5136,Z1948,Z1948⟩,⟨(R Z2680 u120 120),(R (R Z5582 u56 56) u120 120),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3572,(R Z6258 u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3818,Z6554,(R u1 Z101 1)⟩,⟨(R Z1355 u92 92),(R (R Z4712 u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 Z2270 108),Z5266,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2995,(R (R Z5734 u56 56) u120 120),Z2995,Z2995⟩⟩,⟨⟨Z340,Z4140,Z6702,Z340⟩,⟨(R u29 Z1508 29),(R Z4816 u8 8),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),(R Z5379 u20 20),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3179 u64 64),(R Z5890 u75 75),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4356 u56 56) u120 120),(R (R Z7722 u64 64) u92 92),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1789,(R Z5057 u20 20),Z1789,Z1789⟩,⟨(R u113 Z2552 113),(R Z5487 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3382,Z6092,Z3382,Z3382⟩⟩,⟨⟨(R u24 Z1099 24),Z4511,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1976,(R Z5165 u103 103),Z1976,Z1976⟩,⟨Z2769,Z5607,Z2769,Z2769⟩,⟨Z3620,(R Z6360 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3860,Z6586,(R u1 Z200 1)⟩,⟨Z1382,(R (R Z4760 u8 8) u103 103),Z1382,Z1382⟩,⟨(R u108 Z2289 108),Z5297,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3026,(R Z5761 u103 103),Z3026,Z3026⟩⟩,⟨⟨(R u1 Z420 1),Z4204,(R Z6848 u68 68),(R u1 Z420 1)⟩,⟨(R u29 Z1564 29),(R Z4835 u8 8),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z5401 u20 20),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3244,(R (R Z5968 u68 68) u75 75),Z3244,Z3244⟩⟩,⟨⟨Z908,Z4388,(R Z7775 u64 64),Z908⟩,⟨Z1837,(R Z5079 u20 20),Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z5514,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3456,Z6152,Z3456,Z3456⟩⟩,⟨⟨Z1148,Z4553,Z1148,Z1148⟩,⟨Z2032,(R Z5193 u20 20),Z2032,Z2032⟩,⟨Z2805,(R (R Z5648 u56 56) u120 120),Z2805,Z2805⟩,⟨Z3671,(R Z6400 u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R Z6448 u64 64),(R u65 Z26 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R Z4632 u103 103),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2136,Z5224,Z2136,Z2136⟩,⟨(R u113 Z2939 113),(R Z5682 u103 103),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z276,(R Z3989 u8 8),(R Z6626 u64 64),Z276⟩,⟨(R u29 Z1473 29),(R Z4783 u8 8),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,(R Z5327 u20 20),Z2329,Z2329⟩,⟨Z3052,(R (R (R Z5824 u56 56) u103 103) u120 120),Z3052,Z3052⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4273 u20 20),(R (R Z7264 u64 64) u74 74),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4860 u8 8) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z5434,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3313,(R Z6018 u68 68),Z3313,Z3313⟩⟩,⟨⟨Z968,(R Z4440 u103 103),Z968,Z968⟩,⟨(R u109 Z1905 109),Z5104,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2654 u20 20) u56 56),Z5557,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,⟨Z3521,(R Z6220 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3771,(R Z6528 u92 92),(R u1 Z45 1)⟩,⟨Z1304,Z4683,Z1304,Z1304⟩,⟨Z2207,Z5251,Z2207,Z2207⟩,⟨Z2979,Z5714,Z2979,Z2979⟩⟩,⟨⟨Z298,(R Z4024 u8 8),Z6680,Z298⟩,⟨(R u93 Z1496 93),(R Z4802 u8 8),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u108 Z3095 108),(R (R Z5858 u56 56) u120 120),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R Z748 u16 16),Z4319,Z7542,(R Z748 u16 16)⟩,⟨Z1751,(R Z4886 u8 8),Z1751,Z1751⟩,⟨(R u49 Z2524 49),Z5461,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3337,(R Z6060 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4484 u103 103),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1961,Z5142,Z1961,Z1961⟩,⟨(R u113 Z2708 113),Z5588,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3585,(R Z6272 u75 75),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,Z6562,(R u65 Z126 65)⟩,⟨(R (R Z1359 u74 74) u92 92),(R (R Z4720 u56 56) u120 120),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5276,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2999,(R (R Z5739 u56 56) u120 120),Z2999,Z2999⟩⟩,⟨⟨(R Z349 u103 103),(R Z4160 u103 103),(R Z6710 u64 64),(R Z349 u103 103)⟩,⟨(R u93 Z1528 93),(R Z4820 u8 8),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),(R Z5384 u20 20),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3195,Z5935,Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4365,Z7733,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1815,Z5061,Z1815,Z1815⟩,⟨(R u113 Z2556 113),Z5493,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3412,(R Z6102 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R u24 Z1110 24),Z4527,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1985,Z5176,Z1985,Z1985⟩,⟨Z2779,Z5619,Z2779,Z2779⟩,⟨Z3637,Z6369,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3873,Z6594,(R u65 Z221 65)⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z4765 u8 8),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u45 Z2312 45),(R (R Z5303 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3031,(R (R Z5783 u56 56) u120 120),Z3031,Z3031⟩⟩,⟨⟨Z466,Z4228,(R Z6859 u68 68),Z466⟩,⟨(R u29 Z1568 29),(R Z4839 u8 8),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3258,(R (R Z5986 u68 68) u92 92),Z3258,Z3258⟩⟩,⟨⟨Z923,(R (R Z4405 u56 56) u120 120),Z7810,Z923⟩,⟨(R u108 Z1846 108),(R (R (R Z5084 u20 20) u56 56) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2604 113),Z5525,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3463,Z6162,Z3463,Z3463⟩⟩,⟨⟨(R u24 Z1154 24),Z4564,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2069,(R (R Z5200 u20 20) u103 103),Z2069,Z2069⟩,⟨Z2828,Z5653,Z2828,Z2828⟩,⟨Z3682,Z6412,Z3682,Z3682⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39831 ok39831)
