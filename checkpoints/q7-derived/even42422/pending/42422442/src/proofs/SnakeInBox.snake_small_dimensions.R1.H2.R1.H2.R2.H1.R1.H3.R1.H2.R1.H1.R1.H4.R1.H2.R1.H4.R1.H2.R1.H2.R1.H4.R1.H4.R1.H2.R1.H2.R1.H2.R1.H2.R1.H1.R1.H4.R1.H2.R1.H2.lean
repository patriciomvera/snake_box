import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s25572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11677491246) (lf 57349) (lf 57349)) (node (lf 12416589961) (lf 819750794793762862) (lf 12416589961) (lf 12416589961)) (node (lf 57730333745223) (lf 1130538762373087342) (lf 57730333745223) (lf 57730333745223)) (node (lf 8523800663) (lf 1153052359644790852) (lf 8523800663) (lf 8523800663))) (node (node (lf 9740205143286557491204) (lf 963877534855512118) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35737416622125) (lf 1130504670667014152) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510288983) (lf 9076689871766028861448) (lf 6510288983) (lf 6510288983)) (lf 17249059068)) (node (node (lf 99516071190661) (lf 100066027552796) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418983) (lf 1071941933398343700) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 1153055654958497812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 1130511270958104632) (lf 12953559213) (lf 12953559213)) (node (lf 7449976939) (lf 8707755006783841157158) (lf 7449976939) (lf 7449976939)) (lf 3244399))) (node (node (node (lf 7158066364012550996100) (lf 1335380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 864790089333997620) (lf 15772000427) (lf 15772000427)) (node (lf 12249052438445024641036) (lf 6051198663690790535176) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7986913369) (lf 1153049062452035672) (lf 7986913369) (lf 7986913369))) (node (node (lf 9887652997285959254020) (lf 13087146060) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1581233) (lf 698139315498287116) (lf 1581233) (lf 1581233)) (node (lf 1777816) (lf 6789194529629104635916) (lf 1777816) (lf 1777816)) (lf 3211529)) (node (node (lf 118207768879239) (lf 864776896805077020) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543157) (lf 1130538756467507222) (lf 4362543157) (lf 4362543157)) (node (lf 1876069) (lf 7969885235038023893014) (lf 1876069) (lf 1876069)) (lf 3342661)) (node (node (lf 1368227) (lf 17046683720) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 972885282054144068) (lf 12953575607) (lf 12953575607)) (node (lf 1135037413930598572) (lf 8707746005082144538672) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 17047249022) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 1144014369366736950) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 7969732104954111623176) (lf 14430134419) (lf 14430134419)) (node (lf 1007723) (lf 1153056760912593012) (lf 1007723) (lf 1007723))) (node (node (lf 11745222795) (lf 98966247473176) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 1107970729880502284) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810587) (lf 7305586271203111387150) (lf 1810587) (lf 1810587)) (lf 3473693)) (node (node (lf 31337759301641) (lf 11543511084) (lf 31337759301641) (lf 31337759301641)) (node (lf 516147) (lf 891803996086911014) (lf 516147) (lf 516147)) (node (lf 15906676901) (lf 9076590807967389319204) (lf 15906676901) (lf 15906676901)) (lf 3424597)) (node (node (lf 125906229502117) (lf 917600) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151792) (lf 1130533262130511942) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 17114718383) (lf 8707908134668730171440) (lf 17114718383) (lf 17114718383)) (lf 734172511369134104))) (node (node (node (lf 4765048839) (lf 107214061240366) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 138546787385428) (lf 61026049810471) (lf 61026049810471)) (node (lf 122610110881991) (lf 9076590792574226530312) (lf 122610110881991) (lf 122610110881991)) (lf 9335178535360133824700)) (node (node (lf 10134659219) (lf 819738701508034584) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 1130537656418992142) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241820701) (lf 1153029266276384782) (lf 6241820701) (lf 6241820701)) (lf 3391789)) (node (node (lf 119309428007063) (lf 105565196386356) (lf 119309428007063) (lf 119309428007063)) (node (lf 1400987) (lf 891809493645049904) (lf 1400987) (lf 1400987)) (node (lf 16577798375) (lf 1153051257985663012) (lf 16577798375) (lf 16577798375)) (lf 3514795)) (node (node (lf 8486322024707295297670) (lf 819749695282135084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 1071984265065775208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852679253) (lf 1153055657374416952) (lf 7852679253) (lf 7852679253)) (lf 774708756574732316)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12215148598) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828759099600830600) (lf 864786790799114286) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166948361) (lf 140754334695542) (lf 48933166948361) (lf 48933166948361)) (node (lf 140204310421719) (lf 8781623065464292442182) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1122439) (lf 105564055633984) (lf 1122439) (lf 1122439)) (node (lf 1369129474381430828) (lf 1130512367248523272) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53332287332425) (lf 8781623031379431981064) (lf 53332287332425) (lf 53332287332425)) (lf 17249059008)) (node (node (lf 810733705035423890) (lf 10469670940) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9076653869361651925142) (lf 792718756635082774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876163) (lf 7231871356900223533078) (lf 1876163) (lf 1876163)) (lf 3522875)) (node (node (lf 846763051944411276) (lf 12885590080) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 1044936279022436408) (lf 12685058205) (lf 12685058205)) (node (lf 16040943787) (lf 9003074048749571244070) (lf 16040943787) (lf 16040943787)) (lf 3408241))) (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 1135006070466150452) (lf 1417261) (lf 1417261)) (node (lf 1663175) (lf 7969660047360073564168) (lf 1663175) (lf 1663175)) (node (lf 7986683961) (lf 9003083083436616695896) (lf 7986683961) (lf 7986683961))) (node (node (lf 95118293049483) (lf 138549404860500) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282405043) (lf 792718755963994124) (lf 12282405043) (lf 12282405043)) (node (lf 778323) (lf 8707691942095406694412) (lf 778323) (lf 778323)) (lf 3178765)) (node (node (lf 819738705199775878) (lf 1134992876326518812) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639157) (lf 828752501791981604) (lf 12416639157) (lf 12416639157)) (node (lf 7047258149) (lf 1153040261929697302) (lf 7047258149) (lf 7047258149)) (lf 3293511)) (node (node (lf 55528894341157) (lf 917580) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325175) (lf 1062957274601717828) (lf 17114325175) (lf 17114325175)) (node (lf 138554371768492) (lf 1153029268558086192) (lf 138554371768492) (lf 138554371768492)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 819749701120606252) (lf 13221798021) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 105559559405632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726248130400632900) (lf 6494001586253917896712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056427)) (node (node (lf 1433743) (lf 10201169944) (lf 1433743) (lf 1433743)) (node (lf 93091568025198314593337364) (lf 747682759824424974) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056403) (lf 7231871352502177021966) (lf 2056403) (lf 2056403)) (lf 3178789)) (node (node (lf 5972893717) (lf 98967723868206) (lf 5972893717) (lf 5972893717)) (node (lf 1564861) (lf 1130531060959739942) (lf 1564861) (lf 1564861)) (node (lf 9003074085041038983332) (lf 1153022670682914852) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424599)) (node (node (lf 56628540203047) (lf 17046683760) (lf 56628540203047) (lf 56628540203047)) (node (lf 581699) (lf 1130537660177088582) (lf 581699) (lf 581699)) (node (lf 62129856913457) (lf 9076870037741356564528) (lf 62129856913457) (lf 62129856913457)) (lf 774708756306296856))) (node (node (node (lf 13355786375) (lf 864790095440904244) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122169894) (lf 1144052852273938528) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804116164807) (lf 7969876220142187741192) (lf 135804116164807) (lf 135804116164807)) (lf 14093884496544902398014)) (node (node (lf 29138736029715) (lf 83569326751768) (lf 29138736029715) (lf 29138736029715)) (node (lf 9002857885867424645268) (lf 747682760227078164) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16980353181) (lf 1153030365788028942) (lf 16980353181) (lf 16980353181)) (lf 3359023)) (node (node (lf 828746454143238280) (lf 117659824472116) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 1044931880975925296) (lf 1548349) (lf 1548349)) (node (lf 16040911047) (lf 7305703377987562766374) (lf 16040911047) (lf 16040911047)) (lf 3309923)) (node (node (lf 15637733541) (lf 94564443029548) (lf 15637733541) (lf 15637733541)) (node (lf 125357547602052) (lf 1108013062084804712) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852564533) (lf 8707755023276515573828) (lf 7852564533) (lf 7852564533)) (lf 819744752848519196)))) (node (node (node (node (lf 1597573) (lf 13087801408) (lf 1597573) (lf 1597573)) (node (lf 1044936280432230536) (lf 95665028431918) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12101532535098123517960) (lf 6051171642093026263048) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 140204310192311) (lf 8781695123058330501190) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10268778629) (lf 117660831105096) (lf 10268778629) (lf 10268778629)) (node (lf 106114751783085) (lf 1062934733338279944) (lf 106114751783085) (lf 106114751783085)) (node (lf 5973385241) (lf 9003074032256896827400) (lf 5973385241) (lf 5973385241)) (lf 3293443)) (node (node (lf 1237015) (lf 138548935098396) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 891797948437413910) (lf 1515577) (lf 1515577)) (node (lf 1892547) (lf 7305703369191469744150) (lf 1892547) (lf 1892547)) (lf 3440961)) (node (node (lf 4362313753) (lf 138551351017536) (lf 4362313753) (lf 4362313753)) (node (lf 16980091037) (lf 1071957876786708536) (lf 16980091037) (lf 16980091037)) (node (lf 62129722662989) (lf 7969822198936891752496) (lf 62129722662989) (lf 62129722662989)) (lf 3506545))) (node (node (node (lf 2483200005) (lf 1335408) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 864791190456238134) (lf 59926672416805) (lf 59926672416805)) (node (lf 1958087) (lf 7231799291609604079624) (lf 1958087) (lf 1958087)) (node (lf 1693418338862825560) (lf 1153055660595642472) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 95118293049477) (lf 138549404860512) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308920467) (lf 891797947766325260) (lf 16308920467) (lf 16308920467)) (node (lf 680011) (lf 8707754992490189996044) (lf 680011) (lf 680011)) (lf 3244303)) (node (node (lf 963870385950048390) (lf 95669054717996) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639129) (lf 1044925283906158628) (lf 12416639129) (lf 12416639129)) (node (lf 7852564517) (lf 7305658340891777351716) (lf 7852564517) (lf 7852564517)) (lf 3375437)) (node (node (lf 10773348927598900822020) (lf 786516) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362543153) (lf 1130537660042870852) (lf 4362543153) (lf 4362543153)) (node (lf 69826572574767) (lf 9002902917461288992816) (lf 69826572574767) (lf 69826572574767)) (lf 3539325))) (node (node (node (lf 1543577607) (lf 107213927055404) (lf 1543577607) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 1144019866924875840) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400518164) (lf 9002758780282980319240) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 14020088513050675216444)) (node (node (lf 1171597) (lf 10201464856) (lf 1171597) (lf 1171597)) (node (lf 99517816152213) (lf 891797947900542990) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956932425629850) (lf 7231916388498450808846) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326245)) (node (node (lf 5972893705) (lf 11677564974) (lf 5972893705) (lf 5972893705)) (node (lf 2056381) (lf 1130537658029604902) (lf 2056381) (lf 2056381)) (node (lf 7047274567) (lf 8781532974780047196196) (lf 7047274567) (lf 7047274567)) (lf 3490139)) (node (node (lf 10847144912192639614982) (lf 783720898263105580) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630403) (lf 1130531064315183192) (lf 1630403) (lf 1630403)) (node (lf 1657386792662171696) (lf 1153056756349190192) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 89620398800920))) (node (node (node (lf 11208417415) (lf 98966986162228) (lf 11208417415) (lf 11208417415)) (node (lf 131404458746023) (lf 698139315229851656) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076798002144061571222) (lf 9002893888271801679880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304358887647)) (node (node (lf 46732801155093) (lf 83570400591896) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508503) (lf 882790749048438804) (lf 65424767508503) (lf 65424767508503)) (node (lf 8523604055) (lf 1153051256509267982) (lf 8523604055) (lf 8523604055)) (lf 3244337)) (node (node (lf 972878684850651272) (lf 139650057355316) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8389140541) (lf 1098975076504469552) (lf 8389140541) (lf 8389140541)) (node (lf 15503777959) (lf 1153022670817132582) (lf 15503777959) (lf 15503777959)) (lf 3309929)) (node (node (lf 15637880999) (lf 94564443127852) (lf 15637880999) (lf 15637880999)) (node (lf 12027736542807803314182) (lf 1099008059235991579) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 139104664461493) (lf 9076770969544670511172) (lf 139104664461493) (lf 139104664461493)) (lf 89620667432988)))) (node (node (node (node (lf 1204363) (lf 1597512) (lf 1204363) (lf 1204363)) (node (lf 3154468875) (lf 1135002771931267118) (lf 3154468875) (lf 3154468875)) (node (lf 1663115) (lf 7969633025762309292040) (lf 1663115) (lf 1663115)) (node (lf 1112522164304265398) (lf 1153051260267364422) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7453250302387237781643) (lf 139651063988296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953460911) (lf 1130537656016338952) (lf 12953460911) (lf 12953460911)) (node (lf 1777878) (lf 9076870015751124008968) (lf 1777878) (lf 1777878)) (lf 3482023)) (node (node (lf 84023517546404981246148614) (lf 783712103512260636) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558553) (lf 1062934734277804054) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925283) (lf 7969822184643240591382) (lf 1925283) (lf 1925283)) (lf 3547567)) (node (node (lf 158336117080088) (lf 14362001480) (lf 158336117080088) (lf 158336117080088)) (node (lf 8523358271) (lf 1130538758749208632) (lf 8523358271) (lf 8523358271)) (node (lf 68726792233005) (lf 9076626843361478115376) (lf 68726792233005) (lf 68726792233005)) (lf 3424633))) (node (node (node (lf 10000343173) (lf 16912449603) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307651596) (lf 963870382258569270) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040648847) (lf 6125057697579801018376) (lf 16040648847) (lf 16040648847)) (node (lf 1693417238545760312) (lf 9076897092324469669996) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 148435076464646) (lf 702645109585575960) (lf 148435076464646) (lf 148435076464646)) (node (lf 29140480991253) (lf 1130531059214909452) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827037) (lf 1153055654421626892) (lf 1827037) (lf 1827037)) (lf 3277079)) (node (node (lf 31337759301653) (lf 11543314476) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526425) (lf 792724804284579878) (lf 12953526425) (lf 12953526425)) (node (lf 15638241477) (lf 7969786163542802956324) (lf 15638241477) (lf 15638241477)) (lf 3490125)) (node (node (lf 15369347237) (lf 14362083414) (lf 15369347237) (lf 15369347237)) (node (lf 141300197728441) (lf 1130522267014070342) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943791) (lf 8781623053369664536624) (lf 16040943791) (lf 16040943791)) (lf 3441023))) (node (node (node (lf 2617368583) (lf 1135001675037114412) (lf 2617368583) (lf 2617368583)) (node (lf 26941189316623) (lf 139646433230920) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426915254295) (lf 7969786148149640167432) (lf 65426915254295) (lf 65426915254295)) (lf 141304224653533)) (node (node (lf 1450125) (lf 774702706307989528) (lf 1450125) (lf 1450125)) (node (lf 134702591025301) (lf 1130531059349127182) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389402717) (lf 7969876223440722624526) (lf 8389402717) (lf 8389402717)) (lf 3260711)) (node (node (lf 101715094462613) (lf 11677859886) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056383) (lf 828759096714264624) (lf 2056383) (lf 2056383)) (node (lf 7986798663) (lf 8781541981979301953572) (lf 7986798663) (lf 7986798663)) (lf 3408225)) (node (node (lf 12282290311) (lf 810742495758942252) (lf 12282290311) (lf 12282290311)) (node (lf 46734412161093) (lf 1130538760896692312) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577896691) (lf 1153049060304551992) (lf 16577896691) (lf 16577896691)) (lf 10469269532))) (node (node (node (lf 1122313) (lf 864791194952532022) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715651726) (lf 747682759421771784) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777753) (lf 8560181037701221892104) (lf 1777753) (lf 1777753)) (lf 9445881521099733975230)) (node (node (lf 99516071190675) (lf 1134990677303492632) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 972862741596012564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338137) (lf 1153018271562596372) (lf 6510338137) (lf 6510338137)) (lf 3424565)) (node (node (lf 221195) (lf 12214501430) (lf 221195) (lf 221195)) (node (lf 4094009373) (lf 1130538758212337712) (lf 4094009373) (lf 4094009373)) (node (lf 7584161893) (lf 8781532975879558823974) (lf 7584161893) (lf 7584161893)) (lf 3457387)) (node (node (lf 15637815461) (lf 1135001672419639340) (lf 15637815461) (lf 15637815461)) (node (lf 1035945575395639430) (lf 140753326931995) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 134706416615604) (lf 9003074065242245660740) (lf 134706416615604) (lf 134706416615604)) (lf 11544059948))))) (node (node (node (node (node (lf 90117) (lf 13087653934) (lf 90117) (lf 90117)) (node (lf 15637881009) (lf 7896026214343152943150) (lf 15637881009) (lf 15637881009)) (node (lf 48933166964745) (lf 140754334629998) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523800631) (lf 1153055658179723332) (lf 8523800631) (lf 8523800631))) (node (node (lf 1188989885655097350) (lf 100066497658934) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 62125695688749) (lf 882790748243132424) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332287348761) (lf 1153030365385375752) (lf 53332287348761) (lf 53332287348761)) (lf 141304291885248)) (node (node (lf 99516339626117) (lf 105563585773596) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 140754333892628) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892581) (lf 7231862349700968775702) (lf 1892581) (lf 1892581)) (lf 3359035)) (node (node (lf 1946329101) (lf 139650191573046) (lf 1946329101) (lf 1946329101)) (node (lf 12953559197) (lf 891813891691561016) (lf 12953559197) (lf 12953559197)) (node (lf 109412288176133265261412394) (lf 8781541983078813581350) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3285391))) (node (node (node (lf 1089541) (lf 688195) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 864790090944610356) (lf 11745452171) (lf 11745452171)) (node (lf 12249124496039062568972) (lf 6124985639985762959368) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986913337) (lf 9003074076237361938520) (lf 7986913337) (lf 7986913337))) (node (node (lf 9887797121270128132100) (lf 138549404860492) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 698140415009931276) (lf 1466419) (lf 1466419)) (node (lf 778333) (lf 7305703363693911605260) (lf 778333) (lf 778333)) (lf 3227913)) (node (node (lf 118209782161559) (lf 85767544700956) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 140754333909014) (lf 3825639449) (lf 3825639449)) (node (lf 7315726437) (lf 8707836062781040951318) (lf 7315726437) (lf 7315726437)) (lf 3162439)) (node (node (lf 1400995) (lf 688204) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 1130522266879852612) (lf 12953575599) (lf 12953575599)) (node (lf 130307833233580) (lf 8781532981377116962864) (lf 130307833233580) (lf 130307833233580)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 783720904101576748) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 105559559307328) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327403610181) (lf 8781388844198808289288) (lf 64327403610181) (lf 64327403610181)) (lf 2072827)) (node (node (lf 1171595) (lf 100065759117336) (lf 1171595) (lf 1171595)) (node (lf 64324987297813) (lf 140754333827084) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827027) (lf 8781325797102559870990) (lf 1827027) (lf 1827027)) (lf 3490077)) (node (node (lf 48929945346057) (lf 11543642156) (lf 48929945346057) (lf 48929945346057)) (node (lf 516139) (lf 1130512369261789222) (lf 516139) (lf 516139)) (node (lf 16443547845) (lf 1153018272636338212) (lf 16443547845) (lf 16443547845)) (lf 3490133)) (node (node (lf 8412526040113556504708) (lf 16912449632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231119024) (lf 1071965573368102982) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1144045712696983726) (lf 9003074054247129382960) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 10939990040))) (node (node (node (lf 9597689991) (lf 107214061273134) (lf 9597689991) (lf 9597689991)) (node (lf 34637770711055) (lf 139646433230932) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804250415303) (lf 1153018270757289992) (lf 135804250415303) (lf 135804250415303)) (lf 2089087)) (node (node (lf 12013707411) (lf 819738702581776408) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 140754333843470) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389369933) (lf 7969885230639977381902) (lf 8389369933) (lf 8389369933)) (lf 3440941)) (node (node (lf 119307280490633) (lf 12080185396) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056363) (lf 1130512369932877872) (lf 2056363) (lf 2056363)) (node (lf 15638257863) (lf 1153055656032239652) (lf 15638257863) (lf 15638257863)) (lf 3539297)) (node (node (lf 11879637157) (lf 819749696624312364) (lf 11879637157) (lf 11879637157)) (node (lf 97926681115943859833552900) (lf 1130534363923857512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852679221) (lf 1153056756886061112) (lf 7852679221) (lf 7852679221)) (lf 783715955829489692)))) (node (node (node (node (lf 1106053) (lf 12214362166) (lf 1106053) (lf 1106053)) (node (lf 1044936280432230564) (lf 864786792409727022) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729259970569) (lf 6493884492663606050824) (lf 57729259970569) (lf 57729259970569)) (node (lf 140204310421687) (lf 9076770970644182138950) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10268778631) (lf 105564055699520) (lf 10268778631) (lf 10268778631)) (node (lf 1369155862660497452) (lf 1130522262853320712) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 6510288981) (lf 8707908112678497615880) (lf 6510288981) (lf 6510288981)) (lf 17249042624)) (node (node (lf 810731505810817156) (lf 117658213859356) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076626847213796245654) (lf 1130500273559961622) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876131) (lf 7305658333195195957270) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 990895282651873428) (lf 117660629778496) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091061) (lf 1130531062167699512) (lf 16980091061) (lf 16980091061)) (node (lf 9224444023324234301610) (lf 9076861025044543668262) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441009))) (node (node (node (lf 4630585349) (lf 1335392) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 1144013269855109172) (lf 26941055131685) (lf 26941055131685)) (node (lf 1958091) (lf 8707529810309797806088) (lf 1958091) (lf 1958091)) (node (lf 7852597337) (lf 1153055659521900632) (lf 7852597337) (lf 7852597337))) (node (node (lf 10537246853) (lf 138551552344148) (lf 10537246853) (lf 10537246853)) (node (lf 12148170899) (lf 828747552983023628) (lf 12148170899) (lf 12148170899)) (node (lf 778315) (lf 7305793435686459179020) (lf 778315) (lf 778315)) (lf 3244301)) (node (node (lf 963853893275631750) (lf 85769423945756) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107974297) (lf 882795697320525860) (lf 101717107974297) (lf 101717107974297)) (node (lf 7315693637) (lf 9076861016248450646038) (lf 7315693637) (lf 7315693637)) (lf 3342663)) (node (node (lf 10773132750418740527108) (lf 16912449612) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114325167) (lf 1071964473856475204) (lf 17114325167) (lf 17114325167)) (node (lf 1957999) (lf 7969885249331675054128) (lf 1957999) (lf 1957999)) (lf 3441021))) (node (node (node (lf 7231862348606289805445) (lf 864785697394393132) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709976289488486564) (lf 963875879816708160) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762089264516544363790356) (lf 7231871349203642138632) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2072701)) (node (node (lf 11745222791) (lf 10201235480) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025196665124454420) (lf 792718756098211854) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728667) (lf 7305658328797149446158) (lf 1728667) (lf 1728667)) (lf 3195173)) (node (node (lf 31337759285257) (lf 100067235512366) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548467) (lf 1062940781927301158) (lf 1548467) (lf 1548467)) (node (lf 1892455) (lf 7305793448880598712356) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 10846928735012479320070) (lf 139654889193596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 614467) (lf 1130538759688732742) (lf 614467) (lf 614467)) (node (lf 62129722695729) (lf 1153052358302613552) (lf 62129722695729) (lf 62129722695729)) (lf 783715955561054232))) (node (node (node (lf 10134610055) (lf 98966985932852) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122169870) (lf 130852286586990) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804116066455) (lf 8560172030501967134728) (lf 135804116066455) (lf 135804116066455)) (lf 14093884496544365527102)) (node (node (lf 29139004465171) (lf 83568521478168) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499191) (lf 792718756500865044) (lf 1499191) (lf 1499191)) (node (lf 16913244316) (lf 8560262105793049591822) (lf 16913244316) (lf 16913244316)) (lf 3457327)) (node (node (lf 972861642219094152) (lf 12080382004) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575925) (lf 1130531061630828592) (lf 4362575925) (lf 4362575925)) (node (lf 16040911015) (lf 7969786164642314584102) (lf 16040911015) (lf 16040911015)) (lf 3342691)) (node (node (lf 12416589991) (lf 94563637755948) (lf 12416589991) (lf 12416589991)) (node (lf 125357547602052) (lf 1130538761970434152) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852433461) (lf 1153030369411907652) (lf 7852433461) (lf 7852433461)) (lf 864780749122306076)))) (node (node (node (node (lf 1204359) (lf 589859) (lf 1204359) (lf 1204359)) (node (lf 1044936280432214152) (lf 1144009971320061998) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1663051) (lf 6493893499862860808200) (lf 1663051) (lf 1663051)) (node (lf 1144050111280365782) (lf 1153049061244076102) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1253513) (lf 10939531336) (lf 1253513) (lf 1253513)) (node (lf 11879702701) (lf 1071941932593037320) (lf 11879702701) (lf 11879702701)) (node (lf 6510288969) (lf 9076861008551869251592) (lf 6510288969) (lf 6510288969)) (lf 3350935)) (node (node (lf 47832447000599) (lf 139648446742556) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558581) (lf 1130512368188047382) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892515) (lf 7969786155846221561878) (lf 1892515) (lf 1892515)) (lf 3473729)) (node (node (lf 6509797401) (lf 139650862661696) (lf 6509797401) (lf 6509797401)) (node (lf 1564735) (lf 1130534360702631992) (lf 1564735) (lf 1564735)) (node (lf 68727060930637) (lf 8707691961886615994416) (lf 68727060930637) (lf 68727060930637)) (lf 3506547))) (node (node (node (lf 4630683653) (lf 917571) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 963870381587365942) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630351) (lf 7305586267904576503816) (lf 1630351) (lf 1630351)) (node (lf 1693418338862825528) (lf 1153056760107286632) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 774704907278172292) (lf 138549404860528) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8929043885775664726162) (lf 1130512367516958732) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 679963) (lf 8560262104693537964044) (lf 679963) (lf 679963)) (lf 3293455)) (node (node (lf 1253401) (lf 98967589650476) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 1062939682415673380) (lf 12953526453) (lf 12953526453)) (node (lf 6778560549) (lf 6789194542823244169252) (lf 6778560549) (lf 6778560549)) (lf 3391821)) (node (node (lf 88255274414894044026257412) (lf 917588) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568176) (lf 1130538759554515012) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13503521126143666995246) (lf 9076689893756261417008) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3359103))) (node (node (node (lf 2617319431) (lf 94568939421740) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488437388) (lf 9372081002112122585152) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761367) (lf 6789194527430081380360) (lf 1761367) (lf 1761367)) (lf 14020088513050138345532)) (node (node (lf 1171593) (lf 138548666662936) (lf 1171593) (lf 1171593)) (node (lf 103916265447589) (lf 1130512367651176462) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 7969786151448175050766) (lf 1810525) (lf 1810525)) (lf 3162407)) (node (node (lf 5973155865) (lf 11677630510) (lf 5973155865) (lf 5973155865)) (node (lf 1564851) (lf 1130538757541249062) (lf 1564851) (lf 1564851)) (node (lf 7047274535) (lf 1153029267752779812) (lf 7047274535) (lf 7047274535)) (lf 3539291)) (node (node (lf 12282355879) (lf 783720898799976492) (lf 12282355879) (lf 12282355879)) (node (lf 1663171) (lf 1062968269717995608) (lf 1663171) (lf 1663171)) (node (lf 1657386792662138928) (lf 8560172056890246201400) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 107212584845336))) (node (node (node (lf 13355901063) (lf 1135006073083625524) (lf 13355901063) (lf 13355901063)) (node (lf 7010555477762724118670) (lf 698140414741495816) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076770979996205891734) (lf 9076680864566774104072) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304358887615)) (node (node (lf 46732801187861) (lf 1143997876692221976) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258023) (lf 1130511268542185492) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 1153052356020912142) (lf 1827031) (lf 1827031)) (lf 3309873)) (node (node (lf 1269787) (lf 105565330604086) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 1130537658700693552) (lf 4094074925) (lf 4094074925)) (node (lf 9076870068535266164902) (lf 7305793449980110340134) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342697)) (node (node (lf 15637733513) (lf 1135001672419541036) (lf 15637733513) (lf 15637733513)) (node (lf 98531217821732469624815622) (lf 1099008061853302892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 138554908754148) (lf 8781695121958818873412) (lf 138554908754148) (lf 138554908754148)) (lf 89620667564060)))) (node (node (node (node (lf 1597579) (lf 1335372) (lf 1597579) (lf 1597579)) (node (lf 7181033515) (lf 1144009971320225838) (lf 7181033515) (lf 7181033515)) (node (lf 59928551710789) (lf 9002650693891923230728) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144050110474928310) (lf 1153055658313941062) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1155085) (lf 10939531340) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 1130538755527983112) (lf 12953460909) (lf 12953460909)) (node (lf 14564376728) (lf 1153055654153191432) (lf 14564376728) (lf 14564376728)) (lf 3514795)) (node (node (lf 100615582834835) (lf 783712104586002460) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543159) (lf 1071941933532561430) (lf 4362543159) (lf 4362543159)) (node (lf 1990851) (lf 7969876227838769135638) (lf 1990851) (lf 1990851)) (lf 3178821)) (node (node (lf 303139) (lf 786504) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 140754334187576) (lf 4228309039) (lf 4228309039)) (node (lf 110016382146554406048989228) (lf 1153022671488221232) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3449251))) (node (node (node (lf 11074084997) (lf 16913031292) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 963870383332311094) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1071978770662473870) (lf 6493992579054663139336) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1024123) (lf 1153055660864077932) (lf 1024123) (lf 1024123))) (node (node (lf 1215997189164187654) (lf 702645111196188696) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 64324987412517) (lf 1062934733606715404) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810643) (lf 6124994650483552600078) (lf 1810643) (lf 1810643)) (lf 3375389)) (node (node (lf 48929945346069) (lf 11543347244) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845495992472) (lf 1130504672680280102) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15638241445) (lf 8560081973902582349860) (lf 15638241445) (lf 15638241445)) (lf 3539277)) (node (node (lf 12148056197) (lf 14362214486) (lf 12148056197) (lf 12148056197)) (node (lf 869299194305118384) (lf 1044943975603830854) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114718439) (lf 9002983982254581809200) (lf 17114718439) (lf 17114718439)) (lf 3473791))) (node (node (node (lf 4764852231) (lf 1135014320024813612) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060967) (lf 138546787287116) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426780905495) (lf 8707655911099364409352) (lf 65426780905495) (lf 65426780905495)) (lf 9445872513900345131196)) (node (node (lf 1450121) (lf 810731502253277208) (lf 1450121) (lf 1450121)) (node (lf 103915996881045) (lf 1062934733740933134) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510321693) (lf 8707745986390446866446) (lf 6510321693) (lf 6510321693)) (lf 3309863)) (node (node (lf 119307280507029) (lf 138550143057966) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466539) (lf 1130504673351368752) (lf 1466539) (lf 1466539)) (node (lf 7986798631) (lf 9002902910864219226148) (lf 7986798631) (lf 7986798631)) (lf 3440993)) (node (node (lf 15503646887) (lf 810742496027377708) (lf 15503646887) (lf 15503646887)) (node (lf 42336097181701) (lf 140751985139800) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577880275) (lf 9076861034940148318264) (lf 16577880275) (lf 16577880275)) (lf 10940022812))) (node (node (node (lf 40133852209159) (lf 100066497462326) (lf 40133852209159) (lf 40133852209159)) (node (lf 8781505959783715618958) (lf 1130494775062216712) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332287348821) (lf 8707754990291166740488) (lf 53332287348821) (lf 53332287348821)) (lf 9445881521099197104318)) (node (node (lf 99516339626131) (lf 94568469331996) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 1044920335634071572) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457348696) (lf 8707754996888236507156) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3506485)) (node (node (lf 1286299) (lf 117659958689846) (lf 1286299) (lf 1286299)) (node (lf 8389107757) (lf 140749300785200) (lf 8389107757) (lf 8389107757)) (node (lf 7584161865) (lf 9076680881059448520742) (lf 7584161865) (lf 7584161865)) (lf 3195245)) (node (node (lf 12416491657) (lf 1144008871808598060) (lf 12416491657) (lf 12416491657)) (node (lf 48933166964805) (lf 140753327054956) (lf 48933166964805) (lf 48933166964805)) (node (lf 138554908639412) (lf 9076861041537218084932) (lf 138554908639412) (lf 138554908639412)) (lf 11543273516))))) (node (node (node (node (node (lf 155653) (lf 12080930868) (lf 155653) (lf 155653)) (node (lf 15637815433) (lf 819750796135940142) (lf 15637815433) (lf 15637815433)) (node (lf 57729259986953) (lf 1130538762775740532) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986667575) (lf 8560262136579375169606) (lf 7986667575) (lf 7986667575))) (node (node (lf 1188989885655097348) (lf 1144021519950659638) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 62126769446959) (lf 1130511267736879112) (lf 62126769446959) (lf 62126769446959)) (node (lf 5973401673) (lf 8560262102494514708488) (lf 5973401673) (lf 5973401673)) (lf 141304291885248)) (node (node (lf 6641530511650192507012) (lf 10469572636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 738675561106538518) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925349) (lf 7969732112650693017622) (lf 1925349) (lf 1925349)) (lf 3391803)) (node (node (lf 6241361941) (lf 12885491776) (lf 6241361941) (lf 6241361941)) (node (lf 16980123837) (lf 1130512370469748792) (lf 16980123837) (lf 16980123837)) (node (lf 16040960235) (lf 8781623047872106397734) (lf 16040960235) (lf 16040960235)) (lf 3342703))) (node (node (node (lf 872488965) (lf 1597524) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 98962489540660) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285601153036) (lf 7231790284410349322248) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986815065) (lf 9076861052532334362712) (lf 7986815065) (lf 7986815065))) (node (node (lf 10537246859) (lf 6443139139) (lf 10537246859) (lf 10537246859)) (node (lf 3691421747) (lf 738675560435449868) (lf 3691421747) (lf 3691421747)) (node (lf 761931) (lf 9002803818478277361676) (lf 761931) (lf 761931)) (lf 3293449)) (node (node (lf 118209782145171) (lf 85767544733724) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543129) (lf 747687708499165220) (lf 4362543129) (lf 4362543129)) (node (lf 7852597349) (lf 8781623039076013375510) (lf 7852597349) (lf 7852597349)) (lf 3211591)) (node (node (lf 1466531) (lf 14362001484) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 1044942876092203076) (lf 17114341567) (lf 17114341567)) (node (lf 138554371817644) (lf 9002893910262034235440) (lf 138554371817644) (lf 138554371817644)) (lf 3375485))) (node (node (node (lf 11074183301) (lf 878297596391964716) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884133) (lf 1144019866924679232) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933972254741) (lf 9002749773083725561864) (lf 48933972254741) (lf 48933972254741)) (lf 2089211)) (node (node (lf 11745222791) (lf 105563317338136) (lf 11745222791) (lf 11745222791)) (node (lf 93089501971846011145191444) (lf 698140415144149006) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2056415) (lf 7231862345302922264590) (lf 2056415) (lf 2056415)) (lf 3522845)) (node (node (lf 1677893641) (lf 138550008840236) (lf 1677893641) (lf 1677893641)) (node (lf 417835) (lf 1130522264866586662) (lf 417835) (lf 417835)) (node (lf 16443547813) (lf 8707691955289546227748) (lf 16443547813) (lf 16443547813)) (lf 3539285)) (node (node (lf 1368103) (lf 17046683744) (lf 1368103) (lf 1368103)) (node (lf 1153027620096901296) (lf 1130534361642156102) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 62129856946281) (lf 9076861030542101807152) (lf 62129856946281) (lf 62129856946281)) (lf 10201096216))) (node (node (node (lf 10134560903) (lf 95668451049518) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 138546787516512) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441649815) (lf 1153022668803866632) (lf 119311441649815) (lf 119311441649815)) (lf 14093884496544902529118)) (node (node (lf 7748434236364146507923) (lf 864774696171208728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 698140415546802196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241755165) (lf 8707754993589701623822) (lf 6241755165) (lf 6241755165)) (lf 3457325)) (node (node (lf 119309428007061) (lf 12080218164) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056347) (lf 972874286937866288) (lf 2056347) (lf 2056347)) (node (lf 15638257831) (lf 6789194543922755797030) (lf 15638257831) (lf 15638257831)) (lf 3162467)) (node (node (lf 12416508069) (lf 864785692898099244) (lf 12416508069) (lf 12416508069)) (node (lf 15302435010) (lf 1099005862830047336) (lf 15302435010) (lf 15302435010)) (node (lf 8389566549) (lf 7969885260326791331908) (lf 8389566549) (lf 8389566549)) (lf 878297595318222876)))) (node (node (node (node (lf 1204357) (lf 12886237248) (lf 1204357) (lf 1204357)) (node (lf 1044931881714614408) (lf 95663954657326) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57730333745161) (lf 5460875831733246869512) (lf 57730333745161) (lf 57730333745161)) (node (lf 140204310323415) (lf 1153040265150922822) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10268778629) (lf 1135012670153392192) (lf 10268778629) (lf 10268778629)) (node (lf 1369155863667154988) (lf 1044920334828765192) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 53332287332377) (lf 8781695088973470040072) (lf 53332287332377) (lf 53332287332377)) (lf 3162371)) (node (node (lf 810733704834072708) (lf 10469769244) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 1130504671606538262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925351) (lf 8781397859094644441110) (lf 1925351) (lf 1925351)) (lf 3375425)) (node (node (lf 990895282651873420) (lf 12885688384) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 1062950677531951160) (lf 12684992669) (lf 12684992669)) (node (lf 1941613) (lf 1153051258119880742) (lf 1941613) (lf 1941613)) (lf 3457393))) (node (node (node (lf 2483134469) (lf 786499) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 9372080995515052818484) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663119) (lf 8781316786604770230280) (lf 1663119) (lf 1663119)) (node (lf 7852597305) (lf 9076861061328427384936) (lf 7852597305) (lf 7852597305))) (node (node (lf 11610988677) (lf 139648916504660) (lf 11610988677) (lf 11610988677)) (node (lf 12282388627) (lf 1130504670935449612) (lf 12282388627) (lf 12282388627)) (node (lf 1007711) (lf 7969876222341210996748) (lf 1007711) (lf 1007711)) (lf 3293453)) (node (node (lf 963870386017198226) (lf 1144000075715575836) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953526455) (lf 891802896575283236) (lf 12953526455) (lf 12953526455)) (node (lf 7315693605) (lf 1153051257046138902) (lf 7315693605) (lf 7315693605)) (lf 3424585)) (node (node (lf 10773348927599370608674) (lf 17046683724) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1581121) (lf 1130534361507938372) (lf 1581121) (lf 1581121)) (node (lf 62129856929839) (lf 8707755012281399296048) (lf 62129856929839) (lf 62129856929839)) (lf 3473789))) (node (node (node (lf 1105927) (lf 107213927022636) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 105560633245760) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 102762974726248130400632852) (lf 7305658325498614562824) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14020088513050675347548)) (node (node (lf 9597722761) (lf 117657945423896) (lf 9597722761) (lf 9597722761)) (node (lf 101716973740197) (lf 882790748645785614) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056395) (lf 7969741115451901263886) (lf 2056395) (lf 2056395)) (lf 3227941)) (node (node (lf 48929945329673) (lf 105564793733166) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548459) (lf 1071947981182058534) (lf 1548459) (lf 1548459)) (node (lf 7449944167) (lf 7969876235535350530084) (lf 7449944167) (lf 7449944167)) (lf 3359067)) (node (node (lf 10847144912193109418018) (lf 6641611587432091074604) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 680003) (lf 140754334302278) (lf 680003) (lf 680003)) (node (lf 1657386792662171752) (lf 9076897059339120836656) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 810737553325326360))) (node (node (node (lf 11208351879) (lf 107214463991860) (lf 11208351879) (lf 11208351879)) (node (lf 97318524510375) (lf 698134917183275016) (lf 97318524510375) (lf 97318524510375)) (node (lf 9076798002144061571270) (lf 8707745983091911983112) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 115457101795695841518534718)) (node (node (lf 29139004497941) (lf 963853888913047576) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772698647) (lf 828747553519894548) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338135) (lf 8781623034677966864398) (lf 6510338135) (lf 6510338135)) (lf 3178801)) (node (node (lf 972878684850667668) (lf 12080513076) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575917) (lf 1062946279485440048) (lf 4362575917) (lf 4362575917)) (node (lf 16577781959) (lf 9076590809066900946982) (lf 16577781959) (lf 16577781959)) (lf 3178857)) (node (node (lf 15637815463) (lf 94564443062316) (lf 15637815463) (lf 15637815463)) (node (lf 1630279) (lf 140754334580840) (lf 1630279) (lf 1630279)) (node (lf 68727329169461) (lf 8560262135479863541828) (lf 68727329169461) (lf 68727329169461)) (lf 107212853313564)))) (node (node (node (node (lf 1335431) (lf 1335368) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 95663954755630) (lf 1400875) (lf 1400875)) (node (lf 7181279307) (lf 7231763262812585050120) (lf 7181279307) (lf 7181279307)) (node (lf 1144050111280365750) (lf 9003074066341757288518) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1006739467) (lf 13087146056) (lf 1006739467) (lf 1006739467)) (node (lf 12953460911) (lf 1130534357481406472) (lf 12953460911) (lf 12953460911)) (node (lf 6510288921) (lf 1153051256106614792) (lf 6510288921) (lf 6510288921)) (lf 3416479)) (node (node (lf 10256632912558071889926) (lf 774704902915325980) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339772813337) (lf 1044920335768289302) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990891) (lf 8781442895090918227990) (lf 1990891) (lf 1990891)) (lf 3506497)) (node (node (lf 6510092317) (lf 622664) (lf 6510092317) (lf 6510092317)) (node (lf 4362592311) (lf 1130537659237564472) (lf 4362592311) (lf 4362592311)) (node (lf 68727060930605) (lf 8781478938181588418608) (lf 68727060930605) (lf 68727060930605)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 1597552) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 1144014369366540342) (lf 59926403915789) (lf 59926403915789)) (node (lf 1958111) (lf 7969669054559328321544) (lf 1958111) (lf 1958111)) (node (lf 1693418338862694456) (lf 9076870070726705397868) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1171471) (lf 85772107743256) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 1130522263121756172) (lf 1482805) (lf 1482805)) (node (lf 614427) (lf 9076861010750892507148) (lf 614427) (lf 614427)) (lf 3195157)) (node (node (lf 1677910037) (lf 100067101294636) (lf 1677910037) (lf 1677910037)) (node (lf 106115288703129) (lf 1071946881670430756) (lf 106115288703129) (lf 106115288703129)) (node (lf 15906709733) (lf 7231916400593078714404) (lf 15906709733) (lf 15906709733)) (lf 3440973)) (node (node (lf 12148121765) (lf 16912449620) (lf 12148121765) (lf 12148121765)) (node (lf 141300197744825) (lf 140754334285892) (lf 141300197744825) (lf 141300197744825)) (node (lf 17114718443) (lf 1153030368069730352) (lf 17114718443) (lf 17114718443)) (lf 3383707))) (node (node (node (lf 4764803079) (lf 94568939651116) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 6443139144) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 7231916385199915925512) (lf 65426915254343) (lf 65426915254343)) (lf 114852565098911132447113276)) (node (node (lf 1450127) (lf 139648178307096) (lf 1450127) (lf 1450127)) (node (lf 101716973625493) (lf 972862741193359374) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321749) (lf 1153018271159943182) (lf 6510321749) (lf 6510321749)) (lf 3211559)) (node (node (lf 48932092846089) (lf 117659421818926) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564843) (lf 140754334040102) (lf 1564843) (lf 1564843)) (node (lf 7449927751) (lf 7969885242734605287460) (lf 7449927751) (lf 7449927751)) (lf 3318163)) (node (node (lf 11745419399) (lf 783720899605282860) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 1130533263338471512) (lf 1728707) (lf 1728707)) (node (lf 1657386792527921200) (lf 1153029269094957112) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 89620398997528))) (node (node (node (lf 13356032135) (lf 1135014320561684532) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715651750) (lf 1130485978969063432) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076798002144061472918) (lf 1153029265873731592) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445881521099734106334)) (node (node (lf 83418980840616371656237060) (lf 963853889584152600) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 65424633159703) (lf 891797948303196180) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114587351) (lf 7969669061156398088212) (lf 17114587351) (lf 17114587351)) (lf 3375413)) (node (node (lf 237595) (lf 12214403126) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 1107982273275625499) (lf 4094074909) (lf 4094074909)) (node (lf 1908841) (lf 7969876236634862157862) (lf 1908841) (lf 1908841)) (lf 3359083)) (node (node (lf 12416589989) (lf 963864884700430380) (lf 12416589989) (lf 12416589989)) (node (lf 12027736550504384708614) (lf 1099008059705819244) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135041812513980596) (lf 1153049061109858372) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1134996726765027356)))) (node (node (node (node (lf 1335443) (lf 622659) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 819754093060210740) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 9076437670186895654920) (lf 59928551661581) (lf 59928551661581)) (node (lf 9372058511608756486326) (lf 1153056757825585222) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 42334217674757) (lf 6443073603) (lf 42334217674757) (lf 42334217674757)) (node (lf 1450157) (lf 140754333794312) (lf 1450157) (lf 1450157)) (node (lf 14564376728) (lf 7305649320498383061004) (lf 14564376728) (lf 14564376728)) (lf 3547567)) (node (node (lf 118207768879251) (lf 810733701276532764) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655833) (lf 1130534358420930582) (lf 3825655833) (lf 3825655833)) (node (lf 1990819) (lf 8707745990788493377558) (lf 1990819) (lf 1990819)) (lf 3195205)) (node (node (lf 319523) (lf 917576) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 891820488761327684) (lf 8523341879) (lf 8523341879)) (node (lf 139104127590573) (lf 7305793455477668479024) (lf 139104127590573) (lf 139104127590573)) (lf 3506553))) (node (node (node (lf 13221568645) (lf 17046986878) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 9371909859828724056118) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 7231862342004387381256) (lf 5839167571) (lf 5839167571)) (node (lf 1040507) (lf 1153055660998295662) (lf 1040507) (lf 1040507))) (node (node (lf 148437156880394) (lf 94568200896536) (lf 148437156880394) (lf 148437156880394)) (node (lf 31339638464533) (lf 1071941932861472780) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810635) (lf 6493929531958414721038) (lf 1810635) (lf 1810635)) (lf 3391773)) (node (node (lf 1677910025) (lf 11543412780) (lf 1677910025) (lf 1677910025)) (node (lf 499763) (lf 882796796832153638) (lf 499763) (lf 499763)) (node (lf 16443613413) (lf 8707655926492527198244) (lf 16443613413) (lf 16443613413)) (lf 3375445)) (node (node (lf 15369412773) (lf 138552827412566) (lf 15369412773) (lf 15369412773)) (node (lf 9445602264933595545776) (lf 1130531063107223622) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140203773452463) (lf 9076770958549554233392) (lf 140203773452463) (lf 140203773452463)) (lf 3506559))) (node (node (node (lf 2617434119) (lf 810743601377476654) (lf 2617434119) (lf 2617434119)) (node (lf 61026184060943) (lf 7516979276) (lf 61026184060943) (lf 61026184060943)) (node (lf 103367511432038939215151126) (lf 8781442887394336833544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445872513900345000124)) (node (node (lf 96766553849992) (lf 7084369463003828371480) (lf 96766553849992) (lf 96766553849992)) (node (lf 134702322458773) (lf 1071941932995690510) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820749) (lf 8781532962685419290638) (lf 6241820749) (lf 6241820749)) (lf 3326247)) (node (node (lf 101715094462601) (lf 139649654702126) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466523) (lf 882802294390292528) (lf 1466523) (lf 1466523)) (node (lf 6912794663) (lf 9076689887159191650340) (lf 6912794663) (lf 6912794663)) (lf 3473761)) (node (node (lf 15503515783) (lf 810742497369554988) (lf 15503515783) (lf 15503515783)) (node (lf 97926090784102505085681668) (lf 140754334449752) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577880243) (lf 1153051259327840312) (lf 16577880243) (lf 16577880243)) (lf 10469531676))) (node (node (node (lf 1188963496369373188) (lf 107214598111286) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8781505959233624260750) (lf 792718755695558664) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401685) (lf 8781541966586139164680) (lf 5973401685) (lf 5973401685)) (lf 9408965512754617893054)) (node (node (lf 86321931657349) (lf 95667980976156) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669479) (lf 1130531059751780372) (lf 135802102669479) (lf 135802102669479)) (node (lf 876645) (lf 9002983966861419020308) (lf 876645) (lf 876645)) (lf 3522869)) (node (node (lf 1269907) (lf 12214599734) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 140754334122032) (lf 8389107741) (lf 8389107741)) (node (lf 13282160193960349040712) (lf 1153029267886997542) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3309933)) (node (node (lf 15637880997) (lf 810743596075876398) (lf 15637880997) (lf 15637880997)) (node (lf 57729259987013) (lf 140754334613612) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023543) (lf 1153051260133146692) (lf 2023543) (lf 2023543)) (lf 13087637548))))) (node (node (node (node (node (lf 90119) (lf 12080144436) (lf 90119) (lf 90119)) (node (lf 15637880969) (lf 9371765740242601426990) (lf 15637880969) (lf 15637880969)) (node (lf 57730333745221) (lf 140754334679156) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826975031351) (lf 8707836089169320017990) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10268778631) (lf 107215269199936) (lf 10268778631) (lf 10268778631)) (node (lf 62126769446957) (lf 891797947497889800) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973401625) (lf 8707836055084459556872) (lf 5973401625) (lf 5973401625)) (lf 141304291885248)) (node (node (lf 702645114753925252) (lf 10469605404) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651925158) (lf 1130494776001740822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990885) (lf 6494001593950499291158) (lf 1990885) (lf 1990885)) (lf 3440955)) (node (node (lf 85837127663780156267462668) (lf 12885524544) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 1130522266074546232) (lf 12685058221) (lf 12685058221)) (node (lf 15906726059) (lf 9003056034351061729318) (lf 15906726059) (lf 15906726059)) (lf 3375473))) (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 98962489638964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285601103884) (lf 7305577260705321746440) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7986815033) (lf 1153051261475323992) (lf 7986815033) (lf 7986815033))) (node (node (lf 11610988683) (lf 13087014996) (lf 11610988683) (lf 11610988683)) (node (lf 7717969971) (lf 747682759690207244) (lf 7717969971) (lf 7717969971)) (node (lf 761883) (lf 1153018271025725452) (lf 761883) (lf 761883)) (lf 3326217)) (node (node (lf 118209782145159) (lf 85768350105628) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719541) (lf 792723704772952100) (lf 106115288719541) (lf 106115288719541)) (node (lf 7047258181) (lf 9002983967960930648086) (lf 7047258181) (lf 7047258181)) (lf 3227975)) (node (node (lf 1351717) (lf 786508) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 1130531062973005892) (lf 12819292335) (lf 12819292335)) (node (lf 1135037413930598572) (lf 9076680886557006659632) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3391869))) (node (node (node (lf 13221666949) (lf 810742501865848876) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 105559559340096) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135043605) (lf 1153011673687425032) (lf 64327135043605) (lf 64327135043605)) (lf 2056435)) (node (node (lf 1171591) (lf 10201137176) (lf 1171591) (lf 1171591)) (node (lf 93091568025198314593337380) (lf 738675560569667598) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1826971) (lf 7305649321597894688782) (lf 1826971) (lf 1826971)) (lf 3178785)) (node (node (lf 3825410069) (lf 139649520484396) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558540946620442) (lf 1044926383417786406) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15369543845) (lf 9076626836764408348708) (lf 15369543845) (lf 15369543845)) (lf 3359063)) (node (node (lf 30239724199943) (lf 16912449648) (lf 30239724199943) (lf 30239724199943)) (node (lf 565315) (lf 1098987171132375110) (lf 565315) (lf 565315)) (node (lf 62129856946225) (lf 1153051258790969392) (lf 62129856946225) (lf 62129856946225)) (lf 13087473688))) (node (node (node (lf 11208302727) (lf 107214061568046) (lf 11208302727) (lf 11208302727)) (node (lf 91276186993368266130636814) (lf 139646433362016) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 135804250415255) (lf 7305793433487435923464) (lf 135804250415255) (lf 135804250415255)) (lf 14093884496544902529086)) (node (node (lf 1220629) (lf 864774697781821464) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 738675560972320788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389369885) (lf 9076689875064563744782) (lf 8389369885) (lf 8389369885)) (lf 3506477)) (node (node (lf 119309428007049) (lf 12080283700) (lf 119309428007049) (lf 119309428007049)) (node (lf 9224227824150015983770) (lf 1130522265537675312) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16577847527) (lf 7231916401692590342182) (lf 16577847527) (lf 16577847527)) (lf 3195235)) (node (node (lf 11208532105) (lf 94563637723180) (lf 11208532105) (lf 11208532105)) (node (lf 13222035588) (lf 1130537662458789992) (lf 13222035588) (lf 13222035588)) (node (lf 8389566517) (lf 8560181070686570725444) (lf 8389566517) (lf 8389566517)) (lf 810737553593761820)))) (node (node (node (node (lf 1335429) (lf 12885450816) (lf 1335429) (lf 1335429)) (node (lf 1044936279761125512) (lf 95663954690094) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12101532535098123534404) (lf 5534662808028219293704) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 140204310323383) (lf 8707908146763358076998) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1122437) (lf 13086851144) (lf 1122437) (lf 1122437)) (node (lf 11879702701) (lf 1130531058946473992) (lf 11879702701) (lf 11879702701)) (node (lf 5973385289) (lf 1153049057083326472) (lf 5973385289) (lf 5973385289)) (lf 3187075)) (node (node (lf 810733705035423876) (lf 10469900316) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9076653868811560468630) (lf 882790749182656534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990887) (lf 6789194535126662774806) (lf 1990887) (lf 1990887)) (lf 3408193)) (node (node (lf 8117414155484147122316) (lf 12885819456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091053) (lf 1130533261190987832) (lf 16980091053) (lf 16980091053)) (node (lf 62129722712141) (lf 1153052357631524902) (lf 62129722712141) (lf 62129722712141)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 1597536) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 864791188845625398) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827015) (lf 6124994647185017716744) (lf 1827015) (lf 1827015)) (node (lf 7047159865) (lf 1153051262549065832) (lf 7047159865) (lf 7047159865))) (node (node (lf 11611119757) (lf 7516979267) (lf 11611119757) (lf 11611119757)) (node (lf 16308953267) (lf 882790748511567884) (lf 16308953267) (lf 16308953267)) (node (lf 778267) (lf 7969885229540465754124) (lf 778267) (lf 778267)) (lf 3162383)) (node (node (lf 963870386017198214) (lf 1134992876326748188) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 106115288719513) (lf 1130512369127571492) (lf 106115288719513) (lf 106115288719513)) (node (lf 7852564549) (lf 7231871364596804927524) (lf 7852564549) (lf 7852564549)) (lf 3457353)) (node (node (lf 10773348923200854310916) (lf 14362001492) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592305) (lf 1098986071620747332) (lf 4362592305) (lf 4362592305)) (node (lf 62129856897071) (lf 8781541988576371720240) (lf 62129856897071) (lf 62129856897071)) (lf 3506557))) (node (node (node (lf 1006706695) (lf 94568939356204) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488486540) (lf 1135012667535917120) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726246480931749908) (lf 7969741112153366380552) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 14020088513050675347516)) (node (node (lf 11879440525) (lf 10201333784) (lf 11879440525) (lf 11879440525)) (node (lf 134702591025331) (lf 1130511268139532302) (lf 134702591025331) (lf 134702591025331)) (node (lf 1663131) (lf 1153012773601722382) (lf 1663131) (lf 1663131)) (lf 3309861)) (node (node (lf 3825410057) (lf 11677532206) (lf 3825410057) (lf 3825410057)) (node (lf 1548443) (lf 1130534359494672422) (lf 1548443) (lf 1548443)) (node (lf 7986815079) (lf 8707745998485074772004) (lf 7986815079) (lf 7986815079)) (lf 3391835)) (node (node (lf 10847144907794593103878) (lf 7084333445201925619756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1614019) (lf 1044953871208480856) (lf 1614019) (lf 1614019)) (node (lf 13577312605488510992432) (lf 1153055656837546032) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 819744752580083736))) (node (node (node (lf 13355835527) (lf 98966986031156) (lf 13355835527) (lf 13355835527)) (node (lf 105015240155303) (lf 698136016694919176) (lf 105015240155303) (lf 105015240155303)) (node (lf 8191327264458147414166) (lf 8781532959386884407304) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141304358953199)) (node (node (lf 46731190542357) (lf 83569326850072) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508519) (lf 1130504671472320532) (lf 65424767508519) (lf 65424767508519)) (node (lf 8523620447) (lf 9076861011850404134926) (lf 8523620447) (lf 8523620447)) (lf 3211569)) (node (node (lf 972878684850667656) (lf 138550545711156) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575901) (lf 1071953478740197424) (lf 4362575901) (lf 4362575901)) (node (lf 16577781927) (lf 1153018272770555942) (lf 16577781927) (lf 16577781927)) (lf 3211625)) (node (node (lf 12416508041) (lf 1135001672419475500) (lf 12416508041) (lf 12416508041)) (node (lf 12027664485213765386246) (lf 1071986464089030764) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 139104664576181) (lf 8707836088069808390212) (lf 139104664576181) (lf 139104664576181)) (lf 89620667334684)))) (node (node (node (node (lf 1597575) (lf 589891) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 95665028595758) (lf 3154485291) (lf 3154485291)) (node (lf 1925323) (lf 7305550239107557474312) (lf 1925323) (lf 1925323)) (node (lf 1144050111280234678) (lf 9076861042636729712710) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 11476770955) (lf 139648916504648) (lf 11476770955) (lf 11476770955)) (node (lf 1450159) (lf 1098953083653939208) (lf 1450159) (lf 1450159)) (node (lf 5973286937) (lf 9003083039456151584776) (lf 5973286937) (lf 5973286937)) (lf 3449251)) (node (node (lf 10256777027746147745798) (lf 774704904257503260) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3825655861) (lf 1130531059885998102) (lf 3825655861) (lf 3825655861)) (node (lf 1925315) (lf 9076590800270807924758) (lf 1925315) (lf 1925315)) (lf 3522881)) (node (node (lf 6510092313) (lf 688200) (lf 6510092313) (lf 6510092313)) (node (lf 4362592303) (lf 1107986671322202139) (lf 4362592303) (lf 4362592303)) (node (lf 62129722466349) (lf 9002839867066505691184) (lf 62129722466349) (lf 62129722466349)) (lf 3408249))) (node (node (node (lf 9463472261) (lf 16912769148) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651620) (lf 100062001266742) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1958031) (lf 8781325793804024987656) (lf 1958031) (lf 1958031)) (node (lf 1693418338057388088) (lf 1153052362329145452) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1215997189164187654) (lf 6346382606463792283672) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 31339638579237) (lf 1044920335097200652) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608356753915930) (lf 1153051256375050252) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162391)) (node (node (lf 13745439023113) (lf 105564659515436) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 140754334023716) (lf 12416622745) (lf 12416622745)) (node (lf 16443580645) (lf 7305703376888051138596) (lf 16443580645) (lf 16443580645)) (lf 3457357)) (node (node (lf 11611185285) (lf 17046683732) (lf 11611185285) (lf 11611185285)) (node (lf 141300197744817) (lf 972886381565771846) (lf 141300197744817) (lf 141300197744817)) (node (lf 140203773485231) (lf 8560262124484747264048) (lf 140203773485231) (lf 140203773485231)) (lf 3408255))) (node (node (node (lf 1543626759) (lf 107213927350316) (lf 1543626759) (lf 1543626759)) (node (lf 26941189349415) (lf 117654187327560) (lf 26941189349415) (lf 26941189349415)) (node (lf 48934106488855) (lf 7305703361494888349704) (lf 48934106488855) (lf 48934106488855)) (lf 141304224719085)) (node (node (lf 1155209) (lf 774702703623634968) (lf 1155209) (lf 1155209)) (node (lf 134702591025317) (lf 1044920335231418382) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510321741) (lf 1153022669206519822) (lf 6510321741) (lf 6510321741)) (lf 3227943)) (node (node (lf 84122774184073) (lf 11677728814) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564827) (lf 828759098861748272) (lf 1564827) (lf 1564827)) (node (lf 7449927719) (lf 8707755005684329529380) (lf 7449927719) (lf 7449927719)) (lf 3375457)) (node (node (lf 15503581351) (lf 783720900679024684) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 1130534362850115672) (lf 1613893) (lf 1613893)) (node (lf 111830139851395719213236274) (lf 1153030368606601272) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 1134996726496591896))) (node (node (node (lf 7305658333200028598407) (lf 1144013272338382900) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781442908838841073806) (lf 738675560167014408) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798001593970114710) (lf 7969885227341442498568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445881521099734106302)) (node (node (lf 86321931657363) (lf 1134990677303361560) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855654) (lf 1130512368053829652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2089183) (lf 1153011674492731412) (lf 2089183) (lf 2089183)) (lf 3391797)) (node (node (lf 221203) (lf 12214435894) (lf 221203) (lf 221203)) (node (lf 8389107765) (lf 1107982275759226928) (lf 8389107765) (lf 8389107765)) (node (lf 7584161895) (lf 8707745999584586399782) (lf 7584161895) (lf 7584161895)) (lf 3391851)) (node (node (lf 11879620745) (lf 94565516967980) (lf 11879620745) (lf 11879620745)) (node (lf 14430036103) (lf 1108015261108060268) (lf 14430036103) (lf 14430036103)) (node (lf 138554908754100) (lf 8781713136357328388164) (lf 138554908754100) (lf 138554908754100)) (lf 1144003926019784732)))) (node (node (node (node (lf 1597587) (lf 1597516) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 819754094670823476) (lf 11611234443) (lf 11611234443)) (node (lf 12249124504285601153092) (lf 5534689829625983565832) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7986913385) (lf 8707908156658962727000) (lf 7986913385) (lf 7986913385))) (node (node (lf 42334217805837) (lf 10939662412) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460909) (lf 698136016963354636) (lf 12953460909) (lf 12953460909)) (node (lf 14564376728) (lf 9002749775282748817420) (lf 14564376728) (lf 14564376728)) (lf 3178761)) (node (node (lf 100615582834823) (lf 819740900531290140) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542169) (lf 1130537656955863062) (lf 35737953542169) (lf 35737953542169)) (node (lf 8929278100447367282850) (lf 9076680872263355498518) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293509)) (node (node (lf 1351843) (lf 16912449608) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 1130512371275055172) (lf 8523341871) (lf 8523341871)) (node (lf 138554371817700) (lf 7969876242132420296752) (lf 138554371817700) (lf 138554371817700)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 17046683715) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 1135007169977778230) (lf 97318390243469) (lf 97318390243469)) (node (lf 7718215763) (lf 7305649318299359805448) (lf 7718215763) (lf 7718215763)) (node (lf 1007731) (lf 1153056760509939822) (lf 1007731) (lf 1007731))) (node (node (lf 148437156880390) (lf 95667712540696) (lf 148437156880390) (lf 148437156880390)) (node (lf 64325255864357) (lf 1098963530625744908) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056413) (lf 7231799294908138962958) (lf 2056413) (lf 2056413)) (lf 3440925)) (node (node (lf 5972893719) (lf 117659287601196) (lf 5972893719) (lf 5972893719)) (node (lf 499739) (lf 1130511269750145062) (lf 499739) (lf 499739)) (node (lf 15906676933) (lf 9002803831672416895012) (lf 15906676933) (lf 15906676933)) (lf 3391829)) (node (node (lf 99517413499013) (lf 139652339056726) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 1062958374113345606) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911023) (lf 1153040263674527792) (lf 16040911023) (lf 16040911023)) (lf 3539327))) (node (node (node (lf 4764917767) (lf 864786796906020910) (lf 4764917767) (lf 4764917767)) (node (lf 25841409253391) (lf 138546787385420) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441748167) (lf 9002803816279254106120) (lf 119311441748167) (lf 119311441748167)) (lf 9445872513899808129212)) (node (node (lf 1543675923) (lf 819738699897421848) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 1130534357884059662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8389369941) (lf 9002893891570336563214) (lf 8389369941) (lf 8389369941)) (lf 3375405)) (node (node (lf 119307280507017) (lf 100067638165556) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056371) (lf 1130511270421233712) (lf 2056371) (lf 2056371)) (node (lf 16040927463) (lf 9076861023945032040484) (lf 16040927463) (lf 16040927463)) (lf 3490145)) (node (node (lf 100617059360903) (lf 7084369473998944649260) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 1062977065811017832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2007157) (lf 1153052358839484472) (lf 2007157) (lf 2007157)) (lf 13087506460))) (node (node (node (lf 1188989884648439812) (lf 100066497560630) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1450033) (lf 1130500272620437512) (lf 1450033) (lf 1450033)) (node (lf 48934106603545) (lf 9002902895471056437256) (lf 48934106603545) (lf 48934106603545)) (lf 141304359002305)) (node (node (lf 99516339658901) (lf 98966515908636) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669463) (lf 1062934734143586324) (lf 135802102669463) (lf 135802102669463)) (node (lf 827459) (lf 9076861015148939018260) (lf 827459) (lf 827459)) (lf 3359031)) (node (node (lf 1269899) (lf 12214730806) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 882806692436803640) (lf 12953559221) (lf 12953559221)) (node (lf 15638249700) (lf 7969885243834116915238) (lf 15638249700) (lf 15638249700)) (lf 3162479)) (node (node (lf 15637717129) (lf 810743596881182766) (lf 15637717129) (lf 15637717129)) (node (lf 40136939708425) (lf 1130537662861443182) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986896951) (lf 9003083072441500418116) (lf 7986896951) (lf 7986896951)) (lf 11678277678))))))
set_option maxRecDepth 524288 in
private def p25572 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195c2cf47738d4e1dcc2be4f738ee61a9a7b8c5c11d853dbe2e5857c9edb3bec03e4f5780e63d5a7b5c13d00f91e8e1e8807308d60fe23bdc7a30ef51e5605d86af8f421aba3c0c7950f01166e119852b083a166a7b4c14500f917de02a813701be17da7b3c6d3051517de17a845b0bee3d223c2c5b30dba1c2c3c24ee58a723b92381c7b50e060d1a7b2c563025d3d1e0ce8f469ec7176430943ef87920fba7b0c2ed1e913d7e1d28e449e8301847a48f410db90fae1e783ea8ddb02ec35887268da71bb436946b78f421ada7aec2ed03a10fa61e783e89e873d0c0404083833a020a2cdc5810b353d6e22986169eb3037c08c4f578ac63ac27aac5110a2600827a9c3c905ea3c947a48f379e6e1ca21f4c04307d13af61e885611d793d462aa83f09e9f01541f847678f461d9c2804f0f85b217e2042c19d00a6020e2ad8f0e8003020c00080849e9b0f1c01583e09dcb0f3c7724ee99dd2167a77bc5d90cae17ca38ecef70e39110e01584429e9706742ad82f503a13d260ce855d03a13bf60ce814105da3bf40414f4784b2073a7a2c7291e6e073a7a1c6a71e831c2c3958f069e7f00fc7684f3d8792156422a83f29cab002c00b8e549e773a6439244c389861b7279cc2d902153cde3aa86da9e6b14542e14f3384b6073a774c5150be5110e1e3852f08860f82261c70b0e560fc223ac3d11dd111ce23984c308e93cc62ec85430a3d3cbe22283e09e5b150c7754f2b879e3952002c051023200140404f29827a0202793c2f50bf53c962ac845b07e51a963aa86a4861b15b403483f886170c2c1a9830c822f015c08b4ed383363b4a2fdc19d0bf53a860ce8259039e02de05b87838dae1ac63ca86b08d73003400581288bf7154c02e81d08bef046436c82e98f061ae2172c2e906960b922d4c3ab1d4104be29c857e825b04bc009812c8b4b17ec28385f68a0b16a428285a49e4708e4790c7ad0dcb1e3c3724f1f8a8e070a78ec3a706090386070812a8ee71c2c3b9468f8d1e1db20d7c19b005a08d40d7461b81c2042a30bc6170a1e186a0f0c1a10ade0782213c3a3084d3c6e14d83c09e331efc384c3470e321c22380c79b0e013c5e2b3866f0c2906360bd818c8ce719cc1d185c29e2b068c10f80209e2701547794f119c8a0ce40824f0f85de0742786c3a307753c2e02a80291de51c8e34f868f8d1e1c8c1f84f09802a147a783c55d07e30f241f843e5879e0f92782c3c900c20fca781c05300c231fa780c2a906cd3bfe0d0856b0a3d3bf60e88efb9ca21a7a77cc07f0d971b2c77bc7a30d411bc63ca86f09deb15f40e78e510ed91bb63d086ec9de70f241f8807f0f671c8c3d0869e8e7b1ecc3da873c96f3187c5bc4ef1843a09ca777c4491ddb1eac3a0c79b0e81392e31d8e4a9dd70f3c774c03d07d53b9e28f86470bb61342772c04707d53b8e18e8325145d3b861cb83b28f331eac31a86978d2e1e6276fc3710c9d3b7626c864c87bf0f1c1ef4edb8f421c8a76cc19b035d193e31d864e8c9b18ec3264a739db229cc09a8a709db3051409e8ae49daf18ec1bb864e9dab157c2bf4ed3857a14a401881b09da303840834ecf8c8a13d430886789d9b18f43008664894b0dec2cc8652884f087414882788847108c25284269d97135424484fa8cbf138c2c98e4a878b0e9433d410f8c86197432f85d90a7a147a084c109001a043a1e1c3c506920f0a764c04707cd3b1e220843308dd3b1672387569cfb0a4473e4ec3875619f2760c53907c93afe29481ae9d630f447584677875219da75ec46307f13aee15783669d730aa4183467d8c8a19f275bc3cf033e012401046b58f461ad23bfc7a10efd2b7e56f8add09a13ad62a3804907d11c7e3aa871e9d671e8c3654eb188ca0fe2368c0e306cd1a4e231861884df1a4c368409982fe0262136c26f04da0d9a757c433086209e2756c64503c215ac2b7867c9d5706840f04ea981c204a2753c43316c13a9619c8ea387020a6c1dd4ea18c8a13dc2e0867a9d3f06842b881e09d3b0e0c1e046ab8f2a1aaa749c38507811bf60bd8e928d3b1a7437e4e9b8c86197a74cc7a30e391d1e3da87469d2f1af43ac46e18f521b8274ace490eb11d2e3b0874a8e931a5c3a44e8d82f63a32749c38303193a4614a83bc9d1f1c7c3aa86ce8d7f1be43cd86be9d1b13a474646778c8a19da746c39103193a2e2f383770ca13a262c285a09d0f0a5473d47878f0e1742742c6f90f361eaa741c21d04e93a062b0857e8f4f140c30a478d8ace185234ac7a70b2a1a543c485d48f0f1ecc3da87868d331a643c64e6586f2399273fce470f4939f61c083ba9ceb0dd473a4e7b86720eea721c3351c8539e60d181a506cd39de10e824e9caf18ec72b4e758c76139c2f386508d7b1ea435e4e739cbe0eca738c1b5070e0922737c70f0def1ea437b43d387a60f542684e6d854a0b22735c47d087a1132734c43d08b9399e2ca82389ccb139c2ca86529cc70aa410e838706cd398631d83210bce0ecc3278e5f9c921c3a72ec905118e258c72dc38901fe062a72cc33102dd395e27386509cab150c1f54e538d9239463d086d29c9f1efc726c3b30e2f1a7438b47658d1e1d9428046eb8f1e1baa374c7b50dd1392e2e886530f1239263d487a69c8f1ed43d94e458666390e1bf83ba8d870d0c11c469b8d361b0a0c5c17b0315) (q (ReplayFast.packedGroup 6 0x45c64980291ed91ace08b8c930d660ffc0218dfa9fc3045c0a78c929fa3099403f8efb039d3f2608b8c93026e05346958f571c493f1e3ca869e8e4f04f469546b3822e324c1ff8fce82c7114c24f411781ae32d408b8ddb01b637140fd820703de357c7168d8b0a5200b43648e511ef2034c67741578742391208bc0db1b8a045c7f08d8a822f07cc0ab8e2d0c5a38e47968dfb022e385c1fe86b300be3f2208bcfe31b16019c71681570ae23afc2198eb108a633bc69584a10266058c0f38cff1abe037c76981170d6e1b22359c0d31c5a18b471c8f2d1bf6036c6e28fc719de3f9435986b10ee21c9c7c983f11fa2385a7f2c0d71f1232d27f1c0db1b8a3f867e380d701a632d46778fcd80b23f0a7e3cfcd1c5a15342a88fc69fbf10c470b4fcd9f9a15742ab8fc79f8e385a016c02d045e3b627eec033057a06c27edc45307e93f6602e82ed03a13f0e04a8ea09f7b0aa41d3830891af12e423844ff823a03920abc1571f7a357a0abc0d302ad0a36759876f0af9055e0ab80db1b8a33bc06b8cb5005a08bc46b8e171f3e38b47e887690d921b3472886f11ef20a346c583b109fd235e67780d7196a036c6e2822f005a069c12681571c4a016c46b8f9f1c59235e3b4855108021b2476d809307e6121c46b44ff83de376a02bc095045e00b402b819b01be060c05086a90d5a002436784ff1db1055e04981571a5637ec01a8533034e389406d8dc501ae32d4126822f027e3b6436486af1f86235a0abcdfb02ae035c65a4ed18e4209bc0d8415781b6371404780350a6638941178ed90d921b3436786af0d561c7c7e18fd519fe055c768818101a6028404a8cee9f87389406d8dc507f63f0c70b8cef086238d412e80069faf01842ae8f329fab11141f04fbd9f7a38927e9c43319dd3f462e48fc69f9f3e646fd4fcd83e6362a7dec1fb03fe3ef2747c5331db23a3c1f04fcb87020eec1aa824e9f9334ac0af84a09f8f10c471a4fc59d6606c27decfbd1c593f0e1fd8fbe9f8318bc7124fbf8866385a7dec62f1bb504e617d81391d3d3eee3458681076a19f2792c55d00c2096c79243dd80660f7209cc1d30259045606f813902293df602f8f7c9f730cbc1dd46ed80b63d4412e86ec9f6f0aa416f40bf9d320f7a05ec2250a3d001e05f800701793ed60b181069deb3bd46994fb384ba16ca7d8c50d0b3d025e2c48097044d3ebe02b80be9f5b18ac69f43dd888a0f727d5c3a906cd3d7602e8f5c9f533b6c78347798b0a1de27d3c52f07c13e960e88f3707e51e0673386d709fa1e027d1c5271ccd3e860cb899a9f3f00f47cc4f9d8706062a7b1c5611ec502e635780b89f3701a47564f998a720faa597cb2d165e13427cbc06502553de602c8f789f2b154c0e74f938a4e15f27c7c05b1e613c967928f069edf14fc1f54f6182be12727a9c3a7060d3d1605280209e730254132878381761e0c0e74f319e0e157412c8f258e561b740e74ef58c4e35023c0c7810b653b3629a857e9d7f15c41fc4ead8ac60fe2745c0591d41197e31d865e9ccf154c77a4e658a463dba3dac5551e891ea60d08eac8f430dec733479b82ca3ce23c9c04f1ef1166e2e3859a8f1f014c7a34779879e3cc23bbc0611ea51dd61e48f248ed701847b0476983363afa252c63b09491d862788ecc8cab18ec32a41ad833606b20d9c19b036506ae0cd81aa8363066c0d8418782ea061a1eec3c707b90f8e1e383e2839706740e543f387920fca0e7c19d039d07360ce81cc8ccf18f4333466d8c7a19b2334c63d0cd1199631e86648ebf18ec73247558c763a2a328c63b0ca10fd61e483f48ca718ec329466b8c7a19aa38cc4071f1d1b1638c86c48e0f1d8438347438ec21d7a39cc7610e851c2e3b087388d4f1c2c35346918eaa1a42394c7550e511ace3aa86b28d5b1d5435647538f1e1d4a39bc78f0e6d1cbe3c7872e8e5b1e6c39646f98f361be23a8c7a90ea11c163d487048d1b1ea434647338f521cca2c1c7b50b051d363da874c8dff1ed437f40098f4200222ebc7930bad160e3ba85828ea71de42c147518eee160a280c76b0a011d3e3b48500896f1d4c25b474d8e9a12da383c751096d1c163a784b6868f1c1c1a3468d8e0a0d1a004c68d00111a4634880089f2314542d04f5180b63d427a4c0611e913c7e0cf8f1e835f14b40d74f0780c23c1a764c3cf1d9139f61d18e7c878b19141e24ec1879e3b02758c0731d6103960be80e4844f068c11346758c8a19d233cc6450cf119ee322867a831305ec0c4418f82f6063a0e1c19f03850f9e1e783e68b1719242c5465d8c86197232dc6430cb50fe61e883f88567069415946618c86198272bc37d1cad3dc627b8f708f4715b43d14ecf87523b3a74fc0751d3d3ad61e78eb484a70d6c1aa8306849b09341a6825288eb150c23a4f2f880e3cba7c7c0331e5d0c361e8846306193e362c2859e9f1714fc1f44e63874e398a36ec70b0db93e2604a80b89deb067412d85c91de9130e2a884c28d1f15443474f878eb21cfe3d4873e9e5f0f1c2938f2e9efb0f247be4f85833a09940e743e1878e0f820e8c19d03a13d760ce85531eb93e0e1c583669e8b06747a882651e893bde29e8ef69f03000c03f4f7f804e05340404f7d88ae0fca799c19d1e653dee0b0849c9ef3154c7a34f778a4e15342e4857c9e1f17642a18f0e9eeb) (ReplayFast.packedGroup 6 0x1a8238ec0271efe1c7479746b5888e3e9a2b4c45305d63e92160c6f50591045e28a85f881eb045c64980f51bf600ac1608cef009e01fc34f8edb1ea2362c05b84311f9d0b0605b8117192603d46fd83ff1fbd098e29480290aa6013c350869f1d6639443b481b10f263e540e882a506e6097c13187030dbe08e207acec91ea2362c05b8e3901e9045601384091fa903d667781171926013c7a88d8b19fe009c71a8ddb029601f434f8e510d421ad47a38dc5022a38b42b48dfb016e157c08b8c930296009c06c8cb503063f8422382c101e915a608a8e2d0a723fc208ace351bb6045c6498cef009e33fc013814b00fa1a847598ed31abe3dac7a88d8b022e324c71a8ddb19fe009c677804f029601f408a85691a55045634f86b705da04522b4c40b0ad23c4c70b4569816e15a47588fc09c7315747ef4e3599fe38e47168f511b16154c08b8c931fa63bcc71a4e39822e324c0138f511b1633bc02780b70abe38e47e48e170aba080c6e28f470db61a9403f83ff025e37ea71cc117192607f46af802719de013c7f98e390a6e3fc676a80b69f9f3c1c70b4f519ea238b47f88fce9fe714c4161807d0d9606c27f8c1171926053c7a88e2d1fe6357c67780b70ad63fc27f9cf5103d238b27f8c117192600a4027807d0d423acc7f48fe19fca38e27e9c1171926101471ace351c2d3d4605b8fdf022e324c7a88dfb1fa600a475a8d5e9fa7154408b8c931f6710147894f518aa2045c64984051fc13bce0138f129c6b10c405b4e258a5200b23b9c551080a00a4230c5290ee50af60128f1283d7162411341398056020205bce35057a38b409c8cb5016e3bcc6af8f511b8a38946c58fb319de11840f58dda9f673f4c7d98ff29fa7045c649804f00aa3f4a7a8c5290a9a1724146802c9c4b045c6498e3500a602dc09c8cb51fa203546774461857a38b42308d2b016e04e465a8e35022e324c7f1869f1db63d4470b862f0ae23ac47124fe3804a013c03f4ef39c6a0af47168ef30b9237147f88e351fc602dc09c8cb5022e324c0298fd11f6633ba779cfe30d4a1dc47794fe388c234ac05b811719263fcc02980551b1600047f18e169feb119475f4fe38ae2045c6498eb11fc53fce05b8117192604e465a802500fd3bce05b8e35057a38b42a6857d1f2614847798dfa9fe3078c6c54fb38d3e3b6c05b8e35057a38b42a6843307e2385a230c1171926014405b8e35057a38b42a684611c2e1c8c05b8117192604e465a8f2980a2009479447738ee601fa230c1171926014405b8139196a009403f869f0d5e10cc7c48cee816f0af471680b71a563ecc6af852908c13ece08b8c93057a38b42058f6b9d6a37ea779c04907d502de09c8cb5057a38b408b8c93080a385c2068e251c6a3ac42b884331b1633bc0298265012a02dc7f84461827232d408b8c93004a01447b5811719260af4716840b1bf604e465a80250d423acc23081b088bf10a422f446187ca3b242a18cff058638e222fc46108be134209cc2bd1c5a045c6498139081637ec27ec04307cd04e671a82bd1c5a153408b8c9309fa357c29481391de6014c6c58fb303d637142e4857d1fdf1dc47dfc6a500013ece08b82bd09fa084c08b8c931de6013c0678cee9de704e415e8e2d09fa357c2948fef1c6a153408b8c931de6020209cc2bd1c5a13f46af85291c6a153409c8fb31de71a943b8857d0b9203646e2413982663bcc70b8117192601440298d2b1b1605440a78e251bb6119409c4fb39fde045c03f8c9289fb3fbc08b8c931f7e33bc027807f1f7e33bc71a82bd1c5a153434f86a51fe61dfc3b88dc50b9215f427e8fb29f7f3bcc7df4ff3822e324c02782bd1c5a38d434f8e5103c6362c7f8c2651f293fbe08b8c93005200ac6af8dfb1fdb151c1f44ef39c6a0af4716854d022e324c78980231de53c2e09b80809de7045c64980290056357c6fd87278a8e0faa359c53907d10af67798dc51c6a045c64987271c2e015478586b307fe32d46fd80251dca33fc7f686a10d3e3acc7288f331b1607a46af822f03560af47e74fed9dca33fc08b8c93196a00947b44f0b9c6a1c9c70b8ef31b8a3c2c7928d8a9e1738d43938e170aaa045c64981e91e16357a795c0471e553f860158f128e4f10cc3934fcf83e2376a799c5571e651c9e7798dc51c6a045c6498cef1fc2376c3938e511fd607c46c547279fc2376c7f6811719263bcc6e2804f1c6a1a7c03f807d1f9e32d404a872719fe3f2470b855503e23a846c54727822e324c7728dfb07fe10243938e169f9f1acc70b8fc919fe00fc7e786b31c2e045c64984090e4f38947ab87269fdb045c649802903fa357a7f0c11719263f8401180290056357c6fd853b07d53fae2ab878e9fd30afc7f44fe58a6e15fa7f0cef31b8a38d412e81171926013c7f0869f0d5e001a7f0c117192601fc03e81550282052c7128d2b19fe3d5c7728e1707fe37ea779ce351fca3f8465a81ed1b16155c7798feb1e7233ba7f5cfbf022e324c1ff8ec11bf53bce71a81ed1b16045c6498fe1196a00947f28fd119de10cc70b8e350aae045c7798c929fa3155c0128fd09fd314c40d84fe785520c227e9cfd31c2d3f9608b8c9300a607b46c54fe382a238927f0c2031bb63f8471a81ed1b16155c08b8c9300a607e46af80291fc6073c1328cef0866385c3598f429fc7))) (q (ReplayFast.packedGroup 6 0x1ee437b86970592052431a4995932a2a5c4cd505d892218d254bca970eb2135c4cb905d134213bc39cc48b09f51bee2d8826889670b2437a86fb0e061ce4259844ca0bb06a44c2905b870a19fc1d2904985420f0254bc03712722a5c370899d0b2e314c4a79049035226141d189970bd6258c82cc2991c89412601b8939152e1cfc0d489851336135c4ce85970e66109425886e118a6253c35e8385132e365c0739049120a13a40c55049835226141d180371272064c7bf88c712c63d4e14c8e429b2f122c2264c53842e0a0c11c4a978136027c7468904903316642718654902b0e4474d479f89c6129239dc7170e751b8e2f583af86da1b8a0d4c03712720db43cf81331336065448289970352267c27483911d1a39740c5809b064217ac0738995075e2054371c8190e1e0ecc1a1834104720b2437c86e290331b8437b8c52902b165c4ce43af850e26720d4c99b132e122c0ca89050f3e00dc49c836d103220547fc85e50f561eb43d886970dca1c5c0d4896301fe0e240c48995013602940558599075e09fc14083b1129e18e42ba8093066e05a4108817103aa126408e8020875f0db411d8239034e0d0c1d9831106360b7c1548974835300dc49c836d132e3fe43d887170bca192c3cf82b5064216940d483b31dc20e544a78975052e0cc46cb41a9932e17944cd848b006e24e41b68ff90f561a5c19086350bfa18e42a7864b056a169437c87a50c761e7c13f828705020ebc80f894f012606a416382a3054a25d40e983311ea506a62ba8133034e06a4109857d06621dc44ba86a5054a000454b8702a05f0cc4104501f868a08ac163500b81ce112a7d0c09302e1314e11c834505911e7e7d088c6806f00dc4cd8195120a0e3470b80af2046265c2698189133e179424580e706e24124328469d8d3a1e7a20cc7410899030e20c80c2902f077c78e46918d221d3a409c4f1205d086630083990cd100de4ce899b201626844c28381006e24140c988c7053e3ee44ba84ef0452407c4cf905906a60d541d1894f06720f0c10c902912c508661ce86030cd21ee434b87010f6e231c31e8175102e204c1ba82a5062e086434682f70bd2178c10d81c904ae024c3b38c530d42000282cc985006e24144cd81931d4a231a7dcc3a11f71086637b817506ea0a9418b868d058e0b2417b8633043200c407581c70af200243648ed8a0af08740648272a0ab0ccc4b1505389ce4002828c5e72061407e1c083391cfa0eec4a79005074216c44ba86030cce1edc7248ff7132d402e4cd8985074a00dc48283810326136c463829f07820eec721867f06220cbc4b1899f12ea179c152902d01e6265a01bc985070200dc463901f09a613a44cd899f132e1234057818901ce402c2f290491db940ae80a902aa09f404c3de502b86ee17b4328501f8702385a4ccc32d077500de4ca8381103220544cb84dd203e413c4b18037133e090c74684e9134202c4054818b01ce03dc010899b09de17ac24584fb0eb21cfc226843d2056266201bc339132a265c26e88151032407c82789630bda0ddc32887af0e860e0401b80e705360eec1d0897520970a9418b902c82db16c432f4037a03e26544cb84dd0702206440a8171031205b401b80a900ca266c010829b023a412c23d8998a09f0e0419a80ff02e206240b680370152019401081b505560b7a80fc995132e13741c0901f0536266c19a84790776055c82583a512ea1d5c4d08e47209b13bc7d2504b87760e944d084ef09f541263d587af0e821d0c823c44d095213ea80fc963132a265c26e8381053e385c05784e90312267c073816506ee17b41dd83550742194412489750f56069c152901e8e7b10f423e8601089a1cf43345045812605a281ec0ad2079410e10e8293019217041d58278a08315942bf503f8b6219aa81ec0a70041030e0618098a0770a740da82089ce739cc328503985921d1634e8744a06f17b48164ef389be18d47798650a06b164c819c3b31cbe194a818c2a5205b0ddc816502f8c0219a2816c2c90df21eac328502b82420ce4045816e84870e941c0867f07823a3427482431d3540a60da9025204f195c1255025836a0b827e7c38105223f3a811c0af1d1940862f58634a03f1be4165501d8672406e14d83c2a03316c43c35017886e33c280ac7af20271d0c27d501189be1d52807c2d90b4940360398ea88f0f1e1c335500b933a164c4ca50098b2a1d7c803cf21046d40161cf894ea0070e147e95001854a0ddc2f3875501da3ffe74282c89ffb0d6c1254ffb86aa092a7fcc4df0bca19427fbc5e51cad3fc63018e3e925f16644974fe18c6a3f7e34b87b89c73027c71c4fd385323f3e1d183c09f930e8c13c4fc18c0e19a27d3c11305f13e961ce86030cd13e0e15287029c730f647bf8e3908453dfe1b984dd013e3dae07981869ea30ce4797c2a107853bce34b87aa9c731cdc3604e358e161eba716c7ab0d2e18e270bc0af031937ee29f8df98492376e110859e9a17074c1394c3387420cbc1df4c2f9a1630cc030805f185d30ce6858c4d00ba30ca685c05100a6015468547b380a6100c2ae80810f660fca6e2c5330059362e29b85391bf1357e027807c9a57052c7ee8cff8d960002677c55d039d32d62fc85f305523e0a649cef9005907ae07182b281eb07ac1b340b781ea10dc05b40bf817e) (q (ReplayFast.packedGroup 6 0x2ea45df884d04ea2d2c12d8863013e1f92426c555005e079c0f48a9117be0ffc02a807f0b923dcc7c947fd869e0d84127884302fe05f40cf87fc90870a341a78361049e05f41ab817f214e4264421827503421ff63fe8020908742640be817f108642b48528bef1666096c5a581a1109a0082852d0a5083a05f40bf90b10042142c42a83eb215d42c61e78857215f171c5d550ad908605f40bf8abb157a171c12d8aa70342215c0105099a15a426455d50ad845e08cc59950aba156097412c8b4ca157133c26384c109962b2412d8adea14f0d3c1b0824f16da429c554428d869e0d84127828d16da2aa442d90a7964e08d40be817f214a10745ae83cf111f429c010485b95522db40be817f033e3adc0108b5d07a210745b0888f07fa0ffc5b481ff14f90a361a78361049e05f41ab817f051a216c21b82732156067c75b802107a242b45538a9f155e2ac402c8f3107fa0ffc55b81ff14d942b611990af108542ae1ab834f06c2093c146843704e6216c0be817f215a08cc855884300420f3c857d0a5083a2cf412c8acca15b2a9c54f8aa504b208c442150ab869e0d84127885b215208cc28590a5083a0fac42a85cb174942a6289850b0afd42960be817f109e2144010485b869e0d84127828d02fa05fc42d8021214a2ea4853c50b07d542965a5819f16662aec6e286c91ca2428e8518431177d428e2ae80612145216e1a78361049e0a345a58abb079e0f445d48bbf005e1574030885b166608bc2998ed90d923944851cf47086e2b6a42dcb4b07a22efc2ae83cf175200bc28481c310b62f7c0ff8a9121430ffc789485b96960f445df80610aba0f3c5d483fd10b6428439483f0a1431b6c7bc909f81a62b6a42dc3cf17520f445df83fd0aea2d2c030802f1522084416a82d700fe2bfc5f986a11d321ad2146c17d02fe068401083cf07a20a3455d8ba9177e00bc42d8b3303ce07a45488bdf213b102c84dc5511e25216e117884d909a2f7c1e78ba90a6600bc1e88bbf03e62a441ff909c909b0f445df83cf17520ff4426428d879e0f4442282310a5a214484d8aaf156200d442d8ab70b9615441fe828d0ed1216e260823110a215ac1a7885aa13708c41e7856b069e130420e909b174a216e42b859310b63f94330509d80aa324a84dc2310b96215a422c3d1079e21141198851083a2cac5ce81e703d22a0c5d28405109921160be817b155e2ac4552852b03ca079c0f48aab14da2adc015840b00aa172c2a8857d0ee21a9404081330296041c550484382fa05fc4228843004142661188aa4a12f05fc0be8eb7155e15340d0909500420f4455883fd03ce3d3c536509582fe05f475b8aaf004600ec0228a6d1542102c2be87710d4a42540a581e5155542560408d5f00aa2a7c849c433156142460e983310421423e746803f20e51c16277863d02ea136c382508d83b60832840c2dd2101422e1118278a11317bc2f8851ea10f13bc4c9508587221972841c43d08fe113240ac4e9102941ce27490728dc70c84371507d86da0a0483e501389ae404a840c545038541d62749074a0ff0754104427b8b8209de13d835504ed3a161c48e84894b135c80a84a4a0fb085c11c50058c22401250ec3210636287283dc1d320f3094c13a4fdf8cd23f7c810c321204141de1d5867aa0eb03fc839c391031541c61d18274a0df13643aa506da09e3e92835c44101c93a1e1d18e86a0d340547fc506783a60c2a830c3851d3541561bf8335077d406614182170b2e027c11c441988321eaa802c12306113d4e15b87029e6b0e9433f83be9e330e8c14c83ba9d0b03fc0c44e6d87463d4a362c3791efe17b436287b11031045e29e81170b4536462878f34933f138c329499585420b2a4bac63d0c060a9478c866892730bec0388ea88df70a0c80c42cb8742266211dc09b059500de01b899c83533a141634037806e24e44ca899f0352261411d9055062216541bd85e70c9e1eac37c8339065a231c4ba8e6d01e2265a251c425095613ea165c0e7031108ee01b8939035226146c8823b20c20eec1d183a5094508ee11d89a1035226146c88037127226544cf8383120a1d7c3d286e91c8e0d341a4834b059625d437d83070bfa4014832c0c91a1540164a7900520c716c433346fb838a074c4a79005042e0a0c37d4e5d83a609d2165c23b134206a44c28d91006e24e44ca899f070624143af87ab0d2e1be43d286ff06fe258c1bd82a5073a179c18b8603058e18cc17b81a70aea0714105423b835226146c883c3006e24e44ca899f070624143af87ab0d2e1be41bf896306f6266c0c985e7118e024c11d8283129e0b2c2ba8e5d12ea0a9418b82c90c72039c23c81709cbb0d341a4834b03a609d433783068597084410981d3034e25d41528317058d08ee0d48985070624146c8899b0326231c01b893906fe258c0498995133e179c3af87ad0dca1eac37c859506f639742ba8213034e08dc11d834503060b2a72ec995133e06a44c2803712720e0c48286958d2a1d7a6c8c1a905422612251c9a1006e24e44a78995133e16541bd85b1200a40642518e4a932b06a44c2803712720e144ca837306f2258c48284e90316397407f8333133a4184150899702ae25d44cd84a1091a0c746c8473989aa1ce2830c27f05060eec1d1894ea0bf15142a08660952f180c15286670f6e) (ReplayFast.packedGroup 6 0x58435c82eb1e921b6c39483f480f705f41ab835d025604c40b083068077011c575803d14fa008c5b2814d025e15942b1856116722d845bb84550f650026146800916da2aa401d8b5d014201240238aeb007a008c0748b69164e06bc36786a514fa01ec05f8b6100aa101403f40bf9d6202fa03dcb6914fa01ec2028b610ae2083203dcb2714fa05f403d8133026e42340948b0881d301245938b6d155206bc36786a50d9239440238aeb007a29f401180e9025e2d842b2856100aa2ce45bb8f490bee020c1758b0916ae058435c40e99eae02fe5748b088143011c575803d14fa0124593802316ca0534050840316c210cc565804f035e02ee365807c814300f453e804715d62d940a68049164e01ee67f81ae807700245548b6d051a14ac20e807b046a2c9c01d804514fa2bac0508b650812053408a87210d4e0002050c03b14fa008c05083df0e361c8472886a7008a2bac01d8a7d02fa0004099813702962c245ab86b902560794175846516723d245b040a186c20d5c1ae840b07fe2da45b084311d7a3d5c21981fd03d23abc5b78b77061e2b2c5ab8b3904ca0bbc500407b80122aa45b6841d051a0d3c1b0824f00f6011405081bb13b502863798aea80f713041eb800915522db420e828d00460d3c1b0824f00f629f402580bb01420b644f586610efa2dc205dca7d164e1074295836106ae0d740d786cf0426082438f856507be0ffc2048b6116ca3ac475e8eaf06123aaa050c41d0a560284099816502b22d94584840900a202fa050c17b021101ee0bd89150072060c5754009851a0d3c1b0824f05162aec4e88ba900f62a4401d90990176427c5df803b166614cc0cd803915fe0f1c011817b012a016c0c180a1011a1aa435688b700121b3c07481b2817710c4145828d00f62a4401d8b33069e0d8412789d117522aec6e286cd0d56008c84c8bef006e0d5c2198eaf15b6097405183d913a501ee145834f06c2093c14689d117522aec011807b1666011405d8bdf07ba42744f043dd85160d3c1b0824f051a27445d48023157601ec599804501762f7c2058aff15b6013c7f1871d0d3e1a945e98e510ee23de45a58f7717de0f742188f13177d0f762a7855117ee2efc2318ebe81772bfc5d480bb07fe10245df8bd30ac610c42198eb117de2b6c58c809504ba013c7e38ae881772ea403d8b3315fe02ec350869f1d32394476d8b0507ba2efc7838ae687bb0f7475e80b703d207f45a5808317190f7657f8ba902f62f4c1ee844513ce027c4914b0580a62b9e0f48b4a81772b9c574807f17a62c6402a8f57177d01ee6e286cf0d4a01ec5df805507fe01fa03dcb051b8a1b3c35286c90d5e01ec7f1843315b501ee03d843108662fbc56d809504ba02ea582cdc515bf1b3c35280011abe0ffc56f49d18046012401e804721322ccc5488aff13a22b9c5e98ae916322c145ef87690d923944594800100fa10140298bbf1fea2d2a594c17d0266052c35c812b171a0bac23282fb177e3d245a54b0580462ba458c8f57177e01547b44ae980a204dc03e4ae7829a00046af840315bf2b6c4f0c433177d27463508eb31db214841f248678bf217645fb40a3812a028a145c28d0516023c422c43701b9210e20e840b07bd1df62f289ee8ef7157c09740bf817e01f2379c17b122a03cc4f5459b8a6e3b52145c77d051a1bcc12a80231086171c2cd8a6d007a00ec5579099154a14ac1458ed90ddf3acc377459b8b8e08cc14586ef0ef63acc2cd81af108a012401e8a76908b2a0c01d8b2a9087023c54946f386c20d5c3be827504f2095414680230de64264421852d1db21b34378828b0b96171c5f08abd0aca10cc5e1805519260ffc0978baa8de70d841ab877d04ea09e4146834f049e01140bf817d1d6e0954011884510ce171c4e889e104660a2c37786f30ef61a942cd807d15e204cc09b814b161e2dfc538c2fb0d71278655783ff212527462e3817f02fa3adc03f869f0d463b6c378828b04662abc295909703d22ada433cabd175608cc20e81bb03a607944ed89e1062e2e42422c17f02fa3adc02a9093108a171c119828b0dde1dec2cd84331739210e01184cf098e13042659099154a2cd42e3828b0dde1bcc3bd86a50b362cac0238ae710c6210c03e486382fa04cc0a5813716522c1417d8128908701542198b2e8efb0d3c1b0824f051a1df442190990b8e250a42dc0531e65213612e828a9087426459a8abd004606bc36786a5108600f40238a931602133c26384c1099605146af807d15be0154422c4331785210e55e8bab083a24ea3f2c43315bd1df6146834f06c2093c0be817b02fe3adc022877d17562af4580841d0466060c48a477d851a0d3c1b0824f0b8e011401d817f02fa3adc01181bb0fca08cc3be8a8315e2210c59e825b0aae014c14586d3039d210e0bf817d1d6e07940f48b7f174a052c2a687fd1fde39923fec35706ba10142068b9d17423a7c75f85711d62118c184477d846605ec20e852b0b36274448a89db0efa096c38f83df07c603cc5748a7103d2102c57d47e58b8e160401d817f02fa3adc5578a6d0a561f9455381e9156e153484a47e584b6155c02987858f0a073a146c34f06c2093c0be835702fe0a34421819f034e3adc42d80210ffa1f941198845157a2a9c13a85c704b6219a3f2c3d106c205ec1ab8abb17de)))) (q (q (ReplayFast.packedGroup 6 0x4dc0f48ff3166500b601b80090016005c1ab835d00ae2a4420583ff005610245ef8bbf17a6158c58d80730b362ccc299802d04063f945c6830517e6188c2bf8bf70a0e1a4a016c009002e002c58d8b4b166601bc56d804d06c20d3c5b6824b04b2223c55d8095005a1e54364488f8012002c5b2459b801201cc58c801700162c6c5a5806f15b601340fc8b6d15f209640a082ed1abe3bec0e540578012002c031806900ca2b6c5df83fd07f62f7c5e981ff1632015c06b8aba80af2ccc0be817b00ae3ed457f405780ae036c5b64009961200242cd8bdf02fa05fc06d80d515222b6c5008037009e10142058bbf17523adc5998529111e011c57f814500fa1a8475981b105862fcc5abc54307c9223e1e8817d02fe223a584c59b17be0d840be834f02f605fc06b80d9152200dc2058ba91d6e010c5844adf881600da3c1ce531db1166e2cd8b571521166e3c186b3175200ac5bb8aff16e22ccc299859b169607c45c6814b15be3f722cdc78301b22ddc57f8b7116662db43598ba900a6166c5bd871b1ca23ccc8518bee96f71acc5d48533005604545e98b7b177e0ffc2ae8f1296f73d5c5748b188b37014c299802b0d421a7c7598e5103623ccc1618bef0b362fca5b8c6b3175200ac0be817f033e01040f481fd00422d2c5c683d100a6052c5b84b7781b21acc5d4802b06c205f41a7817b02fe00fc5b2824b033e07a40da8021169604141e8805302662dc65df83ff1e852d960bd817f01651e0e55d800916ca2efc219843115b62fbc04a8b571522013c0f6878316952d9601b800903da2d2c0308b57152228041ff8ba91dca080c29c817f02fa3adc433cb3315fe0d3c1ae8b8d05be052c03e86a10d3e3acc7288fe90106219c5f94b57840a2ca606b8038963705f40bf81a100ea0082584c24b01652c1629980351df23b6257cc1fd17191e0e13285570f052b9e291857c95ab139c1be8652955f04f44914aa596d210145b04895958a01a456683fd15a12186205840d1741213637287128517171c12d8f671e65023e01c808f018e29ba047c0b501b900e6145808f00711b4e5578ab707fa2ac205fc407006d00e60be817f00721424285802080730024145836102fa0d3c0bf8ad50042145c01c81ff017d00e60bf817d15aa008428b80090b462b9c0bf817d15aa00841e8800905162b1401c84cf06c20d3c26382290492079c0fd884d0da62e7459e855100c22a945628b3d086e3f0c566484d87a22d1c5dd855d00c2213421b8fc315ad21361e884cf098e2a92369c3d106c20d5c44a827501a642ac43083fd16822b445e18f790b921b4c426489587a20d841ab843704e622541fe8b4115a22bb62a98fcc912b0d3c1ab889510c20a141dd888695cf05fc0be8ad50042145c1e8800905162b141b0834f155e2ac42d1824903fe053455b4ad580120d841a7819f0a3202fa562c53f1dd52a96069843a950f133c26384c109962ac41178b2e94db2b5c12c8b4694232c9412c8ac6940305f40bf87fd1d6e27424f5c3370411279e57c815515d9274e03f8efb1e65248e0298f6d1e650a2e145843301b90a2e145892313a62eea4f0c17d02f6011416a81650209274e1458923151a274c5d289db87fe00da4e9c6ad0011248e1a78361124609240048535036e04c6098857e93a300940158aae9273133c263843a9247002448ac5350b4614342bf48b7916e100c1ff8ba0916f2e742048bb68ffb00a40128aa48ee70ffc3b9477d808a42023b9c43117751bce1b083570b8610dc13946ab8abe3b32145c00906c205f41a7817f006e1aac0d98eb704920a2a0d9c4310dde102c20281b28ddf2a1c1fe8a828d5700dc01c80090d561bcc20584050dde1ab455746ef8e3a1bbc3568baa8ddf10cc35685c916562b341178e250dde213238ec6ad17391bce3558037007200245368a9314ee17241178e250d9a1bc44268a6f08662a1c1fe8a830d5b14fc1f246ab806e00e41b0817d06ae05fc75b86ab14da2a4c54185c907fa2a1c2198a6f04f209740bf817d033e0f44010817b123606dc4eb809f14211aae0bf817d1d6e00e41b08357081610145578bab173a15342198279159a02540278ea1167a07943fe40df95ba2c0458d879301be04dc5a6811905d63aaa2fbc04f00a22b547588ac48b4f04ac587452b973a2cac222c0550ee50f760308e66851b0254376428b8b0a14fc2d141b388622e72050c05300fd00f62c28efe80773dbc5ae4039807200ec5b480090c4a2ddc315828a807300ec5b480a103662d945548037007229f420583e516b900e601e803916ba2bac1fe8b61030602440bd812b161204d445a412b82fa1194095428b96e23bdc5bd41b38142008c5b2803b15520024290853f0a822d74047804b16d229f42058a7d164e05ec109820d02ca24e40848b09056a06c436786a51e5102865b2803b16d200247b78b5d02fe05f4050802107a22d840a6c3fd006d02860048f6f16ba04c401d8b691552068459c803707fa2d84758843108662c245b78acb00ba028203dc05502aa020201dc03b00f604c60be817f1ea903a628685a6817f09242d1403b80762d74011807b0a96158c5b090a1011e29f203dcecd001100ee0048535009200f4023803b00f615fa050c5571e7101ee5758a7d0a9615942b1856116722d845bb80530bee2c2403d84530412) (q (ReplayFast.packedGroup 6 0x2e94015807f0d3e3944799843117c10456036805701be2e9414683d1163600fc0208afb166214cc69582bd1712014458a8a71026605840008bcf0d423a6408a42bd80da015c06f8ba5051a0f4458d8041166214cc01f8afb0056002403f8b050d4208a474c8eb30d6a06c45f282b5022d0a36004817b02fe2eec15e828d16610af602a80df174a052c01f8afb0a660154015800900fe34ac350869f17123a647598edb0d6a3f540d88be5179e0ad429e85f90bb22fa43ba8b1502c229c20a5c0df174a05ec0bf84451609037e7c5800880db015c03c800900da0f4406f8023005600a40138b1b1f16052a06fc06d0862015c03680df07a20af458d8043007e01045ae8bab0b92118215ec05701be00247c58b3d01a2014c03f8b5d21560bea06fc06d00ae00240bd817f07ae037c15e800b009a01bc21880b30452091c03f8b05164e284417d42bd80da10c406f852707ae01b41e8805700f20af459c80530996010410644cb82fa05ec0bf80210166067c1148b05164d0af606890ab057a013c03f82fb8d3e1a9472887711f2a166a15ecac90996014c73340df80ae01b41e88b1b008200fc293852b01be2bac7bb84311601037e03683d11636015c01f80410a4e14ac2a686a10d3e3a647598e510d6e0f8438c843100ea0f4458d80410a4e0af401f807906c205ec1ab869304f23a7c109833105f6037c59381b101e622e206fc5710bee01d47bb80df08a63afa349c3ed016a132c7bb8ea68a9b051400044cb899e131c26084cb0fc914ae005876f0ee23a6475986a507c201fc000805102660af45728a710256279a15ec2bd10c511865958af10a522eac2a6857d0ede1dc475986a51da600045748b7f026629c458742bd81e206c20b9c0b3048e08320a5cb2b15e2150412381c305aa0842036c05700da052c011802b005200240bd817f0166091c7b78b2a8297052c84d800902f605fc06880b315a208a4123804f165a01fc3658768829700242c280ad008200fc021814b0d4201fc000805500a601440998b9d15ea2cb45a08b110a4e34ac5388b8282970024759814b15e22cac29481b10b460b0c29e8bae82973a64004909b15ea1ad45e3853d0b4501b602b817d02f605cc0d082bd00da426c5e1854d0b9211847bb87710d4a01fc000804d00a204cc588812905f62e0c0a58f3f15e91186004817d02fe2e741e7804300421c740268460888b08a4059406d834200240be817b02fe008c001802b00521a4c2e4871d0dda11140368021079e0d74295471d899e05ec26384c1099605fc1ae8b2e8d2705ec0bf835d166911160bd817f06ba2b1a15ec057001205ec0bf8793004611120b9c057001205ec0bf82bd0aa605cc5b082631e2611160148b2706bb091c0594173857a154c02b835d178605cc131c0231e2505ce1ae8a6b00a6026c004817302f605fc05980d1048e2b7459a802904c601fa1aec55300a6096c2e487811e650af602b800902f605fc59c8b41169a17242228b25051b091c02080b280af002401c800b009a0d7402b806d057a1c741468b39154e009403f86a50ee23dbc2cd428d8072015c03682bd00120d7438e869300d601342a9872313a200940138aa915622a8c1468abd15420f7477e852515563c3c55f47238aa600e4026807f0d3e39447ca872304b63c4c5b047238aa63c4c5e14693807201345b48ab7168e2f8401289d2857b10dc02b428d956e2a8c5538ac1080a1dda02bc35d00720134146805717762b445588095057a1a4c7f142bd88163ad45ce4057807201343bc84050aa21ff403882bd0aa2101454f872300ad1ff62028039009a1ff40128aa9153e3cc455347fd8aa23eca1efc52707bd1e562ae878e8ef3002456b8ab70072002c3ca804d004a01fc34f86af1f110a361ae8039009a00243fe871d00fe1a84759828d17762d84543876916590a363fe800906ba1c7484d803900f208340ee8071009a1ff4004835d0e3a01fc34f8edb0d423acc00a8b6916622adc56b8b151b8a324c1468775174a14c45f08be90ef22f9238ec03900161e545dd840b0e391e5620283ff1ede2e923c9caa516c22da45b7854d1e250d7601c807900ea0d74106472796d2102c5ae435d807201bc03a8073009a01e410884311d6a0d745b78b5d16722b2c5b48aa908163f421aec35d0e4e2b7456b8ac91f462b32393c0570d3e1a9472887710b361e4c7f58be08b372d1c5a68f7716790d7675a89d10b360d742058861167a2c3c4f0879315e21b6c3528ae886bb166c4e88ab7162a29b45d2809508120d722cdcad708162b321aec795179e1a7c4f08ae915f5015e0008fe3027a2a8a016c8110fbe065441740098012002c0168ba9006e015c56d806f00c62efc54884051f322f7a02bc057169600dc0168ba9001201340058361069e0d5c1ae80b50b362c64032807315222efc2028bdf0d6614e47728e5515762bfc5f980250e4e2ccc12882e710ce0b0c1018b6d04e6096484c89cc8e4f3b943598361069e0d740fc81fd049e0b8c78f459b805a2ea4004800b0b36223c54880290e4e2cca447c08900111a4e05c869e8b37015c0168ba90012002c044859b0d660fac06c85470419166e004804d01122a4409e807d0d3e1abc7c48aba80af00dc0168ba90012013403a806700e22efc5488b19080a2f7c3598ee51caa2aec57f8bf3004a) (ReplayFast.packedGroup 6 0xbe409d863495cb1afc1644aa389ce40b21dfc38b15460efa21dc5c108752b761b682368f2716dc3c94adb8c063f82568c529036129561b6823891d31b8411c42c385862b4245bc8b7092e124452a48b791de123c47442c3916e0b0a56bc4231c6a1e7a568c8b7146129762cc8a5c959b14ec29b82e49597044c4dc4ac98a7a1682563c4f50cf916fe2a085a088d316e42df851e887711a421d4aa395461a4a560c5d90f4e17ca55fc6051f4d2af622084d0956f179455b49e18bbe278249cc60312712aee16f854505c52ade1bd82391e421952348c20b0426019c75542698a823a220e4c39f0dd209a20e3c1c9038e1a42130c39b1c8e1bfc130870288bb12c422e426b8b6209aa558c57b0ba92aae2b6861495530e6c1cf8a40954f15bc30a469b8d361ef2552c39f13892a1e2af8a8695470b648394aa1843a0a3c1254a9f89d241cc16c8660902f047c40b4a01873628022b5c56b0b8516d627b867b0cf216d42ed4a938c0228e2548c7b10ca92a36723852e897b12e425e843a950f158433e4a8386b6092253ec5610c2929e61cf881285a30b441b34a778ace364430a42c3863a239a0e0c1c1058529c62af85c294df084c105806703c129b6385879c88ff11fc7344a6b86e2194252bc6110cf928461b7836d122d2806301906284c309843334777870e1ddc16f49e78b1a08e220bc225082d27860d382e093a717f47b849d187b2108a179c64904420d9a134c2f304d127362ca8217046d0d1627b867a84c30d1413082f6933f06fc08082e4927317942488ef28d831b94360491b8be60b8a45cc0fb0206008245bc3250636238244dc5450be522561cb8956911f16141254867863625f205ec35b069a0d8405e486386b60d34170458b8b2a27b220bc4170b15182e2f2905c8bb7183c30544698c8a3b0c268856d0bb611a430c40bd9cf202f41b34861872a25f240cc397072a28123fec4e311351f9628385030c311ed63bb82e68f3706fc12642cd859a0d9a16ac2d504991e4e2de851e8c17182c28f47818dca41f23bcc593133d1dde1ad82508eeb0e240c54773836a084a37dc39f0df51da61be900882ff15740bf47538aa62b9a03dc40300f51d4626a8d968e4f0dcc80f4531873e40fa222c4ed0889045629881148e470ea4802471d870e4092320c0351d1d18fe02c8f468b0719042c145d78c7e175a38cc6410ea51bbe32087508b4f0a3c2d3452f873a14ba376c06119dd1b4e29a8d8a8d970e1479a44438812110a35bc37b10311ad61c68e168d570dc4730428d8a820a32349c4e9210919ae03a8ebe8bef012478f45a7875616f40eb8e828b373ad47c582488a9b074c78e452f89e23f02295c0af1d09133e34585a889970e1c0bd80af1cc612fc0c742f39c8e19ac33384af05e61c0a23dc35506920a741254461850a3b82222c47b1cd10d761d38d0a85f70e642d882850f0d0b0e1c38ffd05c10af61b88ff8851b010412381c284c7014c7ca41b3806a14cc1f0417f9efa3cdc7ec4173892e12542438a56826305f40bf82bc8257118c30b41198a7a3ba208ac2c303610416132827d129503ae2008036811f0fec01b40578672082201dc03b00ae01a4594406d86123a7a01dc03b0012015c047806d1519023e01d808f01a229bc53e805706c20d5c2188a9304f2172412e895880af00ec00480eb00ae023c7c586ef006d015e075805700122b1406b8039022a04145b0814d16b90416033810516822bb4558411580c6225401b410580ce154401b83fd0da63f3459e40eb80ae00ec5b48a8d1776035c01c8ab700ce018c5a38ad70aba3f3203cc0610f69015e004853520820024355803b00ae01e4005804d011200ec004817b02fe023c5498a791f163ccc54186d51d6602cc114824714ee037e01a85331db101e60048115001214d40984057899e131c53e80eb099e131c031843a8077002402b812b0012015c3558009023200dc03c803b1ede22da01dc009023200dc03c82630076015c0be817b1ede05cc06f83ff1682014c79989230daa04cc7598145029e2bd45c1879b020a07f45e382b5165a14bc0d840df9272037c03581b284c72f0c1ff8f6f175506ce59e8bab155e2c3a0b9c029005605ec0bf8f6f13a20d74595414b802e3c2201dc009023201e45b0803707fe00ea09bc195116904ae2b28ecc823301e40048057022b002c26784c71d9a157c075c43b01bf034401c407980ae158c766800880db158c766405780f200241b0817b06ae015c0368f8b0e4e037c202840b10c22e7408a800b004600fc02081b315e22cac5d5843304f214a42e48acd009e097448d812b00fa248c350869f167a3acc35b85711d7e3a7c0d88eb108a60bac0758119161d04ae09981370b4d04561e8800902f605fc58d80b3167a034411482470aa62b34595878f0052394c3b440df80da015c0048f8b0e4e01e40bd817f174a0ffc5dd83d101be2c6c0b940df88122f3c1ff8bbb00560d841ab800b007e1dcc57d8be108662b5c13c804f01be01f4491869f168e1adc2b88ebf1d3e3ac422982eb1eb22c5206fc133026e04ac58a406d80da04545a3828d1776037c2ae826281bf01b408a8b4700a6015c06f8ba5005601e4004814b00fe2cc43508541048e070c74c821105aa0b5c57d86b517c90af60cf804100410a3602b811500da2d1c5b4805301be))) (q (q (ReplayFast.packedGroup 6 0x3be40fd81470f4607fc5ea814703f61e8c77481fe828f07dc0f381fb006e07fc46e8eb500ca0d441ac835f156a057c233830707763aa44e783fd170a2d8c5a18bcb028e2bda4e7c35106b20eec1af830717662cfc5c08b5f15e6051e177814691bb0d641af89cf060e23741af8359060e0d8c1a88ab50a8e2f645c28b6316862f2c1778ac507d20eec5e0824f15660ec411989de97b310045eacbd9170d273e7b08ab51dee273c5b1840116cd2ad655a83fd08022e8a55acbb9080e2e7a4e7c5030ace3bec1b1835904ea0d441fe8401168a2e1c5eb8ba304b62b141f48bd50776093c55a83b10466273a77dcefb17093bfe322861683ff07ec0fb81ff06a20d641dd86430c8a1a0c5f64efd8c2a2d4a77dc62f177128261d88a089df3119446ec15f0259051e1d8814711b93bde3248647033e0f3c2a3851e9de715143118be69dd7159c2e14ee98c5e18945cc4bd98c4e2f625eacac517a93b9e5de8ba707fe2a3a293c5270a4a2ec2729c55d0c7e394c06f4caf84623b62655ccab07fa10046564cab9956101c6574ed38706062202fc05f08b60fd2001c0031d153b0e2ae8f048aab15543b24ebf9db60fd275bc37f05c20ef2753c0db07853a861c2865a9caf139c27d8e951cad29ae19a8e430e9b0f0c1d2868088371e64535433f89161794271863b087a13b439c87570eb21cfc72484490ca2193419f841b0e9935ae14d83811f7133b614383b297530c4c1d9474b8e961e7257dc321175116e633f8ece883340442f6841880f700a403d411586622bea018c0310229105e2dc841692eb0d8401d858d069e093a39ec4f10e790e761ce897499a70e1c8144ccd87323f7a158c17d05611f7e3ef81930f8d070629b81c0979f125445e4bc7978e3334676825b19a52f1e5e78bc71ad53a3e0cb87c29d13240429789129cd325cc297899297df2fbc40648ed837e23b2733c48b121113fe07c84fe9cc313bc27689be9c9f13cc2374e3580e60fe2712c5710a3d3746274907305ba37423dac7b507cd362e6c28c691b16321270bc50307f137461c5866085c30d4c1a482e09b2f067c6cb4dc589d219826dcc37f1e1936166c28ded07fe38126cbc1a3049536466c28c691b170ff463b4d85880a102c6f24d6f8b1a00ea27fc44109fd34ae75a83e51d92150c1724d0b8a6e14ec1704cff89de1292677c3330d09249626d84d709aa24923dac0490f69324e240848b135d2fde2838f9097d3067c5f44bf387d6003c28f44ff855613fa074c50301d12ebe5d781950902242a5f7c1950fb52fa60d0820897cb261c0ca8906826f04dc4628193120504de0cb813691db040402542d3890223b2166c2d305992f8632282a91f551ed61c38043008e1ed25efc36d06e221625e9c4d914d52f3e12e82591b092f1e1328db89787140c2f94bbf892a122c46549eb836a27aa5ddc33702d12ede25684af0e05296e26c84d709aa296a5d7c4811315176624589a285c70b8c2ec891a91db122c4764abb892a18da48dcabb1235211614e809310892eae009800b02192ea61cc8e4f10252e9628d85090bf12e861d283811e352e7614f8e9c97231edc5004aa3865e0f0a348c691074a0a8474e8aa306220f0a551c96b05423d4434883a515f23a4c551469192d60a847978311065a0ce45c8838307823f4c1c986910d26205481181168d2327144e088cf12ae16c43484b91938a2a8c1c283c11fa60e4c48689c1119e25f44ab83750c06280409d85eb13612a8e48688cf12fa414c4e1468d8bce2a8a180c2a50d1909b6180826c971b16945658dce81eb03d44be4b898a6a3a2259ec57b006d2c062a285f495972b2c59e8a289597179c58040f59596233a00cc019055a03d2582c0b101fa0622473c8e716092c6e1d28b1a97070ce43654b7f89ea41da0ddc3370376024410445dd8bba0aca065c0cb04ed2dee1ba84e11ed52dde0ba890c95f7046c57d4b7186e20c4c8088b319cbe3b822e7c6270b9d2bd60768b30845b0dcc11682bf056e2bd25b7c09b1d1927de2ca89f696db09946b74b6986d60b225b0c5950d552d7680889f0969b0dc432942619c8e09842578fa48cab3ffc32a4a97888203941af84d094cb15b47734a5d81e2420a346c21706e61a324fbc5e70c9d1a464e289c312fa0ddc2f38a968cab0ddc32a45d38a06150434842bba0e6423c08542378dc21a3415d82368b17162c52f89f90b2e29922c5c5d30b26162a2e9ca5d13ed16be1c783668aef16bc2bb85d29697181423e8634968f190420f4b4187363e0a59ec5eb14c12c062f28a268b7713dc28f85db0b7619f2518ca311602288a518c321062e28c259cc28f03a60e9c7414a938c062a4a158c64705620d9a59ac5ed09be03c48164b338d023f3a130c2a504c12cc60788926965f0ddc3bc4b2d833e06841054ae581e62b9258cc60316312cae28185c2964f0e044cc4b258aa60742574c09b034e1edc574824896370e041e042618c7a180c1304b1994ee374258ac6111ee1239e190832311cd295e1d48a568a03178c2f48500962303cc2f582c8961f158c28f4b09887a112a582ca23064a236a580c31b143d2bfe1ae835b0a992bee156854c95f30cb41e14af58e121ec43274af1855a0d9a576ce7515d739fc4094ae9842a1a32573c53b04990be627380f3206d04ee15287b70f721bdc38086970592) (ReplayFast.packedGroup 6 0x8fe323864301c107e632186450d022df20adc43715a505562e5875281c30b5c580400581c200040fe8147151e2d240fa8b6b00a600145de843108662f8c56c85571e661b6c74586a51f0100167928f8f000a2f8a070c00103fa051c5478b4900a607d45b58eb5174e3b9c015840917a210c45f1825b1e661b5c36d86b10d4a10cc56c8d5f02663ebc58b807308ca03840a28afc80f33fb47b7824e800b10dc56c400182b608fc00280010c92191c322819f00f205541e8851f0a8a2f9c0fc846b0c2507e63118bea82ab056c11f80791dee2d240028147177a3b9c1718beb1de607e203cc3f3047e056c5a48053028e084400280010c8a152c28181f90ada159c5de8be302aa185c17581d10db61a9403c8ab9004a09060a3889900fd01e65f18bbd028e033c56c807907d23b9a0aac45308ce2f440aa84030f6601e40128ad9019e2ae20fcc23f02b600145f586470c861b620adc0050002051c1a884c506b20d7c264819f03f214ec12085230ac20c1c292857308da21f41de85470ad2191c1a8864306be056c48d457386a20d64322887d077a15cc51a8a330d1f180460445738c8a0c6c5228603181115a677188df063623922a3ca1d145e0c5c5104525833e14ec1208eb510fa22045e645238a7615fa1f9c23f000a051c0cf8a8f03f214ec1208a890afe29ec2ae806114fe0d8c1ac864506be15842af8307153609d454a808305de096c36d88910e523f6a174c4670c250b8e2ae80610c8e191430985690c290906324864707a22c3a11fc0050c8e190c316889b0c8619143408c0683ff18b454c408590fa2e6a013c6430c8a1a02002c6430c8a1a045cd4001828e191c1ac864506be0c140ff81f900022a0459d8b8b161a014c2a980271732021411f8b81000a1dc412086a5170a04e42b681430c3a118c5c340058c8e19147c980050f1a0ba45c742418aa6014c3b687711ca23b6c3528f4907e6044c09c423f828e2a040fc8b8b010a014c32484cd06ca131425f819f079e151c5328b850d1e3bdc2b38b930092051c54081f917160214323864304822e5411f81b5160109062a985250afa17147b78b8e847f17dc1a8864306be1df41714085881610145c08b850ada3bda013c14700022a0459d8053161a07fc0fc8b8b1e4e1b6c3528085004e102c29140278c3e2e543be8aef004e3c2a042c1ff03f200045c58b3b161a3c9c36a8e99028e2a04120823f171e2ab404285239d6a2e02174c5c5172502160128523108500060ff81f900020ba42b98b49162e014c04281410db61a944428ba7005601f2442c1f90c8e190c2a386d98c4617cc5f345738c4e0002002c6490c860012174c1f9028e189c5474005848216fa000c1ff03f20d7c1ac8305028e191c3228001000a2aac54d400587a21924266864706ca131425f8645033e00145a48b0716a601440a0856d14ca3bdc30e8545167e118c5a88139168a0ba4350400580a600142b68beb16423d740a086db0d4a04e475a8bb28273102c09c400580a60f4432486470c8a067c77b851f0a8a0014559861d08c6191c2628645099218542384005800a191c3228b1717d62e9c5f381410c3a00ac04084630d422f44174ce99088500163238645000a2fac5d3861d0812118c5e840058c8e1914206840b17662e8c231861c800307fc0fc835f06b20c140a380011dee001477382e9080a102c5cf42e9828e22145444005985e191c32280050c2a2a6a002c2e9000a15ca174c6470c8a1854590400585da0504002876b1eba2ef2002c6470c8a1b6436d82e90d4a00140408453005618745d945738c8e191477e4001828e30bc0ff81f906be0d6418286450a9615cc5a48a7b160e2d0c5a9840500021a7c76d8f5b07e500060a08405000115ce0a381ff03f215cc2b38beb15362c845e584051eba05047df86da8ae7051c61781ff03f20d7c1ac83050ae623741768b170a06191c321862d0be62c7a46ec54b03f2051c0e886d90db60ba435287291dfe114c46e8bbd16262a240a0800513bf102c75a8b9e91bb051c1f98885080a226675a8ee6910b051c54783fd1d6a2a120ffc35f06b20c140a384c5099208440fd81ff0a96157c2b18477110a21f46044885985e0d641af8305110a22641b1835904ea19145b18b43178a0bbc12d889091330d8c1ac82750c8a22645838b4f05e2116c4488a3d0b6228ea44cc64501060bbc36d872900be2c74448825b161522465018601140d22161b1835904ea0d7c1828b5b16762c345c28b9305ea116c4ef4881976a0ffc54e41ff833e0d7c1ac8305028e084429d81fb0c92191c77b851f098a13241e8847706be0d6418281ff110a220454d8bcb07fe2eca440c64511020bbc17a8b0c910b29ec5a183ff167d22064428601110121f61a883590c8619141dd868283ff131426483d108ee0d7c1ac83050c8a21f444888990c0e2e645a982ed164107ee323864514f9051e32383590c8a0d7c0f381fb006e07fc0a3830511ba2aac55a835f06b20c142628645099211bc30b4ab5861a3ad41af8359060a2ad41fe8b810c8e190c322862d0c2a2f0c5d84ab586be0d6418286470c8619145c2862d0c2a2f0c5e44ab38c5a30124efc25b1405273e09b88cf131a064448648dd86a207dc1ac81fb077607fc32186450d0e057e5cd86271811051e0fd81e706b20d7c0a387a3060e)) (q (ReplayFast.packedGroup 6 0xb2167c3f3059d0ace1fe8c8e80370fcc28b850907e20acc00d85a1070a19742a58ba480370acc0fb83f120c213dc00d42b387e60acc167c5170a12168a159c4c1097207dc1f883a50c8a006c1c286cb20063a8436c82cf1749006e00d81f707e6191415943f183ee19141f9801b0ce219fc159c5170a12168427583610839089e15083390e9d006e0fb864502f60e941c1801b0a2e0fcc2e0822706ce0fc425082a1003e146c7dc8e43056510d67d486c901290fce1f983f1015e211425043f387e607dc01683a5070239ec23543f3853e00b21eac00104950d861f9883a83ef145c21a8509105e07dc1b086870b3e00dc40f883b0dde1b5c2c9883486c30f4c01641f78a2e14442e1801700220a640fb834f06c200ec01c86f31e3216345b281e5049507de28885170b860a641f8843507a2146c1ea81f7070a12847e98f191f723c5c0b08477093107de3b68351070607da3b6c6811fa51da627788408ea719c41e9868a81bf0a4406f474f87060eea377c7c7032e204236cc51700360f041b3829f044d1b5e1e883cf1bfa38641ff809319291aa63548738805f128401746a99d2a0af2353c3831331151681185448d1f1384317c5eb1cd518ae2ba86388bf7007c008838d015e17de08581888afb19fc3484573842e0a0c3b4456985423d7a2a5c2a10a8f0ccc1e145458b4620520c7c391031d149e3bc85930f5a1cdc211452586e239ca1e9c64302f613a41e944cd8bca179c43644c38c261a3a20ec00907a50fce1f988a10b32215a1f9c5930b2a21421f8c02f006d07d60fa8daa85af3aac106423f9b5a34dc11a8ca283c70cd46dc40df87463bc205ccd6b1d5500be01780a38926123c453402f847e00ba04ac23101bd016e1188e52805f133426183f305ae0f3c06b80db07e2078c6f68ceb1c3e32cc02d802f0466107404a80a301721aa20f1c3f305ae0f441e783fd195637bc0f182330b96093442b44cd81a60b5a261c2d70a2e14242cf85a32046024c235c7df105d0fce41a83d10af608fc70243f181b636dc1fe8d9e87df08c42e3885680bf156402f42d7879e0f4416b823f07c33614201840d0812379a1efc3fb080231aa1b2c8ab0bd621d216bc5090a220b5c1e783d11b2215fc64242d78a1214441e8836507f60b5a1b2c3cf07a214442848c6718d210042bf8c6a85ff101c63c42d7880e15fc63c4263886e322212bcadb1f490906284851b0be508fe28885090afd07fe34c85cc83f30a740da824c83ef13ac1e941f59b7a116c68941e98a0614342d141cd85de096c0e6414180a205020f1c1e301ae32b20f1c1f71b3e079c6ba855101a63f3466c414180520504040415b856a17d20aac37b0b2a136432941478a5a32ba09cce9709f504ae1e183bb070a1a02070c5851656167a050cb9b0c5e2fb2042c15f17d901fe029828a80db191c322856f05fa1852012cbed0c3e301a000c36306b20d7c0a3800103d2078c0f28037004a15c43358ef700fe0214547840900da2f42042c66b0ae20d8c1ac835f0816101c0368a8a80ff19ac2b8836306b20d7c5428ba7081a2e8c036ceaf1d62118c0364025806e009400081e9028e2a244ef8bbc80f3192432383d11c4900960128147000207a454781e51502191c32180790c5a17cc54c4079800207a40a38025151e0794540854503fd00961f6800103d2051c03f8899000207a403f805507da01e4050872b0d4e02140128fed1571028603c8ef70a963d3a03cc00103d201fc02a83ed174e00ac03c8085800207a4120407980aa1a7c76d807917d615641f8407980aa01e422983ee80ff01fc00081e503c6021443e8c06810b191c321889a80ff00040f281e300fd01e6323864500f101fe316808480f315bc30940018002190c322868116a90126323864501c10016323864515550006024876d1ca2051c00081f500f229fc002823f1532187c3158a9b151601fc17582ff0bf629d203fc6470c8a04ac3c68a891fae2a52024c147000207d403c86430c8a01fc5428a9d19de012203fc147000207d403c8a7f000a01fc54c862b1516191c322861f15362a7405083fd151203862b684630c25028632386430c8a3ddc54a8683065a1e3203fc23f000101e6002807900fe101402984c280ff01e4728876d0db61a9436a8e99000a00040fa807f1d6a08fc0508b5f16ce110c5b940a18a4e014c050802b08160f8409c8f7709222f5c2188bb881432ec43158ba280ff3ad4000823f00f21b6c3528053000a0284015840b00fd02863218645173e2ec430f8bb5176604ac196868480f3014c002800103ea02842058405047e03840de815516be2e7c799807882ab0f3c029819f02aa3de479981f90862056a0fcc649099a0d9426284bf17fe2f14532861f1801055632484cd06ca131425f8b6316e629945bc40e181c201245af40e19e6601245cf807988622eb2024c5f700920d8c1a8807881430004323864301c200040fa80051d6a07e40aa87710d4a0284029800103ea001475a81f90eda3ccc7bc8bad159e10e47d48b9e814300ac05041558a4e014c7998f790aa6074417581550afa0fcc30f846b00560f1c131828504ae014c799855303a2067405086a10d4a3a641ef82d71e9911ae323864517661e345d643f397fe10dc57042d78c8619142f585e50bc21d3c20a86ef0f6e280452983331459) (ReplayFast.packedGroup 6 0x2fb475685630c92191c03180490a3d018e29b8621180d014600280510ac6018c6044051800a302402880638c4a2fb2028c0110c92191c29c8bf28093191444b88930c06125443d81230fa1001601b800517da01245ee856d00a22a74204843880a30134002820717d900163d18b23009a01245ee8005153a07bc5aa855300ba00dc2038bb508622b142198c0317fa2b8c2c085c504ca1e12002c7a3164601340248bdd00022cdc014805102861034040869f1ca201b40028b5505d62c92026c04d1736018c0fd8c090c460ef460340639736190c3228bed0c5a057c5608c06809b01940338bcd0cd601345f680a102be118c5ee404d80ca06840338bcd00f215c40268b9b00022cdc0318a9d00520d641af85370a72301c5da8fe90d9e1c7c2218bdd1d7a3ac41844067802201940d080631736000459b864906c6191c1a8835f00ce2fb42b2851f0a6e14e429a8d0b03da301c4408bfd16fa092c15f823113b1019e5cd8001166e018c54e8029080a14a40338b2302821a8475981cd0361019e032830302bd01961758b9b00022cdc0318a9d00520d64322835f16aa0c1c18287a3179a3d2436a86db1d661a947f4807b180e2f740e6846703623d8c2948bec809b2e6c0008b3700c62a7401483590c8a0d7c02682eb00ca019c5aa8305024e01cc5e68f490daa3acc7f48c071ec607345688bec80cf0764026406586b20d7c1838071061101365cd8063153a192432384c50992013403a8071179a2c8c0328c0908ee0bc422d8a3303ba2204202814b0a722fb2032c6470c8a2a9a026c04d181201940028bcc80cb01346048b5517361924322855d00ca1b6c3768fd904aa2c8c0358ae304ca3bac601406596aa15740268c091736000459b8063153a00a432386450d4a01ec5ee8065180e3fa43648e510dda3f64591806b08ce2b8c30e82650ace300a032c6430c8a2b02026cb55009a2e6c0008b3700c62a7401482ef01061b547598fe9180e01940398bcd00ce3d02032cb9b00022cdc0318a9d00522d5402680830daa3acc7f48c070db61a941778b230282019c0328bcc80cf3954440406596aa0d8c1ac806f15c610c40828c0280c72e6c1b184c506b20d7c26480db16fa0214031806700d20194571827316aa2f34591830504b20bb428d8c0908ee116c501408582fe021410581f30c8e0d64322835f060e0c142b082e8877b191c32183bc84170214323864304160ef629b85f2841707ec6048b9b0c46301a042cb9b010a07360008b370c860ad415f85a5180d02165f6817f010a0c345e6855100022cdc29480db16fa190c0e68f2d176a00d41fe81b11d661dbc732811917f907365f68b9b0c5a301a0bfc17f16aa07cc0508bdc82ff2f745cd80db039a2c8c1058bcd0ed605fc36a8eb30801082e1ac835f038a0c1400281c50002131426484711d5a082a0e6cbdd173607343d18510839b2e6c06d8b7d17ba073436a8eb3038a0d441ac83bd06c62f3428b8509180609d412d8a090803000459b840107f62fb45da86b3158a2b0c0d78bfc8a370004323864514fa29ba28bcbdd173614463148c088a13159c171856708020fec5f68439825e2ed20e6c1cd179a1574030863f1e662b8c21b8c02839b1e8c604855b039a18fc601843915c500e610e835d074e0d9c2a6803b00d6163401c824a899b0e9456342df86b60d3416f43cf879e2502098c01101563d1201ec0110a8200f201cc011026200e21e9cbe5134d0f3e47d8195126d028e47d8193117900b61958fbc803718046664011805a004428b85090a36209440f801b10520f3c42084f5106a0f4c41d868b0b3e17cc05144bd8bca38ea1e7c8350cc6004440f88250a2214241e7803707b21a242bf857b1be9006e417802d0036207c41285170a120cfc41d907509d20e4481184bc805b004401644bd8b46133225cd00b20e510763a08734878b08741498278814717942c98e3a805f413c298401b905e00bc0088887032e1f4a00bc1fd0499004600b8011053e0e041d283bb067212f200bc017105e1da405140178022006c1e280170979028e41a80a30eae391c25c40a3905e107405144bd905e1f7c00885170a1202bc2fd90230b3e07e225cc8410a62200a235c29f06723f2a20ec011105e134c26d84d70d6a1fb21f7c6812039007e1d0801e817313bc298401780220e0474380110a22005c05c43d199aa2db46e543c587460a4474143659ada09946e44327815e092216cc67f0789004600884b908d5007e1938fe68023145c2888509002e0e0c00884e90b4619845d290730efa0b647468f1901b2035c0ab8eab0411004620e80110d02151c1b2401180223e741e8801b1da6034425e4011874a12e400f80111c8a042a1b2c5090a3617cc28b85a1003600440e183651c7a373c6b183ef1c75107600d83d101aa036420e46279d8a1ce2266cba50cc112e625c83391ea2024c15085110a12004434083a51c8a070c2bf821289730ce404982a10a22142400b83851d0e3ee4755857f0421107625e86fc87e740540aa43d587063ee21b0c3a31d210b3e1b183d4814713ec0518036856713bc332424198ea0acc64141f78cfe3a4a00dc3f300360b3c0fb802d102a20ec12083611c76179441243f187e2107471986231bb1107630f862d1bc50fc66f08e410c4e38c21b2c4cd06c907de00d81f70ea6))))) (q (q (q (ReplayFast.packedGroup 6 0x20f4289850b0a3a18542fa86031b990076152821706f6015c3e18315003a180c0c2401d8f4a1adc40d401581ae003c1d183a1074a0e4c00a801d0ff220dc402883d10121ffc10b82a506e6015c09487c3062a04d430181850dea0b2407380ed20e61f6a0c2c63d1c8e1bfc38182f7095e0bb209ac3a110120c541d2883d0c7a0a941c985130a3a18543018b751a2e1c0c09a82c080af024c02b41458b560f4412e825b199d035e06b88470bd6214a06bc1fb0a3a003c1d283a10a2618542ef83a307420e9441581450d260614277880506e617ac3f7886510fe05d406b418590ee17ac4564145874a0e841d1882b0726146428983b50ce620f440484ef033e180c82687bb0dd6061418b8b97028906160d0885d10e2085c141836504d505163018373062e0e746cc822b1a8d035e10b839c801f001400740cd86662cb201dc18510b221542c9884e801f003c1c2803b06660eea01dc00f034606941c28367098200ec2c686610a1614742fc400f8a161474066800f0ff2082c1bf85f5033e07ec06b81448417003c0d18015034a2ca41b34185830a22cc2cb88a2830b16642ca889e828b051411a82331a7d051664f82311949003e0668185047a0f0c1c1837f0a16003c00e851d033e015c78885f504160ba4171814519ee08c467c4145857208c40a28c4685730514631420b833e373c6b1820b1a0108f60c283c0841708c411e418583460694105836704160eec0bd800f002a007402b832d1e2204a453987c2819b00ec73c80cd030a082e1dc8be8830b015c1e1831107060dfc1b4850b0a3a17d419682b9030a082c28c850b0b4238ea15cc86f0faa0d643f888b1110603b427382a50ca906160c287e684170b8c0c983bc830b064c3e640cd807639e41bf838307920ee4188800f003a024c1968f11100a142c28e85f5007639e41b48185019a082c0cf8d62830b1f8442c823d1092139c15285e70ca90336105850b0a3a17d401d8e7906d2146406685a11b850336285851d0bea06840d1822b045e32e406682731a020ae415f87c10fae1f3c3e58175030a18ec1cd870915210f766a28d93045e32a21e4d0a91659015e0d0819f00ad0ef62f387f486bf068c0d283811b2e35bc1b3435990de179c458430f97de20aa0a4c149061e04f40a28cf4861f05246148135186905260a48151027e307a184c7ad0f621b9438b8a5506860eca182c2f911150c0e28c850b071a0bc62cf8d9685df10c423942ed84b619b201cc28f007107ee10581fb10e5082e2f3820a85d3211c2f3885885c71f342f387d6857f03b407887ee847b211c3e480ed0fc104360868168841717ac45441fb8bca21aa048c091036e08220e7c3df18cd073621084b1089506ae1ec84dd08a105fe1b58afa82bf0a04770415b874641620a7c06d0cf1052e2f5844c80d71834304806a807b087401e4143843a0f14149803d84e639dc01e824882830f6420f412789ea19d2087c5e70642106a082c02900a61e0c0e840db847a09141b340bd809e053c03e40a385e20bb46b640a19a2e0bbc683406d8ace3a6c2c2806c8087010c7c583eb0a861982008c0111171021600885ba81070044234408180221e4a03dc0110b6901e600880bc80eb00442ed407380224222038c011207901be0088f1480db0044087406b8022147a010c011004101a61e4855480cb2bac15e406389be1062028c9ab06f624ea026c0a31281009e19985a4804b102401b4005804e00145e6804d00c600940368b550aba0142012c063004a2fb40028bcd009a30242ac81f116aa01460028bcd00c201440128bed009a000459b820704062a744408b7d005214e477283e916062b0c117806500cf3afc364406580022cdc3238643006206ac0ad8c0680c700945f68005179a013422980631812115422d8bdd1ef62c8a031c6470c8a15843094051804a2fb40268063002201340028bcd004a2fb402886490c8e19140328c030abe080c5be80670a3e225c22986470c8a130a033c001166e14e429a8bb5086a2ff2032c02517da00145e6804d04063c945be4051804a2fb40028bcd009a014460180650e561b740f88b5500c23ccc1018b7c80cb3b0c031c1f116a901460128bed000a2f34026855f0c9219140f88b550aba0184761872b0dba073c12a85c2804b00145e68001166e14a402683630c8e0d443218645004a01b45aa8063153a01441fe8bb51e5a08045628c0716fa2ff412585cb046201943c682eb1e921b5475981ad0bce17ac4f9406580022cdc5be8bfd04620d8c1a8824b16aa0d64601827504b6275a028c063153a0134012806d16aa000459b8529000a2f34171856718060f740284063800a01245e64025800a2f340128a9d0093101401b4025981200dc0028bcd0aea0ff40128bb4800b01240028f6517d900967968024800b01240028c090aea2d5c0124049809200da028c20116f901265da804917da102c54e80051812153c2198ae3009a035c06d81ef15862df47e68b548093000459b8bb5006a01245ee804d0ac63d5c5918051153a10cc766820315c62ff45be80950d9e1a9409e8d5e80a3081c0264049800a3024262835906be132423c8051176a0124591847108b219ac5aa830f05ea28cc203840917da3e6c54e404980a22ed40028c09009a18945f680490812081c54e4049802201cc0028c090c4a) (q (ReplayFast.packedGroup 6 0x16442ea440b874e3972204c69b0cd1101e2d8821703921e92202c71706361182200c38d16090ff64b485ed135d0fee79087a083c70a440f1411f823e14020cec11f03390fae08f8766855f047c3b2429b8af618da116c29b078d036e724863b169a3b7c253822c807b39dc124803d055e036a1a8c5e706a10f363af8e5f033d07de1d281f68797404c3de43c787421a9a1e0cff91cfe4132078c0f10295097e1b882850cbd07ee1d486110791047e0fd811f105a136c0ba83cd079620fc31e84ef0e0e1ebc12f811f105a064c3e28195101e07ec41f83cd07961c143db904d10160cbc1c28f19100202e441941fb823e20b40c98195101e1f141d283c109da209c0fd88390cfe16e482a882310160f1c40341fb823e20b40ca880f078213e41d281930f8a0fac72181fa87d7047c41681950542203a1e0c3eb023e20b426d8175079a0f2c25b87070f5e0f0412fc83906fa097a1e0c3eb023e20b40ca880f074a064c3e281750cfe0e1482a9003078230cc4038801053e202c1ba82a50ff60e6c10b870887d7047c4168195101e064c3e2863b170620e21f4c29721210f1e08f84e106ea0a942f5831701e640e408f83c7079a03cc22743c989ee0f2208fc11f10590f7e737818e80db19bc03643bd8a6e14d4139411f823e122c411435781fe13fc74280d70242021c0b541fb86ae201a08fc82d03f620e43ee881d023e208a066c4e9019907ee1de84d9078e0f2c40e88330b26107c39a874103f6208a1abc35710450f263458678877b22bc1de84df11490ef645281fb0bca1d043d5864d0b2622721dcc79f05022cc208fc4d7078e0f2c08f8b6f0841047e1e383cd0e6a1d0425c40cd89ee033208dc11b023e035a1abc4df06ad0e7639f87590e71010e1c884e9008600740238f2b07d614fc13943659f0e13ea1b1c421083a112a0fdc3c7079a07ea1acca870afd0d5e1e383cd202217b4777433d891e00da187c3e707ca002c70b430588623802135c33d04d50ba6154832b0e45097e7fc8822801f0a4c00742518b262b520fdc5e509be11220efc2f50209072e0e58df507fe384a0e5c40b080a37aa0e3c3a720f506ce07b80d6834701841fd8f3d1e7606ca0d0c28f06b9067e1b68cec814700d4051418589de26da0a7c38d0319050e1d582931d0504d612c80590395003e00781428263003c0ef40cd801e0332094c00f029d01ae007806a80db003c03640d7801e04c2008c00f0021021600780848107003c0414081801e020203dc00f00f501d6007807480e7003c0394071801e01c2010c00f0041028e0d985331da1017602e8f4a80771a2c6e3400f8076028c00781a1033e42a4106809302522032007c03b05d2003a051c03b01ae028c007830e81af04d401d81a1033e06143f5888d077a035c0d18209066e21e41888869054a0c120c2c03b001e0e040c241a3807606840cf83bd205e035a094ce8f1055033e1ab84c70cf500ee1e483df03f60a841e483df052e09fc28c850b0342167c0d1803b1b1a04a404d80cf077233c45ef88370ffe1fe412f823906c61b943d68b4c825309fc15083c907be142c28c859f034600ec5fd8bf9033e358465b825106d20e2441b880d0ff20e7440281290f62071c72642518a1614642cf81a3007605ec13f829704a20d941ac88370ffe202441588211d1e2dc4742880486b30d6444642518076142c28c859f0a26170c71b87ff106216c441e41a38346067c057825087bf0a8418743c985421a2c18780d91d190ef604980d68773217c425888d1112085c1bd85991e461e7a1dbc37b0f3e1664803439d90361e7c3fc43658c8a0ea473c436389b21ff21afc4d920550d66285851d111617cc25e434186420dc43558ed706823ffa1a8c3210a4909461c68250864f06e455040cb83aa032a181c2ad20d50bc62cc8ad685db13642f387990ea909ce1c88dc483bf05f4038897482870e9c10e827303be190c1c7814300e205f45784143871e190c1d3821d12ea3aec0a142e981460c0a06dc00101b508662778218859f03cc34742cd88060f7a11ec3a7059908de141823c80f30d5403c423586a20b3a116c373046d071e11a822c82770c5c09d419d833a071a0e4c63d039100660be801885c71ab43da42cd852e4192160c37313ed0afe1438b60810b0ea404242b98a6a174a135c31d157d08f61bd89cc838314d40e041a580020b3203dc3a900f501e61b18078829f13d4066c385074a19fc0a782d881470e3c06681a3034a028c11e414584fe051467982591b1d08f632185ae84570eac1b3420b871a0c9a0c2c5190a160bc2051c3490a32142c0c280a3061d061681185a3079213a4330850b0a3a061206bc80d01ae1f6a0c2ca9f0bf1028e05185130a1606141db83b50afe2cb20c2c64305420d7c00740a3870a41240fd83a520060e8428c85130b8620c441e851d1ea218540518185032620aa0c2c51d0a26185428c85c3030a3fc43f440a38f96028c2d88e3e83f714642858544831f0c4c1528b68830b1f8c3f985b10fed04d63ed8195105504a61cb87fe81af06443e140cd9ade365a051c6030f9d028626f85e508fa106a02bc2a516690076274818e802b005400e80a11a1d007617a80a31ac900566cc80a31a2d003e00790a90199003e00a864b01ae003c1d183a1074a0e4c3fc8805107a20243ff801d1012) (ReplayFast.packedGroup 6 0x392c15d827f164e0132051c14f0032416c00c814f074a166c00c814f0146106c2f780f113020c741cd89c709ae25bc152822d0a0a16bc4a2821706e60f9404d8ed301ce26d42d285eb17ea12ca1f2c4a30dce314a116c96f138e0e9427a829f16361ad40578ed3136a10d42d285eb0f5208b420884a70cde12841f244a7894238a2208c5ab0b8e172412d867d1b120a446c3422d894236ea078c3a50a3216ac2cd89c709ae25bc116894508221e243c8873f0e8613ec25480f11369028e00c814f08360e9427a845b0b360e0c26b83a5094e164c24a823b0a2624f410b82bb0f3e0a0c25285ab0f5a0edc255867d0e6e1a6420f85fd1562028c4bc831505d9144e14f80af0e9e3b4c4bc8967062217e2253c97f12da015c4d9445b85420f1a20dc1931222243c20d89010ad20c74488890f0b26125426b88ff0b7216d402b82a50bce0bb43d587ad0f5e17f437c86970e6e1d0c26682c70c7213ec2d5857b09560aec5a3441b874a14642d582bb009a0e0414f8998829f053c22d841b12a1116e0a789ac87830dec1e0441b829e116a12bc4ef0e72268a0a7c14f12ba053c12b88be874312340104257829e25640c988fd04ae408c49885971d1a026c27784d70a2613ec3ac87330b22108a12bc14f09de256c12b89310a26129212bc14f0032064c47e829f0bf5053e0a788d509de129c26b82572046184425382570032053c26b85791d1a010420d88e284af135c2778567029e23e4277825711b21294249803684af053c00c84a709ae0a7c47886811d3a122c02083a111c5053e12b84a7003218244e484a72046251c14185971d1a026c0a784a30f22185655880368947135c3a1870b094518264e589c9070608ec4db425784ae13bc25384d720461824308c0b90b621eec3de86990e8610445e784fa8c13006425382571d1a135c0e1897f083703641e3425789de135c2b389c709de006425386810836095c252894284af0a7c74e89b30742179412b897e894f129c46a84ef09ae23442b3c5670171129e0c984d7121e244c05c84ef094d17ee28984ef12b6254c2f28257078e252a2fcc0e720a10f2e27783ca8beb13bc82786648be7165c49745f1873e18f4180412989d204a22f7c49511a5176e4e5879f128d174e11d89528b8b234425c88d285ab26cc4a1906f0bca02bc4b6864d1da6163416a45b58b6a16e43bc8193121d170e020894a8b730df42dc45bb80ee01c22dcc37711fd14267af868087ff14241ff45b5832624422d7c5930b2e25122cdc2a11c8916464a783d912a5144e24a88be85b719fc5d0409986da0dc44f74047808e144a037c06f013105f60be8a9685a30b6c16842918a6a3a020d0c21d0341069673e821d07460a444ba838103490c261b683088b0b0e5c4a84579891623c22b8c3970732284a2b6c593169915ae26b84d511d515363218689102a1a4c29e85a30a2a161c65a4545871617c432d44118b2e151217dc57b07b2104200cc54d032e04dc46488bf0032234c17d88d509de1aa446542fb91a607ec461831b077222f41c688cb0476234200cc8c9117e408c45e801911aa13bc17d88d08acf1ef42aac743177e13ea17dc59705f5006645f80191186408c45e8281042e0db4746809b11920c6c0af88d10e1e165c474415f86da057a1dcc3710771154e38b846085770dec141865e812f01c47384019a0463a341c8864309e605ec1d48a570032025c5f082ba8a9b153446289cf092a1a2c4c38991131e164c2a785518a0a1284713454f871a08ec4c4454d918a273c7469023129a261c04d8937092a135c4c785970506153427d84ab084a1ccc3c485468a9b1d7434c8547956226122a2c2830ba1150e4b981c3892a0106277906c803b070c02280410039150654383d08a3f06d428f856a8a7f3ad42cd824a87a30ef42bf4145828a0f42294c4a11c9d14962c28a7085cf14f417345238aba0fd228fc221111d11de27a866f08ed14763aa8edd0bca259a0d2c1a504910ace2fe85ab05650bbe09182ee8a3714d457340e586b60394037451989ea295a28bc5070f4d144e7b78f2b0cc10bbe2798a570c220bba181ce9f0a21049609283028a23142c2b182108a1708442918208837306e410645098a7a11b2280c5031f6112de0be86d088db37e412643ff836a218c73843e589760ffc806846c8153093c2a0824881330084054809885c70f942a182e2824f01ac093448d82fa2af220dc8d1091a26ca115c645043a08aa0efc55b0a66077a15ec953057a256a1ffc4bb11ad0b4600082d08483375463283ff1bad072e0e58240805b048c016428f866e0a3c0da808b20fd062e09084b6815302a420d414f8916125447940b1871a12ec220814f031602c408544e18916262226ec4d509ae268a264c5ed134513161d28ea4898729dc6ca44bd8b5617f426644b9919608ee245823a896f0474010423b89ae17942c98edd0f561eb43d787410e6e1d0c27d84ab0952109411d875087970f2c8264257863a095a253c495209d11c68268603062e3f82234c7391195116e4d189a909de113e31380b88897092412685351bb5018e254806280af0c5402b444385be409c1724439836a39c4126865710c510d6009800b0215108624785eb0c7110762cb907c883702c401040f1892203c2042c38f06520aa438e82f30be217bc04244198af2))) (q (q (ReplayFast.packedGroup 6 0x64a089c1c3007a00644d284ed022625dc4d589a30c0a0c7423f874b0c15079e30282ec8227044c4bb41c3807a070c0ec41a5807a26b401e81a503b3065c4c341a5807a00640e189a509de00f40d241c388b6064a0d2c9770a5e044c30387b90e9211fc4d14193807a0aea042c3a9010900f60cb803c82230444222403d83b200f426b8019032604dc49b898b02f613b424181a509d241cc746809b014a070c008898f0b2e13ec25187590f221ccc1128425129a104c06284f703b610ea0e1c1d9032604dc0d28e8d013613a400c898b090613b40bd8937007a135c4b08373131e165c1f284fb129a1d643998425082613dc0ed83c4834b00640ec81931316120c27681a4832700f42b48019007a064c0668019007a079c27684830452120c27684d709f612943ac896f0e7e070c4da422989ae251449982391285064e82d819283cf0e941be83830452079c33f83be845324fc1be89bb0b2e03344de879f0f561ebc3a084950e86135c27d84a30952026c76980e7135e0ff42264225931e165c141854683b7032414b81d304f507660ec8019026e408c4c88989067e262a0ecc03d003215a40ed824307020e9411484d7053e07645df81e709da13ec3ac873f1c9208944da81c312dd08e680a8b2e844b135c16a85930a39079e4dd89bd047626ba0edc29f03ee064e0c984d706fa243c48884ed090640541e3407385520ea4194871d00e6183c0ed8eb883b30a7c3a741c38bd62972094c0af053a0ca40da8e7105be087c008808903b240ea01ec1970079038e24d8e26807b04a401e899309ae0064730845b139226fc24184fb0eae1d643a387331c92070c0718983128e176c08985971d1a026c212860508b9070e73084d708b627244df848309f61d6472486e10eae1bfc4ae89830736070c2ed89471d1a165c10b8283013609ac11c41c3a046182201ec019038600f427784d71316120c27d8973151a1d5a01ec1c30252006427784d7131e262c24184fb0eae391c05c894d019200f40d280c9007a1a2434988150a7a168c112823c838704a41a184ef09ae006420881c3090613ec3ab87590eb6391c3708697017214bc4a583a301c624d42cb84a513023a3404d81e70b36257a0e1c01909ae070a208c97f137614bc30381130f721d2422289b28687116c09441c3838625ea0f3c3730c02204c3b0832315760d0c2e48238825304a400c8e6106fa04dc26b84830326243c27d87571c8e02e40f388fc878f16e43bc42d98a5e0b621bec19312150b6653c894a8033028c00c88c885670e544bb4019832e006405189868033028c46482d90032028c15989ad053207dc4d583a306f90ace00c80a305b20a6426e83c705650b6605182ba8567070c4bb40a385b204dc05182b311a2231400c84111d1a408c04d88bd0b2e0a1c5df84a3118e105e3c88ab08823234446288d30d160dc45bf85ab0b6e197c054828711790ace05182d909ae2354208813700322efc15984168823235446988c509de135c468856d0aaa1eba16cc0a30032104427a841b11a6170416c441b8146234420d88bd0b2e055421a809f116a0e0c25c44358f5e2efc251441b8032410c20844178082230a208c0a311aa10441c280191e32028c5df84d700820cb446144118146104445e88d311aa13bc5df84a488232ccc00c43dd87b200da1b0c33306c10be61d38f008147065c05140a9871a02bc1498e770b3e0e3410e80af015108ae10e820a81470be405189730456135c00c8495063a263c2a189932086133c7b889371d1a17f401b8597013615ec251879d0c6d0f16064843a85f3065c17c410b896e042a17cc2f90456028c00c84950566135c3458ecf210e13ea17cc1970eb208ac05182f91c9200641e282b313210f163cf854f126d0be6051898e85a303040628020807b0e9c0bd838d043a02bc149803d07890ace1d3817b01922c54007854c84a7132c168820a8457028c09b41a59322129449b40a380320e8c14c80a30e9e0ccc051822b09d241cc84786430c360694085422b8146006414c83a30e9e0ccc00c80a307460a6474e868101c614143a785a501923dc413d841700d607940f881ef0a9213f406e40e387460a6474e902301c61a020d2c44109e61234214852881c70e0c0bd8299043a02bc0d2822b04163b4c07181b70215069605781a48147028c00c8299032624440f381f71225079e24a829909ae13bc0e184fb12021d5c72380c903a60cb41ae82770566094a0a7c0c9001d04a60c989128147192c00c82990146410c2828495032601342f9879f0f5e128c064827b162a026c06e890103ce07bc18e83dc8147192c00c86811f9e12540c9804d19fe244a00cc0a3119200640a782f90252028c4a889a914b626ac24a8411127601442ca81550f561eb43d787410dca1d0c629809b1da6039c4d185e5208d104609489ab074a0a7c1bec9a3078e25dc02b859b12c90be605182bb9192064c48340a3829e006405188bf032623f415d812912b50aee4ac83830ba5028e0a7801920b6028a116c379013e03c62cb83e48147028c00c814f01e20e0c2e241758f121852078c3a501e2230c46988b511a20e6c31d817506fa09442c987a50f561ebc37c82a11c8a230415283170bce0b1c17c868d0e06060c10b84a30a4e124c32040f189ae0e9428c85ab11a622d4468837d0b26) (ReplayFast.packedGroup 6 0xf4418081e91ba1011e18a81bc807f2504070809d070a3c6418883a3053207dc467813b008e27144d381770b56032413b908b03de037405986b9007e12840a441778b2e05dc01b404781c2027409d88cf134e06742d58e8d20e613a41c28f190c8600dc0238178833b00dc07083851e320c4414c81f70b2e05dc4e241798532032413b80cb03ae07c40f780d7094222dc6c58429085e12341fc417784d615ec24b878b0d2e18dc301897c827703841c28994813b087c46780e1128225ac4ab89a7138a2a942d88597042e0dcc1c2899512fa0c541528a010c0609843db87b90f7604ec36f85f10e02178c2f48c53096a05dc0bc82f7013a1c640ce421f8afa03820eec37920310386070898c803b024c00e90731d1a082410981b303ba0f420edc97d0be22e420dec323143d067e1d98ee10732286a0ccc2cf0e8a0d6a0c8c485053503864d389c112820eb400382870b2e0db409980e1058621841d987130d320d0a070c9411382165c0c883ad0d12001c0998325139e0a1c321817b0722205434990731d1a177c29e80e70136168c07083af0b0e255c17c896a832327044a08597075a001c0c8890d1d1a0c9404d80e103b6255a070c36d047101b60368678803b0e44274905f003903560b4846702e1001e00389a6817b0a5c10f4007931a090446780071382270c27185930ada1eb439b80c9067e266c04d89d11361001e4e080bd0cc609043438007053a270c2c989570cc60a141b780e11b8d001e05e866304821a1c0cf858b0a0a0e640c081990d8e1abc4e1837109c615b43d88717037a0ec46e3816d01aa001c6784255818e0082120c98d017a233c12a89c10cc60efc048868912fa180c0488867204624344be81c3043a0e3c14b809301920cfc01b853f013615ec120833712d60d9c4d842419bc609046ec85110ade15fa12ac9c1017a233c1df86630d120a3c14b82550126250448682870b2e027c6318dc7194e032466a8007009e00dc7c586b11b521a8c1ed807c877f27041df838f0cc61a244ab829d0126198c142836f078a0cc458c897c878b0a746cd832112d6147c81d43bf877e27040cfca110732255c4a0890d050a16c42cb809f18a61b7c3708e470e1e1e2433385cf033d0efe3319075022f1a2408b439b80e2037204bc4ff012d0dbe2d882851b9502f605e898c86b70dd4588430184264104104423786ea2dec2f58ae482eb1d041678a48817b233c0ba80bd046e27042c989c2846f08dc4e240918526074c08a81a10662024215bc38d012610040578189018603dc01080c7053a037211bc9c120860a7411b868b1b8e0a144ab423781260a743458957050a270c2718371046e20644339032846f0cc44ab89c3072e01ec35585350ee625aa05ec175119e14142c580bd14d2299c34389fb17f20a1c6e38237052e286a11bc3710ef21eb437287a50c760e5c10b83b918a608dc381809b013e0adc4968e85145502f64e08175099e05d42c58505017a233a12fc09b1d0906f60cf83b3050a275205ec68b17f22fec0498c95037a02f412f8301066e219c6ee425f90320ad4518825f13aa0f3450c40bd83020cc44ab83cf13860e5c15f80bc837b2fec5fc81bd10320d6c518830104be275415f8a1886b70cdc6ee83b106b60c6c502435b8636247c51f89e31d0a138c10b809b156e28da180ca2913ba28c41dc89fe84bf0dac1428ee10e1e39243bc89f9060228fa0dec093192a0cc46ee8321017b37741d4834500f616ac290825f037a358401481b10d9e1a9405e901684bf28a412f89fe82eb27040ba835b1389024606280c1012200821add04306b50d9e17386bf16f5025e149821d012d0d6e467835b06ce0d744b5436786ce255c1b783270e1e1bdc4be89b105cf03cc173437d859e26c21b3c95706de0c9c38786bd0e7e26c45bd82cf013626e4422851886bb0a74049833703831dcc4f581c120810d6e811890c82eb05d44e042438dee090a19fc093052e037213ec717042b0c840cf4175867e233c0ba89c503020f3c10a827d033e076c430427d8636076c4be42158b8203242cb8287013e0eac38786e114aa085414b827882eb05d449689fb09d23a348398e5b0b2e026c0738a2b14c609b614386e282eb0eac27b8175122e13a48398e5b008627744f8832113d215042bd83d9091e374c0b28dec82eb24342cb82871ee2170406483ab04da1b840ba426d8c8605ec2748e8d20e6396c1c8809b01ee295410a827906ce09f413685dc867f0cfc0c083cf12ae027c2cb907d0dc21e242cb828706872ac44cd433f921a233c2748e8d1cb6026c4a0895712d60db42cb907d0dc21c3c193c32108c103e607c810100410bb6370873f15ba278422642e78bd6063a147c4e91cb6045e40a81170d25025e147809680e70a74039421f86622bfa061c21f01850b7e1aa8353053a0cdc669421b882a16b42c7821b0b050b564f2809f124101ce03982a90442334a032c39900c90aee2cc879f0f021eb2158cf530f4909c6387873f059d09ae2bd85cc847308e462940d981b2371a121c70f02bd08a61b58321045108e6426815e8453154c3df418d88f218aa07dc3890eea03ec06b818c844b17f481041d988fa2c220eac29706b9073e10e81d504e20ac403841c3871e167419341a59b160f840e7419388da0d6c1734113807a076408981a5019a)) (q (ReplayFast.packedGroup 6 0x6941f082cd05fd03fe0eb813a818b0dfc1b040ab803e046c055811311aa0e7c40987bd0e8613b423440ab822615a424084ed026e23141c484dd1192232c468823b09f6234c3ac8e8d20461b8404d841d117900f64d981551279007e00f816d023626ec4d284d7007a031449f829f1c860e9405540d7992613ea062c3350b2e0314485809f045a067427c89bd0df61b2c4df40c5a0ea3a140cf89bc8157324c730802f137d007e0b6811b003e070a051c0ab1225021e26b89131cce0104480401f803e15a40de80a2803f028c19a837f003e0a7c80d82df0775007e05183350d96021c05280d709de007c4a1844f1279007e05183350d96021c05280d7073e13bc26b80c5013e0de44d9848b079625fc0918149003e039c2fe8409030d035e4e48947136e122c11640ab91f6244448483c11201029647d8913121e0e7c062408789fe03fc74280a50156035c0c5808702d1070e0b6811b135215a44d680b90f7a1d0c12b89ac837b1a047a8419f8136067610b828307f6055201ec03d1199065e0ca890a831b122c49e416d8236070c0cb819502da26ec466890b071241d44d789a5047626f20b6c1c3032a05b40e7890e82db070c0c68195039e24441b884d9050a0e5c1e9859302da40cc489831b03f624020c6c1c3050a06540c681370fb2242426a848b07a6067427d84ad095e13bc48982e91202067c1ae88fa833f0c6c1428397042e0db40af870d0e26086c381872f0d320a9c0de419d89161f643ab819f1c8e240405c819c8387263c4c581c909c2070a0e7c01909fe03fc74280ab014a035c0c580871775070e4c881c30712262411d8986839313840c681c3826e240c1e9822d06ba24da0cfc7570eba1d0c10d872f0d32067c0dec4190aee0fac39280370af60f6417d840f00aa0fd20cfc5e1087e17fc15385d6833b0ba4489418da0ea00620bbc177050a0a044a14177931e0a0c49b411b81be2522071c0ff1d0a046c82240df81be038c0b8817682f313641f941718c9605c47a8417781c6037c325894d032a23f4742852b12a60af404d893112a2122c083c7af0b32128a071c0df01c6041c4ad41718ad21a02083c10720ea23f419a86cb06fe05c44ca894a82e3257426d80408293048c82240e381be25344ad819501c5041e245895281db039c7db40e3a0ea23f206fc113117d036e80a8250818b0a0c06240a18c02028204cc31b0131031627785b10b2e1e1a050c5b10be9026630280a0810740542b64079858e0b240d380e7042606340b8404d80f209d2003c2a112d60a5c026801d0d0e001c13f829d0106162c5fd8bf901320c7c4f28a471416294452780c506e61e7c10b839f0561026600e858b01be27b452f8a470132283c2b8819f042e036c38740df803a162c4e1837709c6194c3d88717033e2632062c9e5018a291a026c2a1053a00742c580070266013406f868b11ce377206fc01d0b16001c099804d04021a2c19d8c951d9e054407140cf9916054470f40c59416293c10b83b6816706242754083853a1412026c29d003a1412023cacb1bc1010e056879a803b011c026854b009a011c00e80430266408c14f838f036a0ccc21c8443015a020c155810681070ccc14f8cd306aa3912007c6430526003c73180c5026101b626084c700da033a023c04d008e00741c789c103860a7c1d183bb043a032421380df006e3b5429f85ab010607bc2bd81cf0165011e4b5814902ee00740269023053e010c1c78179008e24344ab8aa901da0dd45bb863d12fa269c152826109ca270435d86f51402061c57482c482f305244e24177803a013414f838f0595052600e82db009904ee064808304ed027609989ce809b010c099804d139d010e00e8007053e233c02183c3066a1a42021c007119e010c00e829f05be390a021c01d000e233c021809b071e0274811897d121a25ac1528317046e26c2021c01d071e001c4678e87000e233c021846b003902ce06e8437086637cc64689db1c21010e00e858d0b3a19644e088cf000e02cc00e9023071e027409d8919140a010c4ff8a0d054a15ec0708a14827700741c7809d0c8604ec27980c3053e0ce404980dd0602031c21681b7074104ee2d8839f152600dc333857b03fe1eea059c0b3119e0074003829f02760cd472182df078504ee00e829f03ee04ec04d9023125a290451582a5062e08dc531413b803a0a7c09d833508720f0a09dc01d053e07dc5208a2b062e0a9400e829f03ee28ac5339023125a29642bd8a6301c30d6c34e842081670074467838f000e027614f8fb8809b408c00e403f8182422a00ec9c101c200741c28e87007d007601f80e106721b2c00e89c512820e1483a8957132a0a0c2d88217121a25f41bc81c90dbe07744d3404393fe0c5c502401d807e038419c82a1003a0e141dd83930d9626540218093009a250414189ff140a246450782a5062e027c11b8a14809b01344ee89d513c616c418b8603013901365bb804d13fe281448c8a0f062e165c04f8d9319420ae41468300809b076c4b5404396ee27ec5158a1b148224b410b8373054a0a0c18b8b59068e1be41ad8a62807f00fc070815b027600fc0708333054202cc021804c8167038401f83330d960a8409d89c5119e25f418e860312ae0a0c2d8809d89863662021c4e901f6022402180370606128445b8d8b077a) (ReplayFast.packedGroup 6 0x3c62060c9951201029600f8964814302940508936814b028405280f9006e1e7c3d687370f5e1d0c2cc80c113110296050899101f2028408780a481f302844c340d789ae03e44b0898b01ae2622087d0731d1a039c04d80ec81f313b44c540ed931202d44c240a1814203b401b80a1003e24cc4a2906f0f561a5c2f38321092618e42bd894281db029449d90731d1a24f4073809b016a00da06bc39d0c5d02f60918e588143028406b80ed0f3e1ebc3a180bd06420ee44a9803709ae124c27d810f13a6061205ec0bd003e169405080ed0b321794282868b1c7503b605e80d70142007c4da85a50bd605ba06bc0bd0142007c4b7879f0b321eb43d78737006e1d0c4b380c189ae0f6476584ab083d02f605280a11d1a41cc04d80e7006e02d424989b3050e165c2518416816b135c1ec8489016a1d6427d84ab09520d8a05ac7330e7e0732050c01f014226ac4b289a3018217b43d58697012602d42ec8321052e18e42ba909105660afc4d440a1803e259405280a120e63a344d180e701360c842f580bd12a2090c0768b6912ee0a8c1988723022d02f600f8965014a268c050907301ce3a340d981210bd603dc847836d05a226a414380d7017a25da06bc3df01ad02d62c28a5b12ca26ac07c89508143007c05280b50142324c26e8155135e25a41908171137a043c1dc85fd1ee225520b8d0731d1a039c04d89bb0b2e09b20aac155003e057c27684dd094a13ec4da8759087a17ac39f83dd089105be28289c70d16165c71d415f89da12944b7415589ba029400f90731d1a026c07384ed09f61d640aa84ed09f61d8c38b87590e7e1b841b6862f13660a1c2cb86c30429055639f907301ce259c1ee81d8814325944d189a5192613740aa89ab0142043c4bb85fd07520f220aac4ed20e6039c1b2862e81af0e545d440c18f3e2f4c2648964816b398426e815501ae137473087570eb2391c7248c93016a08640604155814a007c08b41078bda40447768450807b007c0aa8651007a17b44b640b5939205544e540a5814a02d40af80ff019225341e7801f01f62f94083898882bf240c05ac195120e243c47d8597050e0db4492801f11fe029405a80c911fa0e5c10b83270e1a1c3c38986e90dc21a641338add0baa07140d385750126083c19881c9054a2edc19387150e86065c27d4111975e04420a0c09307d1044627d87630e2e0c9a052c01f01f60f3c052816e820f3dfc36081dc814b065c5f281bb124a0f3c1b68195003e03ec08880ff0b2e041c47e80a5042e0e5c0bb84fb095612b425784ed02e200dc177814103923e0c398410781fe0f3c2cb801f01f6041c27d84ab02be067a083c3cf0b2e041a088c111003e0f3c07d816f97ca240c0dd80ff0b2e38e401b41118376007c07d83cf06e62f940ca892508f203fc2cb811102de23f40bb84fb095600dc193873b028105de1cb80fb04fa1d8a0b7cbe501fe165c0dd80fb124a11e40b784fb0956057e01b815f14da05020b7c1bb01f611e43ad869702bf08947b84111879e2f9407f8597037606544928479033e029427d88fd020f00dc3ac83d90e66108c04d833e81f725840ca88fe81f30a041a840ed842e0a041b583130486057c0c7870f0bbe1b844f38272815717ac05540df8662419a050c4810141036604f82a5062e08da055c3171695028618b81e680a30a9418b8198803f007c26a84d700a2044c4754051803e134c72d8924803f007c00c8113056a02ac05088c5117a23444668bbf1192273c14384ed09f6165c252875d11a61a6427482970ba203ec2d580ca803f007c74280df01c641d4282809b0712028401f80d9130e26ac0288977134626a41438ff90636165418440d98d16026c06c81070f3d03664e389910b2e0a1c06c40df88f20d5c64940c1931626ec4d28083137900fe07c8944803f030405082b5007e007c05180df079e03fc0bb8be506560aa42768217045a165c2528903122213ec1c5875903761b8421e8add05da069c07640c18142072415a803f003e028c27680df079e03fc5f2822d120613ec1b684050ec5028e2298bae807f03040e180a3014200dc07f81c90af6124c01f817109da181427d87570eb61d1c34b86370622024c0b78111037507264b981951201070e051803f093106760ce8992837724240ca8988834b39a40ca8e8881470cdc051419f89de421c0cec1951225028e05180a117ca0f3c34480ff0b2e00dc249857b1c4e245471041979cce065427040ff921e06544c740a38146126206ac991032a2442051c0c101421a24695803708f20f3c0498297032e067407f85350a8a028c0ca89911312421c06a40ff852e03fa0cec1cb0426118c16e83f0832f0a5c049816908ca072c56680ff8afe143c07f4171832e262a08ac0c901b9028605082b5022902860b880a081f3250c49e823b127502862b482b51cda007c0ce80f9014106762298c9281f30dfc4ca80f9139201044bf40f9856a39b406f8283003e13b4150802f08a6185c4c18605093236f2043c087120d028619a82b5128a063436589471cda037c00f80a1128503561bd9068807f024c14b8337075617047b8803f019603e406a411582b602aa060c297066e0aa40e98115102e06ec01080c104460752071c32b01c5061e4c48ff7120505261d38293043a05ec129413b8b7a183426641379b16)))) (q (q (ReplayFast.packedGroup 6 0x36c0078e750f561d041be401b81ae0384032800f13720c841b583990c0213c40bf881300361edc3dc8e490d2e03b406c892881db179c32785cb0c65019606b806481c3035c036800f1372003c1cc84f10036036c5768a6081b7003c495406580ca25a206cc4f100360e6457689b481af003c00e40d5801e27745ae89f8814b02944b385e512dd011e00785a5008d03360078a4306422892037c0fd01ee01ba052c5eb0bce26d2051c00f17190196032896e8137003c4d34097801e2502032c06512cd021e00789b0810b003c5244083801e289a036c00f12d5018e00789568083003c348403d801e2632017c00f1385007e00789c480331594185400f801e0a8400f400f801e006403180a5003e00bc1c188c9119a232c16984ed11a213ec3ab8e4708b6230c29788d503ee08ec469402f803e003c03180a50032232446688cb05a622d427688d1005e13ec46987570eb207dc72386bd11aa14bc29888c3117e055c0a788c11efe22f200fc00f00c6029400c88c9119a273c46288cb05a613b421e88d1010613ec469875920e6408c39f80e7003e11342f588c0805f136c06d400f806e00bc01e9043005e00f42628493001e136c02082b502da13b427d87591c92021403680cc810b13b400784db0926060401e80ff09f61d6c34b81c90c0a0644188829d01260702036c041007a00bc195806c8083003c0c080ff0af603ec02081c9062e0a9407081ba8083003c0c08be5007a03ec0ca802f037603cc06b80ed0a32026c422402f806e003c01e802f0082021c6b581e31392260c0428970810f028c020c02f012e00f40f18d6b09de003c26d8493008213ec4bb895f0eb21cfc0438978812f13bc017800f09b6124c27d87591c92025c066c181032a061c06a4097801e136c020803d001e06540a78972805f00f404b8d6b005e003c4e48983010a0d744b840858af60c5c15280e1136d00be04b803d1ad6124c00784db005e25fc04289a8812f028c0078493012d028e00781810339025e26d8195131e043c4a6408781e617ac0d5408589ae124c020407381ba03dc03c8254801f01cc01e800f098a0fba039c03d001e408c14f81f71ad6021a007c00f056e00f2007c00f120501b61d4807300da0212007c0ff0146025c00788fd01561c4434b8321120a15ec2108908801f03340074097921600f404b88fe81730dc481a40a397ca03fc00784d7007a114c276904311fa028c07d836b0221028e07f800f007a2f9482188fd050a114c05180371212126417183d9053a367a007c90317ca03fc489819f001e036447e822901710366733803d0732135c27d80830eae2444723814f0cd2180c0e4400f807a03fc5f288ff001e242c04bc09702d9003e0cf891309ae00f405184fb01061d5c4888e47034a14c400788fc819b410c01e40c389be041a00dc47d0035020e271808281830e9c83c40b58bce0d02055c36b064d029e5df88b6814b15ac467406d869e01b2050c293045501e605380c280c704cc089403f826e00da017c4ef005e170a01ec03d127a00f4050894300c60e0c03c8947019a00fa03cc0a109de1ce43ab8e470a623a1c4984063807a007c49988fb01e6063403c8063128901e600f89330bd602841c280791706251a03cc0a1003e24cc23889951269018e031835e807b00f403c8493132d01e6245803d814202d41d2822701560dec05080b5014a0a8419c8093007a179c83787ab0df21a5c03c83a507760d2c391890112f21b144bb403d814202ac1bd84d9014a02d400f896d007a259c2ca87ab0f5a179434b869912c615ec31884bd0b9902ae05080b5074a089c05080a5015602d400f896f122226d40608981065e1c8c1a5899481830c5c1528237013e26aa03cc317054a01e205ac0ab037a0282055c0a1070a007c06080cd20e63a3426e80ab01ce026c06c80f9016a26744d084ef01e103e64d9818501e1036626e89ad1352043c7438950818302845c1892501420e1400f80ab132a030406c80f909de17ac238890112fe03cc04f80f081b3244c4db80d91305043e277802e8183007c0508925015603044db80f9808225e2060c385018225fc4c184ef09f61d5c72380b91d0e252a060c5eb08e226b2055c38512da25c4055804112bd02ae277832f1e3200bc08d40a58142029407c80a1015606f2052c0ab014a007c060810f09da242c4d786c51379043e08784a51221043e26b84a5027226d2060c15f12d102ae05080a5003e02ac746809b20e6039c0668e61070a135c06080f1139226ec4d985eb0e7a0e4c11340f186e6135c2cb80f109f61d64399873f084a12c40a5810e8183135c4b8804108b6257a055c0a1070a029400f81550156242c4dd822d1d0e2552055c0a1015624244d9822d021d02ae05084ed09ae13ec3ac875b0d7a1a5c7bf80ab0181055647f896d045a3a1c08d413982723dfa08bce3b0d0203e61d28226814b029400f8965134626ac4d284ed06bd029605080f920e6039c06680a509ba268c4d289ad0bd61cf4238839f12ee254414c83d481f3007c07c8965022e05544da89af0bce13b472b4155822e2694276839d059d045e485890f122213b40bc40f9814a02841c28925120e265407c89a2821f3a1c4a940f981422e0c2f58e6101f225ec23889be81f317ac1c28051059e260c39f8601209e1e5c31a82d90622) (q (ReplayFast.packedGroup 6 0x34e405f8c3b025204c40128d3b1a6e3d9469a40bf80e234e405f8d3701d634ec0478f9f1a6902fe05f8d3b00e234e41038d3302a6045205fc0711a7202fc69a84751f5901c625080f71876059c0388d3b018e34d40a68d37061a3bd2063c4a101ee30ec0b38d3300e2031c69d40f780e234ec0248adf1a6e34d45ab8d3f061e118c07b415d865a1a2207bc61f1a81031e796862d1a7d01c60388c3b01261282038c0711a6e276c7608d3480e3158c7668d3d1a86035c2178431030e1a04005847b093e118c33e406f80de01c412e82591a1901c665d825b198501be6838d1504ca32f2003c16b00e201bc00380f7052e038c06383ad07a6019404f82bb00c503de06b8071010e0a740c384df075a09fc01082970329031e14e809680e30a740ae80d700e20a840454071818e01c414b80c0818f0a7406b8187010e137c1bd86530f5a1b940a58c53018e0a8407b40c78296001c14e80c7007901be150803d02d6001c14e806f0136025c0a7879f06320a5c3d681790296018c37281dd0576097c032406f853a05ac13f808709be052c0b580d700de06040c8416b81ae00ba0aec2a101f1043e0b98137021d0356325800b01a900de207803682b3125c01b415587b600da09bc485006d04c620180368253103401b4075875201d204cc38d013102a606b80a8816b016405a4125853a082a090c1f508ae115468b411d9a2207d422c8db2823334846f28c771c16077c6bf4115812605e2080c23f020232741188cb0820308bc1198d5681e7029c25085a5021202940668cfc818f031c0ad8062818f025c22d814f0506021c06b859b005e0e941bd84df018e007a076c3ad0d1503360668107022603cc0b740cd831e03340764013802605d207bc18d0271020602c8e51016901361d58081009903be19c8fa081cb0cb41d1829907760d3411e40d982e6126c69340b58aae3e12055c0ab01820e7c05a40ab87320e5c05540cd81de020a063c595080e194a023c685008d00ee06b803a81670e1c1268193049101d603a8306815b023407c828502ed0276045828502e902361418287018101de06b80fa80e7035c3404071852a018a037c5af127616544d5404b9c5a1932010c179003b007406b8685064a0c8c08881330306054c04e8129030e154200ec13303060c9419181110752035c345834501ae1a2c7678155090e04dc0458133093602145ed85e51c560274094838901f22f842ca85891592389a006c0d70d15002e010800b053a00741ae801a8017024c14e801d001600340b48ec90042035c345835d014a169405180471c060ec406683d307b20212006c00b00f2035c0c580ad001a001c080899f037e04643bb400d80f2002c0c5808d015a048c01080d7001a010e3458185008d008614f838100160eec1d280d70d020f0a00ec40101260072005c337053a002c04983390036100400ec0af071a01cc0c4401381b2164c06d400b80f2002c0c5829d036e057408e812102b2004a006c387008606fc6fd88ec80170a7404984f301ae002c0b5800d07ee10a4219819f00de13ac002848c801b024c00580b309e611bc2398441001a007412680d10b750076148820c801b13cc237844108e60bf40068071022a0782006c4f308de12ec35a816b066e2eaa005c0b3012601e40b2800d033e004c063807701ba02bc00583e701ae07c40058337003a0672009c07100420934356804a801b13cc06b800d002611048358125033203941a981970a023b3410580d109d605f4215827905ad02ce04984f301ae0004098801301ee091c12280dd085a3b1c2468165016504c60498131033f0fdc219839a8263024c03c8131018e079403b40f780f203dc098c1b7004103de098823509e6035c220819f02ca03dc2758e4f085213420cfc441001a04c475a82350126035c83580e502d60d2c12781fd015e13ac22f8339033b1a2c0e580368333110483580e50696092a0cbc34b15050656007819186e240ca070c4e709be0382007c00f1129063e0078af4800f003c003418d801e0b5207ac00f01e9061e007858a830b003c5184183801e0b0a0c0c00f10c105fe0078a3882f3003c4674177801e27520bac00f143105c60078a1e82df003c477416d801e28da0afc00f14c1055e00789f482ab003c525414f801e25f20a5c00f138104e60078a46826f003c526411b801e2772089c00f11b504460078a22821f003c47a410d801e2382083c00f117503fe00788f681fb003c4f140fb801e27e207cc00f13c903c600789f081db003c48e40e1801e249a06dc00f141d03660078a168183003c50540b5801e2942055c00f1435026600580130bed02460d084371671022e0078a4e803b0ce4009808b0242043200dc00f00362484525800f144600745278e7502ea1eaa028c55f0181006e00d800f003a01b4032805113850196007890c80a3003c4e08321050e0b042ca80b503060c2200dc05100ca01b400d80d7137a242c73a89bf127e03643d88717015625543d586f905ce02444bd40518132019403680d701b603844a289b500a202444c040e192b626d413880aa81b7026406b891081330194036801b01ae1a2c00780991cea1ec438b80ab1282271482189568133003c0038917124e028c04c8285123e024448c40d99cea1ec438b80ab127a410c4a940659376003c06b89c300da) (ReplayFast.packedGroup 6 0x3792011c0130a6a14e4103802b00aa31b429d8c3d046214dc638805d0a0e00cc290814b0b8e31bc0408c73004618846344023840e31c42ae8437182a18fc36a86db1d661ca40188ed9035a017c6128023056a30c40b2861a80ab00ac29c8535026201546f7807100b9015606b80130296171c02e85070a6a14e429d802b00661a2c340833300aa354404084371ee2331412c806280ab052c2e385390a6e00a40a386c91ca21e54052805480bb00ac103853918ea37ac29a8539005637f4015853b0a72354c28385350a7214ec009802b006600a40a386c91ca2216c3ca8ce1086e380202accdf086e37fa019c1f1040e35dc6258d2f0052051c36486cf1db61a946be81f11ae6081c62581311aea01540a585c71af2020421b8d7b199215646af83f50266058a015c01303e214ec29a803313b600ac030805d1a62360404a86cf0d4a019c6c184a1086e04cc6af8cca80cf171c0a5405d80ba00cc02980610056019c35084a1011f04cc03e40678296018401989db002614ec29a85371d66019c70a8d57094200c40b28cfa80cf02542e38d5880bb0184019802b13b6004c29d843700ba1b5436d8eb30d4a023c04a8067198d023e03080330056276c29a8ce500cf12840998d5e80bb10dc01989db002614d402e80671c3a38646748259026a035c03782eb030e036c821851680cf156c3c78ce880bb018401989db002614ec29a85070102019c02e855b0f1e33040b084a081033c5c337815c80cf357405b8ce70462025412c86cd0de2035c076828880c300cc4ed8025002607c4103853b0a6a141c0898d7f1aaa02543648e5110b63824706843719c604d431f82eb0ab63c5c7054033802607c4103853b0a6a141c0198c3f189a31ec04e8094806700cc0f88207011e02040308067189d020601982070a761b2404080671881020600982070a6a0254643806782ca1282030c2070026023c29c8e511e920bac2ae863f00c23ccc76d80bf00ce114c24e8263183100ce00981f1040e14ec29a8537019600cc04080eb18fe3144648814700b63c0c3648c1b1ca23ccc21b8c968197309c6118c211856018401a814700b61b246068e511e6610dc61640818102032a05fc55d00c2394476d8f491e6618fc03384530fca02fc21b8c891932058417a8c36817f306460e816105ea02fa065c01303e2081c29d85350a0e30fc6268c7b006202763648e510efe023463e8437182e04d431f82eb0ab6320478b8c82811b171c2c0825b0aae16ca040c4470066004c0f882070a76148403783e30e361c84728826f006230e4030855d0c7e3ccc60884371885019e0308522802714ec10182070a72004c2198067020a01c600683390941019e03380711b55004e04083390a76080c0f882070a7214d400980d70d0209ec03184a100ce2f1c62c8d9f0862276c6d54081840607c410385390a6a0034009c1050862035c009406f80de0ccc29a80d7056a052c0aa81f1040e14ec29c85210d16047c6b081151b1a06c421984310d9233c40408e3680df023404e80d7019610cc0f8820307ee13cc218827702321a2c7dd833900c63af43d1817900de04fc5e34119808203fa065c20301ae146c057800b01e5027606b814b023e081c29c853501ae045434583390942044a046c0d7029614ec29c85350a06141c08c809d0d06184c08f81f10406081c08a8c951b1a371c6b080b71d5a38d421880cb1a5a02340ef409d8296046404e4113822631ec0478c86813b080c10385390a6a140c283868b013a05e41988619023e0454218842f0ce9047e2c9802e813b1a2c0998173093e389c6df85930b52027208cc14b03e2081c29d85390a6a140c2838339065a05e430c812d093e05cc07a8d291a46341461a8681076a165c4ed84f70cfa10c408c40eb9ab6276c622404985c2166a01fc03f1ede047c09480eb0092321a094cc7b0252381a08fcc8b1c3e04c47074115992a38644ed8dfc822700944ed8e06821b276c632410b810a0f7409c40ff81fe052a080c00b139d03fe0c38505015a371a07cc0d7011609443d686e50016077407c40e18a0a061c6e340cd815e112a02bc0d700ae043408080fe80af01b40668057014a057c0b6808301c20c74818405782d6015c0a741078a2a07ac17941059b5236d44ed8c62820305bc2f2810709ce044c066904a81ef08741d38e63021502fe6608cbf13b6303a038cc5913b6367a034c33103a6424428585610abe071a009c2771b8e0514009406780e2066c05f820703e2019c0348131004a36cc07b8d691b3a14dc2ad86b30ef636d46518daf1fca14347ba8dad020214b40d78581020a1b242ff82ae80d30cf46248c5718c2068c3108c5518c6317c29c86b30ef63f946058c5d0a1a01a47ba8c5a80d31574030819b0a5a06bc2c086c91ca201a42ff81d080cf04dc0388291022a312462b8c5b00c215740478c550d66302c03381ae822b15840988025025e367207bcdb10c4236ca05fc56300e2081c0f880bf18923d9462a80350a6610cc609857f0a6a14dc62d8c5f018e10c462e40c78336155c05a85810daa1b7408f8fc4817f07c401280bf1eca359a05fc0bf004a01c40cd8f650ac63f946d286211b4e15fc29a8da10a0e10cc0f8833d02b205e4668833706623c5c6d182770aae02d413285810dba047c4fe40bf804a3d946d4407180e2))) (q (q (ReplayFast.packedGroup 6 0x42b280030afd003e00685a8801301cc02040018002024c1038003000e035c2bf855f00121a04013802500c601741e180208013000c000857f0abe14340158093040e002400c849f021e005400b800f00e9005607a812d1a32014c01040098002052c06b8093002a000c103857f005614342af856301d20024013801901ea04b424f810f1a46171c6924027800e035c34083c3003d002606b800900321a04753801e8033049c266800c801304b424f8008802b000400a80178006081c00c40158002024c06b80150d0200341d48003040e3b5401584cd002d005600a80258002001c00182070afe00ac0284015802a008e00380d701fd00560038af88013001c00a800902fd005e183800f855a3e5a000c575000e035c0008023001e018c00b838303fa0334017802509c6026a012c33902f20ccc1888025092218ec06b8505030e0ccc1968311000e012432687a50f561be4013808301e205b46e18bf106ee1c9c5a0402581ae061c052804a802f003c0008023002e002c196833300ad005e03280630aea005c04b816b0d2a052a00bc14b0506025a007c023000e035c00680ff02d60004011800f020214d40fe8054801f001c00780af002d003e188814b004a003c1e9806300630a1401b402580ca052c060813901f2273a011c001000e008c0fe80250062415a012c0d7005e025c00081fd0006008c0a580070b2a00946e38d61045e32dc003857f0abe034413b4025829616540018001004601cc00683390afe039409d849f01ea043c0968d22804714d406b8023004a3e340a14025800e035c0748bf70099008e29a800701ae008c5c485a10b0e41c402d402381ae0244599801e8003001c01285350412000402c802300be091c12281b700c2037400f82d1055a00e202fc0d701d2017a030c023000e169c285405f800e035c13485bf17ee161c026805b8816007a011c0590046009429280d70d0e016c031805d00160082011c059000e0824012853500b6091c81d81b701ba3dbc219802280bb001c6ef8d9b04b635c2011c00d0afe00ac011855f0cee061202dc02501ae141202cc02501ae014c282405581ae167c1108124804b001c0128208808f001c06b85090785009600380d7008e0f0c34083a509ee0092023c05501ae001c006804701fe00842d48069003d015629d8053001a035c81d805500f6010a02ac09b001a052c003801f02d602442c980631b8e0a1401e4053800e035c3a68ea2809f0194273806d2002053a024c0d70149011e06b8505030e377201bc4e30172052a00fc03702f200f4010816b06e2007c0a78939010d00de00380d700161a140a58505030e00f46e38035850e025a019c0d70cd614140c38eb5022900b618f806c803b0c8c18e81708027024c009832f000e2a8c7dc834b0e4601ca009c00b01ae0cc40fd8685000e004c00e802d01fd00760fd8685000e048c05180df015a052a009c0bd03f61a14003812302d2039c23c8463003a011c051801307620f5c08880850186022a00ec0bd08c607ec3428007024605a407183cf005e019476483d30046027c178801d0215006601580190afd00ae0018e80804b000c1ac40138b4a029400940239bae04346ea401d87620412004c1210239001625080ce8007001400e85370a76000c0038008803b008c002853b0a7214d429b80251bfa38ec6b080351fd21b243678e510d4a00746788433086e045470c8e37040a07cc6e38fd71b1900760158dc7003a045470c81f31b1a157431f401d886238dc05a8d8d03e6325400e8d5e805708140f681151b1a10c405a8e36804b008c01080d70016061a011c005000614ec29c85350a6e14846f08d491baa377401a80231b3608140f68c651ae2276c6eb84330862335c0638dde8047352404a86c90efe008c0f98c6513b6375c21880671bbd008e6b8808d1bbe10c421b802a80133adc0204005800a01cc001853b0a6e001c06b800d074a1d3c751800905ca03bc079400981ae061c00180070e9e14d429b8e45014a042471186d301260094648400580e6000c006867f074a001c3a78ea309d60034001853b0a6e0124039800d0cfe061c00285350012126425080a508be024c011403186923fea015cdd71ae2352402d8cd68053179c03b40238a6a14dc70a86d313b63242009cc9b1c06276c70d4003800601bc04d40038066008c219801303e214ec29c85350006331466d8cc9046201fc2188cdc800700cc011801303e214ec29c85350006353c6bb802900620544491802a80630fb42ba80371bde1cb47ab878b0296347455785cc800700cc02780310046004c0f8853b0a72140c00180550052014c0a38133027a1b2472880590f4638d42328df11aea156c31f40599a12346c31f849f0ab6118c68f40559a9a3d5c68180d7027a1a2c19c8178800700cc0278023002607c429d853902a2014c69784311aa2155c001892280a700a405d81468067008c219801303e2081c29d85390a6a30f46258c6d182a08c402c828b086231ba018c2070a7231d40188023002607c429d85391afa354c118807f060900c629c85351bf900ae2188df68047004c103853b0a7214d4283802b0066008c6a58de918ce00a402981470d9e1a9404780230a7200ac1038c670a0e14d429d8013006637a46a58029028e1b3c3528053040e319c03e81510942) (ReplayFast.packedGroup 4 0x4250803e802b004c00a4017800a0e1c00380d707fe0932007c0790009002e0029043000604cc0ad89cf0292007a002c0d7030e003c06b80050d02002c06280408017002c01e4005801e032400383ab0b8216a413d8279069a035c282800f000604cc000814b001a3c640f78b3d0009003e04b80010296001c06b81870a0a003c59e8dc0801f052c14180628017001c06b83ad0016003407f400b80160eb4007400b829600d406b83ad0d0e001c070400382f2000c000814b000e035c00b800b030e14140068dc71c6e172471740178016035c28281870006001c01d80030002052c05681410b82007a001c179000e035c53580d7000605e40058505030e169405281168007000c0bc40158006273a009c333008d000e00380d7002a29ac00a800300260d347434013802a000c1d180070672005c095400380ca0054000814b000e035c031800301260ce47a882130d02069c1d283bb06d2004c2b9802e8027002c06b80fb01fa046c06a82a500520c5c0d4400381ae004c03180650016006400180fa803300540038001065e024c10981a700ca052c2b9816a802f001c06485c11f91005600a800b003e00342d4800d0045005600580150026006a00ac32b0026003400080070126084401982128007055c08d80d50f561d0416780f08003)) (q (ReplayFast.packedGroup 3 0x28402280f68003000400580030266035c07940018002116c000800b000604cc06b800d03f61694052849b02e638aa000c00b000604cc06b80010676010a000c0030266002c02b800b000604cc1d2800f09ea00141c0817b015e3b4c5ce809901623aa408380a900c61ea40028003026600040038011099a01ac0dc80d30942029c5e34011886211da007c00b000a000c099800701ae03d4096800f015e1d3c769900f014a0362007c00300160074027816a8017002c0098005000604cc0da8017015e273a005c00f001600141c38001000e035c00a80af036a0ca40fc80b308da16340818011011206e474f80030266) (ReplayFast.packedGroup 1 0x10006002c00440038002002c001814b02d60014055803d0136018c0168030800b00140018133139e0e3405781890d6a12fc0bd8001003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25572 : (runProg 6 (evenMask 217) (s25572,get4 s25572 0) p25572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h60 h64 h72 h79 h80 h84 h103 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4199 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1032 84),(R Z5523 u102 102),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1826,Z6696,Z1826,Z1826⟩,⟨(R u60 Z3005 60),(R Z7765 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z165 u20 20),Z4492,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1203,Z5988,Z1203,Z1203⟩,⟨(R u60 Z2248 60),Z6854,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨⟨Z499,(R (R Z5061 u15 15) u79 79),Z499,Z499⟩,⟨Z1401,Z6218,Z1401,Z1401⟩,⟨(R u49 Z2505 49),(R Z7291 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3575⟩,⟨⟨Z671,(R (R Z5256 u15 15) u79 79),Z671,Z671⟩,⟨(R u93 Z1528 93),Z6496,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2682 49),Z7600,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4226 u15 15) u79 79) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),(R Z5598 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1946 u40 40),Z6750,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u60 Z3055 60),(R Z7822 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4608 u102 102) u120 120),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z6034,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),Z6971,(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124)⟩,Z3352⟩,⟨⟨Z547,(R Z5143 u112 112),Z547,Z547⟩,⟨(R u60 Z1426 60),Z6288,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2522,Z7363,Z2522,Z2522⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5276 u15 15) u79 79) u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),Z6542,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2782 u120 120),Z7647,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4252 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1134,(R Z5701 u112 112),Z1134,Z1134⟩,⟨(R u109 Z2122 109),Z6799,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7852 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4924 u15 15) u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1323,Z6094,Z1323,Z1323⟩,⟨(R u109 Z2317 109),Z7059,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3455⟩,⟨⟨Z573,(R (R (R Z5217 u15 15) u79 79) u112 112),Z573,Z573⟩,⟨(R u29 Z1473 29),Z6414,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2555 113),Z7510,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3710⟩,⟨⟨Z927,(R (R (R (R Z5303 u15 15) u79 79) u112 112) u120 120),Z927,Z927⟩,⟨(R Z1656 u80 80),Z6584,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u103 Z2833 103),Z7673,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z4050⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4384 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1161,(R (R Z5845 u106 106) u112 112),Z1161,Z1161⟩,⟨Z2220,Z6827,Z2220,Z2220⟩,Z3209⟩,⟨⟨(R u65 Z434 65),(R Z4997 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,Z6160,Z1355,Z1355⟩,⟨(R u45 Z2336 45),(R Z7136 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3528⟩,⟨⟨Z601,(R (R Z5236 u15 15) u79 79),Z601,Z601⟩,⟨(R u93 Z1496 93),Z6458,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2603 113),(R Z7560 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3763⟩,⟨⟨Z988,(R Z5445 u102 102),Z988,Z988⟩,⟨Z1736,Z6658,Z1736,Z1736⟩,⟨(R u60 Z2949 60),(R Z7731 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4206 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1036 84),(R Z5532 u100 100),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1833,(R Z6712 u64 64),Z1833,Z1833⟩,⟨Z3037,Z7778,Z3037,Z3037⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),(R Z4518 u102 102),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5996,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2253,Z6865,Z2253,Z2253⟩,(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨⟨(R Z508 u106 106),(R (R (R Z5066 u15 15) u79 79) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1409,Z6246,Z1409,Z1409⟩,⟨(R u113 Z2509 113),Z7322,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3596⟩,⟨⟨(R Z718 u80 80),(R (R (R Z5261 u15 15) u79 79) u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1532 93),Z6510,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2720 113),Z7624,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4232 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R Z5645 u112 112),Z1095,Z1095⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6757,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u60 Z3062 60),Z7827,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z281,(R Z4666 u106 106),Z281,Z281⟩,⟨(R u93 Z1281 93),Z6054,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2302 45),Z6987,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3372⟩,⟨⟨(R Z559 u79 79),(R Z5176 u106 106),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u84 Z1441 84),Z6358,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u49 Z2526 49),(R Z7382 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3649⟩,⟨⟨Z901,(R (R (R (R Z5281 u15 15) u79 79) u102 102) u120 120),Z901,Z901⟩,⟨(R u93 Z1592 93),Z6550,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z7651 u64 64),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4322,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1142,(R (R Z5733 u106 106) u112 112),Z1142,Z1142⟩,⟨Z2157,Z6806,Z2157,Z2157⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R (R Z4928 u15 15) u79 79) u102 102),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1330,Z6118,Z1330,Z1330⟩,⟨(R u109 Z2323 109),Z7097,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3488⟩,⟨⟨(R u16 Z578 16),(R (R Z5222 u15 15) u79 79),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1484 93),Z6428,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2574,(R Z7521 u64 64),Z2574,Z2574⟩,Z3719⟩,⟨⟨Z954,(R (R (R Z5309 u15 15) u79 79) u120 120),Z954,Z954⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6592,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2847,Z7683,Z2847,Z2847⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4426,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1170,(R Z5868 u112 112),Z1170,Z1170⟩,⟨Z2229,Z6841,Z2229,Z2229⟩,(R Z3234 u64 64)⟩,⟨⟨Z462,(R (R Z5016 u100 100) u112 112),Z462,Z462⟩,⟨Z1359,Z6182,Z1359,Z1359⟩,⟨(R u109 Z2365 109),(R Z7144 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3536⟩,⟨⟨(R Z612 u80 80),(R (R Z5241 u15 15) u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,Z6470,Z1500,Z1500⟩,⟨(R u113 Z2613 113),Z7569,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3773⟩,⟨⟨(R u84 Z1019 84),(R (R Z5468 u100 100) u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6666,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u60 Z2961 60),Z7736,(R u60 Z2961 60),(R u60 Z2961 60)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4212 u15 15) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1040 84),(R (R Z5555 u102 102) u120 120),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1844 u40 40),Z6734,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z3044,Z7783,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z181 84),(R Z4568 u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1229,Z6010,Z1229,Z1229⟩,⟨(R u60 Z2258 60),Z6875,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3325⟩,⟨⟨Z512,(R (R Z5071 u15 15) u79 79),Z512,Z512⟩,⟨Z1413,Z6258,Z1413,Z1413⟩,⟨(R u113 Z2513 113),Z7334,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3616⟩,⟨⟨(R u16 Z789 16),(R (R Z5266 u15 15) u79 79),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1536 93),Z6518,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2746,Z7636,Z2746,Z2746⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4238 u15 15) u79 79) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R Z5658 u112 112),Z1108,Z1108⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6769,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7841 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z290,(R Z4702 u112 112),Z290,Z290⟩,⟨(R u93 Z1299 93),Z6066,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2306 45),Z7004,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3385⟩,⟨⟨(R Z564 u79 79),(R (R Z5208 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u84 Z1447 84),Z6378,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u49 Z2531 49),Z7492,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3671⟩,⟨⟨(R Z907 u20 20),(R (R (R (R Z5293 u15 15) u79 79) u106 106) u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u16 Z1623 16),Z6560,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2796,Z7657,Z2796,Z2796⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4336 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1146,(R Z5746 u112 112),Z1146,Z1146⟩,⟨Z2162,Z6815,Z2162,Z2162⟩,(R Z3181 u64 64)⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R (R Z4933 u15 15) u79 79) u120 120),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1341,Z6134,Z1341,Z1341⟩,⟨(R u109 Z2328 109),Z7108,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3496⟩,⟨⟨(R u16 Z583 16),(R (R (R Z5226 u15 15) u79 79) u102 102),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1488 93),Z6440,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2578 49),Z7527,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3739⟩,⟨⟨(R Z960 u20 20),(R Z5422 u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6632,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7687 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,(R Z4082 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4454 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1192,Z5962,Z1192,Z1192⟩,⟨Z2238,Z6845,Z2238,Z2238⟩,Z3245⟩,⟨⟨Z475,(R (R Z5038 u106 106) u120 120),Z475,Z475⟩,⟨Z1370,Z6194,Z1370,Z1370⟩,⟨(R u45 Z2394 45),(R Z7166 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3547⟩,⟨⟨(R Z617 u80 80),(R (R Z5246 u15 15) u79 79),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1504 29),Z6482,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2617 113),(R Z7587 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3799⟩,⟨⟨(R u84 Z1024 84),(R (R Z5489 u106 106) u112 112),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1788 u39 39),Z6677,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2990,Z7752,Z2990,Z2990⟩,(R Z4170 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4216 u15 15) u79 79) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1056 29),(R Z5579 u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6741,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z3049 u124 124),(R Z7790 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z244,(R Z4588 u100 100),Z244,Z244⟩,⟨(R u72 Z1235 72),Z6020,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),Z6879,(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124)⟩,Z3335⟩,⟨⟨Z536,(R Z5110 u112 112),Z536,Z536⟩,⟨Z1419,Z6274,Z1419,Z1419⟩,⟨(R u113 Z2517 113),Z7346,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3620⟩,⟨⟨(R u16 (R (R Z799 u8 8) u15 15) 16),(R (R (R Z5271 u15 15) u79 79) u100 100),(R u16 (R (R Z799 u8 8) u15 15) 16),(R u16 (R (R Z799 u8 8) u15 15) 16)⟩,⟨(R u29 Z1557 29),Z6528,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2754,Z7641,Z2754,Z2754⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4247 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1119,(R Z5693 u112 112),Z1119,Z1119⟩,⟨(R u103 Z2022 103),Z6793,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7846,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),(R Z4911 u100 100),(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨Z1315,Z6080,Z1315,Z1315⟩,⟨(R u109 Z2313 109),(R Z7035 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3427⟩,⟨⟨Z568,(R (R (R Z5212 u15 15) u79 79) u100 100),Z568,Z568⟩,⟨(R u84 Z1456 84),Z6402,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u113 Z2551 113),Z7505,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3677⟩,⟨⟨(R u84 Z922 84),(R (R (R Z5298 u15 15) u79 79) u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1645,Z6576,Z1645,Z1645⟩,⟨(R u103 Z2829 103),Z7669,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4362,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1154,(R (R Z5782 u100 100) u112 112),Z1154,Z1154⟩,⟨Z2199,Z6822,Z2199,Z2199⟩,Z3198⟩,⟨⟨(R u104 (R u72 Z395 72) 104),(R Z4962 u120 120),(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1349,Z6148,Z1349,Z1349⟩,⟨(R u45 Z2332 45),Z7130,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3503⟩,⟨⟨Z594,(R (R (R Z5231 u15 15) u79 79) u120 120),Z594,Z594⟩,⟨(R u93 Z1492 93),Z6451,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2589 49),Z7535,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3759⟩,⟨⟨(R u84 Z970 84),(R Z5433 u100 100),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1723,Z6648,Z1723,Z1723⟩,⟨(R u113 Z2921 113),(R Z7722 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4121 u15 15) u79 79)⟩⟩,⟨⟨⟨Z141,Z4470,Z141,Z141⟩,⟨Z1198,Z5978,Z1198,Z1198⟩,⟨Z2242,Z6850,Z2242,Z2242⟩,Z3260⟩,⟨⟨Z488,(R Z5052 u120 120),Z488,Z488⟩,⟨Z1383,Z6206,Z1383,Z1383⟩,⟨(R u16 Z2442 16),(R Z7237 u64 64),(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3566⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z5251 u15 15) u79 79) u106 106),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1508 29),Z6488,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 Z2639 60),Z7593,(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3806⟩,⟨⟨(R u84 Z1028 84),(R Z5501 u112 112),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1815 u100 100),(R Z6685 u64 64),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7760,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩,(R (R Z4194 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4200 u15 15) u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1033 84),Z5526,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1827,(R Z6700 u64 64),Z1827,Z1827⟩,⟨(R u60 Z3006 60),(R Z7767 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R Z4494 u112 112),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1205,Z5990,Z1205,Z1205⟩,⟨Z2249,(R Z6855 u64 64),Z2249,Z2249⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z502,(R (R Z5062 u15 15) u79 79),Z502,Z502⟩,⟨Z1406,(R Z6232 u64 64),Z1406,Z1406⟩,⟨(R u113 Z2506 113),Z7310,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3589⟩,⟨⟨(R u16 Z682 16),(R (R Z5257 u15 15) u79 79),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1529 93),Z6498,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2705,Z7601,Z2705,Z2705⟩,Z3823⟩⟩,⟨⟨⟨Z35,(R (R (R Z4227 u15 15) u79 79) u106 106),Z35,Z35⟩,⟨(R u93 Z1082 93),(R Z5603 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1947 u40 40),Z6751,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u60 Z3056 60),Z7824,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4614 u102 102),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1254,Z6038,Z1254,Z1254⟩,⟨(R u45 Z2297 45),Z6973,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3353⟩,⟨⟨Z548,(R (R Z5150 u100 100) u106 106),Z548,Z548⟩,⟨(R u60 Z1429 60),(R Z6292 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u49 Z2523 49),Z7378,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z5278 u15 15) u79 79) u102 102) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),Z6544,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2783 u102 102) u120 120),Z7648,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4314,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1137,(R (R Z5712 u100 100) u112 112),Z1137,Z1137⟩,⟨Z2150,Z6802,Z2150,Z2150⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4925 u15 15) u79 79),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1327,(R Z6100 u64 64),Z1327,Z1327⟩,⟨(R u109 Z2318 109),Z7064,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3456⟩,⟨⟨Z574,(R (R (R Z5218 u15 15) u79 79) u120 120),Z574,Z574⟩,⟨(R u29 Z1474 29),Z6416,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2556 113),(R Z7511 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3713⟩,⟨⟨Z934,(R (R (R Z5305 u15 15) u79 79) u112 112),Z934,Z934⟩,⟨(R Z1657 u80 80),Z6586,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2835 u120 120),Z7679,(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R Z4054 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4388 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1165,(R (R Z5846 u106 106) u112 112),Z1165,Z1165⟩,⟨Z2223,(R Z6828 u64 64),Z2223,Z2223⟩,Z3211⟩,⟨⟨(R u65 Z440 65),(R Z4998 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R Z6168 u64 64),Z1356,Z1356⟩,⟨(R u45 Z2337 45),Z7138,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3530⟩,⟨⟨Z606,(R (R (R Z5237 u15 15) u79 79) u100 100),Z606,Z606⟩,⟨(R u93 Z1497 93),Z6460,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2604 113),(R Z7565 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3764⟩,⟨⟨(R u84 Z1016 84),(R Z5449 u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1737,Z6660,Z1737,Z1737⟩,⟨(R u60 Z2950 60),(R Z7732 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4207 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1037 84),(R Z5537 u112 112),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1834,Z6719,Z1834,Z1834⟩,⟨Z3038,Z7780,Z3038,Z3038⟩⟩,⟨⟨(R u84 Z175 84),(R Z4526 u106 106),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1224 u8 8) u20 20),Z6004,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u60 Z2254 60),Z6869,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨⟨(R Z509 u106 106),(R (R Z5067 u15 15) u79 79),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1410,Z6248,Z1410,Z1410⟩,⟨(R u113 Z2510 113),Z7323,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3613⟩,⟨⟨(R Z720 u80 80),(R (R Z5262 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1533 93),Z6512,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2731,Z7625,Z2731,Z2731⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4234 u15 15) u79 79) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1096,(R Z5646 u112 112),Z1096,Z1096⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6759,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u60 Z3066 60),(R Z7831 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4668 u106 106),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1286 93),Z6058,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2303 45),Z6992,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3375⟩,⟨⟨(R Z560 u79 79),(R (R Z5183 u112 112) u120 120),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1442,Z6362,Z1442,Z1442⟩,⟨(R u49 Z2528 49),Z7390,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3651⟩,⟨⟨(R Z904 u20 20),(R (R (R Z5283 u15 15) u79 79) u102 102),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1594 93),Z6554,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2787,Z7653,Z2787,Z2787⟩,Z3876⟩⟩,⟨⟨⟨Z87,Z4326,Z87,Z87⟩,⟨Z1143,(R Z5738 u112 112),Z1143,Z1143⟩,⟨Z2158,Z6808,Z2158,Z2158⟩,Z3158⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4930 u15 15) u79 79) u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1332,Z6122,Z1332,Z1332⟩,⟨(R u109 Z2324 109),Z7098,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3489⟩,⟨⟨Z579,(R (R Z5223 u15 15) u79 79),Z579,Z579⟩,⟨(R u93 Z1485 93),Z6430,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2575,Z7522,Z2575,Z2575⟩,Z3722⟩,⟨⟨(R Z957 u20 20),(R (R Z5312 u15 15) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6596,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2853,(R Z7684 u64 64),Z2853,Z2853⟩,Z4066⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4442 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1172,Z5939,Z1172,Z1172⟩,⟨Z2235,Z6842,Z2235,Z2235⟩,(R Z3235 u64 64)⟩,⟨⟨Z465,(R (R Z5022 u102 102) u106 106),Z465,Z465⟩,⟨Z1360,Z6186,Z1360,Z1360⟩,⟨(R (R (R Z2381 u102 102) u106 106) u112 112),Z7152,(R (R (R Z2381 u102 102) u106 106) u112 112),(R (R (R Z2381 u102 102) u106 106) u112 112)⟩,Z3540⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5242 u15 15) u79 79) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1501 29),Z6472,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2614 113),Z7571,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3774⟩,⟨⟨(R u84 Z1020 84),(R (R Z5474 u102 102) u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6668,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u60 Z2962 60),(R Z7740 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4213 u15 15) u79 79) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1041 84),(R Z5558 u102 102),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1871,Z6736,Z1871,Z1871⟩,⟨(R Z3046 u124 124),(R Z7786 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),(R (R Z4570 u100 100) u112 112),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨(R u72 Z1230 72),Z6014,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u60 Z2259 60),Z6876,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3328⟩,⟨⟨Z522,(R (R Z5072 u15 15) u79 79),Z522,Z522⟩,⟨Z1414,Z6260,Z1414,Z1414⟩,⟨(R u113 Z2514 113),Z7336,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3617⟩,⟨⟨(R u16 Z790 16),(R (R Z5267 u15 15) u79 79),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1553,Z6520,Z1553,Z1553⟩,⟨Z2748,Z7638,Z2748,Z2748⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4239 u15 15) u79 79) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,(R Z5666 u100 100),Z1111,Z1111⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6770,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7842 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4714 u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1304,Z6068,Z1304,Z1304⟩,⟨(R u45 Z2308 45),Z7016,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3388⟩,⟨⟨Z565,(R (R Z5209 u15 15) u79 79),Z565,Z565⟩,⟨(R u84 Z1450 84),Z6382,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u49 Z2532 49),Z7501,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3672⟩,⟨⟨Z908,(R (R (R (R Z5294 u15 15) u79 79) u106 106) u120 120),Z908,Z908⟩,⟨(R Z1628 u64 64),Z6564,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2810 u39 39),Z7658,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4342 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1147,Z5752,Z1147,Z1147⟩,⟨Z2189,Z6818,Z2189,Z2189⟩,(R Z3182 u64 64)⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z4935 u15 15) u79 79),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1344,Z6136,Z1344,Z1344⟩,⟨Z2329,Z7111,Z2329,Z2329⟩,Z3498⟩,⟨⟨(R u16 Z584 16),(R (R (R Z5228 u15 15) u79 79) u106 106),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1489 93),Z6444,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2579 49),(R Z7530 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3741⟩,⟨⟨(R u84 Z967 84),(R Z5424 u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6634,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2865 u40 40) u64 64),Z7691,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,(R Z4084 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4462,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1195,Z5966,Z1195,Z1195⟩,⟨Z2239,Z6846,Z2239,Z2239⟩,Z3246⟩,⟨⟨Z478,(R Z5041 u106 106),Z478,Z478⟩,⟨Z1375,Z6196,Z1375,Z1375⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7169 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3550⟩,⟨⟨Z618,(R (R Z5247 u15 15) u79 79),Z618,Z618⟩,⟨(R u29 Z1505 29),Z6484,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2626,Z7588,Z2626,Z2626⟩,Z3800⟩,⟨⟨(R u84 Z1025 84),(R Z5492 u106 106),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1789,Z6678,Z1789,Z1789⟩,⟨(R (R Z2993 u106 106) u124 124),Z7755,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩,(R Z4174 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4218 u15 15) u79 79) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1057 29),(R Z5580 u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1930,Z6745,Z1930,Z1930⟩,⟨(R Z3050 u124 124),(R Z7795 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z247,(R (R Z4602 u102 102) u112 112),Z247,Z247⟩,⟨(R u84 Z1238 84),Z6024,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z6882 u64 64),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3337⟩,⟨⟨Z541,(R Z5111 u120 120),Z541,Z541⟩,⟨(R u60 Z1420 60),Z6278,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2518 113),Z7355,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z5272 u15 15) u79 79) u100 100) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R Z6532 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2757,(R Z7642 u64 64),Z2757,Z2757⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4248 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,(R Z5694 u120 120),Z1121,Z1121⟩,⟨(R u103 Z2029 103),Z6794,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7847 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4916 u112 112),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1316,Z6082,Z1316,Z1316⟩,⟨(R u109 Z2314 109),Z7055,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3451⟩,⟨⟨Z569,(R (R (R Z5213 u15 15) u79 79) u102 102),Z569,Z569⟩,⟨(R Z1462 u124 124),Z6408,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2552 113),Z7506,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3679⟩,⟨⟨(R u84 Z923 84),(R (R (R Z5299 u15 15) u79 79) u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1653 u80 80),Z6578,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u103 Z2830 103),Z7670,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4364,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1155,(R (R Z5800 u102 102) u106 106),Z1155,Z1155⟩,⟨Z2209,Z6824,Z2209,Z2209⟩,Z3206⟩,⟨⟨(R u104 (R u72 Z398 72) 104),(R Z4986 u112 112),(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1350,Z6150,Z1350,Z1350⟩,⟨(R u45 Z2333 45),Z7132,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3505⟩,⟨⟨Z595,(R (R Z5233 u15 15) u79 79),Z595,Z595⟩,⟨(R u93 Z1493 93),Z6452,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2590 49),Z7536,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3760⟩,⟨⟨(R u84 Z971 84),(R Z5434 u102 102),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1725,(R Z6650 u64 64),Z1725,Z1725⟩,⟨(R u113 Z2933 113),Z7725,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4122 u15 15) u79 79)⟩⟩,⟨⟨⟨Z150,(R Z4474 u100 100),Z150,Z150⟩,⟨Z1199,Z5980,Z1199,Z1199⟩,⟨Z2243,Z6851,Z2243,Z2243⟩,Z3261⟩,⟨⟨Z491,(R (R Z5058 u15 15) u79 79),Z491,Z491⟩,⟨Z1394,Z6210,Z1394,Z1394⟩,⟨(R (R Z2456 u40 40) u64 64),Z7260,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3569⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5252 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),(R Z6490 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 Z2645 60),Z7595,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3811⟩,⟨⟨(R u84 Z1029 84),(R Z5502 u112 112),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1820,(R Z6687 u64 64),Z1820,Z1820⟩,⟨(R (R Z2998 u106 106) u124 124),Z7761,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩,(R (R Z4195 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4202 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1034 84),(R Z5527 u112 112),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1828,Z6704,Z1828,Z1828⟩,⟨(R u60 Z3009 60),Z7776,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4512,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1210,Z5992,Z1210,Z1210⟩,⟨(R u60 Z2250 60),Z6863,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R (R Z3313 u112 112) u124 124)⟩,⟨⟨Z506,(R (R (R Z5063 u15 15) u79 79) u100 100),Z506,Z506⟩,⟨Z1407,Z6238,Z1407,Z1407⟩,⟨(R u113 Z2507 113),Z7313,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3591⟩,⟨⟨(R u16 Z684 16),(R (R (R Z5258 u15 15) u79 79) u100 100),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1530 93),Z6500,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2708 113),Z7614,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4228 u15 15) u79 79) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),(R (R Z5612 u100 100) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1948 u40 40),Z6754,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u60 Z3060 60),Z7825,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4655 u106 106) u112 112),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1255 29),Z6046,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2299 45),Z6979,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3357⟩,⟨⟨Z554,(R (R Z5158 u102 102) u106 106),Z554,Z554⟩,⟨(R u60 Z1432 60),Z6350,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u49 Z2524 49),Z7379,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5279 u15 15) u79 79) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),Z6546,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2784 u102 102) u120 120),Z7649,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4316,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1139,(R Z5716 u100 100),Z1139,Z1139⟩,⟨Z2151,Z6803,Z2151,Z2151⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u72 Z332 72),(R (R Z4926 u15 15) u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1328,Z6106,Z1328,Z1328⟩,⟨(R u109 Z2320 109),Z7085,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3458⟩,⟨⟨(R u16 Z576 16),(R (R Z5220 u15 15) u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1477 29),Z6424,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2557 113),Z7517,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3715⟩,⟨⟨Z936,(R (R (R Z5306 u15 15) u79 79) u112 112),Z936,Z936⟩,⟨(R Z1658 u80 80),Z6588,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2841,Z7680,Z2841,Z2841⟩,(R (R Z4055 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4394 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R (R Z5864 u112 112) u120 120),Z1167,Z1167⟩,⟨Z2224,(R Z6838 u64 64),Z2224,Z2224⟩,(R Z3232 u64 64)⟩,⟨⟨Z455,(R Z5002 u100 100),Z455,Z455⟩,⟨Z1357,Z6170,Z1357,Z1357⟩,⟨(R u45 Z2338 45),Z7140,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3531⟩,⟨⟨Z607,(R (R (R Z5238 u15 15) u79 79) u102 102),Z607,Z607⟩,⟨(R u93 Z1498 93),Z6466,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2605 113),Z7567,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3765⟩,⟨⟨(R u84 Z1017 84),(R Z5459 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z6662,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u60 Z2958 60),Z7734,(R u60 Z2958 60),(R u60 Z2958 60)⟩,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4210 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1038 84),(R (R Z5546 u100 100) u112 112),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1838,Z6731,Z1838,Z1838⟩,⟨Z3042,(R Z7781 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u72 Z178 72),Z4546,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R (R Z1227 u8 8) u20 20),Z6006,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2255,Z6870,Z2255,Z2255⟩,Z3317⟩,⟨⟨(R Z510 u106 106),(R (R (R Z5068 u15 15) u79 79) u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1411,Z6252,Z1411,Z1411⟩,⟨(R u113 Z2511 113),Z7328,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3614⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5263 u15 15) u79 79) u112 112),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),Z6514,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2734,(R Z7626 u64 64),Z2734,Z2734⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4235 u15 15) u79 79) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,Z5652,Z1101,Z1101⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6760,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u60 Z3067 60),Z7835,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4670 u106 106),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1292 93),Z6060,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2304 45),Z6994,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3378⟩,⟨⟨(R Z561 u79 79),(R Z5186 u112 112),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u84 Z1444 84),Z6366,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u49 Z2529 49),(R Z7391 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3654⟩,⟨⟨(R Z905 u20 20),(R (R (R Z5284 u15 15) u79 79) u102 102),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1606,Z6556,Z1606,Z1606⟩,⟨Z2791,Z7655,Z2791,Z2791⟩,Z3877⟩⟩,⟨⟨⟨Z88,(R Z4332 u100 100),Z88,Z88⟩,⟨Z1144,(R (R Z5743 u112 112) u120 120),Z1144,Z1144⟩,⟨Z2159,Z6809,Z2159,Z2159⟩,(R Z3179 u64 64)⟩,⟨⟨(R u72 Z380 72),(R (R Z4931 u15 15) u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1335,Z6130,Z1335,Z1335⟩,⟨(R u109 Z2325 109),Z7100,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3491⟩,⟨⟨Z580,(R (R Z5224 u15 15) u79 79),Z580,Z580⟩,⟨(R u93 Z1486 93),Z6434,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2576 49),Z7524,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3733⟩,⟨⟨(R Z958 u20 20),Z5418,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6600 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2861 u40 40) u64 64),Z7685,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4444 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1175,Z5954,Z1175,Z1175⟩,⟨Z2236,Z6843,Z2236,Z2236⟩,Z3237⟩,⟨⟨Z471,(R Z5036 u106 106),Z471,Z471⟩,⟨Z1368,Z6190,Z1368,Z1368⟩,⟨(R u45 Z2383 45),Z7154,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3545⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5243 u15 15) u79 79) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1502 29),Z6474,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2615 113),Z7576,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3793⟩,⟨⟨(R u84 Z1022 84),(R (R Z5476 u102 102) u112 112),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1765,(R Z6672 u64 64),Z1765,Z1765⟩,⟨Z2965,Z7748,Z2965,Z2965⟩,(R Z4156 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4214 u15 15) u79 79) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R (R Z5567 u106 106) u112 112),Z1042,Z1042⟩,⟨(R u45 Z1879 45),Z6738,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z3047 u124 124),Z7788,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4576 u100 100) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1232 84),Z6016,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u60 Z2261 60),(R Z6877 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3331⟩,⟨⟨(R Z533 u15 15),(R Z5093 u102 102),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1416,Z6270,Z1416,Z1416⟩,⟨(R u113 Z2515 113),Z7339,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3618⟩,⟨⟨(R u16 Z793 16),(R (R (R (R Z5268 u15 15) u79 79) u100 100) u102 102),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1554 29),Z6524,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2749,Z7639,Z2749,Z2749⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4240 u15 15) u79 79) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z5671 u100 100),Z1114,Z1114⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6772,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7844,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z300,(R (R Z4904 u15 15) u79 79),Z300,Z300⟩,⟨Z1307,Z6076,Z1307,Z1307⟩,⟨(R u45 Z2310 45),Z7029,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3413⟩,⟨⟨(R u16 Z566 16),(R (R Z5210 u15 15) u79 79),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1451,Z6386,Z1451,Z1451⟩,⟨(R u113 Z2549 113),Z7502,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3674⟩,⟨⟨(R u84 Z920 84),(R (R (R Z5296 u15 15) u79 79) u106 106),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1639,(R Z6568 u64 64),Z1639,Z1639⟩,⟨(R u103 Z2827 103),(R Z7659 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4354 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R (R (R Z5769 u100 100) u106 106) u112 112),Z1148,Z1148⟩,⟨Z2197,Z6819,Z2197,Z2197⟩,Z3183⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R (R Z4936 u15 15) u79 79),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1347,Z6142,Z1347,Z1347⟩,⟨(R u45 Z2330 45),(R Z7117 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3500⟩,⟨⟨Z585,(R (R Z5229 u15 15) u79 79),Z585,Z585⟩,⟨(R u93 Z1490 93),(R Z6448 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2587 49),Z7532,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3756⟩,⟨⟨(R u84 Z968 84),(R Z5426 u112 112),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6636,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7696 u64 64),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,(R Z4102 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4464,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1196,Z5968,Z1196,Z1196⟩,⟨Z2240,(R Z6847 u64 64),Z2240,Z2240⟩,Z3258⟩,⟨⟨Z485,(R Z5042 u112 112),Z485,Z485⟩,⟨Z1380,Z6198,Z1380,Z1380⟩,⟨(R u109 Z2420 109),Z7181,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3563⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5248 u15 15) u79 79) u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z6485,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2628,Z7590,Z2628,Z2628⟩,Z3801⟩,⟨⟨(R u84 Z1026 84),(R Z5494 u112 112),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1791 u39 39),Z6679,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2994 u124 124),(R Z7758 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4219 u15 15) u79 79) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),(R Z5588 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,Z6746,Z1943,Z1943⟩,⟨Z3051,(R Z7796 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z266,(R (R Z4603 u102 102) u112 112),Z266,Z266⟩,⟨(R u84 (R u72 Z1239 72) 84),(R Z6028 u64 64),(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),Z6950,(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,Z3339⟩,⟨⟨Z542,(R Z5122 u112 112),Z542,Z542⟩,⟨(R u60 Z1423 60),Z6280,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u113 Z2519 113),Z7357,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z5273 u15 15) u79 79) u100 100) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),Z6534,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2778,Z7643,Z2778,Z2778⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4250 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,Z5697,Z1128,Z1128⟩,⟨(R u45 Z2084 45),Z6796,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7850 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),(R (R Z4922 u15 15) u79 79),(R (R (R Z324 u8 8) u15 15) u39 39),(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨Z1321,Z6086,Z1321,Z1321⟩,⟨(R u109 Z2315 109),Z7056,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3452⟩,⟨⟨(R u16 Z570 16),(R (R (R Z5215 u15 15) u79 79) u106 106),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1469 29),Z6410,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2553 113),Z7507,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3707⟩,⟨⟨(R u84 Z924 84),(R (R Z5301 u15 15) u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1654,Z6580,Z1654,Z1654⟩,⟨Z2831,Z7671,Z2831,Z2831⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4370,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1158,(R (R (R Z5807 u102 102) u112 112) u120 120),Z1158,Z1158⟩,⟨Z2212,Z6825,Z2212,Z2212⟩,Z3207⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4991,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1353,Z6154,Z1353,Z1353⟩,⟨(R u45 Z2334 45),Z7133,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3506⟩,⟨⟨Z599,(R (R Z5234 u15 15) u79 79),Z599,Z599⟩,⟨(R u93 Z1494 93),Z6454,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2591 49),Z7537,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3761⟩,⟨⟨(R u84 Z972 84),(R Z5438 u112 112),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1734,(R Z6652 u64 64),Z1734,Z1734⟩,⟨(R u113 Z2934 113),(R Z7726 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4123 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4476 u100 100),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1200,Z5982,Z1200,Z1200⟩,⟨(R u60 Z2245 60),Z6852,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3263⟩,⟨⟨Z496,(R (R Z5059 u15 15) u79 79),Z496,Z496⟩,⟨Z1395,Z6212,Z1395,Z1395⟩,⟨(R u49 Z2491 49),Z7275,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3570⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5253 u15 15) u79 79) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),(R Z6492 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2651 u20 20),(R Z7596 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3816⟩,⟨⟨(R u84 Z1030 84),(R Z5514 u106 106),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1821,(R Z6688 u64 64),Z1821,Z1821⟩,⟨Z2999,(R Z7762 u64 64),Z2999,Z2999⟩,(R (R Z4196 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4203 u15 15) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1035 84),Z5531,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1832,(R Z6708 u64 64),Z1832,Z1832⟩,⟨Z3018,Z7777,Z3018,Z3018⟩⟩,⟨⟨(R u72 Z172 72),(R Z4516 u100 100),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1216,Z5994,Z1216,Z1216⟩,⟨(R u60 Z2252 60),Z6864,(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R Z507 u106 106),(R (R (R Z5064 u15 15) u79 79) u102 102),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1408,Z6244,Z1408,Z1408⟩,⟨(R u113 Z2508 113),Z7320,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3593⟩,⟨⟨Z696,(R (R (R Z5259 u15 15) u79 79) u102 102),Z696,Z696⟩,⟨(R u93 Z1531 93),Z6508,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2714 113),Z7620,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4231 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1091,(R (R Z5633 u106 106) u112 112),Z1091,Z1091⟩,⟨(R Z1950 u40 40),Z6755,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u60 Z3061 60),(R Z7826 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4656 u106 106) u112 112),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1267 29),Z6050,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2301 45),(R Z6981 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3359⟩,⟨⟨Z558,(R (R Z5173 u106 106) u112 112),Z558,Z558⟩,⟨Z1440,Z6354,Z1440,Z1440⟩,⟨(R u49 Z2525 49),Z7380,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3645⟩,⟨⟨Z883,(R (R (R (R Z5280 u15 15) u79 79) u102 102) u112 112),Z883,Z883⟩,⟨(R u93 Z1590 93),Z6548,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2785 u102 102),Z7650,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4318,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,(R (R Z5720 u102 102) u112 112),Z1140,Z1140⟩,⟨Z2156,(R Z6805 u64 64),Z2156,Z2156⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R (R Z4927 u15 15) u79 79) u100 100),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1329,Z6114,Z1329,Z1329⟩,⟨(R u109 Z2321 109),Z7086,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3469⟩,⟨⟨(R u16 Z577 16),(R (R Z5221 u15 15) u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1483 29),Z6426,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2558 113),Z7520,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3716⟩,⟨⟨Z953,(R (R (R Z5308 u15 15) u79 79) u120 120),Z953,Z953⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6590,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2844,(R Z7681 u64 64),Z2844,Z2844⟩,(R (R Z4056 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4408 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1169,(R (R Z5865 u112 112) u120 120),Z1169,Z1169⟩,⟨Z2225,Z6839,Z2225,Z2225⟩,(R Z3233 u64 64)⟩,⟨⟨Z459,(R Z5007 u112 112),Z459,Z459⟩,⟨Z1358,Z6178,Z1358,Z1358⟩,⟨(R u45 Z2339 45),Z7143,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3533⟩,⟨⟨Z611,(R (R (R Z5240 u15 15) u79 79) u106 106),Z611,Z611⟩,⟨(R u93 Z1499 93),Z6468,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2612 113),Z7568,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3767⟩,⟨⟨(R u84 Z1018 84),(R (R Z5466 u100 100) u106 106),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z6664,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u60 Z2959 60),Z7735,(R u60 Z2959 60),(R u60 Z2959 60)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4211 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1039 84),(R (R Z5554 u102 102) u112 112),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1839 u40 40),Z6732,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z3043,Z7782,Z3043,Z3043⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),(R (R Z4556 u100 100) u102 102),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u84 Z1228 84),Z6008,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u60 Z2256 60),(R Z6873 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3318⟩,⟨⟨(R Z511 u106 106),(R (R (R Z5069 u15 15) u79 79) u120 120),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1412,Z6254,Z1412,Z1412⟩,⟨(R u113 Z2512 113),Z7332,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3615⟩,⟨⟨Z722,(R (R (R Z5264 u15 15) u79 79) u120 120),Z722,Z722⟩,⟨(R u93 Z1535 93),Z6516,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2737,(R Z7629 u64 64),Z2737,Z2737⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4236 u15 15) u79 79) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,(R Z5653 u100 100),Z1107,Z1107⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6766,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u60 Z3072 60),(R Z7836 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4695 u112 112) u120 120),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1293 93),Z6062,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2305 45),Z7002,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3382⟩,⟨⟨(R Z563 u79 79),(R Z5188 u120 120),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1445,Z6368,Z1445,Z1445⟩,⟨(R u49 Z2530 49),Z7491,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3656⟩,⟨⟨(R Z906 u20 20),(R (R (R Z5292 u15 15) u79 79) u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u16 Z1614 16),Z6558,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2794,Z7656,Z2794,Z2794⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4334 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1145,(R Z5745 u112 112),Z1145,Z1145⟩,⟨Z2161,Z6811,Z2161,Z2161⟩,(R Z3180 u64 64)⟩,⟨⟨(R u72 Z382 72),(R (R (R Z4932 u15 15) u79 79) u112 112),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1337,Z6132,Z1337,Z1337⟩,⟨(R u109 Z2326 109),(R Z7106 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3495⟩,⟨⟨(R u16 Z582 16),(R (R (R Z5225 u15 15) u79 79) u100 100),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1487 93),Z6436,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2577 49),Z7526,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3735⟩,⟨⟨(R Z959 u20 20),Z5420,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6630,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2862 u64 64),(R Z7686 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4450 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1179,Z5958,Z1179,Z1179⟩,⟨Z2237,Z6844,Z2237,Z2237⟩,Z3242⟩,⟨⟨Z472,(R (R Z5037 u106 106) u112 112),Z472,Z472⟩,⟨Z1369,Z6192,Z1369,Z1369⟩,⟨(R u45 Z2385 45),Z7165,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3546⟩,⟨⟨(R Z616 u80 80),(R (R Z5245 u15 15) u79 79),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1503 29),Z6478,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2616 113),(R Z7577 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3794⟩,⟨⟨(R u84 Z1023 84),(R Z5479 u102 102),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1787 u39 39),Z6674,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2979,Z7749,Z2979,Z2979⟩,(R Z4162 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4215 u15 15) u79 79) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R (R Z5577 u112 112) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6739,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z3048 u124 124),Z7789,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4586 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 (R u72 Z1233 72) 84),Z6017,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u60 Z2262 60),Z6878,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3333⟩,⟨⟨(R Z534 u15 15),(R Z5097 u112 112),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u60 Z1417 60),Z6272,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u113 Z2516 113),Z7341,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3619⟩,⟨⟨(R u16 Z796 16),(R (R (R (R Z5270 u15 15) u79 79) u100 100) u106 106),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1555 29),Z6525,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2750,Z7640,Z2750,Z2750⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4246 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1117,(R (R Z5688 u106 106) u112 112),Z1117,Z1117⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6775,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7845 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4906,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1309,Z6078,Z1309,Z1309⟩,⟨(R u45 Z2312 45),(R Z7030 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3422⟩,⟨⟨Z567,(R (R Z5211 u15 15) u79 79),Z567,Z567⟩,⟨(R u84 Z1453 84),(R Z6400 u64 64),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u113 Z2550 113),Z7503,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3675⟩,⟨⟨(R u84 Z921 84),(R (R (R Z5297 u15 15) u79 79) u106 106),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1641,Z6574,Z1641,Z1641⟩,⟨Z2828,Z7667,Z2828,Z2828⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4356 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1149,(R (R Z5774 u100 100) u112 112),Z1149,Z1149⟩,⟨Z2198,Z6820,Z2198,Z2198⟩,Z3195⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R Z4956 u100 100),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1348,Z6146,Z1348,Z1348⟩,⟨(R u45 Z2331 45),(R Z7127 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3501⟩,⟨⟨Z593,(R (R (R Z5230 u15 15) u79 79) u112 112),Z593,Z593⟩,⟨(R u93 Z1491 93),Z6450,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2588 49),Z7534,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3758⟩,⟨⟨(R u84 Z969 84),(R Z5427 u120 120),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1712,Z6640,Z1712,Z1712⟩,⟨Z2916,(R Z7704 u64 64),Z2916,Z2916⟩,Z4114⟩⟩,⟨⟨⟨Z139,Z4466,Z139,Z139⟩,⟨Z1197,Z5974,Z1197,Z1197⟩,⟨Z2241,Z6849,Z2241,Z2241⟩,Z3259⟩,⟨⟨Z486,(R Z5049 u112 112),Z486,Z486⟩,⟨Z1382,Z6200,Z1382,Z1382⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7214 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3564⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z5249 u15 15) u79 79) u102 102),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1507 29),Z6486,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2633 60),Z7592,(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3803⟩,⟨⟨(R u84 Z1027 84),(R (R Z5499 u112 112) u120 120),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u103 Z1809 103),Z6682,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7759,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4220 u15 15) u79 79) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),(R Z5593 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1945 u40 40),Z6748,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u60 Z3054 60),Z7818,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z267,(R (R Z4606 u102 102) u120 120),Z267,Z267⟩,⟨(R u72 Z1241 72),Z6030,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z6956,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3351⟩,⟨⟨Z546,(R Z5133 u112 112),Z546,Z546⟩,⟨Z1425,Z6284,Z1425,Z1425⟩,⟨(R u113 Z2521 113),Z7360,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5275 u15 15) u79 79) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),Z6536,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2781 u102 102) u120 120),Z7645,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4251 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1133,(R Z5700 u112 112),Z1133,Z1133⟩,⟨(R u45 Z2089 45),Z6797,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7851 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R (R Z4923 u15 15) u79 79),(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨Z1322,Z6090,Z1322,Z1322⟩,⟨(R u109 Z2316 109),Z7058,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3454⟩,⟨⟨(R u16 Z572 16),(R (R Z5216 u15 15) u79 79),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1471 29),Z6412,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2554 113),Z7509,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3708⟩,⟨⟨Z926,(R (R Z5302 u15 15) u79 79),Z926,Z926⟩,⟨(R Z1655 u80 80),Z6582,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u103 Z2832 103),(R Z7672 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4378,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1160,(R (R Z5809 u102 102) u112 112),Z1160,Z1160⟩,⟨Z2217,Z6826,Z2217,Z2217⟩,Z3208⟩,⟨⟨(R u1 Z408 1),(R Z4992 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,Z6156,Z1354,Z1354⟩,⟨(R u45 Z2335 45),Z7134,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3527⟩,⟨⟨Z600,(R (R Z5235 u15 15) u79 79),Z600,Z600⟩,⟨(R u93 Z1495 93),Z6456,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2602 113),Z7559,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3762⟩,⟨⟨Z979,Z5443,Z979,Z979⟩,⟨Z1735,Z6654,Z1735,Z1735⟩,⟨Z2946,(R Z7729 u64 64),Z2946,Z2946⟩,(R (R Z4124 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4486 u106 106),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1201,Z5984,Z1201,Z1201⟩,⟨Z2246,Z6853,Z2246,Z2246⟩,Z3294⟩,⟨⟨Z497,(R (R Z5060 u15 15) u79 79),Z497,Z497⟩,⟨Z1396,Z6214,Z1396,Z1396⟩,⟨(R u49 Z2493 49),Z7285,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3572⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5254 u15 15) u79 79) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z6494,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7598,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,Z3818⟩,⟨⟨(R u84 Z1031 84),(R Z5516 u112 112),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1822,Z6692,Z1822,Z1822⟩,⟨(R u60 Z3003 60),Z7763,(R u60 Z3003 60),(R u60 Z3003 60)⟩,(R (R Z4198 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25572 ok25572)
