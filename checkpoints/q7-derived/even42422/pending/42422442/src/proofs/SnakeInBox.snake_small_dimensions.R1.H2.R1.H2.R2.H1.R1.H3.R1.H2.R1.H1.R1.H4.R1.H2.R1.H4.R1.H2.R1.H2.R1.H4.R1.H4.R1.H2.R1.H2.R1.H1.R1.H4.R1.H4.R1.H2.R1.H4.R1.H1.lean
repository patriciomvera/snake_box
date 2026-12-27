import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1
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
private def s38063 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522835) (lf 129755660517446) (lf 57349)) (node (lf 10330573011789929414664) (lf 810740302842593320) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107957911) (lf 864785697058684958) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348761) (lf 1130494776941264932) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 13745036271623) (lf 3350935) (lf 1153022668267388984) (lf 13745036271623)) (node (lf 88255274414891845003001860) (lf 123158187999267) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 499765) (lf 864786797509853228) (lf 499765) (lf 499765)) (node (lf 843877) (lf 138004547862632) (lf 843877) (lf 843877))) (node (node (lf 25840603750407) (lf 3342697) (lf 25840603750407) (lf 25840603750407)) (node (lf 11611234443) (lf 6715398548333900709904) (lf 11611234443) (lf 11611234443)) (node (lf 14027366537) (lf 963882483328925772) (lf 14027366537) (lf 14027366537)) (node (lf 9224444023324234301610) (lf 81373255860236) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283283) (lf 774702703288090648) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 918839887301017624) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1130534357884059662) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 114359142055956) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1204363) (lf 3473695) (lf 140751984918616) (lf 1204363)) (node (lf 7969822186296669536392) (lf 105564659351587) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772813337) (lf 864791194616905758) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368537) (lf 1130538757541249062) (lf 14564368537) (lf 14564368537))) (node (node (lf 11342651529) (lf 3490125) (lf 11342651529) (lf 11342651529)) (node (lf 56628003282983) (lf 5756068777307456864272) (lf 56628003282983) (lf 56628003282983)) (node (lf 516127) (lf 918839888643194924) (lf 516127) (lf 516127)) (node (lf 1990851) (lf 5534662808028219293704) (lf 1990851) (lf 1990851))) (node (node (lf 9346855575561) (lf 3219847) (lf 9346855575561) (lf 9346855575561)) (node (lf 11611234469) (lf 8264961079325340647440) (lf 11611234469) (lf 11611234469)) (node (lf 59928551710733) (lf 1130481580922486792) (lf 59928551710733) (lf 59928551710733)) (node (lf 909419) (lf 8707601870102859120652) (lf 909419) (lf 909419))) (node (node (lf 7822230220957885309060) (lf 711654507528044572) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 29140480991253) (lf 8264852999531353325596) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 1153059503249293332) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753999134936) (lf 135249997512726) (lf 140753999134936) (lf 140753999134936)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 7231871364596804927524) (lf 4630814725)) (node (lf 103914386137229) (lf 918829992434565166) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526453) (lf 864785697729773608) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 972885277557686299) (lf 2056395) (lf 2056395))) (node (node (lf 24740957921293) (lf 3408215) (lf 24740957921293) (lf 24740957921293)) (node (lf 8486285992611741450374) (lf 6641530507245635469328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 614467) (lf 7896026214343152943150) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 107761266884616) (lf 15906676901) (lf 15906676901))) (node (node (lf 14026940557) (lf 684626312694005776) (lf 14026940557) (lf 14026940557)) (node (lf 11142328850567594852366) (lf 7822122132363240767512) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707800064226900869260) (lf 1130537656016338952) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2105553) (lf 6789068429939049660430) (lf 2105553) (lf 2105553))) (node (node (lf 118207768879251) (lf 918823944650850332) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702322573461) (lf 864786796436111388) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406084) (lf 11007123492) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 210015311806526) (lf 135250937036836) (lf 210015311806526) (lf 210015311806526)))) (node (node (node (lf 1543626759) (lf 3522869) (lf 9445804912619148918820) (lf 1543626759)) (node (lf 999903581552459926) (lf 105565331415094) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564861) (lf 864791195287994408) (lf 1564861) (lf 1564861)) (node (lf 193520556769360) (lf 1130538759688732742) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 95118293049477) (lf 3440993) (lf 95118293049477) (lf 95118293049477)) (node (lf 10920940896786378424328) (lf 6346436645261274316816) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 125908377247941) (lf 1008911881727639604) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 6789149491433807593480) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004465171) (lf 107215269789712) (lf 29139004465171) (lf 29139004465171)) (node (lf 11745435793) (lf 6420241640352802766872) (lf 11745435793) (lf 11745435793)) (node (lf 1504262754050555918) (lf 137998105378828) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7852564533) (lf 140747018862606) (lf 7852564533) (lf 7852564533))) (node (node (lf 7896026205551489900690) (lf 105563719753758) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1499191) (lf 963875883843239964) (lf 1499191) (lf 1499191)) (node (lf 12617969311018801217558) (lf 16846094424) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3326211) (lf 118759604551736) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548871) (lf 3408153) (lf 118761215164496) (lf 548871)) (node (lf 84122774184073) (lf 918826688060915747) (lf 84122774184073) (lf 84122774184073)) (node (lf 100617327796375) (lf 8264916051025648255006) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549291054346977304) (lf 1130533259848810532) (lf 1549291054346977304) (lf 1549291054346977304))) (node (node (lf 9740061028098481635332) (lf 3227973) (lf 8781623064364780814404) (lf 9740061028098481635332)) (node (lf 125906229469349) (lf 954875282128011340) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559221) (lf 8264925065921484406828) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 140754333728872) (lf 1892581) (lf 1892581))) (node (node (lf 87420906365063) (lf 3482023) (lf 87420906365063) (lf 87420906365063)) (node (lf 8633859947400709554314) (lf 7895990169053459496976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 972891882010476680) (lf 1008923977160851542) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7315693645) (lf 101164465455116) (lf 7315693645) (lf 7315693645))) (node (node (lf 99516071190661) (lf 105563317100568) (lf 99516071190661) (lf 99516071190661)) (node (lf 7717969971) (lf 8265060162915189489688) (lf 7717969971) (lf 7717969971)) (node (lf 102158438002440724053245970) (lf 1130485979774369812) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 134150351650836) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597587) (lf 3195173) (lf 16509747304) (lf 1597587)) (node (lf 253979) (lf 918828892922937388) (lf 253979) (lf 253979)) (node (lf 1405154423310975000) (lf 8264961087021922041886) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1777817) (lf 1130517868027969592) (lf 1777817) (lf 1777817))) (node (node (lf 5033287691) (lf 3457359) (lf 5033287691) (lf 5033287691)) (node (lf 88859811120685952419553314) (lf 6420151563962208682000) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819292335) (lf 7896125292435443646508) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 6789041405042750504968) (lf 7315726437) (lf 7315726437))) (node (node (lf 1224988445433233416) (lf 3441021) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 15906218149) (lf 1008911879311720464) (lf 15906218149) (lf 15906218149)) (node (lf 59928551661581) (lf 10402988040) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927727) (lf 7674674273965792755724) (lf 7449927727) (lf 7449927727))) (node (node (lf 47830433718291) (lf 774704902311346204) (lf 47830433718291) (lf 47830433718291)) (node (lf 64325255864357) (lf 7895963154052764991516) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 1130504671606538262) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753864687800) (lf 7674674279463350894614) (lf 140753864687800) (lf 140753864687800)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 9445480653445977653284) (lf 13221568645)) (node (lf 990895282651873428) (lf 1008913530592428078) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953526425) (lf 8264916056523206393896) (lf 12953526425) (lf 12953526425)) (node (lf 15101305037) (lf 1130533261996294212) (lf 15101305037) (lf 15101305037))) (node (node (lf 42334217674757) (lf 3539287) (lf 42334217674757) (lf 42334217674757)) (node (lf 31338833174565) (lf 7822122127965194256400) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 963875885051199534) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 9127657480) (lf 1892455) (lf 1892455))) (node (node (lf 3422724115) (lf 711647910458277904) (lf 3422724115) (lf 3422724115)) (node (lf 16040452267) (lf 6641539518842936737816) (lf 16040452267) (lf 16040452267)) (node (lf 5436432455) (lf 1130484879725854732) (lf 5436432455) (lf 5436432455)) (node (lf 7986896979) (lf 90169483231246) (lf 7986896979) (lf 7986896979))) (node (node (lf 100615582834823) (lf 954870333855924252) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702591025317) (lf 8264925057125391384604) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 12348489755) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1056865) (lf 108862791794726) (lf 1056865) (lf 1056865)))) (node (node (node (lf 4765048839) (lf 3473719) (lf 8707800042780114944038) (lf 4765048839)) (node (lf 319523) (lf 1008906378532118582) (lf 319523) (lf 319523)) (node (lf 1564851) (lf 918839888374759464) (lf 1564851) (lf 1564851)) (node (lf 123710025179345) (lf 138002668781648) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 6346382602072256233604) (lf 3539297) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416524455) (lf 7527028265980833103888) (lf 12416524455) (lf 12416524455)) (node (lf 12027736550504384708614) (lf 8265096207105371308084) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1108016365720617126) (lf 8707610875103090622472) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 46731190542357) (lf 954842291477438480) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433745) (lf 7895981166252251250712) (lf 1433745) (lf 1433745)) (node (lf 5436448785) (lf 1130538755796418572) (lf 5436448785) (lf 5436448785)) (node (lf 16443662517) (lf 8707601871202370748430) (lf 16443662517) (lf 16443662517))) (node (node (lf 1253401) (lf 918823944785068062) (lf 1253401) (lf 1253401)) (node (lf 65424767508503) (lf 8265096193911231774748) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 16846258284) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 140749837434936) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 134154378182736) (lf 1138821)) (node (lf 119307280507017) (lf 963877533915988008) (lf 119307280507017) (lf 119307280507017)) (node (lf 7010591510958326464662) (lf 7527055295275178770462) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 1130511269750145062) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9731907719) (lf 3211591) (lf 972891875701358672) (lf 9731907719)) (node (lf 6641602578041397330052) (lf 1008918477656555596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12684992669) (lf 7822230229749414133804) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 1130538762373087342) (lf 1876131) (lf 1876131))) (node (node (lf 96217938911367) (lf 3277173) (lf 96217938911367) (lf 96217938911367)) (node (lf 59927477723173) (lf 7527082309176361648144) (lf 59927477723173) (lf 59927477723173)) (node (lf 118761216049288) (lf 137998641618964) (lf 118761216049288) (lf 118761216049288)) (node (lf 15906726093) (lf 118756651761676) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108525670533) (lf 918823944382414872) (lf 117108525670533) (lf 117108525670533)) (node (lf 16308936883) (lf 6346391615862070296604) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 1130512368053829652) (lf 16309215443) (lf 16309215443)) (node (lf 16577896633) (lf 7969930269934786052116) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 135255768875116) (lf 1409359877)) (node (lf 1302683) (lf 1008900880973979692) (lf 1302683) (lf 1302683)) (node (lf 12416639157) (lf 1008911880251244574) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 1130534360702631992) (lf 1810635) (lf 1810635))) (node (node (lf 11476787339) (lf 3277139) (lf 11476787339) (lf 11476787339)) (node (lf 100617059377319) (lf 7526956208386795044880) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575609) (lf 8265105209906579554348) (lf 12953575609) (lf 12953575609)) (node (lf 7852630117) (lf 82472499068936) (lf 7852630117) (lf 7852630117))) (node (node (lf 1225023080250851336) (lf 3359103) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 130303739076749) (lf 7896161305839299887120) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124496039062568972) (lf 1130504670667014152) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131407344877742) (lf 936825695286984716) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830433718279) (lf 810737553593761820) (lf 47830433718279) (lf 47830433718279)) (node (lf 93091568025198314593337380) (lf 6715389547731715719196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308434414017740820) (lf 1130517865746268182) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852630077) (lf 107763145932836) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 8781478931584518651940) (lf 11074183301)) (node (lf 1288046537603203086) (lf 107215270084660) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 499763) (lf 7527055300772736909352) (lf 499763) (lf 499763)) (node (lf 14832738461) (lf 1153059506470518852) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293049483) (lf 3359067) (lf 95118293049483) (lf 95118293049483)) (node (lf 57728185999399) (lf 6346391609265000529936) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734412128261) (lf 8265096203806836424750) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 135249057988616) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013707411) (lf 783715955024183312) (lf 12013707411) (lf 12013707411)) (node (lf 16040452239) (lf 7895918115857467949080) (lf 16040452239) (lf 16040452239)) (node (lf 5436399631) (lf 16845471756) (lf 5436399631) (lf 5436399631)) (node (lf 16443662547) (lf 108861181181966) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532435) (lf 756694358199435294) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702859460757) (lf 7896017197248293535772) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254355) (lf 16845930564) (lf 65426915254355) (lf 65426915254355)) (node (lf 17248821441) (lf 129753513033766) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355786375) (lf 3211577) (lf 1062940778773151782) (lf 13355786375)) (node (lf 1368227) (lf 112163273834572) (lf 1368227) (lf 1368227)) (node (lf 2056371) (lf 7822338313941447966760) (lf 2056371) (lf 2056371)) (node (lf 141302345474265) (lf 1130538760359821392) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 7527046286980976582788) (lf 3260771) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11342749833) (lf 6641602564839673528336) (lf 11342749833) (lf 11342749833)) (node (lf 1035945575395639430) (lf 963875885588070454) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621353597059760168) (lf 8781478916191355863048) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 29139004465157) (lf 1008885487811190800) (lf 29139004465157) (lf 29139004465157)) (node (lf 1581229) (lf 7822203197156533583896) (lf 1581229) (lf 1581229)) (node (lf 15101206733) (lf 16845488142) (lf 15101206733) (lf 15101206733)) (node (lf 1103514964915290292) (lf 9002758783581515202574) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759301641) (lf 963859941058854942) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424633159703) (lf 864783498035396638) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 16846323828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211529) (lf 13154189380) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 129756868477016) (lf 1138823)) (node (lf 119309428007049) (lf 1008913530189774888) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653869361651826838) (lf 864790095105261598) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 137999850209318) (lf 15101272277) (lf 15101272277))) (node (node (lf 10268778629) (lf 3375437) (lf 10268778629) (lf 10268778629)) (node (lf 8412526040113556504708) (lf 1008922871206674499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 7527091331768779194412) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1153059509691744372) (lf 1892515) (lf 1892515))) (node (node (lf 783713206245908618) (lf 3252619) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11068532857727317475340) (lf 864791193677381648) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980235) (lf 138002668584987) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 134149814779916) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822122132367603810436) (lf 963853888912908312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 864778000342958108) (lf 1482805) (lf 1482805)) (node (lf 64327403610195) (lf 1130533258775068692) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248985305) (lf 108861718052886) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 2483134469) (lf 3375401) (lf 135256305746036) (lf 2483134469)) (node (lf 10478020865789331144716) (lf 105564793585699) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 101717107875993) (lf 8265096195010743402526) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827019) (lf 891820483057057819) (lf 1827019) (lf 1827019))) (node (node (lf 15944059559947) (lf 3424597) (lf 15944059559947) (lf 15944059559947)) (node (lf 127005875364007) (lf 5829873768000938803216) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 7896017207143898185774) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 7305586267904576503816) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731956873) (lf 3473791) (lf 9731956873) (lf 9731956873)) (node (lf 61026049777679) (lf 6346382606463792283672) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 1130522262853320712) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958097) (lf 9445705820233207054348) (lf 1958097) (lf 1958097))) (node (node (lf 47832447049751) (lf 105563585536028) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740197) (lf 7895981168451274506268) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 1130534358420930582) (lf 119311307415701) (lf 119311307415701)) (node (lf 208914994790460) (lf 11006705700) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 1006706695) (lf 3375413) (lf 8707755005684329529380) (lf 1006706695)) (node (lf 105014031999119) (lf 1008905283517022260) (lf 105014031999119) (lf 105014031999119)) (node (lf 516123) (lf 7527082322370501181480) (lf 516123) (lf 516123)) (node (lf 14967038111) (lf 138001997692998) (lf 14967038111) (lf 14967038111))) (node (node (lf 112709673787525) (lf 3539291) (lf 112709673787525) (lf 112709673787525)) (node (lf 57727112224777) (lf 7526983229984559317008) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295867589) (lf 8264961099116549947444) (lf 14295867589) (lf 14295867589)) (node (lf 7986798631) (lf 7969732104954111623176) (lf 7986798631) (lf 7986798631))) (node (node (lf 1220629) (lf 819744752043212816) (lf 1220629) (lf 1220629)) (node (lf 11745468585) (lf 7527028270378879615000) (lf 11745468585) (lf 11745468585)) (node (lf 7449665551) (lf 1130512367516958732) (lf 7449665551) (lf 7449665551)) (node (lf 2007157) (lf 129751902421006) (lf 2007157) (lf 2007157))) (node (node (lf 118209782210711) (lf 783715955963707422) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424759956) (lf 7896026204447548293148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003847) (lf 13959913552) (lf 65426781003847) (lf 65426781003847)) (node (lf 3260675) (lf 140748629475366) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208417415) (lf 3440955) (lf 7969876246530466807864) (lf 11208417415)) (node (lf 29140078370853) (lf 116561320345684) (lf 29140078370853) (lf 29140078370853)) (node (lf 9224227824150015983770) (lf 8265096200508301541416) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1153045214564942040) (lf 1130534362850115672) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1140973575) (lf 3211625) (lf 1140973575) (lf 1140973575)) (node (lf 1400875) (lf 7822194185559232315408) (lf 1400875) (lf 1400875)) (node (lf 14564335815) (lf 8265060179407863906358) (lf 14564335815) (lf 14564335815)) (node (lf 7315742763) (lf 1062924286098735112) (lf 7315742763) (lf 7315742763))) (node (node (lf 99516071190675) (lf 734173610880778264) (lf 99516071190675) (lf 99516071190675)) (node (lf 1384593) (lf 8264952076524132401176) (lf 1384593) (lf 1384593)) (node (lf 14027432081) (lf 1130512367651176462) (lf 14027432081) (lf 14027432081)) (node (lf 7986798679) (lf 90169885884436) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945329673) (lf 1008913529518686238) (lf 48929945329673) (lf 48929945329673)) (node (lf 93696104703966975552176150) (lf 8264898036627138740254) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061472918) (lf 17180917787) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3408145) (lf 135253084520516) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 130855172161606) (lf 155653)) (node (lf 10330573028832560988180) (lf 819747502097350696) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015777091751) (lf 7527046288075924013086) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 828752495148040219) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 22541129293831) (lf 3547567) (lf 7969885260326791331908) (lf 22541129293831)) (node (lf 88255274414894044026257412) (lf 123158188548192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094009373) (lf 7527055302971760164908) (lf 4094009373) (lf 4094009373)) (node (lf 942183) (lf 138004682096744) (lf 942183) (lf 942183))) (node (node (lf 3154370575) (lf 3195245) (lf 3154370575) (lf 3154370575)) (node (lf 15772000427) (lf 864786795630805008) (lf 15772000427) (lf 15772000427)) (node (lf 14564237449) (lf 1008918479602712652) (lf 14564237449) (lf 14564237449)) (node (lf 1941613) (lf 6789077436038792790028) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657349) (lf 783709902542848024) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557187603) (lf 954868684320047128) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 1130537656418992142) (lf 5839167571) (lf 5839167571)) (node (lf 16577880247) (lf 118757188632596) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1335435) (lf 3490079) (lf 15838576744) (lf 1335435)) (node (lf 972878684850667656) (lf 105564660326444) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 31339772715033) (lf 7527091324072197799966) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843417) (lf 1153059504457252902) (lf 1843417) (lf 1843417))) (node (node (lf 6198790635083801870468) (lf 3539277) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 30239724199943) (lf 5829855753602429288464) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575607) (lf 954868685662224428) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 78074452492296) (lf 1990819) (lf 1990819))) (node (node (lf 44531361898509) (lf 3375485) (lf 44531361898509) (lf 44531361898509)) (node (lf 11611234445) (lf 918839886764146704) (lf 11611234445) (lf 11611234445)) (node (lf 59928820162629) (lf 1130484879457419272) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960495) (lf 6789149493632830849036) (lf 7449960495) (lf 7449960495))) (node (node (lf 1237015) (lf 878288799225069596) (lf 1237015) (lf 1237015)) (node (lf 64324987412517) (lf 6641584557038233780252) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 10403102742) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753999134904) (lf 140747555733526) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 9463472261) (lf 3375405) (lf 7969741127546529169444) (lf 9463472261)) (node (lf 121506572181645) (lf 954858784151855150) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416622761) (lf 7527046293573482151976) (lf 12416622761) (lf 12416622761)) (node (lf 1663131) (lf 972885282054144068) (lf 1663131) (lf 1663131))) (node (node (lf 42333143965709) (lf 3424599) (lf 42333143965709) (lf 42333143965709)) (node (lf 8486322021408760414342) (lf 6715317483540607893520) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 680003) (lf 8264961095818015064110) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 108860778528776) (lf 16443547845) (lf 16443547845))) (node (node (lf 14026940553) (lf 734172510832263184) (lf 14026940553) (lf 14026940553)) (node (lf 11142328850567594819598) (lf 7895909108658213191704) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854109071898132620) (lf 1130538755527983112) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140753462198480) (lf 82472901722126) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 87421443301511) (lf 918820090991370268) (lf 87421443301511) (lf 87421443301511)) (node (lf 103916265447589) (lf 7527055294175667142684) (lf 103916265447589) (lf 103916265447589)) (node (lf 8117540287063797563540) (lf 16845668388) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 210015311740990) (lf 140748495257636) (lf 210015311740990) (lf 210015311740990)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 828753597881057318) (lf 2617368583)) (node (lf 999903581552459918) (lf 107215270101046) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548467) (lf 7527091329569755938856) (lf 1548467) (lf 1548467)) (node (lf 193522637217880) (lf 1153059506604736582) (lf 193522637217880) (lf 193522637217880))) (node (node (lf 112710479093893) (lf 3473761) (lf 112710479093893) (lf 112710479093893)) (node (lf 11342766245) (lf 6641584550441164013584) (lf 11342766245) (lf 11342766245)) (node (lf 117111747289221) (lf 7822338320538517733428) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 7305658325498614562824) (lf 16577781959) (lf 16577781959))) (node (node (lf 46731190509587) (lf 918823943845543952) (lf 46731190509587) (lf 46731190509587)) (node (lf 1433769) (lf 864785696656031768) (lf 1433769) (lf 1433769)) (node (lf 1504262753647902734) (lf 1130533258238197772) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7852433461) (lf 6125057700878335901710) (lf 7852433461) (lf 7852433461))) (node (node (lf 7896026202252887867526) (lf 105564056305694) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772796967) (lf 1008911880117026844) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104419557713788950) (lf 1269864) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3350935) (lf 12348883000) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 13959495760) (lf 155659)) (node (lf 101715094462613) (lf 918826693899681832) (lf 101715094462613) (lf 101715094462613)) (node (lf 135801968418983) (lf 6641611579735509680158) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564384981) (lf 1153011673150554139) (lf 14564384981) (lf 14564384981))) (node (node (lf 9740061028098951421958) (lf 3293509) (lf 9445705851019532632132) (lf 9740061028098951421958)) (node (lf 99517413499013) (lf 954875276826345539) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559197) (lf 6715425585324827770924) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 1130534364192292972) (lf 1925349) (lf 1925349))) (node (node (lf 96216999387271) (lf 3424627) (lf 96216999387271) (lf 96216999387271)) (node (lf 1417261) (lf 8264925050528321617936) (lf 1417261) (lf 1417261)) (node (lf 114362498449544) (lf 8265105227498765598796) (lf 114362498449544) (lf 114362498449544)) (node (lf 7315693613) (lf 107761535320076) (lf 7315693613) (lf 7315693613))) (node (node (lf 117108257235077) (lf 105564056256536) (lf 117108257235077) (lf 117108257235077)) (node (lf 92487031301390908245950482) (lf 8265096191712208519192) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430150867) (lf 1130494775867523092) (lf 14430150867) (lf 14430150867)) (node (lf 1112522164304265398) (lf 135249863294996) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 17180917864) (lf 7158066364012550996100)) (node (lf 221203) (lf 954857684640227372) (lf 221203) (lf 221203)) (node (lf 106115288719541) (lf 918839887703670814) (lf 106115288719541) (lf 106115288719541)) (node (lf 190221015138330) (lf 1130522266074546232) (lf 190221015138330) (lf 190221015138330))) (node (node (lf 9597722763) (lf 3539279) (lf 9597722763) (lf 9597722763)) (node (lf 88859811084653856798556166) (lf 6641512492847125954576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292319) (lf 8265060173910305767468) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 639585920856735752) (lf 7852597349) (lf 7852597349))) (node (node (lf 10035389073414974177288) (lf 3473789) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12684992653) (lf 7822338300747308433424) (lf 12684992653) (lf 12684992653)) (node (lf 12249124497688531386436) (lf 16845438984) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909359) (lf 9445561705045130936332) (lf 909359) (lf 909359))) (node (node (lf 30238650343447) (lf 878296495806578716) (lf 30238650343447) (lf 30238650343447)) (node (lf 64325255864341) (lf 8264898035527627112476) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308436063486623812) (lf 1130511268676403222) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056435) (lf 9445561710542689075222) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000375941) (lf 3506477) (lf 7305739405685070168100) (lf 10000375941)) (node (lf 990895282651873420) (lf 105565196288035) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416524441) (lf 6641611585233067819048) (lf 12416524441) (lf 12416524441)) (node (lf 15101304989) (lf 1130534361507938372) (lf 15101304989) (lf 15101304989))) (node (node (lf 42334217805837) (lf 3178841) (lf 42334217805837) (lf 42334217805837)) (node (lf 22542605918217) (lf 7895909104260166680592) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 1008911881324986414) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 129751499767816) (lf 7449944167) (lf 7449944167))) (node (node (lf 5570207763) (lf 878288798419763216) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 6715326495137909162008) (lf 12819226791) (lf 12819226791)) (node (lf 7449747531) (lf 1130485979237498892) (lf 7449747531) (lf 7449747531)) (node (lf 7986896947) (lf 91268994875406) (lf 7986896947) (lf 7986896947))) (node (node (lf 118207768879239) (lf 963856087936163868) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702591025301) (lf 6715425576528734748700) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834291348) (lf 16845832248) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2105569) (lf 114360350015526) (lf 2105569) (lf 2105569)))) (node (node (node (lf 9597689991) (lf 3506487) (lf 9445669805729839185958) (lf 9597689991)) (node (lf 352291) (lf 112163071557667) (lf 352291) (lf 352291)) (node (lf 1564843) (lf 954868685393788968) (lf 1564843) (lf 1564843)) (node (lf 141302345490649) (lf 1130533262801600592) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 7526974222789667537028) (lf 3162467) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11342766217) (lf 7822176171160722800656) (lf 11342766217) (lf 11342766217)) (node (lf 15503909063) (lf 8265105214304626065460) (lf 15503909063) (lf 15503909063)) (node (lf 197919140266084) (lf 9445480638052814864392) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 29138736029701) (lf 954870333050617872) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953428137) (lf 8264916047727113371672) (lf 12953428137) (lf 12953428137)) (node (lf 6510223377) (lf 1130484879860072462) (lf 6510223377) (lf 6510223377)) (node (lf 16443547861) (lf 6789149494732342476814) (lf 16443547861) (lf 16443547861))) (node (node (lf 13745439023113) (lf 918821190502998046) (lf 13745439023113) (lf 13745439023113)) (node (lf 30239992635415) (lf 8265105201110486532124) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 15973179502) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 108864805060676) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 135253889826896) (lf 1204357)) (node (lf 101715094446217) (lf 1008898681950502947) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 7822203200455068467230) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777879) (lf 1130512369261789222) (lf 1777879) (lf 1777879))) (node (node (lf 92919001325703) (lf 3260743) (lf 1153035862406922320) (lf 92919001325703)) (node (lf 8412526040113757855906) (lf 1008918473160097859) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 864795044384964764) (lf 7896017206044386557996) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1925351) (lf 1153059509289091182) (lf 1925351) (lf 1925351))) (node (node (lf 6420178585566483398790) (lf 3309941) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 59926403915789) (lf 7822230214356251344912) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 137998775836694) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 9396092940) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136348821) (lf 918817891968114712) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 6420178592157042720796) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1130517865612050452) (lf 14430134419) (lf 14430134419)) (node (lf 17249001689) (lf 90170020102166) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 140753327095916) (lf 2483101701)) (node (lf 1269907) (lf 1008913530458210348) (lf 1269907) (lf 1269907)) (node (lf 106115288719529) (lf 7896125284738862252062) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056413) (lf 1130537659237564472) (lf 2056413) (lf 2056413))) (node (node (lf 13624270987) (lf 3293523) (lf 13624270987) (lf 13624270987)) (node (lf 100616656707719) (lf 7822104113566684741648) (lf 100616656707719) (lf 100616656707719)) (node (lf 17248559295) (lf 6715425586424339398702) (lf 17248559295) (lf 17248559295)) (node (lf 7315693637) (lf 6051207670890045292552) (lf 7315693637) (lf 7315693637))) (node (node (lf 1225023080250834952) (lf 3383707) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8707709974640019669132) (lf 8265096187314162008080) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531337228) (lf 1130511267736879112) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958125) (lf 8781587004781436207116) (lf 1958125) (lf 1958125))) (node (node (lf 47832447000599) (lf 810733699330375708) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025198314593337364) (lf 864785696924467228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486509076) (lf 1130522263792844822) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 208915800162412) (lf 108862657576996) (lf 208915800162412) (lf 208915800162412)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 9002839860469435924516) (lf 13221666949)) (node (lf 1288063580369010710) (lf 918833290969448500) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 499755) (lf 7895990182247599030312) (lf 499755) (lf 499755)) (node (lf 1008927826794610844) (lf 1130517868967493702) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 112710479093899) (lf 3391835) (lf 112710479093899) (lf 112710479093899)) (node (lf 57727112241161) (lf 6420178585559972954128) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940565911115702338) (lf 8265105211006091182126) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7986864231) (lf 140746616209416) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013723795) (lf 878297594512916496) (lf 12013723795) (lf 12013723795)) (node (lf 96218744414351) (lf 8264852997332330070040) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449747471) (lf 1130494775330652172) (lf 7449747471) (lf 7449747471)) (node (lf 16443662515) (lf 114358739402766) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782145171) (lf 774708756708950046) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702322458773) (lf 8264952078723155656732) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 13288128539) (lf 65426915254343) (lf 65426915254343)) (node (lf 3162371) (lf 130853024677926) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3277113) (lf 1153012772662738982) (lf 10134610055)) (node (lf 1400995) (lf 116561118134307) (lf 1400995) (lf 1400995)) (node (lf 1400987) (lf 7896125290236420390952) (lf 1400987) (lf 1400987)) (node (lf 141302345474257) (lf 1153059507275825232) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1171471) (lf 3309923) (lf 1171471) (lf 1171471)) (node (lf 101716168319113) (lf 6715389541134645952528) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027382981) (lf 1008911881861857334) (lf 14027382981) (lf 14027382981)) (node (lf 197919140266024) (lf 9445561702846107680776) (lf 197919140266024) (lf 197919140266024))) (node (node (lf 46732801187861) (lf 1008913528579162128) (lf 46732801187861) (lf 46732801187861)) (node (lf 1417361) (lf 7895990173451506008088) (lf 1417361) (lf 1417361)) (node (lf 1712333) (lf 1130494775464869902) (lf 1712333) (lf 1712333)) (node (lf 2023543) (lf 828740403741523982) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 963857187447791646) (lf 48929945346057) (lf 48929945346057)) (node (lf 93694038668630720082395158) (lf 7527028273677414498334) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191327264458147414166) (lf 16509747227) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293449) (lf 129755526299716) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 130856380121176) (lf 1204359)) (node (lf 828746454143238280) (lf 783720904101576748) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 7527082316872943042590) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 1130533259983028262) (lf 15101272277) (lf 15101272277))) (node (node (lf 92919001391241) (lf 3391821) (lf 92919001391241) (lf 92919001391241)) (node (lf 1368103) (lf 1008922877850550356) (lf 1368103) (lf 1368103)) (node (lf 516151) (lf 7822239236948668891180) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 76974940848136) (lf 1990891) (lf 1990891))) (node (node (lf 783713206245908614) (lf 3277175) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11068532865973856059404) (lf 7527091316375616405520) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679437) (lf 138005084799003) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 135249326424076) (lf 15906480301) (lf 15906480301))) (node (node (lf 7822230220957885309074) (lf 1008889885857701912) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339638579237) (lf 7526983236581629083676) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369429) (lf 1130534358286712852) (lf 48933972369429) (lf 48933972369429)) (node (lf 17248985273) (lf 114359276273686) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 4630618117) (lf 3457321) (lf 140753863966836) (lf 4630618117)) (node (lf 1279038238836817932) (lf 105564794544174) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12416639145) (lf 8265105202209998159902) (lf 12416639145) (lf 12416639145)) (node (lf 2056415) (lf 1130512371275055172) (lf 2056415) (lf 2056415))) (node (node (lf 42332338626571) (lf 3473749) (lf 42332338626571) (lf 42332338626571)) (node (lf 127005338427527) (lf 6198808649475800924176) (lf 127005338427527) (lf 127005338427527)) (node (lf 1597507) (lf 8264952088618760306734) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 90169080578056) (lf 6778560549) (lf 6778560549))) (node (node (lf 14026940559) (lf 3506559) (lf 14026940559) (lf 14026940559)) (node (lf 11142112669538808283150) (lf 6420169582758764707864) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886822541) (lf 137997836943368) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248919761) (lf 1107962482066784268) (lf 17248919761) (lf 17248919761))) (node (node (lf 84023517546404981246148614) (lf 105564056289308) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973740181) (lf 8264916049926136627228) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771093) (lf 1130537656955863062) (lf 134704738771093) (lf 134704738771093)) (node (lf 8658018415) (lf 129753378816036) (lf 8658018415) (lf 8658018415)))) (node (node (node (lf 1543577607) (lf 3391797) (lf 972867686445547556) (lf 1543577607)) (node (lf 122606218043535) (lf 1008905279020490804) (lf 122606218043535) (lf 122606218043535)) (node (lf 417835) (lf 7822230227550390878248) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 1130533262130511942) (lf 1843297) (lf 1843297))) (node (node (lf 95118293082253) (lf 3318163) (lf 95118293082253) (lf 95118293082253)) (node (lf 57728185999369) (lf 7822131135164449013776) (lf 57728185999369) (lf 57728185999369)) (node (lf 15369609413) (lf 918839889180065844) (lf 15369609413) (lf 15369609413)) (node (lf 6912794663) (lf 738665112659066888) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944596496403) (lf 105562780229648) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953444525) (lf 7822176175558769311768) (lf 12953444525) (lf 12953444525)) (node (lf 1504262754050588742) (lf 1130517865075179532) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 7852679253) (lf 130851414065166) (lf 7852679253) (lf 7852679253))) (node (node (lf 118209782145159) (lf 783713201077731358) (lf 118209782145159) (lf 118209782145159)) (node (lf 9002839869819446395028) (lf 8264961085922410414108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426781003799) (lf 16846028880) (lf 65426781003799) (lf 65426781003799)) (node (lf 3285391) (lf 107764488110136) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 3473723) (lf 8707746009480191049784) (lf 13355901063)) (node (lf 55528357437477) (lf 117660629778467) (lf 55528357437477) (lf 55528357437477)) (node (lf 1548349) (lf 8265105207707556298792) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942032) (lf 1130537661385048152) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 25840603766799) (lf 3228009) (lf 25840603766799) (lf 25840603766799)) (node (lf 3154485291) (lf 7895981161854204739600) (lf 3154485291) (lf 3154485291)) (node (lf 14027382921) (lf 8265096208204882935862) (lf 14027382921) (lf 14027382921)) (node (lf 7449960523) (lf 1152996279988322312) (lf 7449960523) (lf 7449960523))) (node (node (lf 117108257235091) (lf 711652308504789016) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581201) (lf 864791194214252568) (lf 1581201) (lf 1581201)) (node (lf 1843409) (lf 1130517865209397262) (lf 1843409) (lf 1843409)) (node (lf 7986798647) (lf 91269397528596) (lf 7986798647) (lf 7986798647))) (node (node (lf 48932092846101) (lf 774711497837576227) (lf 48932092846101) (lf 48932092846101)) (node (lf 93696104730989123407757334) (lf 6420241643651337650206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 17181139072) (lf 1777753) (lf 1777753)) (node (lf 3457297) (lf 140750642741316) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 286725) (lf 3277079) (lf 135253218738246) (lf 286725)) (node (lf 10330573028832560988168) (lf 105564390883363) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107859607) (lf 7822194193255813709854) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549291054346977364) (lf 137999715991588) (lf 1549291054346977364) (lf 1549291054346977364))) (node (node (lf 22541666230281) (lf 3178821) (lf 9445669822222513602628) (lf 22541666230281)) (node (lf 99517413531813) (lf 123158187999299) (lf 99517413531813) (lf 99517413531813)) (node (lf 499757) (lf 7822203208151649861676) (lf 499757) (lf 499757)) (node (lf 942187) (lf 138005084799080) (lf 942187) (lf 942187))) (node (node (lf 87420906365067) (lf 3244397) (lf 87420906365067) (lf 87420906365067)) (node (lf 11745452171) (lf 7527055287578597376016) (lf 11745452171) (lf 11745452171)) (node (lf 14564335753) (lf 963886881375436884) (lf 14564335753) (lf 14564335753)) (node (lf 7315742797) (lf 90169349013516) (lf 7315742797) (lf 7315742797))) (node (node (lf 99516339658901) (lf 810731500307120152) (lf 99516339658901) (lf 99516339658901)) (node (lf 7717953587) (lf 963875883574804504) (lf 7717953587) (lf 7717953587)) (node (lf 7718215763) (lf 1130538755930636302) (lf 7718215763) (lf 7718215763)) (node (lf 16577781975) (lf 9932963860) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597579) (lf 3522847) (lf 15972810856) (lf 1597579)) (node (lf 972878684850651272) (lf 105564659540012) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 31339638497305) (lf 7822239229252087496734) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101272217) (lf 1130511270958104632) (lf 15101272217) (lf 15101272217))) (node (node (lf 1138699) (lf 3359055) (lf 1138699) (lf 1138699)) (node (lf 56628540203047) (lf 6198790635077291409424) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575599) (lf 963875884916981804) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 6051171642093026263048) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361898505) (lf 3391869) (lf 44531361898505) (lf 44531361898505)) (node (lf 12684992677) (lf 954868683783176208) (lf 12684992677) (lf 12684992677)) (node (lf 44535388872717) (lf 1130485978969063432) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960495) (lf 7674593209172499939340) (lf 7449960495) (lf 7449960495))) (node (node (lf 17044108140563) (lf 756694358065217564) (lf 17044108140563) (lf 17044108140563)) (node (lf 64324987412501) (lf 864783497901178908) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972254741) (lf 16845553686) (lf 48933972254741) (lf 48933972254741)) (node (lf 135256306548920) (lf 7305658333195195957270) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 747687705076613156) (lf 10000343173)) (node (lf 846763051944411276) (lf 963865983540813870) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416622745) (lf 7822194198753371848744) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956932425629850) (lf 1130522266879852612) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 42334217707533) (lf 3473751) (lf 42334217707533) (lf 42334217707533)) (node (lf 8486322024707295297670) (lf 864776900026007568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 918839888777412654) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 114358336749576) (lf 16443547813) (lf 16443547813))) (node (node (lf 936828446616682632) (lf 702640711203520528) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 91277957943849737030778894) (lf 8264843990133075312664) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 1153059502443986952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 6789077437138304417806) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985504407) (lf 918841536836894748) (lf 100615985504407) (lf 100615985504407)) (node (lf 103916265447573) (lf 7822203199355556839452) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834406036) (lf 11141341222) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 210014640652350) (lf 101166210285606) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2617434119) (lf 3408183) (lf 8707691956389057855526) (lf 2617434119)) (node (lf 8191210140077751713934) (lf 918834384642531382) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548459) (lf 7896026211044618059816) (lf 1548459) (lf 1548459)) (node (lf 193522637217872) (lf 972891874627551259) (lf 193522637217872) (lf 193522637217872))) (node (node (lf 112711552835717) (lf 3490145) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716168335525) (lf 6715371526736136437776) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172895966150788) (lf 7896125296833490157620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 7969741112153366380552) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944596496389) (lf 918813493921603600) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953444497) (lf 7527046284777389129752) (lf 12953444497) (lf 12953444497)) (node (lf 1712209) (lf 1130534357749841932) (lf 1712209) (lf 1712209)) (node (lf 13724904574675183108148) (lf 6789140487533087719438) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7896026205551489900678) (lf 105563720015902) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772698647) (lf 7896125283639350624284) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 2056296) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3416479) (lf 134152767569976) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 129756331606096) (lf 77978150488493595035746308)) (node (lf 119307280507029) (lf 918841537642201128) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642742935) (lf 6715398556030482104350) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 1153059504323035172) (lf 14564384981) (lf 14564384981))) (node (node (lf 9740061028098951421956) (lf 3342661) (lf 1062957271447568452) (lf 9740061028098951421956)) (node (lf 125906229502117) (lf 954875284275494988) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 864790096044785708) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 1130537662727225452) (lf 1990885) (lf 1990885))) (node (node (lf 96217938927759) (lf 3178869) (lf 96217938927759) (lf 96217938927759)) (node (lf 59926403964965) (lf 6715425569931664982032) (lf 59926403964965) (lf 59926403964965)) (node (lf 118760544960648) (lf 8265105231896812109908) (lf 118760544960648) (lf 118760544960648)) (node (lf 7315497005) (lf 108861046964236) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136316053) (lf 105563317362712) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282405043) (lf 8265105198911463276568) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 1130504671472320532) (lf 16309199059) (lf 16309199059)) (node (lf 17249001717) (lf 140747421515796) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1089541) (lf 3326245) (lf 130857722298476) (lf 1089541)) (node (lf 221195) (lf 963864884029186092) (lf 221195) (lf 221195)) (node (lf 101717107974313) (lf 954868684722700318) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827037) (lf 138001058168888) (lf 1827037) (lf 1827037))) (node (node (lf 11476770955) (lf 3244369) (lf 11476770955) (lf 11476770955)) (node (lf 88859811120682653817520134) (lf 6715299469142098378768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819226783) (lf 7896161321232462676012) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 8781289765007005958152) (lf 7047258181) (lf 7047258181))) (node (node (lf 10035389073414974177288) (lf 3506557) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 15906218125) (lf 7896125277042280857616) (lf 15906218125) (lf 15906218125)) (node (lf 12248998395249496195084) (lf 747672307484549128) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040943791) (lf 9076680866765797359628) (lf 16040943791) (lf 16040943791))) (node (node (lf 47830836387863) (lf 783715955829489692) (lf 47830836387863) (lf 47830836387863)) (node (lf 64324987297813) (lf 6420241642551826022428) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544182333624451366932) (lf 891795194289283094) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056427) (lf 91270471270436) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074117765) (lf 3359023) (lf 828752498369429540) (lf 11074117765)) (node (lf 8117414155484147122316) (lf 105565197197364) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7084382990303170461848) (lf 6715398561528040243240) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 14832804045) (lf 1130537660042870852) (lf 14832804045) (lf 14832804045))) (node (node (lf 86321394720907) (lf 3211609) (lf 86321394720907) (lf 86321394720907)) (node (lf 57727112241189) (lf 8264843985735028801552) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 8265060175009817395246) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 130851011411976) (lf 7986815079) (lf 7986815079))) (node (node (lf 82814444134824463330082835) (lf 756694357259911184) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745419407) (lf 864778000074522648) (lf 11745419407) (lf 11745419407)) (node (lf 5436432399) (lf 9395462156) (lf 5436432399) (lf 5436432399)) (node (lf 13651122103080490516530) (lf 101164599672846) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 118209782161559) (lf 1008892084880957468) (lf 118209782161559) (lf 118209782161559)) (node (lf 103915996881045) (lf 864790094971043868) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 13153894427) (lf 1761367) (lf 1761367)) (node (lf 2105537) (lf 118758396592166) (lf 2105537) (lf 2105537)))) (node (node (node (lf 10134560903) (lf 3522871) (lf 972868785957175334) (lf 10134560903)) (node (lf 417827) (lf 112163072270412) (lf 417827) (lf 417827)) (node (lf 2056383) (lf 963875884648546344) (lf 2056383) (lf 2056383)) (node (lf 141302345490641) (lf 1130534362313244752) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7527046280383705464964) (lf 3195235) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716168335497) (lf 8264898028930557345808) (lf 101716168335497) (lf 101716168335497)) (node (lf 14430036103) (lf 918839889314283574) (lf 14430036103) (lf 14430036103)) (node (lf 1621353597059760168) (lf 828737105206640648) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 46730922074117) (lf 963849490866397200) (lf 46730922074117) (lf 46730922074117)) (node (lf 1417385) (lf 6641611576436974796824) (lf 1417385) (lf 1417385)) (node (lf 53331750395921) (lf 1130485979371716622) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443547829) (lf 747675610448707598) (lf 16443547829) (lf 16443547829))) (node (node (lf 31337759301653) (lf 918841536971112478) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424633258023) (lf 6346436652957855711262) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 16846274670) (lf 118211661586583) (lf 118211661586583)) (node (lf 3547567) (lf 114362363281476) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 140751448047696) (lf 1335429)) (node (lf 119307280490633) (lf 1008898686447255592) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925142) (lf 7895990176750040891422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384921) (lf 1130517866820010022) (lf 14564384921) (lf 14564384921))) (node (node (lf 10268778631) (lf 3293511) (lf 9445795929609149972560) (lf 10268778631)) (node (lf 8412490009117514285188) (lf 1008918479804039244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 8264952087519248678956) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1130538762775740532) (lf 1990887) (lf 1990887))) (node (node (lf 711647915559436422) (lf 3162487) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11068316684945203691532) (lf 7896017190651223769104) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 630859) (lf 137999849668635) (lf 630859) (lf 630859)) (node (lf 130307900154029) (lf 129751768203276) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283269) (lf 918841536568459288) (lf 117110136283269) (lf 117110136283269)) (node (lf 16308953267) (lf 6641539521041959993372) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 1130522263658627092) (lf 1744981) (lf 1744981)) (node (lf 17249001657) (lf 91269531746326) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 135255903092846) (lf 4630585349)) (node (lf 1269899) (lf 810743601377476654) (lf 1269899) (lf 1269899)) (node (lf 106115288719513) (lf 8265060166213724373022) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 1130538758749208632) (lf 1810587) (lf 1810587))) (node (node (lf 7453250302387237781643) (lf 3375445) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 127005875314855) (lf 7895891089861657165840) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559225) (lf 864790096179003438) (lf 12953559225) (lf 12953559225)) (node (lf 7315693605) (lf 6124994647185017716744) (lf 7315693605) (lf 7315693605))) (node (node (lf 79724190736521) (lf 3408255) (lf 79724190736521) (lf 79724190736521)) (node (lf 1433647) (lf 8265105194513416765456) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 1130512367248523272) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248936145) (lf 9076734909961325903884) (lf 17248936145) (lf 17248936145))) (node (node (lf 47830836371475) (lf 819744752848519196) (lf 47830836371475) (lf 47830836371475)) (node (lf 93091568025196665124454420) (lf 7527046286976412385308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470319301) (lf 137998776467478) (lf 134704470319301) (lf 134704470319301)) (node (lf 208915800162364) (lf 114360215797796) (lf 208915800162364) (lf 208915800162364)))) (node (node (node (lf 13221798021) (lf 3522863) (lf 9076626836764408348708) (lf 13221798021)) (node (lf 1288063580369010702) (lf 918833285130903604) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 516147) (lf 8264925063722461151272) (lf 516147) (lf 516147)) (node (lf 15101321431) (lf 972886377069330459) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552835723) (lf 3440987) (lf 112711552835723) (lf 112711552835723)) (node (lf 31338833158153) (lf 6641539514444890226704) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940561512599404548) (lf 864791196093300788) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927719) (lf 6125057697579801018376) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161207443) (lf 810737552788455440) (lf 14161207443) (lf 14161207443)) (node (lf 131403384938639) (lf 6420223625954293252120) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449698375) (lf 1130504670935449612) (lf 7449698375) (lf 7449698375)) (node (lf 16577880275) (lf 118756785979406) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488007) (lf 774706001822973982) (lf 100615985488007) (lf 100615985488007)) (node (lf 6936804533563976614036) (lf 864791194482688028) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 16845946950) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 134151559610406) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 8781713119864653971494) (lf 11208351879)) (node (lf 1466531) (lf 116561118781524) (lf 1466531) (lf 1466531)) (node (lf 2056363) (lf 8265060171711282511912) (lf 2056363) (lf 2056363)) (node (lf 141302345441489) (lf 138003205652568) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 17043571204107) (lf 3342691) (lf 17043571204107) (lf 17043571204107)) (node (lf 12416524425) (lf 864785696119160848) (lf 12416524425) (lf 12416524425)) (node (lf 14564253893) (lf 7822338321638029361206) (lf 14564253893) (lf 14564253893)) (node (lf 197919140249640) (lf 9445669789237164769288) (lf 197919140249640) (lf 197919140249640))) (node (node (lf 83418980840614172431630340) (lf 734172511369134104) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953395345) (lf 8264925054926368129048) (lf 12953395345) (lf 12953395345)) (node (lf 14027432081) (lf 1130504671069667342) (lf 14027432081) (lf 14027432081)) (node (lf 7986896983) (lf 1062927584633618446) (lf 7986896983) (lf 7986896983))) (node (node (lf 48932092846103) (lf 1008895937332641822) (lf 48932092846103) (lf 48932092846103)) (node (lf 93696104730989123407855654) (lf 7822176178857304195102) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 16510050422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326217) (lf 130855037943876) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 134154915053656) (lf 1335431)) (node (lf 972861642219094152) (lf 819749701120606252) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1515577) (lf 7822230222052832739358) (lf 1515577) (lf 1515577)) (node (lf 1777877) (lf 1130534359494672422) (lf 1777877) (lf 1777877))) (node (node (lf 10268844169) (lf 3440973) (lf 10268844169) (lf 10268844169)) (node (lf 30239724216359) (lf 1008923970718318659) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228243487) (lf 7896026213243641315372) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 7674476113383164837896) (lf 1925315) (lf 1925315))) (node (node (lf 783713206178758790) (lf 3449251) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 90673421238057828838834188) (lf 7822239221555506102288) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551710789) (lf 138005219033115) (lf 59928551710789) (lf 59928551710789)) (node (lf 1067481769849749676) (lf 140746884644876) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822230218758660702340) (lf 1008913529116033048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638579221) (lf 7822131141761518780444) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158341) (lf 1130537656821645332) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443449529) (lf 118757322850326) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 2483200005) (lf 3506473) (lf 140753998184566) (lf 2483200005)) (node (lf 1279055281468424212) (lf 105564793757742) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12416639129) (lf 6641602578033813061672) (lf 12416639129) (lf 12416639129)) (node (lf 1728715) (lf 936856480001851419) (lf 1728715) (lf 1728715))) (node (node (lf 24740957888523) (lf 3539285) (lf 24740957888523) (lf 24740957888523)) (node (lf 6715398561535624495238) (lf 6346382602065745772560) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 565315) (lf 864791195690647598) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 91268592222216) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731940489) (lf 3539327) (lf 9731940489) (lf 9731940489)) (node (lf 11142328850567594852390) (lf 864776900562878488) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898132676) (lf 1130533257969762312) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2105581) (lf 9445795892225754628108) (lf 2105581) (lf 2105581))) (node (node (lf 87421443301523) (lf 105563585798172) (lf 87421443301523) (lf 87421443301523)) (node (lf 99517816152213) (lf 6641611578635998052380) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206597) (lf 1130538756467507222) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986864191) (lf 130852890460196) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 1062939679261524004) (lf 2617319431)) (node (lf 855771350710796430) (lf 1008913530995081268) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 417819) (lf 7896017203845363302440) (lf 417819) (lf 417819)) (node (lf 70925010280529) (lf 1130534361642156102) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 112710479126669) (lf 3375457) (lf 112710479126669) (lf 112710479126669)) (node (lf 10920724715757726105608) (lf 7895918111459421437968) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13758931077) (lf 954868686199095348) (lf 13758931077) (lf 13758931077)) (node (lf 16577847527) (lf 8707601867903835865096) (lf 16577847527) (lf 16577847527))) (node (node (lf 29138736029715) (lf 105564056190992) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433773) (lf 7895963151853741735960) (lf 1433773) (lf 1433773)) (node (lf 1504246260973486094) (lf 972862741059141644) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7852679221) (lf 134149948997646) (lf 7852679221) (lf 7852679221))) (node (node (lf 6715326495144419672198) (lf 810734798842003486) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857884217955877012) (lf 918839887569453084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 14496235547) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 108863999754296) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 8707800052675719594040) (lf 13356032135)) (node (lf 55528894341157) (lf 117660629778499) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094074925) (lf 6641611587432091074604) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564909264) (lf 1130538760896692312) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 2080514063) (lf 3260777) (lf 2080514063) (lf 2080514063)) (node (lf 90068884478223274941366282) (lf 8264916043329066860560) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564253833) (lf 8265105215404137693238) (lf 14564253833) (lf 14564253833)) (node (lf 16040943819) (lf 78074720927756) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626131) (lf 756694357796782104) (lf 99516339626131) (lf 99516339626131)) (node (lf 864786797510852752) (lf 7822239225953552613400) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 15101206673) (lf 137998239596558) (lf 15101206673) (lf 15101206673)) (node (lf 7986667575) (lf 101165002326036) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846089) (lf 774711505823563816) (lf 48932092846089) (lf 48932092846089)) (node (lf 93696104730988573316399126) (lf 6641602572536254922782) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 17181925504) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490065) (lf 114362497499206) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 286727) (lf 3375385) (lf 140750776959046) (lf 286727)) (node (lf 10330573028832560971784) (lf 105564391890984) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802102669479) (lf 7895981169550786134046) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549287205854937112) (lf 1062939679260966939) (lf 1549287205854937112) (lf 1549287205854937112))) (node (node (lf 9740061023700435124228) (lf 3195205) (lf 972885278631592004) (lf 9740061023700435124228)) (node (lf 99517145063557) (lf 123158390112352) (lf 99517145063557) (lf 99517145063557)) (node (lf 499741) (lf 7895990184446622285868) (lf 499741) (lf 499741)) (node (lf 106994141370981130044981282) (lf 138005219033192) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96216999387275) (lf 3285391) (lf 96216999387275) (lf 96216999387275)) (node (lf 15772016811) (lf 7822203192758487072784) (lf 15772016811) (lf 15772016811)) (node (lf 118761216065732) (lf 1008922877649223764) (lf 118761216065732) (lf 118761216065732)) (node (lf 7315742765) (lf 91268860657676) (lf 7315742765) (lf 7315742765))) (node (node (lf 117108525703317) (lf 819738699561877528) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691405331) (lf 1008911879848591384) (lf 3691405331) (lf 3691405331)) (node (lf 7718232147) (lf 1153059502846640142) (lf 7718232147) (lf 7718232147)) (node (lf 16577781943) (lf 129752305074196) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335443) (lf 3178789) (lf 16375513192) (lf 1335443)) (node (lf 237595) (lf 107215270019116) (lf 237595) (lf 237595)) (node (lf 11511025036863824265240) (lf 7896026205547059920926) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272217) (lf 1130512370469748792) (lf 15101272217) (lf 15101272217))) (node (node (lf 1006739467) (lf 3408207) (lf 1006739467) (lf 1006739467)) (node (lf 88858040197222780681601030) (lf 6346364587667236257808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575583) (lf 1008911881190768684) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 6124958618387998687240) (lf 1876069) (lf 1876069))) (node (node (lf 44531361882121) (lf 3416479) (lf 44531361882121) (lf 44531361882121)) (node (lf 11611185293) (lf 963875883037933584) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162573) (lf 9127026696) (lf 59928820162573) (lf 59928820162573)) (node (lf 909415) (lf 9076545758776975998988) (lf 909415) (lf 909415))) (node (node (lf 30238247673875) (lf 774708756574732316) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339638464533) (lf 7527028272577902870556) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 1130494776001740822) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753998905528) (lf 7305739397988488773654) (lf 140753998905528) (lf 140753998905528)))) (node (node (node (lf 11074084997) (lf 3440941) (lf 8707610890496253411364) (lf 11074084997)) (node (lf 990878240020267148) (lf 1008901980485607470) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526441) (lf 7895981175048344272936) (lf 12953526441) (lf 12953526441)) (node (lf 15101305045) (lf 138001863475268) (lf 15101305045) (lf 15101305045))) (node (node (lf 24740957888517) (lf 3490135) (lf 24740957888517) (lf 24740957888517)) (node (lf 1384489) (lf 7526974222785304559632) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 954868685796442158) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 118756383326216) (lf 15369543845) (lf 15369543845))) (node (node (lf 1543675923) (lf 878287698908119056) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 6420178589958019465240) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898083468) (lf 1130481581190922252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852679219) (lf 675618016410648590) (lf 7852679219) (lf 7852679219))) (node (node (lf 118208171548823) (lf 954848888547205148) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973625493) (lf 7895990175650529263644) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 16845684774) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2105473) (lf 107763280150566) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 9445561719338782097446) (lf 4764917767)) (node (lf 303139) (lf 954863182198366262) (lf 303139) (lf 303139)) (node (lf 2056381) (lf 8264961092519480180776) (lf 2056381) (lf 2056381)) (node (lf 1585337444088873040) (lf 1130522267685158992) (lf 1585337444088873040) (lf 1585337444088873040))) (node (node (lf 112711552966797) (lf 3514795) (lf 112711552966797) (lf 112711552966797)) (node (lf 92919941079177) (lf 864783497095872528) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 747672311913824264) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 918841536031588368) (lf 29139004497941) (lf 29139004497941)) (node (lf 1581231) (lf 7822194189957278826520) (lf 1581231) (lf 1581231)) (node (lf 6510223437) (lf 1130537656284774412) (lf 6510223437) (lf 6510223437)) (node (lf 16443662549) (lf 738668411193950222) (lf 16443662549) (lf 16443662549))) (node (node (lf 7896026205551422750854) (lf 107215269904414) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424767508519) (lf 8265060165114212745244) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 15838961772) (lf 135804250415303) (lf 135804250415303)) (node (lf 3449251) (lf 135252279214136) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 130855843250256) (lf 1106053)) (node (lf 101715094462601) (lf 963862685005709347) (lf 101715094462601) (lf 101715094462601)) (node (lf 135801968320663) (lf 864786796570329118) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441764505) (lf 1130504672680280102) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 84122371432583) (lf 3162439) (lf 9445669823322025230406) (lf 84122371432583)) (node (lf 125906229436549) (lf 963882476215304259) (lf 125906229436549) (lf 125906229436549)) (node (lf 12685058205) (lf 7527082324569524437036) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 1130537662861443182) (lf 1876163) (lf 1876163))) (node (node (lf 96217938911371) (lf 3195253) (lf 96217938911371) (lf 96217938911371)) (node (lf 59926403964941) (lf 864790094165737488) (lf 59926403964941) (lf 59926403964941)) (node (lf 118761216065672) (lf 137997836312584) (lf 118761216065672) (lf 118761216065672)) (node (lf 13429720636300764741676) (lf 114358605185036) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 99516339626117) (lf 107215269855256) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 6198817663272125448220) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 1130511268542185492) (lf 14295916691) (lf 14295916691)) (node (lf 16577896665) (lf 8707601874500905631764) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 872488965) (lf 3162407) (lf 134156257230956) (lf 872488965)) (node (lf 1286299) (lf 1008900880973791267) (lf 1286299) (lf 1286299)) (node (lf 101717107974297) (lf 963875883977457694) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 1130533261190987832) (lf 1810643) (lf 1810643))) (node (node (lf 13624254603) (lf 3162451) (lf 13624254603) (lf 13624254603)) (node (lf 88859811120685952352403462) (lf 864774701002719248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 864796144030826654) (lf 8265096202707324796972) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047258149) (lf 81372987424776) (lf 7047258149) (lf 7047258149))) (node (node (lf 1225023080250851340) (lf 3539325) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 103915460010125) (lf 8265060158517142978576) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124497688531386380) (lf 1130494775062216712) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911023) (lf 7969930265536739541004) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238247673863) (lf 783712101566103580) (lf 30238247673863) (lf 30238247673863)) (node (lf 93089501971846011145191444) (lf 6641602571436743295004) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308436063486623764) (lf 1130512368188047382) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8658002029) (lf 101166076067876) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 8707691955289546227748) (lf 13221601413)) (node (lf 1302559) (lf 105565196410932) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 864786797241417768) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 1130538759554515012) (lf 14832803997) (lf 14832803997))) (node (node (lf 112709673787531) (lf 3277145) (lf 112709673787531) (lf 112709673787531)) (node (lf 31338833174537) (lf 6198817656675055681552) (lf 31338833174537) (lf 31338833174537)) (node (lf 55531042086981) (lf 7896161322331974303790) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274567) (lf 134149546344456) (lf 7047274567) (lf 7047274567))) (node (node (lf 10134659219) (lf 774708755769425936) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 7822131139562495524888) (lf 16040452263) (lf 16040452263)) (node (lf 7449747527) (lf 10403020812) (lf 7449747527) (lf 7449747527)) (node (lf 16577896691) (lf 107761669537806) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488019) (lf 1008913529384468508) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702859460773) (lf 7527082315773431414812) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106587207) (lf 13154607172) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248821441) (lf 11140923430) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208302727) (lf 3178809) (lf 9445705834526858215462) (lf 11208302727)) (node (lf 1351843) (lf 112163071557699) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 1008911880922333224) (lf 1466539) (lf 1466539)) (node (lf 123709890961617) (lf 1130537660848177232) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7527046286980976582794) (lf 3228003) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416524453) (lf 6420241635954756255760) (lf 12416524453) (lf 12416524453)) (node (lf 15503777927) (lf 954868686333313078) (lf 15503777927) (lf 15503777927)) (node (lf 1621353597059760168) (lf 8707691939896383438856) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 46732801155093) (lf 1008895936393117712) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953428113) (lf 864786796167675928) (lf 12953428113) (lf 12953428113)) (node (lf 1513262256791060496) (lf 10403037198) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16443416757) (lf 8707610878401625505806) (lf 16443416757) (lf 16443416757))) (node (node (lf 48929945346069) (lf 954849988058832926) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424633258007) (lf 6420223629252828135454) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 16375832692) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 118760409858116) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 14496366680) (lf 1597573)) (node (lf 119309428007061) (lf 1008898681950724136) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076626847213796245654) (lf 8264925058224903012382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384921) (lf 1130522264866586662) (lf 14564384921) (lf 14564384921))) (node (node (lf 84122371432581) (lf 3342663) (lf 1153040260453433432) (lf 84122371432581)) (node (lf 8412526037914533249156) (lf 963886874261880899) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309039) (lf 864791195556429868) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 1153055653616320539) (lf 1892547) (lf 1892547))) (node (node (lf 783705509597364358) (lf 3211639) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11068532865973856059428) (lf 8264952072126085890064) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15772262603) (lf 138001057775643) (lf 15772262603) (lf 15772262603)) (node (lf 15906676941) (lf 130851279847436) (lf 15906676941) (lf 15906676941))) (node (node (lf 6641530511650192507012) (lf 954846689523949592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8929043885775664726162) (lf 6715326497336932417564) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972369477) (lf 137998642249748) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577667257) (lf 101165136543766) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 140753461313646) (lf 1409392645)) (node (lf 1286173) (lf 819750794189783086) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 7896161313535881281566) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 1153059505665212472) (lf 1827027) (lf 1827027))) (node (node (lf 1155085) (lf 3391829) (lf 1155085) (lf 1155085)) (node (lf 100617059360903) (lf 8264825971336519286800) (lf 100617059360903) (lf 100617059360903)) (node (lf 17248559289) (lf 7822230230848925761582) (lf 17248559289) (lf 17248559289)) (node (lf 7852564549) (lf 6789077433839769534472) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956877) (lf 3441023) (lf 9731956877) (lf 9731956877)) (node (lf 61026049810471) (lf 5829873772398985314328) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 1130517864806744072) (lf 130306155323589) (lf 130306155323589)) (node (lf 2105583) (lf 9445669791436188024844) (lf 2105583) (lf 2105583))) (node (node (lf 47830836371463) (lf 819740898585133084) (lf 47830836371463) (lf 47830836371463)) (node (lf 93091568025198314593222676) (lf 7822194192156302082076) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771141) (lf 1130533258909286422) (lf 134704738771141) (lf 134704738771141)) (node (lf 208915800096828) (lf 118758262374436) (lf 208915800096828) (lf 208915800096828)))) (node (node (node (lf 1105927) (lf 3277107) (lf 9445561718239270469668) (lf 1105927)) (node (lf 10551816850382935736334) (lf 954862082686738484) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516139) (lf 864790095776350248) (lf 516139) (lf 516139)) (node (lf 15101321375) (lf 1130522267014070342) (lf 15101321375) (lf 15101321375))) (node (node (lf 86321394720901) (lf 3490139) (lf 86321394720901) (lf 86321394720901)) (node (lf 57728185999397) (lf 864777999537651728) (lf 57728185999397) (lf 57728185999397)) (node (lf 11953940565910645915652) (lf 7527091336166825705524) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798663) (lf 6789140484234552836104) (lf 7986798663) (lf 7986798663))) (node (node (lf 7748434236364146507923) (lf 810727102260609040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 864783497632743448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449698319) (lf 1130511268005314572) (lf 7449698319) (lf 7449698319)) (node (lf 9224480056519836713138) (lf 9530310670) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171532423) (lf 878296495940796446) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857885867424759972) (lf 7527091322972686172188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 13959299099) (lf 65426915254295) (lf 65426915254295)) (node (lf 3219847) (lf 135251071254566) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 7674728341350577111096) (lf 13355835527)) (node (lf 1351717) (lf 116561118134339) (lf 1351717) (lf 1351717)) (node (lf 2056347) (lf 7896161319033439420456) (lf 2056347) (lf 2056347)) (node (lf 1013431976714764496) (lf 1130533263338471512) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1140973579) (lf 3178857) (lf 1140973579) (lf 1140973579)) (node (lf 828755251310133384) (lf 7527046280379342618640) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13356277897) (lf 7896125297933001785398) (lf 13356277897) (lf 13356277897)) (node (lf 7449976939) (lf 972852293282758664) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657363) (lf 702645109250031640) (lf 86321931657363) (lf 86321931657363)) (node (lf 1581225) (lf 864790094702608408) (lf 1581225) (lf 1581225)) (node (lf 15101206733) (lf 1130511268139532302) (lf 15101206733) (lf 15101206733)) (node (lf 7986896951) (lf 82473304375316) (lf 7986896951) (lf 7986896951))) (node (node (lf 31337759285257) (lf 1008893184392585246) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 7895963155152276619294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 16846340214) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3375377) (lf 134153572876356) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 135254426697816) (lf 1597575)) (node (lf 972878684850667668) (lf 819749694678155308) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 31339772813353) (lf 8264952079822667284510) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564368537) (lf 1130537658029604902) (lf 14564368537) (lf 14564368537))) (node (node (lf 11342585993) (lf 3457357) (lf 11342585993) (lf 11342585993)) (node (lf 25841275035655) (lf 1008923977362178134) (lf 25841275035655) (lf 25841275035655)) (node (lf 516143) (lf 8264961094718503436332) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 9076428662987640897544) (lf 1925283) (lf 1925283))) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 11068532865973856010252) (lf 7896026197850478526480) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 42336231399437) (lf 1130480481410842632) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 6789140486433576091660) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 734173611149213724) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64325255864371) (lf 7895918118056491204636) (lf 64325255864371) (lf 64325255864371)) (node (lf 46734814781461) (lf 1130538756333289492) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248755897) (lf 130851950936086) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 6789149506826970382372) (lf 4630683653)) (node (lf 1279055281468424204) (lf 107215270035502) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 106115288703129) (lf 6715389554328785485864) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056403) (lf 1130517868833275972) (lf 2056403) (lf 2056403))) (node (node (lf 24740152582149) (lf 3359063) (lf 24740152582149) (lf 24740152582149)) (node (lf 8486322024707362447522) (lf 6420169578360718196752) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 581699) (lf 7527091332868290822190) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 101164197019656) (lf 15906676933) (lf 15906676933))) (node (node (lf 114908697043081) (lf 13087801379) (lf 114908697043081) (lf 114908697043081)) (node (lf 11142328842320922066958) (lf 7526974227183351070744) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8117504253868195217548) (lf 1130534357481406472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941713) (lf 81373390077966) (lf 1941713) (lf 1941713))) (node (node (lf 100615582834835) (lf 107215269888028) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322573477) (lf 6715398554930970476572) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470204565) (lf 11006148635) (lf 134704470204565) (lf 134704470204565)) (node (lf 210015311806574) (lf 134151425392676) (lf 210015311806574) (lf 210015311806574)))) (node (node (node (lf 4764803079) (lf 3473717) (lf 1153011673151111204) (lf 4764803079)) (node (lf 999886538786652302) (lf 105565330522147) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11584834534455200006170) (lf 8264952085320225423400) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1585337444088873040) (lf 1130537660177088582) (lf 1585337444088873040) (lf 1585337444088873040))) (node (node (lf 112711552868493) (lf 3408225) (lf 112711552868493) (lf 112711552868493)) (node (lf 10920940896786378440740) (lf 8264852992934283558928) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14295801989) (lf 963875885453852724) (lf 14295801989) (lf 14295801989)) (node (lf 16040911047) (lf 9445471630853560107016) (lf 16040911047) (lf 16040911047))) (node (node (lf 46730922074131) (lf 105562780491792) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953444521) (lf 8264898033328603856920) (lf 12953444521) (lf 12953444521)) (node (lf 1504262754050588686) (lf 1130522263121756172) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7852564565) (lf 135249460641806) (lf 7852564565) (lf 7852564565))) (node (node (lf 7895918115861830975622) (lf 819744752982736926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424645268) (lf 954868684588482588) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419557713788998) (lf 14496784472) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3318163) (lf 114361557975096) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3522875) (lf 1062950674377801784) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 117660831973462) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094074909) (lf 6715398563727063498796) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214430691536) (lf 1153059507812696152) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 3154255887) (lf 3309929) (lf 3154255887) (lf 3154255887)) (node (lf 11745468587) (lf 6641611572038928285712) (lf 11745468587) (lf 11745468587)) (node (lf 14564335813) (lf 954875284074168396) (lf 14564335813) (lf 14564335813)) (node (lf 16040943787) (lf 7674485122781442850828) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670547) (lf 774708756306296856) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 8264961083723387158552) (lf 1466419) (lf 1466419)) (node (lf 1712273) (lf 1130533258372415502) (lf 1712273) (lf 1712273)) (node (lf 13798700558169410289718) (lf 107762072190996) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10330428896601853558792) (lf 783718705078321192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107957927) (lf 6715389548831227346974) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 747687700647411739) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522833) (lf 13288407110) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p38063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c051801901d907960f28f7d03f23f820f2c1f703fa3e0a0f0c1e5003607828c8d19123263ee416a8fe2a3270b6416d8faea3233b2475f82d71d75463e137804d052146360a78196a2ef15ec3119176a317008406990c4a3130314414870d0636461e4958849921221228c2c6cf0de1460e17d8340a3031b1c14c517f815603a2162c4ab095a0b128bec4c50d8e0a640be81930056034c272517b895210428bcc14f03bd45de3e5867ca17f42fc1a05175818a2f9a8b9c881120145c639b87a884ff099c01c831304fd45be0a7819ca2db1cac665516b8156045a8b4c0ab0225459e05580eca2cb18ec23c516382fe45623e7c7cf0cf919fe08b830101560cca33ec67f0c5a19f28b0c93d10ff117c441887ea2bf0fdc8aec93710cf2474433515b898a1b0c272864f0b7e42728acc64f2139092e117824aa2af02ac07551558b1a1d5a487c921121d454e1398301005545461f382aca29f0074352514d897e01a42744911920e24428a5c38d08f1452613886e10d49451e47587eea28b0bb4370806f0581450e49087f0a28323ac47b513f911e247c3f7513d8b5644ee49488b9923a22e23aac6a50f561d54322492584ce00e435782828fcb24943f2913991be198a89bc4bd09a944d648f888ea253099c13f47518f561d4288ec4bd0d5a13523a8c7510c89445e1d386af007a0a0288ac6ad0de121be213882f123e21ba87ec14f033143a628a852c81e3071c32c826481df03bc00880f0a18312ac86050018c9a136429f4f55845212640d582529b4708a424e810304a920a6242870d0f6d09861188260847b178c3f3881e8343089c33185a70479066e0cd801303410bce13780470d8a0f24179829680af01ec02b480b8cca1f5e3e185bd92622372041c91d10150026004800121d1015e26385ef0dc613c2003c05b00ba017c02c811f0102020c09385bd1ffa3d447cc8fc900ae0d3413887d70d921b84801800710520af2416c6af04fd20a608d81c50e562d52003cfff000e000417191288faf015c7ff8271000e000416082c505c6103c7d990050d5e1b3480045bd823e016c02e805900ae131c2de8da31e863e541a686e7023613c48808659095609822dec4c7024e047c02e805900ae16f44148f531f961f5c37390fd220120a62de8083023e017402c87d7222e015c88a87391eb51f5e3eb8f4b06a23f4a3ebc34f069a3d6a2dec1270106017402c8057000e00042de8f531f960d3413886e722020b048058405081e0b8c3658fdf1f6a1abc41686f11fda23e43eb8829050209fc1cc83a707520c4c7c09011201a053c02985bf033a1cf410687a68b7b047c02e805900ae16f47e78f55222a3d5a7aac34d1ead16f6041805d00b23d5488b811f00ae16f488ad1010dce131c87ec11b03b213c27aac08300ba016488a834d0b7b09c427c84f31eaa3d3c41690fd223a3d242948f3f05c63d6402883290d820a522dac5b50b7a1912899c6cb0de50d4e05883530225447e0048001223d44c63b787a4a25f0e34209512d80a60672438d12510e1233e48f88f68fb71f6c4678606a257053c0f14873920e21ca894cfb30d5e400637888f90fae20a413f83130e7e400288bd11709e63f1a88ad115222f015c7e784c7225213c43719116a2533f3c2f791179fae445c294873f1fa1445627991149227449c37847df8fbe244a893c8f9224b2484414512382a211e2890c05107a60672416c6cb0d5a001c00090fd0de20314480827f0fc71f8c41640b5846a02d288ec5a522390d2e1a5834708f1447600480010d5a1b2c88e511f8d5a447637890e109ad43a630390e909ad443648388ce9037443440d511b849a18cc23c51198aba42f63f48820915342f445451178d9a439288acf4f069a3f1a889c6e5058544460a781dca21f124412448a5914a443649988dca21706440bf802aa21305ec0c5802a8493193c12451078c9a170a882c4c709e1440e26386e709e143b611790eca20309c437382c4a1ff162c2e450fd8d96439284dc629213543ae11790ea920b24cc4524803920e200a430c91912091fb63f68860a1f7248444350f98dce0b0a87bc9051232222287ac8dd117f24cc45f50f38ffa237a3f4c7e9115121164938844a1e342bc46f48c791ce231a3f3c7e7118543be46388e710d543b632890eb8916092a874c88712422332853c651214d439e42e891d1025439600480010d5a1354871c6f121c3221c49088f8a1bf08c411a8114a1bb217448e8928a1b7429449650d99262248a86bc41b08de0d5a86ac0e30495434e139827508f120463f487fb025d1ff649388108fd71fac3fe42638222098a42dc92710b5434626484cb0c89433e2c185e2a19b05643ac85c4a1970e3417f848d08f14326113823ca18f123c0c2909ca18b092c123848f033910e621c8222a187063411250c18462071413048eb923e20ba08cc1190032046a42ac7ed10a91f563ea88eb0d0d42fe85b87c2a17b242449c50bb8126072411150b9868242de49c885192122142426c933109942d60a7802aa16708c413150b18b161712857c927124942b6499881aa15724ec411c8e7104524c64998930a1531a1c47b891f11d5429e11780e70922092a852c7eb102d428e11380c1047e4286097909f9022249c3fc4249845e061c124509d845e092284dc0a10449426638084730c89) (ReplayFast.packedGroup 6 0x1c47da8553220a1b7c7de523791f21baa909c043242548d625284b8a4671b7c8825231a1f648be47c8680a45b0f84156522b91fe1a02914c6ad0559489e1f081e2a44b07ec7db52238302055a910c6ab0de124ce01d8932a43f1adc26b521d8916427290ac4a704b9481e1c78156a3f30e4c0ab51d98ca2091a8c4c64d22fb170c874c63d0a7d22b6175806f12151bd645688888de710f420b46818dea1a043794927924e3ed286bc8f70dd5435628c80b4a18b12a486b50a3a1c2445284cd1150d5a00fc47c90fb09ad412e2a8904a9267149488e474f8f521d3c3d349278aa23eca48fc0cd0055247632b90b292370f843c549198c96091a485c34f12131b8416049078d5a4612401c8030019046e039811a85870ba416148f584de45f2479c22f218923c624190a289ab12f426a48ef8da247e2437c05d10dd2016168880491cf12148c448e58f5a426246dc0432429236603592068bbb12fc2ee48d780d24762416c267105923562b390e884ab08a412a48838ca24352141c26705050a061338280847f089c11f4239844e08e211dc2270475134e25e84d284af08a412b42538452094a128c22904a10abe13482ae854f09a415344e9897e13a2155c26905550aa613482a884c712b4131414d91060532436c88310d9209644188249033220c40c480d910620323ffc8830ffd21ee473887a9143239c472488191ce22823ecc8810fb11f8644087e08feb22043fa487791b621da3eec8db0fb9225646d8894913f242444f483b921220ea3fdc9090ff51d3648e874c90bb247442e4879924e21e2400c9271001226e493889a90fb24cc43e48639266218a42bc90710ad0e2e483838a91a7241c48d42fd92320bf2456c9191159162648f85888fa7247c3e9474d92161d32343c8f50d0d23464798686916723c434348b191de1a1a315c8d90c5522be46a862a90fb2344315487b91ae18aa43cc8d30c551626457858890ef22cc2c448579162162222fc87d08bd210643c845e907f21ec22f480190ee117a1c5c85707150bf641f82fc8fb3210417e414d90020532006c7d900191f4e3e9800c8fbb1f7400647e18fc200328e8c22f23a146fe03491be858b09c4162518184de46028a2c271228945563d5915484ff1ad413f40f1846203c288bc2d7222d0d4e03a835282af08cc0ab47578f561d5a184c27306110b0613882c0857f09c415f4245845e0912123c22f048d0936117824c853309bc14c429784de0a5a149c26f05250a561378294857b09c415e44e5898a1392380c7ad0e010e5e13a8396852309bc148425f8462097a132c23104c90976118825ca437121c3da511380f2444a880c07d2201486601586970581046e138811b038a0af290bc1bd0055485617a9213827a028a908c64f03390ab6368826922820ab28ddc14f2375483e356920d9116480a905c06f04e20bac1a682c0a4131e243d2520785ea04e4051520580e24412900c62b08be480446b44f1898e13c2901c03f0375233e0cb802101d120be367882f119e4612865c4a92195205e40b845f2403239c43e51ff87320672447c8df0cc10bb603782ed238d20de4408836878b0b441e2482f84d212fc417888f055a13a41f085cd03c50ffe1ff847889ab00ec06284d4a35f1cf4199488ba35e222a8fec6ab0dd547ee01f911521c206ea461c62b1186178a8fcc2d1228202328fbc0a323eb004408b511384e2103c88951f384e2101c37282be858709c416182c107fe0d2a8c5c6512315471e13891c6a3e3237c45bc927116d06ee25e86ad037547be17490f8a3db0174378917323cd479625f91e4a3431b448d0510380fa440a26bc4bd09ad47ae13482ac878b09a436883c4a3d3048404350f984e243e28f3c03103f202228f2c5d509d1478e31588c39186247446a50f9880a43e28f0c0af0c89477e3559184a38f1b948e3490192021fd28b9d1730fe9248632685c49207248448151dd8d6e16a43b2486f859e0f9c437808ca3b7008408e4875926621d422f51d987ca46fa8ebc27121f147563c484168b97011405145c78b8e18bc2e551cf80d2473a8e9c7890bed47463278246878b0f9415643bb878a0eec23c51cfa37a46e4046c2690119473637b870ea3970cd408b51b9a3722252476c92111da1a1a8e4c27105851f7e3ef888a922b247c48a44f18f1213c28a8c0ab026e045a36cc26900ba023636c91508117022c000808ca38f101c16151c5897a00d426b512b841644aa8e1c7fd1039450e1838478910f450c44351c1806a17e28dfc2690db60ab28dec4bf0dae174c2745141920220da402c6d107ca20148a091b0a3770f2c0ce51b991b620d28dbc895235f46bc37551b58c7214f21a4c3490e8546ce196853b01d946c635486f08d371b743c5869b0e6146be46d88fea35b44d447b45f9897a1adc2d184d68bef17dc31b85f8a357183c8d4c58b0be906ee2d284d68007016c0dd80030111469e1f888049203220448086ec8bbb1b5c2ee84e8a34b461402f87f391fe022420cc8db0fe5105e20b84690831468e021813522cd445e1339116900b09a440251a184d20f9c16882ad22821bca8cfc013001e07728cec00f03bd2016368806505590f7e483880487b70f7c23183daa33708a425087c12156094a87cc07d21f146660e386590be9465e0c3864f0b8946562428c8ca327)) (q (ReplayFast.packedGroup 6 0x4f6624f872b217d4f5e25581d504b94f569df93d3a1e6198a9e8c56b279f4efc8798664a79b03f42b582551036199a9e5c7ff11d14f262758506a78f038c12653c58c7a18e42fa53c384aa0c7e40d866286330c7c2298318a783183c9d453bf8906030411f53bd8bf616ba9ddc2b3082d4ee63b187b922764ede2c185ff0b5d4bbe9779358a76b06141ed4edd9dba41741699046a7671b1414c53b1830e47429c0c48f27014ebe98f8828a75b0bec18d53ab8562105a9d4c1870b854e9e0e58222a74b192c86353a3926e1f029d0c72b06814e7e06e8246a73b0ba41ab539b8f9619e29ccc86310b142e639590b90f894e5e1ea876d23fd4e563e684b8a7271b9415f5391816e0912473c2fb11cd4e3e3b183b2a71b164c0ab538b909a210a9b1c44926c54de6250877d26f14e26244843f09714e1e03a82bca6a34d44494538589421f0a9c1c85d07614e060c28244a6ff1b0414a4855868221542af532582b24c9297dc48325f61d8c40c892f26b14df6202807922214dee24484b8a2bb45743e2537983721f148558256a6ef21d44218316a6eb4db41a05373888212e29b8c0790579211e23e8381083e09e41d78847063d4dbe3608292a6db208c429536b853a0cea9b4c7cd26294d9e1d08238a1bb43741d853538aee4d4a9b2d35921b608e28acc48b22b14d8e24584b8a6c3212c8528238a6bf0374876535d8e561f129adc49b0f814d6638687b8908f217442353578ec64cd29aac1590b5914be28a852ea6a7189c33e5351917216ba9a7c2b722f54d363ee88d08e331c6438986a4a6971d6490d534989021d8c3da5347918e178a9a2c51510f94d0e1c683d8a68318e42a1533f8566104299ed0ef07ed4cee2e2863d0a854ce6979852aa66f06342e2533589024c343da53338dc20afa996c49126594cc62c78156a65f206445e532d8c964bb2995c18507b14ca614283d6a64f162c2f953258eb20f62991c29d07e9184632a86110cf14c860c683d8a63f24b4450865ea63b040c12b531ba17a157a98cd187062d20fe1c0829d107e4c5e428833ca2c31df41c09160a62b128c21b84b8915712843e090ab04a9176e081872b0abe229c45587e910f2209449c82570bb61f12989c51526154c4639587c2a61f059c864530da1ba0eca985c7c31152157a984c58b0b814c1e0c9909ca60b21ec49d5303917216aa8b0d1610f894c063be87c0a5ff0e0443a52fd87460c7297ad2f50a594bee23e80cb25f305cc11c461b8c36191c33c485590aa22aa97bd2eb03fd4bd644f8814918f231c49d52f3910224b2978c6c505254bbe495889f0a5d4bb606d824aa5d71ff440452e980a20a42973c4a104ae1f04972c1a30ee61052971c64b21d54b8614982910d12003c1604fa58c96092a771c4a3086a12e275cc7fb10413ad67d28eb900d2019c75a4eb99f4a3b8c0328eb89f4b016c02e805f1f494b7e02e86db011244fc27452dd808e0a5296dd29d075221c285ac073216948062c19200a5b3106447f9220a3b701cc8ed81e6a5af1abc01987f10fde4494475882d0502495c23e82fb110d001e04480070115221e368805d24ae47ac1c08497110d4b563689258910f20044278340837700c48f388870375487e2d4921ea5a700d48d2435580ea0d52968c87510b20eca967c41911fe4b3636886f0a5971b4488a52c990ea210c18d51ff809a0a52259c4b308f11aee35d91fea58f196485947538ea60e5a962c04b098a16fc01584e501a6067a961c873084d49de363805524ed4b0603c840523914afe02886c507a60a5a95ec8c10bbd4ae601792b8a5771b1c02a84e4a57348ac04352b78d9e00cc35792a6a56b1a2c959c30908f14ac601a8088a457106491551e9805e01648f452af829e0f1c0ce50f985ca43e2956c2ef07920a5a955c02f0d96049c95352a9a1c244da953c901010d4a961a69150a5470ce492b48f591ea03a2950c1eb01114a7e1e38296a53b0ea435c82808e03145c380529b871a1052438c871084d451e36a805d024a0ce4043914705554a6619282c30d120a5c14a83b906420d2c23c840305790c9619283c305214a5e37382c0a52b0c8423c5293a1c644da948c06b026a02ac484528f80ca0f948f5528d917222ba945c6c5052d4a2614091270d014a1e93188f8a50b0e342548414a50718b42fa52818d120a5293fc0df0a8149f60e08156a4f7010435d9279074e22343f18280a4f3169426b5277a3920b0414b90cb052949d63638296a4e71b1c14a5271864e0a52937c1ef24db47942ea87db8fb6224a935c06d041e028a934c0470521499e88b86af1225499603782eb0145498e892828082370d3408d526187ca48a292fc18524bb123c92dc651213944a602086af0dde23e487d9125226e44a428d830b2345496635786f0a3ff010426b82810b2a47fa92bc6d105a60aaa913c86507ed151e02e82d323cd15062a086310a8d472e4758909237e008491349098db601a447591cb05550d561aa8908a4ab00ac0e78112a4a7428c499525189561052927c6ad2475479603391e4a49b212441f524b8cc6492643c88dea48f1b941604307860e1a92922c6290145490e2df84e48dff1bfc0568308a483194490e523f8a464472493c9271e9148f6232824aa4731aa43754927924e48e47a4523b911624ca200c40103c50f1603283c4a473) (q (ReplayFast.packedGroup 6 0x45a40079166aa0742cc05594baaa0302dc2a154ff80f20b0287bd0f70e1d53f60be818f005553ee39e8542a9f313642a054a78e1a529aa7bc5a9213153d69f78260a9e71464a5d54f1a15a368a239c4db24090c1e237846508e60c1aa77c46f08ca0f5aa76c10f005553ae0bc802a8eaf0e443ab47df8fbe487aa74c3d707b2014414a54e78c521e92a72c7590f69538e8898356a9c30e3c01554df8eda1e8aa4ac64d09b252542e053759b4612749ba54dd85f6121438680c52912212c440852e87d70cec1f58256a9b712149df90db0f6d5366495889f0a5d535e44d87f8a9ab19441265307831a52c2131c651091e4c1c441909d04c6462ca13c17d0055190e28b8519061118d631a8643284e150aa69d00b1f6a0b347e554d19e963d241668f56a99b4274a66824a860f434c1838478a99f03fc66154cd809603b2a65c24b213a012c8b354c9853a3d2aa63cf491eae0b641668ea3296a3d2aa62c39108f1530e26284c70a0d530607d8254a97f06e412b54bd81fe03f460b54bb84c242cc0398116a97312341dc9294a96f00840f152058a22481428354b580de0af2a59c4d90a7952c626c94af8c3e171aa56c3b908f152ae0c9824ca95303fc2b48130a8e7193ca3954a7818a14be2b4852ea9131c34a4454a5818a04baa51c3030e01524630e9490a943486c0ac87590b8d4ea630f93a8a93f03cc859549d81fa0952a4dc4ab08f149c60269270a933123c98354978372094aa4ac63d0a79524e0c685c6a92313642e3548f8d4a522c15c8412a91b1d6c476548b8f061e1c3525489818a0c6aa43c881109549461c69250a90b123c84e472f818a4f9a396c72d0e5e1a92962c6c325894a66172929891eb015447a51b98db646e26f1c6d11bc502ce11780b2a8170174a055405807250128c5c0112315505e3b79416a8cb193ca3242c580fa0b12a41c6cb24715036355940ca8831ae4a2053b989024ee29e0c58b27814cae2b3852ea653123c995530f88fe4c3a003c02f000d4b2e16892caa56f123499452a385b24ada93cc05d2545100601f927882a7054c20051b3809e46ca0a6c22b029921de26188768b13130c2c448578986215a1c5c26d07151f6613587d885fb09ac17e53f589064fd2980c49b260151563109454a903121c11f52a580ea4a92a3fc13b28514fde36293f6a43f00fc90f537d84164df29acc48526b14bb624892eca60f193c983432585de0c922eec0670bb951f6253891c910708bc44142638462098aa3dc48b04911d4e1e08752a4871b0c921527380aa49ca8c0c055230151e625090ad126251d2a3bc4a727b551d6a3782530ee6068c2fa5473a13a092c055910aa8e306441265417871a064ca0b546f89421f02992c4870ffa42bc8649325243551b60b4946b890e4322a34c7830f0e1c5aa33d0ad1262094c1f487c0a8cb064c3b785c49abf036c9c04d5d81ba4ec2322cd5f1aba191211ec23d04a5518e12a8eb902615186247824882eb029c01b8174a8bf06b4129467b8cae1f4433d545d8cc6516e2de87c0a8b317f486754578a2a18aaa2ac62d0c6e4cde3b79336a8a707142558410a8a31944125544f818608faa26c5d910f1512e1f1833aa30b011c178942c87f700d435691a50d9e1ab48c2803511f223dc87d913509ae17fca0843f987f611541fc42c58dce441432c82c504c14f762c193dd0bc1512601986af23491d4e0a88752a4af017492b54478d5a222c8e046bba1f6449435d524380a6490aa22c2d124514a3e036814f0412078a8dcd1e523724a3aa21c49f068151061d68280a87f184c3d3543d85de0f62a1dc4d90a2150e68a082aaa86f0f94156514f803e453aa1ad435155605a4560543582e605bc5504331809a0cc2a19c051285950c602a942ca3bb01d4a1847df8fbe4772a18c23504620d34089542f8412028a198c6c106620a5233bc6230ced50b6194937ea55b1b14956542b8b7e503a50dc9ad0182286aa14c3510231509e321822f0c6a08d407780e9009e14f2a10c61d0a1d4aae1658086a1bf1b5416692529bd74ab414b83c70b891bd637a91369bc71aa416986ee823b08d411894211bc60d3403a811c9bc71cfca10873321be0dcc09c8d291a9e37ac6f18dc51bb2017416992ab238e1a9c3558dc127ee37ba86fd4210e7e437aa12c2cd1f69437e86f8d291a9e378c6e28dd905a6049c57350df80d6437aa11c4870f6d508639f8dd90e6635bc2a98deaa52f01f494b51c78d5e0b649554803a38e17d20bac80302e9507e43a88dca5bf07cc2ea92dea83b1e2420a53b982de4ee2a0dc6cf24a550663118c74a82f10c41ec53eb80a24faaa0ac5cd2821504e0658aeea56f017c95b541180be13a2a07c3d3033d503636686f0a5b34b64043540b859e07f404454098d261c72a02d40504fd501e2949136a80b20ac20c8006a80745cc88a5401813e142a9ffc1ad04a14ff63e283ed06791f6e2e987db23794fee373807d24ed4fe60c9818708994fde1e48292a7eb032c11f47178e221c5c35253f38cb21e240ec85f48dfb1eb437e86448167193c05980ab0c8a119c12553f18ae6137428853ef83a2075c01553ed844e21e29f5c3d327654fa626284c90a794f9e0428132a7cb0bec07f93d8a7c712ac32c81d904c14f8625581c504b94f7e32c81c704bd4f762ae87e911894f6e32c81c704c1) (ReplayFast.packedGroup 6 0x11a41858eab1f9e1dec7ca8be323ee23643f5477b80fe31bc14e8399078e1dec7d64f95891a3dec0b48d070ede3f541ee87af06523f42257c431095d20f61b6837106a620f42558cf3199631bc14e8fc52b4e31bc1a984ab19e60a747e28423170e1254a8d82091f2a0fa4acd551b98de0d4c2558cf3053a3f142118b8708d2123408f83d5051603fc7a582592b4520f61b88ccb06a61254234811f186212bc07d94c1103a2084411836d0ff624ec637883d170e0214aad84172a36569c75f555b8ee64d7241ec7fd107a52a40ac818528d62f8aa54c629044920f63fe8353092a11a4246807f025202dc9c08be3090e4c94a2787c71a061c6caad47eb86a612ac6378b87010a33cc14e830b07321fac07f8f630ef63db23f5cc6f170e021414e841d091a09dc1e382dd29aa20f468187eb295116462c887810ed21d5aa64c0fb299157362228b8686a70d741a955cb915657267ec83e71fd1571e3199484ab8b185c2fb55c3871a104294ac0b72529570649787b8ab2f03fc7af54c784c201cc85951f7891a063c0708244a3bb028c42980450489446e491893126013aa631b8260924b45ac12e48538086028a1a9c35310a6110421882e918de332c08f82bd270e01e412e8c3101f635c48ee94b9298d214e1a984311d511dee24b95632b36214c3bd87eb12493aae24b95969d533aac75483530882332c679829d023e11145c380851d7a446c61895c101f63d2a88dd11b24d601b4008801323ee078aae0c06b0226004446c55bf810a3af2755c44306a53aa61a9844118dd3a967528ea905ae3aaaadece371d120b5c70655bb9c6e3a2416d8d44ab731b94adbc075058156d604284231d7d3a8675095b12a2156ce49a9300ab630fa47af4ef181f63bc2ad7c06b22d556b67cb8ebf233e01b405155aba902427c094558fab1e2082aa2c4a1260206e4aa255a9ab520b541678facab533af41648ebaab4f569c16882cf1d91569e7e782db1d790d4e1b88352ab4b1fac42955a3843e01ac92252f7890e4bdc86455a1877a11e2acac863101d47de32c94baa23709741dfc06b23ed0d4e1b6848d023e2a1c5418ccb077e30c424e80fb06a6565414d95a1071a446c5f191dd2a72530440e8821264a214419d834305f21eec146948b1bee11e288dc48d045e06141ea83270642446aad0cccb01f631bc67994b5057a4e1c03c8ea1037234247a3c6172aed3a867508f4505b63d1aacac3bf199630c407d849d2b2a33cc1c6841308221dcc0d182572b3f208c49d935cab2b0db46378ccb053a0efc61880fb023e3bc608c8f4a86a7332c61880fb18de123408f8b87010a3bc414d91dd2b3e0e34aca8d2b06a63a8aacfcc6f19e655be21195109de32e1c2468ef1071a1044a8d8d2b1d4634a423c80730602044aa8dc48d00da55bc0514ef198de332c679951b29910efe6658ef1077e0e340e29453082a0a6c3b99599893e566a1dfcef106da31bc6658cf3053a125c1df938701e234243be959a877f0db46378ccb19e60a74118848d2b32567c19083291b8e3f4423c87af077e3f52acfccf3053a3f147d6959d85ae3f3aacdc72b2ac642dc3e2559999e6125c637829d2b2f558c85b9310aa330b5c7d65295a14a5202778c36d18de047c5c380852a324a547784ead8e5603fc7565295871a5654118848d1a564a548c85595891a4994ab7c28b2add3bc66378ccb19e64ccca5a84230e563bc2a8cc23115062a1c2469519071a104ca9c828d2915564e246828b031e0f52a8cc36d199631bc5c3951919e547768ee8d6eab2301d403c8f42ab1f2144ab1558d80da078aac5c86707f10d4e1a98478ab131f1c25c4809916e2022ac3c06f2391561600c80eaa67f075499f50cf8bfe433a492c6af01fe04a4375912712490fd64268863067a1eec1fa5583909a558e3959562ab031e240ec8414aaff068c13054ab8c9e52aaabec931262155ee29387b6aaf31ddc3bd90d78faa435aabbd39322020af403c85f6aac703fc1a150cb871a0a3486587ab2ac555d60d9877d07f155cea5a8ed2a677193499d55718676116c1f9556f808a0f52ab6c125202955ae4248820aad33024a608c88aacf185c3d45565a3865302ab1c38d219612a43d6948eaac3185c0e3821eaabf49cc1ed555d8ede06341ed555b80fe518c2b285410a061e9c3a187730e3e1f12aacc6290f51555e07d83eaaaab470ca275553a3865272aa8c28707b5553e035807304390ac61588412aa9b072c27685f6aa9724ac9ac5549a15a52729dac2770eb24ed2aa3d46f2a8b42ac12952e5a8de4b9412955438c5e18f42a25541895a03c2a9fc27707b554f613a94e0a0ef14a483b553ba1b652029a0c62d268154e63d6830308f10a36246828d0eda0f5a1f5c229215a21341f58874aa6f5304a9655358ee6539a90bc1c3242d535607394d4aa672e8407d8bc8aa630a747b5481190222082a97c7170e8554b660493bf174154ae64493bf1791541ea838c9eaa5306f499855278c1e162c8cb5525a4be340aa91c4872a1a4322a76c33b08b60ff27cfc11129d93e6e7cc8f9b0a9e3e7aa90c8292a3f4bcca53551d8ca2340a9e3c18f278d546e6658cf318de4e1ca8cc4232a1d545e3e38828aa2b03eca89c49d04a954467a693871f89543e14e8fc4aa1b436c90d550b90922052a84d5032701541e9df8bdaaa0b)))) (q (q (ReplayFast.packedGroup 6 0x6ac14e84232ae1559e62484a3193e0a74ab7555786a64d342478ea12aad04be1bb8353015a4d34888848f1d420d4c24f95571d720bec0978bf9010a52f409495a51f2d04be07d8da310421fec428812f06821594ab2c71f0e853ae624f8c09189203ecab480851d71555e1a98b6b2a7f2d4c17d80fb0e564dd29cbc2fb1f294d36247818527024e242348377272d44461a980ad091e3a848888c89018a333405b8485182e1d6408f8119297a4d3418987b92a6f248ca6cd0ad299f1284a4e534d8ca209349f58f48a22302b49a68651222233329a6c37718aa02b42478ea1182e12848638b75010a305ca5e949d1d733ae4094511186a632243ac870d29b24d62152d50b063502b615280ad17c51ad614d8412854b02b42448bc906a62eec15284a7222212e2152c0ad1792127c1a98bbb05f62e84a60882110a23e5a056c22706a60e640568ccb194e121c06093bf01fe1ad2151c2a505464d320eec07303b94db6a9f8314815b4db405650b185f60c5241ec60d216102b641e8489015a1f34a67838d07b205643d18773090e432424f880f12624d72a67c489107a0ddc0568227090e54dc06082fb277e203c40a8849062a09dc1eb837f10ea125c6338b7f010a533cad5553786a62dac6248c9f010a108c14e9537090e203c41c90c905ba54fe0ac953eaa6f125cac1552b80d6028a41ec4890f9a20f4a9555338cb20992a95c7cd06a654ac409808316ea122405683d902b212e498a84a706ee330c60b8c5503564dee211808503fd4db61a9937b26d9544617d93bf101e541e4268f96a6f7122405683530f9a3b8c25c846906ee53a4346868929be559c3c540ada6f602b45f153a19e123d348b4800f22fd4dee0568353194e332c9bd80c10906089c1cc93bf0d6b127c17d880f102a213443a87fb10920d0419d826d02520c6c18a87290e46017416586b500660a0441388eb23d60e2454287d4a6f702b407f8ccaa6db329c9df880f109a329c665919f85f63e5e24f80ff27413b8625390b29dab193429e40ad815a3b541a98ee117763e5c888c7c727c93e5e253937a9f2b12149ac918729113b860568ee11da93dae32c81d904c93b8625384890972127c3ac87c7243655f449140ad9daa129c056875906a62dd45e48c892a56030440988b906ee315404295ab01e61dbc5e48b7519a23e540b4865904ca068c0ec92f70846330a76acee1015a127c7b582fb09121d647cb84b90f8e54345d095331daa555c5ed4f9789464db41a98ee10946541c23480ad093e3dac17d8489168a2e84a998485045206acab28f971e9a1db48cf807322220ddc14a83d4a6db3b840568377093e3dac0608483044e0d4ca8382fb2a6e4db414e94bd02525444042956516a53dae1a98b6b177655a440e87fd28da1dbc6574ee189121d641a98ee10f8e3dac25c5589a14a24ea056c37701593b5624f8ba10fd6530414d8ed4aa1b54349df5557890a0becaab892329c95596a2594c0aa5b542c18a544b903a2084400885128953dae2518f6a846b2064ae040ad891208d40564ee7818256aa770cbc92a1a54aa056d5cd09120d4c056838d09460f5477080f31dce54b4104919126d954b61c695c31e8756e420a4ee7982e1284aea4ee1ab9a0d4c7708ee71e864db624f8c4917562fe4ab293be9e873d247a682d71ead3b9e24480ad09460d4c3ac953301f654b440c892f2b12486a770c3532b693b569b6833a9d4f3b8476a82d71dcd02b608f8119015a0d4ca5e95d72a0e3a9c15e93931e9a56c4ac84ea79dfa3d2c14e95d0815b12240568235894e4e52056c11f06a657342448f431d4e0e341ea818922fe03a411a80ad08f252f46b84f6b9986305cacd952a9d4f5734a5e811f06a602dcaeb9507092e54dc0948f6b0022003c0898ea69ed702dc1a995d72a0e125ca9b8129023e45fc07480191d4f0af403f8353073257640198ea71ee63dac16c86d10d5e4a1c37855d980fe0d4c7538f64aa6f1fe43fe87f7215a54daaebccc3093657527a1c11f06a657342448469092a128c1ea818922fe03a400c82bd1e8652f4aea83530946541c7538f4cabab305ca9591c304a93d0e251811f06a65734244846907aa06240748019057a45fc10494bd1e923d347a58f4307ca0b2463355cd86a61224362829507a6004c00780472b9a4e52ae9c63f0c66170aae8cc4901822eaaadacc17094256d2954c5292551541ea838c292b9f203c7b6c49f215a5302753c4971d4e31245d58bf9090e4efc17d83eb101d3a9e14e8f6d05b63a9aae6c4a3094e56fe112821b0c2e079aadacc172a56203c85694bd04a9568e2b495a2ab4f1b943d155a381fe04baacdc4992aa54bae9758206ab0b214c021958491f7218447d558f82d24322aadc2cd1f89551e15d8356aa3731bc5c395b519e54cce0e4934e9f2b2dd46688bc919a63ab60b493b69d57005c01481989d43129c25c483d88d212e23f5c4a1071a104cae187730346551a11dc0c304751dee31c80d101690d4e1ae8352895f121ca27435386a60dc4257877b0806110c6658c6f26664e1ca5a95cd010a3ab23bdc36d095e0a6c1b88ccb06a612543bd8c312b1e53023bdcc6f0536332c2558cf327264e1c15e94b500f203fc75044af907a110c41e837119960d4c63784af095633cc14e8445170e56fc2228b8718de0d4c2558cf3053a) (ReplayFast.packedGroup 6 0x4ed4863862d2166535c2478fa8a9af2a0c543838f2bc23e7c3ac953ea76b0d4c679849b015a08f425693db1a121df46538be3283a03049df8931102a20643e287fb113e24bca6b8f02a6f718a42884fa7a3ba0444036825c8fd7461c02383d4847b3e9c218937b015a0d8c9c680ad1f4e12a41c68353276a30c4056838d0952123c117914329320d4c11e848f045e02b4254838d023e1fac15b91dd2b4a34ac1a5423d894212a41c687c7170e2a0c54395d51a0e53a4a6f87a90ee61e242fd823d1a114ed66188ca7276a2e1aa0ec80f2a5d4ed62508be3277e203c856945f04a634240d1941ca6f74e347d38c3115062a1c05684a9071a4dec5f1822f091e4ca48a195d4a6f712841a98ca72aa64efa7d4c18523fe4e027d3d5ad19e64ed4ad68fa92bba110c7d38c31083a52645c38c6f2b4a341c0d58f55103a207c857808326f608140ac85a7290a4d64a8e55dd888a4ed2ad6c4412769566e40793beaa5f4efc5f145338a664bcc4145175823e03bc8ba8f08a76b4e3461880ad06c64e349da952f19e5559e08f8123024a3c24ac88ebeaa5f539408f8b8718de06ac04295aca9cb33cc5c3842318dd4ed67d4938d186233cc24c925f1a060d4c653818529ca068c129881d108a42bc88893b526b15396314821e9f530d4c7d4938d86ce02b27d4cca719e630c4acd8be29f4f0d4c6534eeb85a23baa7a2cd410f5e34f2781c1330aa604a2451c30501a643523ffc0c5294e15a445187ff27cd3ade1a9811f271a06cc75b8f451e064f1c2b980a31f5201c42a88fa69e07047c6819193018a3c0aa6bc445090a33cc5418a8700fe126c31494a71a0615cc287851109b6535c3e387c129ca54d2a6bc5730c521114aac87a70ed21b8caee952ea88749cc2a0538d815a12b45438d090cb20994079938d1a06529ca6b9442a71b12b432c82650222043c9e39567005605f49c655e98c16162caf3c4d9220d57960ea934eabc754846815567871e11c413a851b278e559c7cf428f831e0a3c1ed55e1871e09d46538a871f3e4f1c68195dfaa3e4d62aeeca83150e1cb28c3c3d52a0e0a5218ed1870639576e06095ab11e201fc2b295d98c52143aaebc77d0f8957561c6876d0ed2523a8a1c7ad228557462c5860b2b9b1934ae0c4d90b81566eacd93beab7307540e7802aab6b1264a4e43ef893651bc1f78252a98b1eaca6255b1809601341ed4ec99d923af41668ebaab07003c08b5175a2ea2eec0618caa815b02b4ac18443023e0d4c1be55a5970e0214637559190a6010c00c80e8ab0711040565175818245d29e3c651091e4f1aac0c3e9040155f6856884d04af095c19d81a30536104211ec583035a08f2ab8c81f0106080aa13d499091e08bc328925f1106462ca139484aadf1d640ac93b6aad312acac04a9195222a540155567845e43443288a94a11b1dbc327908ca3ff541c8ff83d4aaaf14642b98542815b02b4aab83530f8e332cab2d3e5194d555e3e680aca5cb1284856893125c9541e1ea86c507b104be2558412815b02b4a83849f06a604bc65382fb01fe52ac85c553f891e063c1ed804d0489529603d81e2815b541c0568353025e329c3ac94a50eb20bec7ca849f29321d642478b871a06341c32880ff213a05647cb90b9109e1dcc45b93b7287e3422a92c485063653068c387b8a67f12ac99f549b871a526a83dd07b2981541e0978ccaa97b1d64a55c7730f45529605683531996329c17d8f952a49510e2b494a4a11b064c41e507b9046117a75cd507108504be75c80ad025e114c2478ea120f642341bb80ad091e3a841a984b917f2305c23484a329d230a4344829d08460afc7e2508d86ee02b424784b9211a03ec056848f1d42127c75c82fb025e114c83d846909460f5ca608277103a208440f8485108a21444339111062a510c05b90eca11b02b42478ea1025e114c75c907b06ee02b42478c55010a423425c5111818a1c3418c508d88d2128c1ec8cc302b206ac7aa842303ff207c04181fea0f754fc5ba4eb986a602b4097845316d632242478ea11812127407d95691042207c42888671d720ddc24e8c492ade327c1c683d728660f6275cc353015a123c750812f08a62dac1bb83531912302424e9569104624ec40f88671042214407d80ad091e3ae462480b7010a55bca318c9f0aca0e341eb94e924e61a9c2a0874319561c7c293852506861f1483d908d053e23ba229d32908d24e22097c12f0e06444422982fb090a4d34a838922a69b1d643dc4453a22202b42478ea1093e04bc3818353269a1d646048b6b01f655a440e8821103e42bc42887e7297a02dca558caf0f721ecc229833b06820a6c3dd9557193e0a741bb8c48aaaf0e3425184132b861e240d190cf196152f688880ad091e3a841a9934d16d60ddc75c42f98c8611e2097c0ad091e04bc05b94ab22221d64750849f2aae0be417d80c52aca30e461a8651049a0564a5e8f972172213c3b988b7276e50fc61d5565825e0be4062911105f602b4aab837701f6127c6d188210ff621441a0871f0e86159409880850ae631d2a21cc752ade33e217cc0ad2222555c24f812f06a602b42478ea12ad2207c433882110a21fec40e90af181203ec3ac822f06ee312404281310aca559cab78c9f071a0be4ab2944285f3159405b82f908a611e43dc86330c82149c2a18caaaadf)) (q (ReplayFast.packedGroup 6 0x6400780e89def3bdc332569b8dce1a92b4ccc972a8a3292b4bd1130be15a5624190c8ad27516c3325691830a0892b47c021002603b2b46c5291e1d5a2e30f850e871f163c1c7549b8462526ab44d4fd21395a1e360871cad0b56c48b35683955e180c592507d8b2641f2b40d6811706180468256818c0617f45c2567fa60233bab3ecaa30c062b6ab3dc48f031e013c12256798f360f72b3bc48f2a7a0f641eb826f29f959d6328853ca9d709bc13882f6a95b030c5c8543d985630049fa8b98a447301c3868c3281b30364015438f871e488aa04c49d189d49f636092dca0fb0e3c93e50778d12502218fc31f04a141b6a1e8faea0c7060401541138022003c089505ba0ee41f2826c04b29d541169d78bb2a0873d347ef81231e113bb677690431e1e048476250438246049474d4ef79036094a776cf531dfa049c7514ee5863e094a76dc3c329593a9e76d8eed1dca0b3416c8ea69ddb3b6c16d82d11d4d3b9676b82d3207d3b6e76d8ee505920b547534ee5a0c60b2c7764edba09a41141678eda9db33bdc76c82cd05b23b9276cced905a6410a77bd05b1dee0b2c8365673838e18542f9567180e601d4ae1566f891e08bca70d0d329c211e2b36c0dd28a159ae3869524acd3199440d8254accf12749e149d793da20a44eb566591ce3002991c4972645598e3178156acc3121464054b7803252da977c70d090a4bbab2fcb6310522e02b2ec64f25d9596e00d800f033d535e3b394d6acb341443dd9054acaf211418b565585f60cf2b29d27326de59468c78540ac9f249c0a2538ba7160c5ab26c3812c35592e0e482b7082d59268c792e904894f0632793c0ac8f193c1254f67ac223d9c35241ddac760772aa9d55318dd591632785c2ac8703840c18244ab070044ac15641841e0982b1fd52f2b1958f602380a2ac77008400d81129ecf453c01281129d4b3a9416d8f669ee73d947b982d91d4958e60118114a8c71274a31561981fe586297cc47f25f158de13c8c6eac6b0af4a5a80790435588e32881832c450cfe85b833eac671dbc9905631839601ac11154f58cb253d2b17c43f030a4e049c4846923fd57be021821aa49b089caf7924d0471535624894d4a8e3193c24880e128e158b614e94b51fb1575e24d95d697d3059c5f4550f883e543ab15c659235158a6978936f231e46049749174ac4f09e47e141ff83fe094ab12c4630495588e071824691cb071410f46fd8dfa2392b10c9310f814c369869616ac3f1e04b0f47198f021e1438c561f8f0a1c5a3aac6e30ea953ce31c94f2ac3b05bc9db56038d12580aaf6c7c50ee657b2b0dc2fb08fa2002b0cc72b0abd585e24087b8ac2b10841d95613802200840ce43a3908a20041d183168d6b2074410880110a20dfc35a833aaaab5554a4e561180460074089560f8042006c08b560d88420fda97fc49725fd439e23f95db21ce4e3ab05d4d9101d457e1c083b0a2bb126caeb877d0366457a1fec49b22ba0ff2b04c76302de4cd2b03c421075d50ee30e943aa69b1c0c9a655f1a192486c0ac95f097d305bc5f45605abb6436c9a456038d161cc2b00c6170f121e9aaf6c45b06fe57b22afc5150ad2157aaffc1b31e8557f61c98414abf7248c407847f21920e9490d55f9834657e29c1d38310814ffe07e93feabf3188410f55f7a1ce08e2afac1191df93dae2558f6aa49b0e9c1ce924d062957be23e95eeabe721744204817902e08e21d0c3a1062957c63ac883c9f2f213c7cb48cf8096233aaeec4872bb957be407881510ea21248aa55ed88260a6c19e515588b60e6c18a4f4389361df48af930088af4f840e28f4328a50e561ca876722a90d0e0b392f6867f0d0c22b833eabd71e240e691d5252e5712a7cc57329f13d9e16a8f66abc3579c31e9000aafb1274abe55dd8ffa42bc86483ab24354e3e0b9938eabb711fc0b990c8a6af05cc9ab55c1808a065aa4bc499292d56b69348ef2ab4b0b64840527580aa49d2ab3c81310ba0ebaaadc06b022d554e679841f19c154fe87383b2aa5f004c00d80a2a9af1dac3525467883e419a11ac487046a5202a1ed55b1fc5509e26584c50b815076a1e83dca76b0aec8a7538d87b201441eb4f038032003c0764eb7804a005c07443538942094a131c4a128cd08f62508254815b3adc218811f015a08f4781848f276a3adc2218fa729320d4c9c68231150e2a0c6798b872b4a31bc68387ff1a06098c32c8d090efa17fc76887971d8d3c0e9c68eb708864ed41a980ad047a12b467995a517c6535c24d941d01824efc0798931102a42cc3fd86591e06575c68453b5888a3ada7d3c4ad1f4d45d632685450c7a172275bc0ad1d6e0e3411e942706a64ed4af2938d170e45d43ff951b86c631baa13d38d015a08f41a98be3277e205444f94a71a061fec40780c1044e3adc9f18d09276a12b41b194d72b4a03cc09990b30a9a18dc316887d0b06341c3b7861d2b810d4e1a9938d194d4ed675b838d271a08f41a990c127c20714a29862d01e60b1465390c72bb62f8a75bc0ad06c63ada8baca871506509c6814eb7847a08c405684ad276a4e34a728dcb06a6329c8ba848f21a6047c5c38cf32b4a546c8ee811100da3ada8bac353271a53948ba85731fbe559ca6b551dab22028ca6fc0490a81535ead28ee717c54ed60568363271a02b411e84ad06a6) (q (ReplayFast.packedGroup 6 0x13a41f083350b9a153c8a891db1a6e04eca5d824b2396008411288f51ad31d043d448f580aa50aa29dc6c7098a0bc46e587ad0c8211dc31d863304de14ec6978d350eaa350c1f388f509ea34e43d296ef0d920bc4163836d0e7a46049f58d3d0732348c8d881fb258623f26acd41d06da460247ac63b0d8e09bc26286330f5a190423b875509ea1e9a29dd6ef058e23d46b48e131cb6017419490770e7e14ec7298d59024e4ae26b4c8f51b961b1c26287ad0c8211dc31d863304de1d5427a87f10e7a1e9a3f8ce1b0fe240c247ac2c71b96000c6d384f52dde1b7c31d86c704de131431987ad0c8211dc3aa807b0d521b2447a88351b8d23d635496ef0d9238847488e7d00ba07f48d8943911fe0ce420c8d850a8e001c0458d9f11ea35a26d3c6a9058e372cb7786c90006384c41a8e610dba39746d388f711fe23ac20c92791af201cc6d48e5703fa151c003808b1b22356447ac11f064e02ac47a4da98f1e1e4cb7d4da7adde1b248d84835a2821b62419c02f024e021a001c2f1058e1eac23684710822000c6988e0f1c5a36a402e86d1106638d441a8e25222a23fc46b84191c4e4ac437181f30f16179c71548d78da2017447b88ff11d644d420c91bf09d206cc95848359c5a1b443d6864108ee18ec319826f098a1b1cb7787550dba389c718883511ee44d48f28e2b0a9e13fc714483585e234c471686d1058e21bc7198835065246c4717486f8da2488241ac63b04de131431987ad0c8211dc36387551c4e4fac6c6803125be1e3c715483385e2000c6988e0f00ba36a471682c7234e20d4475841911ee0db4a068e3327d6363401892a087cb00bc354940680070b1c00183e5106638646da805d0db207c441a841910de4ac4723486f9c3207c41b69181073221ba419c00307ca0b1c1b6868111ee23f447f88eb10e6106436c8da700b60fa40f8842725620e648c08e108fe301748d043e585e234ec6978d2500ca4682001c47108da104417882c700060f9469d8d2f1a4a350c36883c50dc623acb7788f7222a34ca1f2c4c70f5a19043d584770c7618cc13788331b4e388402d81f10dc61d54b77878b0d8a38442f38e1f2562385c1f287f09067017441986c90dc644cc743483380ba131c3d687ab04de5bbc35286a70d8a20cc6d7878b0bce235a6d7d4371b79235e368805d286e1bc46d58dbb1b660f9447c48338f5636d47438e471d0a07c43c580350112179c3f88e7507cb43ec8e043df8bce1e2a001c47108da104417882c71b625bbc75a83df000634ec69792611a65000e1ef800323c50f7e3d58db51b7a36bc6d596eb0f16173427491ad120d000e1f281f10006235c1e28e5880071eac419883507be106400180890b9a00d43c58e4ea3c738646d38e131c2207c435692d29b630bc475a82c70d9236c470c8d2f1b4e384c71086dd1c3a478c3f78419226a23fc8f292211c2e1e3c70f51e383e2001c0448d53006a00c41938e111b164fac70f92210a9e23dc70a913509fe479470b4db18d920bc475a82c71b621b747438d43226736f41e281f1106a23ac20c88f7000e02249108d6900623a5419393eb1b3d36c634482f11d6a0b1cb7c83e51a4a344c6da8daf1b7215646b6913311f223dc47f90fb226a106436d854f0aaa36c409d91e31b560154b6996fd000e352c05583270a7203b2b7ec1fd03ee36cc2dc8d88ada70154272853909fe352c6d981fd000d478e35680352da6135c2c191e3219d5bee73187af1cbd5be616386c923d623ac47b8835083220cc439868922660db417882c70d0234ec0f8842701120e640168298a26736d48998db8adef1b8c2f7878aadeb37540348dc6ade71b7c39856f1841245bab77c7ad0f5609bc26286c70d495bb635885a30a46134ab75c6cf0da2384a37ac6ad0d5639322b7c5230d661bd42b756e9a36e4792b73c7cd088248d2b72c48b04895b8e2e986d70efd5b861d587dea1d3193487485c8adbf0f1c8c754398da250e2b6ecec905b20b4c7d6559f893e567c6d156db8ffa42bc45096d98342486ab6bc16928d643ccb6756d58cae129c130557183563d542109570850700f435c8282a9ff013419382e3052a1a24a7f56d3806a0b6c36787f3222946e616491b8ada303742a052ab80664aaa8a6c32724e51b6e36d914cad9f17f433156cd8c9a1512b65c6470b815b262459646ad8f18f431885c0ad8b0a747ec56c38c9a1702b60d1f10cc153d625394f4ad7f06ac24c8ee4ad7b11243e695588f9f189c3e751c3a8d6470c12955ff870257fa990c38d085e4c82b5dd6532d7309e47da5351a6921d8c9a84f7388fe4322752cea51ee55ade24f945ca3930a44149800f0d12472248bc9170efd114e21f8452ad6b112caac53a98c9e4ea2a24c2d92891462e117918aa97f1264a5f55c789163a82a94c17b2a514c4624f9310a82f123ca0b5441807a5102443c2d3110d4b5e16992d6905f01a4417483f892e20fa8e5c0732395458624d91608bb712842ed525580e649524f8c22f078e571c76d497993e218044bc56b3893632f23ebc7d70cc5418e3b784df20c61712b58c4850f695abe241823ead5b118420a56ab90522ecab54c6e30f155576222955ca43309c490c507d82f241f276ac5b91da95a9e07d9666a1b7436c41456a580f245e2b51c82915e95a8665e954519915a7e46f8664ad3b) (ReplayFast.packedGroup 6 0x28143a087a6940b28146f24a138aaa21f2502ce7d140a284c16d85050e821ce46d78d4494271d0471b87bb0e7238c2502c6ad0dae159425f8003222a23e447b90fb11d644d42ee8a051a2e14146988035282244742ec851510fa237433087750efa46fc6878e370e761cd433a8e2f1c62284c37b88ec9a1f1eec6dc4a058dae445447b91350bba1ab472c88f921f63a4c3dd8dfd0dae445447c90fb11ee44d42ee86ad1cb23a4c3dd85050aca12fc001873b0cea281488a88f90d5a000c6878d3d1c2e1e646a04a058dae445447b913511f21ab425f94110eea1c8447687cd14093a4e6dc8e930e6a37b2749c7391d2536e63e3800308ce15ec2828e7f246a1cfc39c8e8b1b72387469f94ff07ca359273fc7c918dd39f63a08e510f76398639c8e4a9c2f1bdc3a288ed04d609b450987bd1c2d396603488ee9b67011c72286ad0dae18cc31f82f30b8239ec37588f911ee43ec89a921f0bba36546d983c72de1389e028929e9c4338bc16d8d3c9c2f1ec4a0f865e8db30b3c36c4e138a5219126d8ce511cfe470474c4daf8f7634fa6d4c0030c8218cc29f83310a7935e67298d790aa639726c0c54f1b01369e6dc85591ad935ae1b992729ab3000c3208633286245342a14d358e7e392241bc7411a890abe41b82ae87bf1eac37183de9a2b016c0f892b092131a048b992b08e9b438490f47259c5a389471994f71b19161e01a923e8a771eb43d584c72d35103e3958cc887c717ac1f143e78e0a0014476400385c6000a1f1c7ab0dca103c3c542a99c8a1e3c727400385de000a116c051255d053691891c0814b1ab48e240578f5a5bca001cde51b96000c17882c708da11c429d822d1a5e34cc36886ad014a34d40a6800100c6348402b84131a860f9c37682f11a861ab436882c70f5623e447b90fb11d62454154833507c617342f4877f1a721d148fd8d4109ae348c3628da687c701ec35682f108ce18cc1f18d37027613e48a8824b022e1e940088021296e135c1128595281d0f8e17882c724a6447468f851b051301341938287826e459a0a6c2f1014a34d436882c70f56053447b88eb011a47ac6a183e12ded053635686d1058e1bb2052c2f1058e241c356806911de350c25e86d104d2343c0d188f911ee23fc87d88eb226a0aac8f584e9066a0f841f185cd0d3634fc2ac85550a9e1c946908d3711da01cc8a8813b1212161c68f80a500761f7489b9457115e053490f874c845b14ec6e5800303460b1c14384bf0d9e017c6e880350d5a0fec48388f911ee23fc87d88eb226a471489b84e90b06145411588af0fce178c36c8dc6845708ac1168d1504d21f72143c53b1b96000c163826f050e384402e91a11c761eac72787f30bde1b8c353922d0f150a1e6e58003058e1ab41438d6b051243ec47c86f1259a5bac02b8e2085130b1c0018dcb050e35ac35691c50b2a0a2420c88ff0de24b343418e1f1b5e5b846c54289858e000c6e582871ad60a246ac8da91c3e487c6c54da98d5a1eac02e82ad25620f840fb8da91b2217acb5442898d5a00d48e28595058e000c6e582871ad609bc028814f1b5e0174a0582ad25620f840f4819d051237543d6864108ee18ec31984c7294a1d542f48e7c9b5f053c02887ad0c8211dc31d863304de384c70f8e21098e47043aa8e170c520a240ce4d6b8d5a11b423887730d9a104c37888f911ee43ec47586d91c26387c03d91c1243e385c6c585e9029e08340f142878d5a00d416387ad0f561b146b586cd0de223e447b88ff21f623ac20c91c5226e1b642ca851b0ee20a1c14283d30e3a362c70d81f707ca02240458d5300b2047c8b38d729ad71b1435687ad0c821eac23b863b0c6609bc6b584c70d4a1d5436486f111f223fc87d8419238a35646d3c59507a61dc26b5c6ad006a384c73092cd11fe1064a05878f1cad35667108d9f00ba07dc95847f38f5a190423b863b0c66393c71d84c70ea914ee6e5853b1b4e35646b587f30b7e36ba6b5c53b1ab21ea427382f10e82143a3f9c05f058e1fcc70b8d8b2456479a3f9cda900be5bbc1638d6b0fe600c46ca8d93239e367c36e854f1b3535ae6d496ef00aa389c0188db11b2a05041938539239e459c6cf8d6b0dba15646cd4e2780be1fca6d7c4e70d8e015417884e50ae6143a6d4c1fd03ee36526c2c6a92349356629d8da700be1b1c6e58003058e1eac6ac8d851b52387c2db877107a636bc6c54da9adde1b7471086c90d8e015432086330d5648843a288f9121e36a427284ff1c2a15446b9835100e6454439985429b5316542dc87650756362a6c2ce1d0a9e13fc70a4d598a765bbc0018d850dba17ac3c782c708ce11c46d48d589b6300bc0188d489b535bbc364814f041a13fc6d48e6d1cde15643558d7b00e620ba6d4cda911ee48842a78e8e9b5323ac8df855107c2153c0f180731b01361629d8da700be139cb7786c91b96000c163846708e21ba46d48db11d2a488447b913509d2173439c8e7106da0de42a891811b0a0f6410691ca9b631b1c3d585b70ee20f4c6cf8daf806207dc3f9c7f30d0136a602f91a09b4f14ec1788dcb000634bc0348da71b521e3c8d08d429b535bbc1788d410d5601a427f88ef1a6e350c2a786dd1a7d369e03482f12dde1b2416384670c7611b43198d39239e350c36e8d3f0ab21a0469088f700e623ac89a91bf0556))))) (q (q (q (ReplayFast.packedGroup 6 0x144001863325d2066c0ce92ed2a5d085e001800909ce389c1e386c125d2358c283850b042e176406d819a89d308ac0048da909ce000c3198c71027e13a41e382170a164ba40cd92ed0bb113a6115813f001236a400192bf00a2139c274876318b2184c311862918e631d45ac87c92dae2e9c285862318ea283437a856b15d11bd62338633012259dc066824a89d308ac09f8003001236a495f84e71a36142c74282150d9e2d642748e8d0662494c6b344e98d5a1b3c37788f911ee43ec89a923f0002152427484018b064a349db413f801204fa115c0091b52139c0018d930d3610041158c710dea365428485a305e6367237ac0030f3a36743b18c590f3e188c2208e7f1b4110060048d930c6618fc2e486c508011a6e00185230a4a36641988d48845700246d48d93045610060018d97283649c46a4422b8006119c31984710c7e1b0436295071b3236742e4852318e21d8c62c413f89ce141a004c0030f5608ac2fd80091bca1b3c09f86c5257e574c3b883990792374435683fb222a47ec47b88fd1b1a348c475913510e6011c8f28d890802367c8898d8b00d20ab415586db07c20cd42e6869b0e56366a200c6cf23ca362403685fb09ce12fc3d687ab0c7618fc3b985d31cb217c45088a0f1b1615fc8a480a31b3607a43909579084d04fe6f286cf001208ac2fd84e70c6618fc2e086f5027e393437888f7226a47946d587db0b4e363c200850c8fb739342fd863f0c661704001846708e2143402384011b1e34444618e24827f08ac2fd863f0c6617046f286cf0012139c0018c5b0a1a011c3ed8d1323be23e447b91fb21f644d42fc91e5007636246a4813f24d5344e3678d1298b73794004822b07f617ec31f86330b821b3c62d85a30b4a35046ce8401222a36ec47b913523c9316e11585fb0c7e18cc2e080090006316a689d1fb1b39316e2fd87a90f9a31aa461c3d90756316a004c22b0bf6139c004850c906f0f24ae987708d4f3d1441b411ba2261e92004c003008e002436292bf05e60a546f2811b0d5a1a9c6c682d11b161cfc45683271b32366c6a4948300764aa208dc0030456011c00482f31bca1b3c7128d3505a238440a188ad24ca392ca4188f7226a47942ac8dab023635da353c22b1bca1b3c907400980123792200c06d008e000c2338633041258f487e813f0495002611585fb0c7e18cc2e0804700061b3c37a80091c9a10048f28dbb1a22002411586cf0bf618fc31985c10dea393420091e51b76011c0018e3305a2387c889873f028622b474692650d4e3a3a200c891112a43ec47f84011b3a1f6c71982d11c3e1cfc4568e8d29063a3a3edc00302861762004c6f50d9e08acb74800904561bd42fd863f0c6617043ed88939b8e0b446e547db8d9e011c11580030fb6224c0a185d9241a3622449c047000634423edcd111b550f963a087a0801308ac37a86cf000601bc1f2800923ca224c46987db0b46169c7278d8f0e8a5b8c1f083e92b0e38943448e268fb7011c00187db24d9002611586f507ca01bc0238003118634446de8dab0b4600243edc1e90afe028a004c5d300121f6a688c14324d5230e11585fb0dea0f943d246a78dea011c001846708e2520c2ac86f711f2240c353820907b20a5c148868906160c9c905870f1a8e14a46bb46a788da11c420a8d6d069a52d21f2c6cf0456000c372911307ca4794456920b1b4d0f9636791b6855307d4936422b9bc2344428282a91bca1a9c11595bb0e7e1ebc710422b9a221a9c15487590f46379435583e5118608ac71b873f0f5e38ba461c6231a221414353800308ce11b46a284b91cfd08ae36786f111ee44d447c90fb11fe374402f8419097e345446180351a260f8c1154d118a0a0aa46f286ab0d4e0f943c98d1d1c9e38d46888d43120e349647c88f711fe43ec89a84191185344671a82db0a0a350a154c3e5055239d4742878f1d0d0aa61f28d110d5a0aa437a4d11940a23e487d8d111a4a37c2461c6cf006a471468a9411226e160c28a88c29a4b0f946924db380be00c40fb80889a4b1e3c6fb4d118006391473d86c5257e365401f91371a1f000c320863b0c6618fc39f8d0e940b1b3c37546a787ca37dc3cb84e71cea1b3c7228e750d5a000c319863f0afe143417985c11cf617646dc8d948bb3011c1e3821307cf54bc0ce43e589ce28141f28e751b6614321f2ca050dae12fc001879d0a0a384c1f28d3b1a821ab437588f911ee43ec89a921f0bba348c6928e27042e08b42ca83e687cb281470986d70006176471383c7042e4ba435386c11bca1bac47c88f721f644d48e285dd0b2a08b46db83e5064e352a2ecca051c261e742bd85d91d0a1e7c74487af0e7e3a022ecc03500be1e7420e86d70aca000c35686eb11f223dc47f90fb226a10648e291370bba504428a85d91c2e4ac40438e7d243e344443e8807040539f668d8d9d10fa05bc46e8661015a317a70bc00305a639f490f8dbb1c3e4b0420280790dc21cfc34482bd1d1e385c7464e7d85a6000c6c48d8b2582101403c86e10e7e1a2415e8d9b1b32385e938834d0ab20f946a34e138f3a39343cf8e510f5e34d26dcc88b243d0f9e35680030d121b0496083e71a823a3470f91c521c2378a1f3c6ad0e8a1bac47c90fb014a135c26983e71a7936be3d78e889a2f23e4a414d0f9cee49c47094a058ee6) (ReplayFast.packedGroup 6 0x1b1429d87f30db238422fcc6a9006a1bd488e85f91cf61b1468745f9806a447428d82db03fa480ca0592b100b217e46b382891b0517e6001826f0d8a4afc2fc4837800638947158e3324064afc6c6483580ce0f9441a87591ad120d603384f90fbd1a9e35492368d07135c35492371a66135c3548703000643ec37a8d1f24e21b1435343e58fbe1ef436584d70d52000c41a88f911ee43ec47586db0d060f946998d410dea487c68f88371a450f9636d90fb09ae1aa400183e524f2384470f86f5243e354c6c58837864e5b7a1f2c4d721f61b6c1f286a91c3e20dc444c33524ad1b6e00187ab0d8a4afc36d48379c9a360c37a807722a2359a1f2d0fb0eb20f943cb87950f5e36c21f2c75909f20f9241ad23909ad1f7e0048dd48f7b135c004800309f638ec2828e57290623e487d92031b224afc72f87af0e82398a3d8d0fb1a2d1a0e001863b0c7e1b9c8eb807d21f2101c88284f90be917e629d8d8a8a3b428c2fc44d78e7e37a2198cd151b6d019e6d48067045639aa033c3311c7e39a435684d71cda019ca4144d7866239a426b8e29111238fc35680670d01135e0048e531cd21a0c7378331061638fc68c80030fbe38548eb807d07c2101c73884d7121639b226bc6cd0e8a1ab425e86f7290623e447b87bd120643ec4768915239a09ac002826d0efe14743d8920109ad1f7e1988e3f1cd21ab43ef806791f243ec37a80668fbf1b4437546838012394c73484c71c7e000c3d686410f5611dc31d863304de1b1495f853b0eaa1a946c986c90d061b6e3ce88368d0739c470a86ad1c520b4441a91fb1a6e13f473343319c7e00247298e690d5a36a4001846708e209bc1988d5b0fbe39ac37a90fb11f21a0c73786c5257e4fdc978853b0fd638546f18d368d0738fc35686f521f623e425e87590db638a4a418e6d0d06222616d82d11a6e22b470a47df8f5a5a1a36dce3f0d5a1bd487d88f90f5e39cc3ca8e7107571b3437543319cd238fc001804d231e0a541cc86c51cde0cc41e384271b250cc67348003009a0a543628e6f066239ac71f86ad097a36a41d586838d061ebc73986db0f2639c236dd40d0e8a1b3447b86b78d6e310c4fd87050fa91ade383870d14121f52341ce6f1c7e18cc31f8e670b82168c638870d1889109e356921f0fbe43ec34192368757000c0268295231e119c2388e292a0e0b6c69b88c3027a1ada108c88b0de9019e1938d5a8013019c0048dda83db15646bd4069a1ee1bd2033c069084e019c0048da909ce1eb448d81ed0aa208441448d5305a60b4468f83ab1aa90846001847508da35cc6a382d305a20c9c6908d75231e04f44f880ee83db35840268327050e15446be4069884e07b403380030f5a154444487371236283c7408e891afa386435986f506a201a444291350db6173439886dd1d0e17748de8db51cea08443ce87af1d09084670c846d08e238b420982cf1a7604e4108963e941f1c940f6491b869e1b84398488980121d366d4822a8e4b1b3c92744278a9e37b20f6c1ed1c8d08ae3d6822a8757011c46c82190a0d07b60048e3f00ce000c31d846d0a9e15447258d7706aa384416882d31c4a34cc02388d902725904a14413f8e62392a033c067000607b46c792bf1c9a01440048e3f285a39243d78e510e6e04fa0f6c00900ce36a43d681ed045639220f6c0671c8e1aa436780090dde23dc47584e700061eac283850b0e9a1a2436288891c9e07b470891bf0c26246a0f6ce4d1c8e1aa437788fd10e6056417683e32b0e1c946d583e1075607b4213488980ce391c35486cf001238fc37788f7000628344448e1106aa15446bb474d8012139c28580671c8e1aa436786ef11ee1d347278889141a22b47084a0da26a23ac8df877d0db5222609f8e3e8e9b019c0048e3f0f5a1eac137874d0d4a1b7409f474d8012019c71f8da90006283429392711aad04fe2a78e4a80cf04fc033803f02b200246d480030c6618fc3a686c50b9222243678a0f29ee39ba507d23f21c2241a444ce691d0a148c2d48c708e9b04fc033803f0012000c44492710e992226507813f0d66019c01f800909ce000c7348e890a4644dc2858889008e218414a830b239a1cdc7414a0f827e019c01f80091b52139c00192710e9a39a429185070f9250623a6c6b30d9e1bbc47c90fb247e1bd46ad413f801236a43d6813f1cd608ae3608a0e827f04fc03380091b521874508822b0e9a3a0400183311ac11d36001852518e216a4742422b80ce00246d48a112836241c3a6822a9423000c3628a1128362ba49388d6295d31eb45074a118f5a3a04507c3290e3908ae0018e8d0662359a033c00304564afc31f863300ce18742e048c3864e04f48c940678012139c033850a89d31c14854406780ce08ac02880091b52000c2748d5b064e04f414891930d6f061407744e980ce002411584e91cd6000c95f8e6f0d6e1bd487d88f9120e39a23edc00308ce18cc1e382130bb2066c09e824a8deb00eca0344e9800650ca033c22b00ce13a210bc54f1d15019e2918525042e000c95f8051001236a427385070a1608543ed86f521fa0664a978a0f1aaa359c6b08d4b0d6e019ca1b854f1186354c1aa8d64941f000c19881350aa235fa37ac5250006014437a80a300d6230c1939192918715446a346f580064afc02886330dea1a3c97682948fb7)) (q (ReplayFast.packedGroup 6 0xc00280572dde1b7437180692862085c72d405780ae019c0a6800480af019c00480050d8e000c319863f05e6015a115c4312261019e2b2803b000900260018005001201a403394311cb5019e1158565000a356427a8067257508ae0048069000a1b1c26280030f5a190423b863b0c6609bca188e5b1a7a38bc29d87550fe23a02004c565000a139c00440918aa23602034c0050aca356495d8003229a49d426284750c8218cc31f826f00d208ac30e850f0272024405a9062845701a4001800524ea15946ac92bb2dde015423384710c3a019c287963322621e1c3c292652c7e372c6d28de5100a371a0a6c003226249d2034c0050aca356495d800324ea1b1c26287ad0c8211dc31d863304de1d5427a8068827f56249884069a262019e00286c700aa000c319863f1bd5015e71385c48077356495d40099ab2508495d400580ce1594002807f0fbe0024373807d220a184c288400980121f7c002807f00ce00ec7238e19006a1acc291826900ba44dc442888d0fea01a404382cf1c5a1b6c742814d1d0604fc36a8056829b1cdc6d7413f9afa154c74140579c8e1acc25e856500ae3a0c37b87d50e8a3a1c3cb851080af0d4402b4069800a019c2b28da9024a049c6be82891ac100ee004800500ce15946d480030f5a1aa401d8e110da20b4c02e8de30bf223dc19a88eb23d601a42938d5724e20a243448d7724f204fa034c3e10fbe001403f80670aca36a4001851107be393c3be861318e500ee0338009000a161c87d88f91bc600ec16d8e0f0db648e436585d91c3900ee002800900ce48c42c340098fbe131c00280670aca36a43d687ab04de00243668e491d0200d42928d6300763a2c36f86a50d8a3a340348e1b0da20b4c02e82891afe049496c40698d9a1f7c01d8e8b00060f9201dc6cd1c92019c3ef8e810d960014137803b1c3614ec3628e8d288e39dc03e800323ae1b9c94b80090a4a358c0268327052244141cc85e90bce4a141e3842680771b3403380091c9214946b18e81000a00d42b28da905a6451c1448d7e8013019c2b28da90d4e019c2b28da900d2001401a807f00ce1594288911d111a43ec3fa88f90d9a1ab4004803b259a386a01dc6ad00121f7c002826f0a761b14746940d20621e5c1f183311c5d002600280670aca36a416d822b1c5e1e5c1d59030800b00246ea80670aca36a40028609007608ac69e403b829a1adc36686831ac609bc3d587ad098e3a2c36f86a50d8a3a343568071008e019c2b28da90006242c09e88c3064e386c14880ef00760e640c28427884e1a6a341c14d0d6e13f436686ad00ce24cc87d88f900e21bac36886831c351b3603385650e991ade26387ad0f5609bc7248e4b0d821b7c352414d80ce15946d4814d0d4f08ac724414d8d96019c35686eb11f243ec4998071008e131c2b28da9000609bc11584670c66358c0a685531afd182600280670aca36a4034c22b1d01001603480051bca374427e860900e21a0e137853b0d8a000c8eb86e7220a4824001863b0c7e43e44014407880e5bb2304cded00ce148c354803b1b8d176670f87370f5e388a01dc26f0f561eb426386df0d4a1b14368803b083a13f48b8403b84de1eac3d684c70dbe1a94362803b1116447201dc03f007613f4445800309a6165430485a31ace367441b813d0bb1182671587db1b29001603484c700ce15946d480030f5a1eac1378d3b1a7e34cc35486df097a148c35286c51a821a0c68f8609247223e447b90fb122a48fcb76921f09a6001469c8d23291a1a143538d2f064e463c1e38d3105a21ada353c6df23ae01f41f091050b9a179c3bf8d428c13182469d46838d5224cc87d88f90dd618263688d2f07cb01f4485406980ce01a469d8d330d960f9468f840712650f9603385651b520a242a98d20829b04d40559157014600ac0bb909c80d301a436586a900e2011c03386f70aca36a4001814d0d121b1427e83e51c8a3934a4188f911fa443434180a303d2154c6bb920b051238446ab82690a4e44142e686070c1252342b589648d0704e42a98d7687cb053436280690d9613f4353806707ca1a0c31f86330b82148c35480470aca36a40018471120643ec8e6893324060c2c6b38d9d0522230c09e87db265203ba341c7b12dd90f9603385230d961aa473d83e509a6101e87d86a687cb12f436586a90dee520c47c90fb291a001491f414d80d2011c0018295064e011c001829506161aa4033814d1aae149ca4188fb239905360238003052a0c2c36586a900ce148c8e689030d4d01a602380670dee000c72386b30a46053414a9271061601a46b0414d8d8a13f474280671c8e148c38f87030aca36a4319863f1cea17043a185a30f9a33fa033cde500ce0f9473083e500ce053420344d780da50ba203c009080e13ec39c8d3e829b0f94033814d0012101e39c8e5c829b0f9403384d70006053436d87391d1e00d425e86a9080e387413486d105a601746f1944711f223dc73c90fb11d61e5c88e91eb1d221c14abc4407a3ae101c74886cd288e13e473c45f985a60174a1c414d80ce13e41f280670e7238c416d84c71cf2000c3d687ab04de053436292bf0d4a366c36491fa829b39e40a68e8e87cb019c1f287df0f7a1b2c26b86831a2e43ec41a84f909ae1aa4004826f106e0b6c37788f711fe23ac20c85f91c9a) (q (ReplayFast.packedGroup 6 0x2480e45a191be167685793488b2f19942b285068a5715b43324529834607ac13280f3025513a62de865e8977168430c8a870c7e26fc3288a7112c215b43278a790c5a131428a84bb0b2e090c27486611f063fbc6ee859f11b913a64b08619150e131c00f84c50996009430185fd0012263c53f96730be2279c08a878d01fa1f247b044bb8c322a1c31f89bf0c9e29e431684c7099612ec30185fd131e29fcb3985f30be2279c0d187730f92466a25dc63f137e193c3288a710c322a1c28a8a79127e198446f889b116e42bc27484bb0a521f243d944bb898e12ec26290870a5616ac84186cf0e121c142c290d689d31864543863f137e198446f889b11ba194453885150c9e29e449f84c7097613143af875b0b3a421c29590830d9e13a4375459d8b3a377443e4597898a3534263859700fe14322cbc63f137e194453885150c322a1c2b6864f14f2191409587f70ff21fec43e889b11c614b42cb86608c8b18b407980ff01fa28fc23b89e68c7f186454384278f92109a2edc5150ad2176a30cc7cb0c1315ec33e45e78ee21ea22ecc4a7258d171625693da8afb18b484e456f898e1314314809d0a19148630b91988a13126477b4477895a42ca1f2c54f206909b686d93f484d709ac136880087c71224b73409f813e0f8c213852108ee2a6cb0283e50cf215f42b78a9b046e131c0148017098a142404e899d033205a47c8457d8a42109c23b809f046e15bc2be8f810c523aaa2beca9b02d218a44ce456f884e11dc2908a9b2c0a15fc33c4477813e15bc23b8dd91bb619ac80a456f8ade131c262857d0a0d15be2b7852107c6027c11b8017004a03ac2e285e707ca17622f3d0090ce640822e2c017046e00942b780eb07c6027c30485e707ca20742e2861912ce37846ef90d10cae533c4f6461987c6089c294851f2846248c49690a528d6167e2cf887c8c13005c11b80250ade03ac290809f0bb32a344b580c30af63c3a2e2c4c909961914797866d1e71148629086190b89148629084270bb219e41cc8973013e08dc2638029003e005c26280250c5a193430e8a910cd212bc06189350ff22064286892f00fe486c0958759262203f42e38a4913f2065c10484ad04c1176630e85a1898e13142bf85068a431874290455589120e3421593248a431314265863e884f027c3328521084e131446f87fd215e5204a1180b70e0615cc2a0452187c6148446f87fd215e520429494228a43027c3324427813e19941f184c511be179c3428a8c87c71a0c04f83e3090e00a400f8017098a009429084270d0a237c332857f152225cc28a944f01864bd2213c521084e1a0c04f83e3090e2a6c546866511be15fc3fe944f12d514862b98682884f1a0c2b985950aaa027c1f18237044e131432985d90cca237446f87fd215e51aca40921b284616842d3887d0a42109c7228e4321a11556341809f044e1324262862d0bb2199446e88df0ffa42bca3594812436508c05b87030a8a18242d085a710fa148421384c7098a422c84185550e6a4222304c4c9098a027c31685d90cca237c85794230e061ff4a4080b70a8a1a143418a8d018615fc4b545d98d06027c1f18487098a132c304857f0cf2581454d85d9284d1a1630e86688ce3131c262940087c719c41f184c50cda19cc6e88dcf21a11a0e04f8671898a3fb22b7c5710d05027e2438647013e15bc304c5fb0c26188c314861d153e267454d85830c1119ae338866b21a11826ac78169102622e42d6456f8c8e17ec2b7866f227115be32385fb2272159426287fd290202dc85794230e061504323869b084f51b43148994813f191c3048565013e15bc213868511be42bca1184c50ffa520405b87030a821a6e30e8a8c8d0b17ec331456f8c8e159430c86831519109e54d8a950c9a109a04fc6090c8e17ec2b28487046e1a3c2638029002e13142ca96050bce237c34286290cc6066454a8679133a047cac78169103224bca11870324fe15bc020850b013e0a547bc46858c46191a341c649084d19e64b980ad14b919d62938ff28cdf121c3fe90af2af65202334c7fd215e5284a3546478aca530a31fc5d90b811826292852307fd179e3fe90af28d616a490d45c5898a132c32385c50bb3170c2eac75902b2548a2e2c4c509965b2a29dc81928ad11de33a8dfb0cea19a43378dfd21a1109e26484c527d214fc3818403816e0ffea9d942287cb168c2d2952287c713147fd43df8ae6530a1e4d14f022d0eae3568d248663100c1ff421791f2240c487870f0d0a1d920f8c059024a021a0a6c05b006607c416a808880d3083cac640678cae19e202bc6b30de900ee01d8f990bae401201dc5d50ba63e82004c0091efe168c7c440098b4e16947fb40058aa23d7a001c0091bb6000c002927500761dbc033403b8006001401d80570d8e389c319863f0b8a019e2b992ba80af35a401dc00509fe002401d80571cdd00ee00285b70075015e02b8005000649d423384710eb20f642dc803a80af002400296ef0d92000c93a83c91bca019c73786ab0dd6019c0048003000a49d41e48e6f1bca5bbc02b86e51ce21aac3a2839911f2243c3b285950075019e27f800480af1e5c001800524ea0f246f284ff000600140049275073239bc70a8d591ce21aac3a2850309ea4aec69b8e530b2a0b4c3b28a0d1219002600280090a06) (ReplayFast.packedGroup 6 0x5c06780d88f63005c06b891e8f5b1eb43d88c790c0231da3d8c6030bfe31ea3d6cb5b16be17f45ae46d9ad021b623aac01323391b666838d090bfe2e1a359d3112156368a34dc42f2509191625581c5085e4a6a264c10d27c1131645c889c802f1a6c00b409f8b06197c46e8931117e1f043df85df08b2284a00fc66529b2237200bc88d0d6613142fd809f002e263c4df86010c0629fc53c908d0eaa29443ac84810f6a24b44508665003e005c36c44c5802e198c46f90af11ba027c4df84c9098a191451387b10ade1c0c53885732ce91916498801706ba19123a6c77328b11c9646e869d92624c42347c0c31e01157e39587d6898f1e243a640298cb211da00fc017098e131400f857f0a1600a4395868f147d00a62af84c7098a400c7fa900f204a1fd43928f16803f15fc3f8801713ce263c2af84c70052007c0ef8a7f035a3e6a347c10d0fbd19169888a3e8b2f153c80940258946009214cc42b225d005e1b8917705321f248bb8299002e0dec75b869b0fb6159404f89ab090a199446f90af100620a43da8703138a1eb43e685968adf1f2441440918906563a012c42b2535005e4468025002e24b44509177053215bc3ed40258ae61f6a00bc37b0f9a45dc14c80910d361f6c2b28017004a03b434789d70cca237485684a106ce5274322468f891600a400b8647033a5b92048c7db0122193c0a090ea81230244327848b004a5332213c4a128bd02463e6809082a7109c7e140918c9e43ac9af822f0122434434d91770d3a007c012836706121a3c245822f094e1964ae3892502a611e2486c2db05ae3b7a47dc7cd0f4d1a863e695c68d2f0b447dc468f85321f2434b869d0d421a3c7b3855f098e40dc80385591ec1230e11484a120f5200e85788c28feb04d42af87f51005230e3db9423090a26aa446d1770f920a62445c7e50f6d20de496883591421fce2b586648fb70dec3f941ed893e1cac07f930a81231f6c263809122ee0a640f687410f92398a0f6c09122ee0a640f687410f92361a0f6c5590abe37b2048c55f098e02447368e5303da1f6e1bd869d0d1e1a5c35080250fb5024634e868f0d2e1a84012809106f61f6e1b383c88123157c04887da8fbf1f7c401c55f098e3ff47a8855320051f7e2af87df0feb15442a78f5a8fbf3d4c2af8559201d1f6e2af84c71af11f5686c88288f67160c0b793508c33189c30c455f8abe1ace8bb82988abf1acc3ef87b30f921c7c3fa8961101619944018a710fb623743ea8f6b120a03cc2af4803901612844f347df8d3a1a5c3ef47f58d3a1a5c3ef86b30ad6159c4b347f3898e007c00b84c52986142c1bb92448fe3184ca6147df86d21cc23edc49b14c51f5638f88dd11be24c448287c30f7e11645388a7f0a2a51342ad47bd8936202a359c7c90d651ece34e86970db70d9c39846b38e721cdc36d8733098a150428d869d0d1e131c8429095211e1acc84986cf0f664a4c163891b24e2509483547b3806a010477a8fb505e249c236dc4c9098a1594399853d2cea1f2436d809f0c5a159438f869d0d2e1cc44df84a50f661f5c25087bd134511de08684768f7b043485946db813e1b6a3d9c5fb29851ec63db8485144d149629285231e291eb626484c52d991e1e7f6968d20191d6e40882548eab193ca13474d88764eaa37ad2490cc11b7e2b386648dbb0b2c7da46db8ad6251a36cc56b12c11b563c7861303be105a366c4ab038a4a6a33cc76f0c42524a338d5db265e16ba14cc299150d132e2a2873f0a7d0f7e17d810326e90a6633883df14ba19e44e7848b045e1a743478029003e005c350802506f60d9c1b884b709620ddc4b9830914660a6450c82791b8611e41cb8ee3133a028c0428eba87bf19c452e84cb0d1e00a400f8017004a0d9c1b88377243228cc14c8a1904f23ebc7bc84252b52267410a83de8d8b1c0c2a246b7abe60eba33cc371146619e4060837b12e519e61b38a4905f619c452e847f099608e440a8849062a09e41bb8a188ce30e641bd86788b5312243e68646899716a434d899d0996193c54d816f0cf2131c262857f0a1619c436644cb8d3626740ac84cb0d6d16a64e7869b0b52187436246cd82b21a6c4ce8a9b02de2974247801f24260912265c1590c3a132a35bca9b02de1ada265c4c509965912362c69b133a056426285a902ce171c3b78a5c8d6f521452e4673891219ca353c651273d1a6e31483de86eb122421f8375271211a41b791868d0b027411246838c5a4302339c38d08560f62336c567275d191e25393728b7b43cc33345a9953605a44ce4597898a3fec01480170332027c4e485a91f1912ee24f87d6884f3b4c1658fd887bf0f7c30c8a87098a132c25d93a9084e26fa25dc4c707be1314286859709760e6434786a114f21dc43b185bd2ab1165e30c83df150e12ec26384c509961f1c04f89bf275229e49a4892d1142165a2b7c5650cc90f7e323868f09760e6430c84c70d4213142b796bd0a0e0f7c4b987590ee2159454a947b0a2a273c06192ef06e228ca323c4bb09021f24323866511be19ae85787b50c7f1d64b5e44bb8c7e027c30c84c7098a15bc28386790aca12ec22496bd0f9a1d643d387730cca237446f8931215e1ed422787c0897712ec52890c7137d18fe30c87c90c7d19a607d94628c8b252c6d189528c7f15bc33c45bd8426)))) (q (q (ReplayFast.packedGroup 6 0x267ca2889e886bf002417b80c506be0d8c0048a06879310ec692435f86be349424586dc873703ec7a6412382460bde00489fd06ee288a091c41d016e0054139802704ea09bc06280c105ee0e6c09184f10d2e0c4c6e18479079215cc7da8541024e136475d84d50332140c4ba92251ef11a5e05b801504e6009c13a8de908f20f242b9900d0a82049c26c8ecb09aa066428189751f0e07ec80c44f19b820c4c6f344d5802a009c32888f2879327042458a6c82470f8400482f7024613c408f8015003a028c34f86990d221a8c137802306c61a5c26a83c91e911a5e08f801d0046045c7ab44d5817e047c357868111f243ec89284d505024a7488b83990d3e1a4400a80270d461c7434b819d0ee23e2234bc01d0046136408b8f4e89e3002417b841d073609c413a84110d2e049c2098699003a1ccc766854f09e23b0a34bc27104de1a5c3fa873f1f963ed44b9900a8feb1cfc7624697817e0314138801d004e09bc39f8fcb1f6a402c35786d125263fb441784f71ff9048e137812302421fd438186970e7e3ed23fac27104de1fd41898fad1d763ed403185011f7251147d847f584e23b2c7e8900d00c6140481194451fe50e6e004811f0736048c138826f0fea3eb47da873f0e723ee47dd89151f791fd618986968dbb02dc692945114151a5e13886971fa2408c80686af0fea1ce481646978e7e1ccc7e5900b121e403a1cdc4ab09525844251827104de3d247a583131eb20df439f873329d63d5c7a98f5b21be153c7a784f71ea10bde060841d04e21a5c1cd82f72b86128c4dd42f780123494138827504de1b741ea820905ed1b76060848913750e6e34b80c1083a09c413a9453023e09bc4d8897f1322068c1048a5308261dcc1cd899f045209c413984a104a62074411893b0f8a1c7cb0d89ad0dba0d5a1cdc39d07363de2529c991034611f44cf8229023e125425482532c2226b440e80fb05f620041ce8f3e932311f44cf841d023e09c413a826f22f658444d680fb05f63d241cd88c292ff002434b8d2504de09c420e82f68dbb0074b1c4697883a002434b80b727624e0420e827104ea514c0f480bf018a047c00e826f00460f8496d897f0dba3aec09081151e9125fe529876315111b7613882750ca24764125820908c2104234bc0b727021a4435193b10ee21a7c138827504de3efc189902f0e3a19448ec873f0496404423081270822082476740098d2e002231ac4a3023b122c869400992fe34c406080c5058e02dc08f827104de2644217843506fa12a40048d2f024e047439f96dd20460c4c7dc411d84e209bc36e8fca80130b1c08f827304ea09bc1098219001215cc8ec8d37136209e408e8dc308f1047608e863480131a4400a86a304de270452993b104f21dc454484e500123eda69bd1d90925264608f82c7002a007405180c504e209bc6978127010a26442b994d292ff047c6988d3712fe021469c4d3b896a434a69cc27104de0b1c00a801d01463b2269bc435144534d621e82c7023e09c400a801d04de028c4bf80851d911a5e13782710d2e09c4699c2c92b391a5e34b8fac9a6309c4137906c9a5f09c41378ec89a4b27f406089a492eb25d4060897e9a470e04b064d2182624f2c3324d1f8ace2b6268ec0ad15d903ae00c800f01d5344600c800f1a21346e1c6842f07b134660d686011dc9345e256810d04b9344e28a85690ff6227c3f4812b0a5a157403f84cd09ce1432688c65713f2042412f4d0fa99e206c3f94c77a79604c2638c69d2691176e11485da96b7122c3258fa516b6427262dd0b3298e273a62cc59303a217d25d3c0210036289a5aec6010cc515262a4854f10f224d43df4b5badaa29e4a3e43a38746585a5acc7c90fcb1f949a44a91a76e2a44a2f4ae9888a087a54fc7fd215e57c254dc72b10152a563fe90af28d643343da467182e619c2548c8b9103d2a3620294b4950f026404a802a91df1ab427b8fb0900b0b44354880511de0ab47c98fc107c201b40a7928f105e17bc7d94a7f8d5a017416992cf256129e6055804b002d29c68598a6388c2092a4e2c69308620e3434a868913892976939927d0a811d461ed927322e900f601e86ef213223e40b792628b6b1d442da877094a3404c7af81251da105d6a358175290111c62c185e0879f11c4233800307aa1dc2197c04d065e0f3c9d94a498dc20d3c19882be802f005c85a4a3f802e53d2519c0172d11289e00b96769433005ca9e4a13802e5382508c0172cdd283e00b904c941b005ca7e4a09802e535a4fdc0172b7127e600b921693e3005cb0f4719802e1c624f6c0172ba9279e00b8f9e860f005c18349d7802e432a4e7c01728e5272600b9468938b005ca47472d802e1cb24dfc017291526ae00b93ee9347005c8844717802e1c5a4cec0172215265600b9254931f005c8a946a5802e1a92015c017005525ce368805d0d5e0b54019897323d6263c0448421250e4b324c7c6af120125ce36886af05aa4502196c32d050d25ae02e92d71119259e218912e92c30b8c9fd4953a48e105415e494b8066016c044469d8d3a248a4a3c14f0412011435d493f8006370a48fc6cb224e46c248dd0d928dd245635487f4921f1abc3fa488d80ba4aaa401c6af05591fd619c806328711fc657780fd17f51f7e24380cb26c91f6e237846507a90c6613c831881b3) (q (ReplayFast.packedGroup 6 0x3b6a4d3c4452c6511d621e9600860f11d41834991aaba49cc33c497fa9e22372139c4cd11a903b61398dfd1bf609d423c826f091612244d68a35096a03b24bec7fd12f3237c3f948f181fe23c24bac9b50182287248ec47f289d1c761b18a3a81031c74040491589623d32487d51501f62042477c27104de3f4c7de82cd204921c621e95ea896709c413982751b8a3f646e384b290631f2498048058ec21d7434348038bae51ba38ec0c1018628a236ec7970f1e0f6a36ac7310e851aee1c096088d2f068c2f04635818208e22f5c6030cc50d063dd83408ae31f24b5844f1926a4c420efc573296504be2c18670804f09c400e802704ea077c09781e2882309c413783a9adba3b247e782cb1f710e9e138826f1f860a9e7ec82cd205503b67e18fe9074e03b213ed53f28d5048e3be8d22822b10ec3d240ed8752548a040c9a7018a2702031c015004e09d413783d707aa1dbc0cc40099fc23fa432e8fde8003047c1388015003a09bc01183e10012020408a80630eb203b40918a2701d23c1478386b9058e3c4c34082ad11f20004931412381da02041bb8a4c81db09f40318759022a0204004811f002a009c13780230732028427880e901da194409182a708221184046819d09b24c22208c27104ea1e2420942a784e2005401382750c1606740468461082617ac2084123823e0054011826f0012045403184f101d209f404080a1003a009c15381df095615c42828363045e00741378023022e52ec493863b07520eb409190d28ae3047c00a802304de002408a806309e203a4013801d04fa020405082a703be0d8c255822f0eb200741378023022e52ec31d90d30f5209043a0892707520eb47be42a7823e0454031826f04e209d4208917b09560a9a278cf0507523c221e4c0ff01fa2762153d611054e03f4137811500c6047c138827522f6584415380ff13b10a9e7a683a91e9109f608a94eb0101048e1208f7c811b005401180e924b603b2031c081022a048c13e84ab04e2007401394eb01421b5408f827d0952045404083e1001212aca7580a12c220b1c138801504de008c0318fc51f5a3c1c7e68fcf1e960d7c0768f7b0ae60f247e584f70aa23f22031c11f04fa12a408a808107c212aca759611058e023428084f700c63d5c80585511ffd018e368868111ee23ac8df91eb00c63d42046c3e10012020408a827d095612a408f917729d60284b0882c7002a008c04686d10d0223dc47591eb00c63bf47a780ed0a364392046c015004e09bc1f08fe3202e3ee47ab8ff109e2018c35d8831011a0a9c81480fb0f1225e44fa43c98d2e018c31a85070e7e15c41e4469784e20054013826f1f5a3f3c7e386bb245d18d613786d123d623ac47b86ef24b223ba2b8c06310050f26138826f1f5e3eb47dc8f491f76018c402427d824604540408009023e09c400a827304ea008c1f08413082209f40748d511a9e11e4784826f1e0a0b1c00a878f1e2253ac789835f1e020f44104918c86bf0e9c88b81fb10e109f6138811504ea104c04082c70012047c348801504e60074351802307c208bc3c794eb04fa284423c87710c9e0d7c12380ed04e209bc26c84f107923f147d68f7b1f9a49ec7e344f19fc6405c7dc8ff124f63e121e4c6d10b2a13641e4911f24510f267ed8fb124ce3dfa1afc59504e209042df8f071e123c4c78586d1223e511213ec27104de008c31984671b86371c6f294cd0d5e1b4428d82ad21ca5bd427b8dd08247008c00a8115023e002478c80e91be209c47ea826f1f7e3f946f78081058e09cc13a83e106c6048c255902708f21b4412092671f11048e1388fd504de3efc16396111eba018c4019026822b10ec040c11f0012020408a8d3513f904564fe827104de04748368015004603a407686510246288a040c0090d2209cc351827504de020408a827d1aa23c146a78f09140e128c17b8479134a122450083a9074e3c6411a950d0fbe3c043b887030f92282c2df8a150aee150213ec1150102047c00a802301d209f46e58a0705ef08bc31a427d823e04540408015004603a40768651140e048e1178271002a09d413784a30916487420890d309ae370c6e38d2b12e6379208ac0810012047c138801504ea09bc011811d01d203b41178651022a128c245921d0822434c26b95a91b95045600a802301da09c400e827504de0df48bd81231f5e56a49099453039a15cc08a8926824709c46998d30823b09c41378f051e0e0b247844081801209c4137811d1e0a3c1c04082cd1e250206218827100120474783826f1e0a047c00a801d07c2280413e843d014625f474d8081055a3c4a08ec437140e0074137811d05ee048c75d42f784de09c47d682d31f71047613882f7023a0b2c7e742f784e2007413796dd024710f446d411d823e005400e843d014634ba004c11f00120bdc062835f023a349436e848b06f904761af82f70182031409180b7023e0f241279611023a118427880fb08763d32278ca4128a226b208ec35f023e0f24127961105ee048c05b843b1e9a410c07d80c1018a29044d68571023913566e090d2823b08bc38e86970c6604721e4c35f05ee03040628123001202dc08f801d0046135408b84f129762474316871d135a0f243fac0ff1e991c7605b90eb0d2f28ec54187c927c913c64cf89e921da278a26ac4610956) (ReplayFast.packedGroup 6 0x22c80281fd09ea407a171c6d100621fbc20c88eb11fe0f149108fa12072053c92193eb214e23d2017c02f00ba20cca0582e2829b01f40a642e3a02613fc80f42ab85ca389a140c03100a637d414082db05b23f9c4da8fc08503053480282ab206a0d3c485842905c63f9c7e08281203e13fc80985511ebe4a8c08f812722d63c6a155c14d200a1b3c01880531bea0aac80f82811fce0ba44da8fc105e63e840f991e5227e252a179c2710062014c0a7937d080a0af44f382ad8ab23d7a155c4ff0b2d0a0601881fd28923f0436382e324e250cc78d9031005e36120a6c271006237d427a84f3203e404c14090350d9625847e082d90066496447f841903e23d7c1a6929705d23f9c0fe814d000e3e8453c8f1a85030a04163890a85030a042148fe6850313d480f8271006237d40fe8961069e3f0488086af00660f8496d90390e6640c4a0286811e3623e447f912508320a040a683991f42053c962421785de01563638e268063085c80280551fce00c48148f8b0a060bd4768421789ea00c202ad02900aa07763678527200901566fa8df703ba3f5c17482171f820154363832512c226d414a900500ea0c847af8297949217e210bc0310a063b4481482d90062085c3ce9038842f3e2ca20912511f2496481441dda0523e2c0ee8fc1059a085c768805d052e0044007804f1e360ab481c9441104e20ac4758419055622348f48335023e045c7af42ad8f3a00c214bc1dd1f8240a416682171da201740188df3052e3c6c27a84ff200a404c2a78551146a20ca14bc1dd1f8240a416686af1f160a5c81c891328810a5e81480310d8616dc272853909ea404c802803b0009085e281803083bb00c481481dd05a6085a0eec0550d8e0bbc14a8df5052e27d49388f1b255a40e401890291f16077410bc5031da10776355805d006e1bc415688f711fe0f8447584190556022404391e9066a07a40f5811f1ebe3e8412c81dc806340a47c58df5203e085c76882f3200a0d7c7f3852700623f0402a92ad12c240e47eb86ab05a647b2018d02905e640141af8fe70a4e407c10b8ed11f161abc16c803123da3f5a018d029042e3b4416c86af05e640141af8fe70a4e3e2c01891ef05d23e8494b805b09e60d3452892a68a4f1b443658fd7206a01f4214c2e912150d7e17990052052407c10b8ed11f160b6c2148fc112e6499c1af8fd70d960f8481a834f220110a6814901f042e3b4416d82f3200a3e2c6fa89611fae48ac2a342f39f16085c768902905e63f9c17ac2db245636ca179d0290d9e3e2c80f82171da207e40188df505e63f0402a92ad20721aac2d391a524de0b4c7d08fd700f226d2179c1f92891085e80f82171f8213dc80290290d9e1abc7c582f305ea3f9c8db90290d9e01248f28fa124d6140409c800520250bd616b926685e70b1c17a92671fcd085e80f865d230a40c436382f124e23c6c2938049052e0e6414a830b20521aa47c586cf0a02404c2148fe705e640e42d3821723f910a636786a903f61bac47c88fd120621cc8e68551206a3d7c1aa8fd705a210a2293c5270a02404a2fcc559206900ee01d8f1b0bf23b4416686d10d5e1bbc47b92910cbb13dc80245f980763c6c09b80ab236640c416686af01e637cc0198de30bf223e447b8335224a23ac416828106220c34443854f200a01dc8b5403b81e637cc01d8ed100ba049c8e3896a80770b3436886af00d6012427b90050a06407c01d88d91fce46e49338fa11f16053c417403ba03e0b34802854f206a159405088851fce083c39b85f7007640f433e865d18f5221616686d12372499c7c582091f41169616d8ed0842722b481a8fe70426101e27e85050b2e4012109c2d71f82461481888ad206a0bac02b8501229a49cca4190131e360c2c47c8527120634da02bd01f058e3fe420390050a0e1b3c0a180571fae22b481a82131fce0b5c7e091852062520c47c88f721f644d490191e51f16135c7d04213915a40d43678213008a3e2c9018885226a47942ac8fa11ebe0d345464213a4ca49ac0f482131f4249b42d28f8a80af1b3c16382cd05a23f047f38047230a0bcc935903120723e842d191e524da22440f790fb1f16015c1e38f1b064e49a2203c4fb202635047eb86d1059a0b447e08fe7230a0bcc81884072071350645686e7206a482c69fc5531ebd251e09c8907928e1b3c48391fb11ee3e2c89a84d723ca3e824a3c6ad05ea0bc41758fe71f823f5c032927b25963e847c5894711f134f653c8f8a8a671c342994a6384be09743168a6283c7004c00781e29a734c3c8798b5c945309543328553270927b62bc96d080cb019451448f1886227b23d5c56b11e1077e32681de879f1eac1e744718bfa11c24b0c00312c1191e24486469a2b0b6c68a4d378d52473269ac4212bfd34ce00195bc89af011426b4c598cb231625d3c013174d0a662518298845b082c1164283875a0a0a183c46b060d1c5638a94a29a63000c7004d2f80063822544c0031c0929b60018e0c94a7120c92642a3890e57c2134c2690545290624b944a87d7125c1f543f589360fd251ac05d25ad28ce24b94ec94530b44a1b49ed895227b250ec48f1465282e243938e88a311448aa4a01890a52224fac003297127a624f956293af10c44eb49e3893e42e24e0d6ef24ed26d600192989363188499b49ad8006))) (q (ReplayFast.packedGroup 6 0x9e43e6917712de1f247e1403d92ba1f344ae8371129e122401f827504de0f5c3ac803d12860f540ac87df12c60ddc4a6836712a212e42518959053a12cc3e4896f26a6018a01fc95d06e2253c1bb894d06ce254425884b5007e09e42208954807f09bc26a82711a620a7421b8958807b25741b8894f06ee2534117848b007a255413c803f096212dc8698a6d0f9245dc4b7403f92ba0dc44a78377129a0d9c4a8803d12aa09e4138803f12b20bdc4498a88807f09c4137829d083e40fa01ec94d04e2005400e826f0076028c2208ea68077123c0c2808d270100d632b85770ced00ce93980510b8d00be327899d107900b68eb9696804f10342048478803309bc0158305131e4a041604007828e01843e94005a0520014915802f0032001c288850b20263fe47688035000a07c47af8077004e01747eb86e70059009e0178019000e142c2888ed100663f9c7fc90291a2a3e842f48035000a404c0f88f5f011220cc0f481f71e36009c69e4033805e0064003850b20263fe47688035000a40a401d8055006623e447f90fb083244742c38933010e146c8188f1b007a2942019c02f00763fe400291152051001e0178ff9000a40a43568007200a1b3c87180191da2001c802805f000a00bc7fc803500660224043902907f61b3c28685650d5a37cc052911d0de223dc1d58515226a3f9ca08858310fa22bc46e87e70cc2178c46b81eb1fae10041748623015a1d8c62f4033a052001c80286cf005e3fe40029402800f00bc7fc80191da2001481484f9203e001c36486d10d96149c7eb90351fce0d3c03e81fd220244149f1947f1ebe01644844007805e3fe400290290d5a450427c901f205200140178ff900323b4401a851d207200cc7af813b00ee00fc0208f1b000e07a40fe81f303f23f9c7d08f8b00aa0f2c8f7814f1fae495c8f5833507c2045c08c912b0022096c2f6819d01664632020c0191da240a4952915111123f5a01fc02f1ff20014a019028806713e480f9029000a00bc7fc80191da200d428e90390d5a00cc0528595120200647688005205200bc7fc805903763e2c8f492b11e3607a40fe81f300963f9c8dd8fa080670014814802f21463fe2018c57d04c100b602d91050bd23e8200cc005005e3fe481486ad006640c400c90130a4600c4377929324a623e447b802d007e010478d90fb11d63e2c7e0813d064e134c9f582f124d240e426b83c70b463e847f3901f078a08549328fd6806340a436886cb00623f5a00cc005205200bc00c8ff8806700cc3999034806700bc7fc91851f82001481486cb0066404c9298f1b225234fa019c005205200bc7fc850509f6407c802894705590066282814309f6407c4839004800b0014818803300323b42019c0331fae0b1c8148df51bee0b6c16c8fe700ca3f0200cc0052062006481a9029005e101c02b4033806640a200cd02900323f5c019c2d3059a00cc7684019858e40a46fa8df700da01944568fc105b23b42002c02f205200647eb82d3059a0b447688fc11fce015c023821909fa141446c8004803300bc7fc90290d5a01b400c803b1f820b64768805700de086446d85051e3648ec809401980da0b1c0178ff920521ab46fa8019121640d436589b5009a084478d406da0523f9c10985a480330b1c8148df51bee0064007807500de01f47af8ed1200a0b6c7f3832500da0c8414b406d864a0a4414a83b90d121a2c1a582bf06120cc2032c6c1065250b41498011001e0f0c1dc82c306961a4c1848331057900f60178ff920521ab402a8289065a4ac47e0804b007a3e2a02ac05d00b63f5c8f78fa0807707748144033a30a3f02018c8ad206900168098005200900be8148033200a01547e0802f112a23fc3578a04805f00ec0178ed10a02404c281901f00664014367803123ca15447d08f5f0272135a01dc0551f8200bc7688501202600cc80285511ebe00ec1758fd680ab00bc768803100aa40e42df924327d60f4c95f90a70142066a02ac033200a1b3c0178ed10a06407c02a8fa123ca225447f91fc80ab00bc7688501202600cc8028df500da01547eb82e713821b841f24055805e3b44018814f0412019481c86ab00da00cc802882f058e0b4402a8fe680cb16fc8904033805e13dc768402fa05200c40178fd7029a40143678033248640e403284ff203e01cc7e082d92892477c0fe81f311ee3f9c7d0913500f21014a0a912a80e700c4019806509fe407c0178fd7029a401436786c705020aac95d80791fce16541548fa080cb01cc8094033805e3f5c0a69005006601948094073805e3f5c0a6900500cb15447af8075050100ce01884ff0a7214dc80f8f1b206200cc7e082d9280a07a40f982171f4100ce29a853909fe136c26c802f1fae01fc018805305020aac00d8079044623cc0cc402f80e6136c0178031006601947e040338066106447f82d325a901ce019841911fe0b4c018924310de40e2019c05d05a601fc018808b1f821abc019888d011207a40a084ff09e6407c80281f31f42053c10b92432072477c47b882f11d601ccacb9256842f053c02984d90a7214d447990fc8283404c01d8a50811700bc10b803080cb0bbc713402f85a600c47f389731f8209bc171802f1e360c9c8c093eb20721aac0328fa114f2022c29c814125765264077408b9ebe01fc8098a510aa2) (q (ReplayFast.packedGroup 6 0x25c41ee8569150a43ac05b852d113214d47208e3909f238f21f2d1772cba28c43868a850c9e12f426184bf098243ac90e84a7016e0334298808b1132042445f869704b90f768bb8a930c9e12f42608569150a43ac90e80b70b7214b444c8ddd0a690a2624584a705110dbe8bb83e50b4a27344fb85bd06de165c4b8436fa2ee178c54984c50c5a18cc1ee8a5b27721c34518836f15090f762ca92bb097a130c247967b22b6168c45a85ad02b20f74122846908de0334a638a10898b45dc25e84c309824bb4518870d2772296c24794850496056405b85ad098a14c22f1d1770b2e25c49af8a848b2f45dc25e84c30b2e02b429a8a5b116a05bc2d645bd8b7a178a2f2c213251d178e25e84bf1fde3fac27e8ec08b7f02b452d45bd8b2e12f42618535080e22d42de45a58b2e16922dec1eb0b59169626184c10f92492a2d1c5350b2f12f425f84f59bba374c27a8dcc80cb129c032921c8b0f0dec4a2457d897a130cb7281590f9216b48f8865e8ab312fc260856b01fe1984452855c87f30a741fc4527897a130c26085268a8f0bec42a4537834603cc9ee45358986130443e4429898612fc21443b989420ee4a2f40678f96019a293c52d098a16b2292d3850aa608f2291ca8b28f6264a28ec4bd09824ce441445058c964e6a280c9eb28ee264a203c4c3097e101a27fc10501161a9a26ad2851309134e40182528813130c2608408896712f426193490ec644f21fdc0fd07f510a617a92bc88334a342d6441189861304982930088070e34ab442f189b20bc43ac94952d8e1c0c2019000881b02dcaf04409a60a4c42203c2f511821782200c7590f6e1c0ca4a40358c9200d21fdc4bf0982446412a43e58452130c26085ff10f20f921f5c4c3097e1df42f242538452130c260862b104a094a1dcc81f0fce0ee21f2c8c107710f7e04e821c87a7270cae689c68797056411243c9813a08821e3c51901490f163ac95d087874c0c45743b9898612fc0d685e08757196499343a7810a1094103435f9a3a2b9c1728c4e869f06ec132434b85ca2dba196c66727964f9a194d0811df60b3c83943258a5643cc48e4321892e4daa184c7c90a550bde98795951a450bd626084c310f10bce26c861f0c9a061c9d4917d0b1e034c154851085e31934a91921b02b224b494a917c85df15cc28842eba69224b445085ea80bb09d491e80b480a3014402e42e982ee09d2173c21304c10b9624f856b15350b8ea3686030b790b2e09e830501690b0e0158197033a0344b2341358922092a033c62700cd00be09a88528003000401742ad800229e2155c0011a210aa60008a86852f00044e242898002316a140c00116b509d600087b081b3000406c40178002005a138c001147d09be0008a1c84b7000450742178002283210ac0011411084e00089fa842300044fc41f7800227c20f8c0010e31077600088f0837700044f341998002275a0a6c001139d050600089c882770004396411d800226fa076c0011355029600089a2811b000438b408b80022672044c0011329021e00086a4805700040154081831a187c03ec1df0c7a579a039c245048e1184032c62d04c1018e39583de803b127c85f400180020de400e837b140d007600e8001082204e4399873f00c500760398065003a00041b4869f0d3209c4398807d20e901ce00e8001028601ca03ec065003a000413890690aa63dbc09c807280cb0074040800100fa050c1b4869f0d321cc40324081803a01cc00e800104de04e47b482cd1ee901f600e807384e209bc036cedd00da41c41658ef880db0b641668ee880cb40342a9902c80c709c41378064803b018c3a0873704e209bc00e8065a9a623bc2a994d080c71044000870306d21a7c34c87310002050c3a1405f891e59b202ec5251e15016613c952c80af484412240518f0e149433a403f8c4619f201ec2c920e500ee8409067059a415a011c48510521c3498c401d800204e420840158e6e0d5a000c03b0f9a00ec1b88367007a1a7c34c869104e200543518023003a3d9c02b8001007e03a402c805112ea532450d40519a9e0144258811c80b3000413889d313b2267c02c89de807f00f401d801d0d461a4434f83670d323d9c02b848b079209c41378f4b1e9200fc164891480b70a747b1405786e20ddc1b389ff13a208a44fe82fb090a03ec0008d6f1ae2280c1f5880f277e269424590d3096254545208f4c803b00ec1bb8057003a45dc50a401d80ae00f401d83710002129c118837706ce09c400a801d04de008c02d80e900a225d40408a1b053a371c86984b509123a9c7e280a3083e15cc3e78a5880b7129c1188271002a016a02bc03b094e08c41b8837706ce015c01e405b8916571c869863b127e371c13082cb24d634aa02bc01500461f246fe90d3091603a402b405981820a747834057800209c43e48fd901da3c74692829d12e9015698f934880970e04400403b80ae1f2402a803b074e281a01dc05500ae00f4138836306da28ec511800114c2012c02c8a4d293200ec53a898b0c065adc22195c880b3125c24282fb1bf20e0441a845e8097288c00a8023009626ea02bd177150501568bb8a83007a1d0439b827104de15ac80794d30e561c7450340519aa234ec08e404b81d201060608f1c807f35bc6b890d2807b09bc4ae837706e225344a7803d12aa) (ReplayFast.packedGroup 6 0x22641dc4433a2b204868bb820313ee056420c8a990c9e064c52d957114d2161c2dc812112e24bb47f08a31230210cc7db8279142d048611482f5103a08f426084c310fa201c103889922ee12f42ac8121024a14b45494587897a182c7f7457d8ad20fea2acc4bd0c1a10dc26c9078883308a420c4203a2ee19642ac8159150a51dc25382891336098454c81a30afa2024101457d897a130c2d64559a2ee2a1432c84bd097e176425396e501560984138804f1fde17a47f54527855a098227fc4bf0982156a259c1c70c2e061457444538cb20a22214c59303a205f49034375937a0dd42c34407928a26f425f84c10cb2129c859802901e60dbc4d74375937a45dc4e683670ab226ba1b7c72b262222a42b142c5897e13042ae420b880e082c4de837513420dbc25f86a50b4626dc3b98449038a4f8420b8025058a26cc25989c7069a18844d78e550811101e10591770f9227321bac20b137a0dbc1148407085211240d181b90ee626dc251859684170dbc2d983750416114c27f895f097a1304537856d0f92197c9d788df144a226c24893910a5913fe22984f5a2ee2a12229c20b22ee12f426096e5016e13d44b88a9308a615a42964453a2ee51ec54c84bd0986226444e8931117216ac3ac876314b6114c33987c7260229a227ac20b2dca02dca3d84bd098213d427f89650ace1a7a27fc4ff0ad6149a29bc62911f5149e26184c10a4e15f44f54527a43a18b425f84c100ca129c29b90b289ff5b9405b84bd098612fc260856d0a5a226444e889b117e21f445c88df08e208a42d5865f03461d643b187c700ca114c4ee44f5816e12f426184bf098225a4545856d0a5a226445f887d0bc208a40d184fe841712f42608159030e06143488693041602dc121852709ea2a2c2b6869f8a5a226c44744f589ea149e8bb8a99152615a42934691a2ee2a140c3818514de056453b84bd098616b445b88df0f9212cc32f856d12ad082e0c2818722ee1a4c1058a9315161a4452a4693830a061c8bb89710d2625a2105c185030e05648bb84bd0986082c54c8a5b0b5a1d8c45c892926b208361b88a30841743ac3168187098613042b6820b041a15f611486f4841b15f44f7420b894e09840d1820b041a101cae387411cc90dd62d9836f06ea51ec88782492762118c23080d7019a197405b9177097a130c260869f152627dc51882290e1a21f444c85308d3306fc0e482748cbb54a4330821104b90dd61b785b306ea1a8c0bb818302b212f426184c10d5216b445a88bb117e227c32e80b701b61a644f583b913a91a6606d80cd016e198410892150d3119760c28177030645dc32e89f714b61aac259820b0f8e571c542465d830a05dc0c18159097e11c40d186ab0f921972355c66114c51aa68bb8a9913de1a5c53387c90d4b1df42d146a3a2ee1a8c54c89ef0d4a5b9453b46a581ae033431e869e8d4745dc3518a9313ee1a9406b80cd0c7a2a12352d177097a130c9c0824514b612443b18a310b5644ec9ac46a38d46130c25f869f27021a9446085e1034601cc4f246a5897a130c45b85ab0ec6293a34fc0b701b629bc51284bd09821a7a351c4bd09825b9405b80d7019a036c31e89d513d61a7e3868531113e24ac2b7463d842201921bac5b306de08a426184c10c7a06149c08d5f016e035c43e8429080e22644918773034606e41ba8699897a130451283b914dd0dd6012837514ca545c50f463d86f618f21e1d17715320f0c52d45b386de19442d98d5d26be037486386a72c4605dc27c863d13c913e612584610cc2097453881c309f20842330c1090cc11a5e9f085e30cc30414015465d898627bc9a889dc8c7b08a431e45b386de16cc32e869704521304261887911be19842b282f28d2f1974a3d89e50c77061c12496230c7519762d9865d12d2497c349c9570d231f24259465d8b661974328869113de429cb118a2b14ee4874875817701a608442fc87c927ca290a348c5b30ca2497c27ac4bd097e1a4427a83c28d2312f42618a4f243a05642d6856b2d81197632e85b28cef552446e4675887a539a32ec2290ca2101c0dc925f0982130c43c88df0cc61f1c31e848b1dc648745338159083118f653b83c3149d16ce8bb85b313ee08a431e8a990786497c52d463da2ee51ec54245b3a2ee16cc92f962314b612cc54c8187049218ee9d8846301a654a4108802b08c21884313d54f04b917e625681bb04b916ce8bb87c70ca216cc54243c3897a130c2608763078516ce8bb84bd098612fc245947b218e3b8c84e8a9914b629a40ac84810ec60e042d988b5117a22fc3f685e10bbe0fa41d94419897a130c260841886df0dbc4bb9177133617e43e485a28bf31df44c385bd131917b62f184ab0c9e097485981cf0c7209d402e83dc8bc704249eb45bd89164da22d1c4c3097e177c21487e708b24e8a2cbc41508c64da21b7c5a506dd13fe03289ee87731c34298436f86de45dc4e683b915310f7604591d0877345dc1ee83b913ed0fae24d877d03660fac210838126790f768bb83dd150913e631c805c87cb042427f43dda2ee0f748538a310c9e43ac90e935f01a625c404583e5118a214424591770f9a0ddc1b39315142e291c53480ff098b0bec19043e5a2ee130c25f85e10bbe068c0d98773242a29a403a8437082d0f768bb864f097a12fc2608a9307ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42cc130814f04e2266c2ff8a9d27c629a410187c70c8e571c52d912d045a111c1b88367142e55dc5188a47053a09e4820420382b245dc05989cd0406296c0c7836e84e345dc05989cd04865b9425390eb0c5a09840a790b326c6060c3e3836e848745dc05981931532273406d827102b2090c54284a707562a742ff899b218e4d8c52d87c704050eae25386590a4e1762138d177016627341388a930ca20eaa138c0b322ee02dc0c98a9907a628c454291770166273406880e101b609c431e8a9d0bfe266a1e9d177097a13043868531113e24ac41493590f8e1d8c52d86471509064e8bb80b3139a193c0c983aba43a2a12128d62301a610cc1088626848307242194193a2ee02cc1d589f7139a061c4cd84bf0982064c53481ab150a0d9c52381030e56094485e8562832745dc05983ab13ee12844e683d30482061c0c9817f080e0fac549857d12e20dec54243eba2ee02cc4cd89cd01ba10cc073897114624f941fd8363148d0eae8bb80b3139a0f4c120819314b6061c4cd819102fe036c2fd82ad153a0fac534840706de4f5c2f68433058625c4549952114610dbe8bb84bf098203cc0dd836f148d0ab6120819107860ab40a680770755101e8bb87c7262a2a121fdd1771462296c25f8a17231e021413c8fb300e23aea1e9d1770166273432790eb15090bd632c80ed04c902ce3e480b283db1dbc98340b3816607b42b5894506f626f2162cd6b1d4d0ae626c82ee83db02cc15c89cb0cca237448282c501e624c40f680b309861304988887d135e08a4aa089a08573199446e890509fe1c7c16280f3126202cc0f680db097e173417a84590452268498893010f8226bc4db87730bae071486282b9056e44146d642f585ea237a0f6c0b312ee036c30089cb0c061f240f6894507a6159c3e480b308320dcc4d443d3938e162c06d85fb098613041e987590ede26cc24087b5124621f41148407134107b605980db12ee18044e583fb134219643e484c10ad607b44d784ad09e62374482949f058913ce3e487f287f712842b583fa84a713cc301825289e7265c3008a9688cf29dc301898c8867034c071802a86eb092423093da84a717f44cc4203897a130c3b19349227616c2059c0db0166080c30085fd04a60dd42918a6e86eb1f24101825306ea17f430085670866119a26fc2492762118c23080d7019a1972233ca7714de443c20c8a24886751ec291841906e228aa1bac6010f92263424587cd262a37e4208898684a7080c2fe86010f9212f412984f306ea265c4c684d90f9a3fea179c57305e5094e3e4820308ce180425e84df0866037426c89491b9a094a233c4c3098208a4982846689e743b48ec8a77030e26321bac0d301c619442fd821109e60dd490e844902ee0aa411144f38492061c2308ea92bcd134e35380dd0ca2134a26fc433276225ea269d62302ee13e2101c7c90986130453e84df12da13cc10190ed097a373429c84d289e729f426f896d097a130c25f84c1151e15b418488dd10fa374c6e684f31bad137e3e4935f151e1b7c46e88df126242bc988856f148a0d6c51644d38ad6375a233c4a109a510ce4f985fd13dd0dd653e85fd14ed094e3e484c30982080e43e81fd91ba1fca059c0b30f92130c26081fd28f60924a93846108f61d649ed87b512460dd443e41fd81661f2406d85fb03fa094c0e393db27be01cc2308495095a12cc2198077022e02ac125862f23321dcc3e08935127642bc450820288671f2426184bf098217dc3b987c1126a374c43c425383d21f242fd84df0866061483e925f270202dc233843f043e08940d181cb008600ac06884f50942094a27ac4bd129214044ea856d0a65119e863862d0c5e27943e484c3098208a42508879126a2074a3a443388ce1f2421988dd1246080e33293490405137e2fd845306f6119a219c4c3098224c443e82290865119e1ba87c90986130443e89232692293a229c18520fa4e0413a81cb011e08721bac22913c901ce03993df030605dc33041fd816629dc26184c128ee27bc114887d08a502ce06d85fb06ea02cc0fe445391ba119a0fec6030f9212f426184bf098229dc23388dd10fa114c6e98dcd03fa13dc69344678f921fcc1bd896888a7130c260887d1bf212dc6e440b38f92130c26080b30452128443e887911ba24d440e8a28816702cc229864f016643ac05b949913ba12043e484bd086624d444d90af11aa1ed41e289ea88674c441b389da81672794057c6592932162c327822f016620f484e85c3048e1dac230846709be16d413080af01d902ce32c858b02fe06441e180b301da00ac27683aa878719642c5864f045e097c8598a7101da11b48f043b985f600721bac7c90772264c1e1837513021066386851c86eb0dd41b9894087870ee42b3899287730dd44a0935f13190dd63e484c3098215ac33288dd10fa37e43e6898c81b7169406d4073838e4f6c9ef807308d21184084909d2cc609d2105c6130f49080e2b58956824312849e640db86ea082c8bb8a9d01b613d409089f70452080c4cd917706ee0dec50b8971084a16fa101d17728f60f0c056837b12e1048620e86a081b745dc5429177040627dc11480db133651ec1e1843f0c2e3f8206dd177040627dc11484bd098613040908433153210640b78a5b015a25c49af96e5152602dc06d887d1462) (ReplayFast.packedGroup 6 0x1fcc46f90af0f6e1c0c47187fb2a4234042b5831319be4d24682836318da4f9c05b94f886271f2424287f311be42bc3da87b70e161c1c470808311c620ec46e89312a4234041b18c6d005202141cc87590ad629ec27a8cf109361ef43e087270eee22cc48887650c060cb4211820506260fc416e44f5a78e123c1c68431268657945d3821709e706ec45144d589aa0682260c2a7034213041ae84d58f920b9466444c18f922f849e88ca4880f0e0499142a786ce00241538cd3080e2e340d083710981130eb0c88a926211306658848519620bec245849f0b521f341bb8ceb2c92571c98a8c7b083a33f4042827907020a7416e883910ea0fd4705440783422e345f580ad19d64c3c407884d233e101a153c367054d119e9df84af19510a9e00481a1054e2dcc3e4837127ca2da2153c371034216a43e6846709160ddc98a96490f923f0c2b58df90cca237c1538c53188e317463284bf893e5932153c0852ae60a9a233c1a10b5215ac3e481a10cca237c3fe8467277e4c3c64944678f9206841728bc6801300242338d08897b0d7465244678342002461784598f92343a200c4010f6910662b282f0801300241b38cd31876018c203c371196100261b3800883fb0e3499241e1973e30543d58c068013068422c800916e61f240fe40098342116420387c906e20ddc24587cd262a078420c8fa3103a42b40d590af11ba330464e8c650ade199433180fb010a33dc2b285fb03ea3d84769888311b2002222cc40709162d4460a87c906ee2fdc04287cd262a3b4cb168c26880f0dc422c840716862dcc5b48411ab9e4efa203c37108b21f243e6840703c210647d1881d03561ff45ec93bf1939101e3e684a3086e4c54208846308f612249728407101e2f1c9878cb888b32d445cf8c070f924f549e7950d29b617ec30185650eb21c0c9119495186d1066a8a8f55198110462508c8701f622ac9e184098ee617ec47d41fd9eda07f2203c4a10452545407d82fb11561dcc35a43fba70e0af403c921487db09e420f905687d71cac1dc43458f96186a138d2f32655083607993d884071cac2b3931283432c9c1068b27068a2b2c0d08add00c609c20d0c3eb03421f1c32b82030c36191c5968b3125f62c521a2c48503422c9c1f587c70502122c1b38add262a2c2411484a10206368c58f82fb2b3e1cac410882308be0fb4428834487df159c28a8da302061cac98d43eb966a1f240d0420d86e22bea033c64b00cd06860d091771669080e32485770cf50686593820315f606848538b2d0dbe2374498931104e1080e0d0820d090a127c988872b126a202c3eb90af0aca159c2fd85710f6e2cb43ac8703292a2cc49a48603162a497c55a41a187d62bec0d08b2d0dbe23744989311040506861f58afb1596121c0d0820287d72b2c1368b2d09060684106cb0906ce2c9a0d0cacb093e4c4439589351276202c3eb87fd215e22842b285fb2436068410643d390520f2687886de84e30d9c5844253894208a4856893107de21d2019c29125e200ca116c17f2bcd08361788b3084070d7458440db901e237449194812af61992059c61f079100a610180b309861304113887b125a4d2c01496bd0166036c243827081b7080c26184c101b602cc9f6893504a61f043b9822d0052089c92585fb041a20644cb95db130a110447d4253845a00a410688190166036c26184c10406089c925844f0942127c24d897b1306261c21b8271132e094caed81d90f121352138c0b301b6083440c823f016e43240ac822d0406130c26093ed11be19942b28227249617ec43d892d24361edcabd87590e064cec4c9422d81b602cc26184c10406089c9258603041a2064987802904e2128424d822d13de094c52b8a6703b21e24012422d8166036c1068819089e08fc05b90c902b200a410184c309824fb446f86650aca089c92585fb10f624b4af083d3045a55ec52a43d38166036c1068819089e08fc24d8203098613049f688df0cca089c43d892d2af629921b7c76f2ba109c626184c101664fb449a82030f821dcc113887b125a4d2c06d80b3098613041018227249600a42fd87cd0f4100a606d82030166130c26093ed11be1994113924b041a2064014898d08ce2d749878a7d149e1dbcae8856714dd00a601480db040602cc26184c127da237c332881d126a14944f242438bf6087a014c029038a09c468b82030166089c121427181b6080c05984c309824fb446f82708053036c10180b3098613049f688df005209c63f9895e8053080c0598227081200a41b48a368053080c05982270812104451e802914f9090e2048a3c845b1dbc339420d8166089c26184c10c55080e3e480da832f1e143c0808681b745dc542837b22ee036c4b8419389c6065a0a7c4a7086a4f840e28ee30436118c1b3837700d6254ca2940dba2ee130426180b3044e21f440793bf041902ce059917701b61f3454240dba2ee02cc0a7899b22ee02cc54284c1098645dc05980db13ee08a443c884f139a122c9b18ee3094a29a4523837b06e20ddc4b88a31142e03ec262414f816645dc06d89f703262a640a78a5b150a130426191770166036c4fb822910f220744e6848f1eaa4c54534414f897a130c0b787630b6222d4114853481b745dc0598a85016645dc4e6824303262a6406d85fb097a129cb7290eb0c5a)) (q (ReplayFast.packedGroup 6 0x9123efc5f70fa601dc35181348fbb517424d8b188d9f12440c2907d0d9d1f4e31792828f9f0e3420d477b8ef600aa3d8c35d02311e1e28c808a8b6716cc19447818a2e1512333cc770ccd1dde248822f235e1c4e00195a08667127cb594303851612442c884eb0f421db404383030e260cca237d1af08de59e43ed475383ae03b44c780b4877b10a40eb871703b21244117818f042e263c05a8641077611e41de8753066607c43d2471781a21dda1a7c4ad069d1386354960f0e2d065e2c58215032e1384b61477b931e43523bbc0e101d91cee31880b48e6b1aa438bd1f503391a6e0e6869a8383072c0e046cf849a1a8e06886a2825b343c0964677931e1b0401545c18cee1992156ccb5198e1c5c662427399fe4d2466d412d825a0ab48538c2b0a56237c857889b0d9e162c32794990c1a04d460c80b709021ed43ac82730b811b3e8538c2b0a56237c2b689e1169a30b43018613204240246ee90170e6a1cec80d90190e421c9c38494830a2a23e443c85850a691b1e3019020855b1b3c85382ad23ee0d74363472d80d6097a156c1d1055a0d2c396876585ca331a396c56b0c061c66309871920411c7623594c7131d1c6630987412011074632c84ad216609840e881ba8d9f0ab42b5866511be42bc9a482e506ba331a30ac6152a9904b6853849104921b3c0968c19185a30ac38bd34921e214aa096c2ff02591c3e14e83f28deb0a74a3346f18b1619344d841c1838200aa377c1c102ee087a367d1f70d9d1bae30a802b05524e9a373cb03093a040c27d46d78ace0152367c18520fa4e04068802b0396185c5744203893e080a156c4910c9e183409a82ad21391b0606880b50c6204d235dc4210d75166e068826e89f72c0c1018b22825b1b843b9862727be4f8c36084b30c2e03cc9ed849508d6071c85384910cb2166c3ca9561044658c40bb807f005602ac09a862f03e246bc2f9927509f61b1c3e086d7127215b43fd87e9025a416c373841f0d9d1b9eb0c8c4e8b371b843c086270d8212cc30b93df06ea12442cd96310f524a2c3b886bd0cfd1b8630b862727be071cae28c59233201dc317802b015604d22cdd0a709661b1c1ba841d27be4f8c360861701e6071c36b859b0f2257148cc80770c5e454409a46d799da3314634829d067d166e2cd83810d9f130c65e459b8ada130c66385150ec601549a48e97266a248c2cd887c8d8f336c2618cb48d83185c0e3844b0142088a35ac617043e58c4aac87a7257e07c433f433f8e560cfc98846ad88fe5552354c01b001e06721f3c04507cd0546010815125651a9679b8f330f763cd21e3d4f903be01f4b4e83c687430e84b0d46a381c200aa116c58f04591a8618295e5144d1a7e21892848d270214212820480531ac40144309895e43cc18442ff895a0bfc2488627006217e40dd82110ef642ca018c1bd02ee00c2348c7cd26c51a1eac589368cf711fc11f466b8e06550a32ec29d2b3101668bb80588c93062c10f463d8bf218dc0bb91f88c4f1244b2140298052473230dc799044916fe21990ec8b6b11243504251a1b24d2202cc05906ce094226ac5270a710946684805909ee068426a87c904a2343c61745598fe6206cada4251895a1f242b587f311be42bc1ae8ca5279e5ac45f0875924be337c9a48d050c42061c9d891970b1e094226acd0900b20684680856d06ba32943e481e18cca43c4414405983c2016426a44118c3e0bc202cc4f7034211243e68559015a334c675848100b230ec1b88cb105f616d42088bea8b6b02b4675848b1dc633f41c088c280b302b4675848106e2571c6588beb06ee0bec9df80c100b231ea2acc4f7034215643e485b506e216fc2f08c868b7f121c30d85bf2a29186e60385e1ad7a175e3ac950c8b6b0dc42da8b9f178e2ee4a8a84850b7f19ac40e45b58f9a1124a3d848b21da4c5492f8377231e3f0c2da82bf0d2a1a243b895a68b6b3fa47ec82c918a62fdc63280fb2b9515660d087c9094e11243e683771d42118c22b85a92b8e0dc47f4855927a20b94643455997b22f4420f8ba885fb0bf42ac45b385b63baa0f0c4f703c21352233c62d299507860d085bf0b660dc40f08cd31a162fac65884672a1614020f0c5b503c203f42b5890f09fe2f1a2d9c7cd089251ec245936308d20ddc1b88fa92c9216cc6698d0b19d632c46868763272d16ce3e48fe90b663f0c2eb856d195231cc13c8ce48baf199446e902b215a0b5ca8a8c528b7f1f3422481a1094e0dc43238ea12b8e118c077837708ae16d478485bf19d631ec20f8cfc8b7f1f342da87c91e3916d62da80c501862ee22dacca901822f9226ac4d51a1116ce60a8c3311ce301a27cc56901fa13e22d2c765122214c22d1c5630b0d165e3bf88d30a61164e387802990c21562003c029000d161e014880482eb00a40ba457d80525232134c02904d115de0149578801b00a4006456380521f822acc029116114e601488d08a6b00a4476453380521a1a298c0291165149e01487dc8a470c04109405180a21e1a28ec7632c2d00fe2bb803e8a030bec50044ffa142520227cc811047913de8bb80088983141c3719204862701fc177c4d90c3a0bba153c5730c3a5252004c009054e3422004c2a7170a13041538313001112f624b8d228627068426a831309790fc639387bf0dae156a189c4850f92) (q (ReplayFast.packedGroup 6 0x1f24359480582ce470a057c0b909a215ac3a788110d56184c05785671009204605c84d10ad61d3c3098567198a1f245ee8227090e127c3959311126a24e41af87fd215e214467f90c92902486c3db858b02ca056c35893f306e633b465084d585f602f43838801067a0e24134433b867a154c19d44d18ace2e0205cc7c90fde33140f080b91901133e26884cf09a920264148c96900f1c3424293f50196205442493ac8fbf2e040f08b6285c7199446f87fd05c62ecc0f08bdc85c70b8c3ef8cfe8fbb21dc3ee47778eee078457a480599fe336c401c60316b11fbe24f8a9a8fdb237449887c926211f8639286de81730dcc05c47df890e4fd4ac78ca28e7703b413043c38c9e19641e180d714e11aae32c84290d56035c066866101da097a355c6590852063c35580ed0cc21cea3eec7090a711e161b98bb28ef70dcc5b144e989d24c420c7c48f031e09123bbc2e50ecb32040f08cc484ff3c3c806900f201609fc7da474f8ace2c8a39dd0b308d61cec538427f923e09fa373c48123291ad624d86b48d8f1cac58046c190e23d1a35ac49f160119de26e850a8ceb243477d45c38c5a46d22d9c049008a170a010c0210026583c17a403da0da00f41689518807b3ee41648fce807700ec01e82d105ae4122194c3290b663bcc16990668c6303fc4f1403d807a417a0f2c1e51d5e3afc0fd8ec68397072c11045e7903a42b43fe90af11ba5b622cdc233224511be1b880b8833b1d3c2f34113ac76044c0ce41db856e076c8ea430180561a8c05a42ff86021b0205cc7c901710a8e276850e84774374b0b412d8702059cb0a40b9825a08ec05c8ac50baa02e459182ff0dbd02e615180b906ba166a05cc2a3017208ec3b7860d08061e843b9835d08dd08ee1ae812d04762b145818b250b3f4c441afc48706bd08ee151859b0c2602e415187650c6208ec20186770b3d18c6363834a8bef43cc257459b82321cb47b042a386ba02e424682a30bee063431886f10ede346c2cd4631854602e42fb818d091a1dbc222856b1a36539c3b986308bef0a8c05c8617047617dc58186b30d6a2b5a2fbc0b9054608ec33a836d10e217dc33bc77308dd17de30b907d0b3e553408c85f688df15ac318435f926a5b6c49d423b81720d7c096856b0cca237446f87fd11360b9411d42a3854602e433b836f06bf1b9c2cd840315ad0a8e05c8677025a0d2c2b5865b0cca237449882a30c1a4f8c19987c10ee61c5c1af846f010a1d0476246778cee2c0cb4187198e4a198a11dccc7178208ec66246778cb602e433b86130ae615ac38c47538bd643cca364719a0161d4c9f1836d08de55dc1af8ec505a63f2a33bc56b025a1c6433b860306951d4e08c8f530e5b03f407f8c0e8e3b141c024850e8e2b1db43d446b5888a164424681c727b64f7c1b6859f08d21ad43c2828d010e1cdc38a4717888644c2237c65908de075c396446f891a028c429963d008a11ba371d311157d167e22287a7038e4f143e9871b20fa19d42b9954d0a86167c2fb4675891a0a2c072818908dd0b0e05082c28b3f035408b42c38dc6143a03dc58b0be201ec8d440b9825a02e45878ac52c0a2c942cf88dd11be1ff48578f7302b257a459185670a2a2c3c0b089051262089c4ad85cd0586508c3ae876110fa1c1443b83f10a71167e36f85d516450bf628a85670ab902e6096859f01720bf430587f311be1ff448e8f7302b257a46878c2a8c17343c5cc42fd8172182c2c5859f05fa1fcc46e88df12621ff448e8f73261e0564af48b8123321dcc9f9935b19d90bf609687168173167c2b5830b0e3a089c23f87f311ba237c3fe90af1ee6576c987823f14e62e0c05c82e50f6a1d643ae8761074a0bf467787890ce90bf624d87bd10ea1c8439382fc8e3b04b42cf8bdf0b421fca38bc2e506ba2f022cfc2e506ba32d211dc2270186145411d859f11a91756ae885d52bd11b3e2c5860d27e50a8e33288df1a1e42bc3fe8b9906120a8c3268c2a832f1834b15860d0f0a065a33bccff06122f7a318c6650666516a2fbc77b01aa00aa270d43515922acc0b38b12880710c420142ff91ba24c4988825986ba2c0a096c49104b2092409642c3961e2c8c24083c90f6904b609690a705860bfc27044fb87924d22270cb2307920ef217fc2590c2604b4853822f15ae0bfc0cc86e685ff04b485384e10ee6553436787d303461c5a161c259214e04b49ed82ff27be125407984fa84b3096484694710c9e184c09690a7092218c48b1909d058613b433b85f70346076c38bcad716462c642b385088cef1dcc3c484e08c63096430980ae8b372c8c1998b030ace2a6a270cb231632126ca2d86de84b304b4b4182588607159c5584259825a096433188dd11be42b4857830301e60ef430991f70b361e2427081db03a619da2cdc7dd0ee613840d1835315ad13862fb87d309da166c09a43038cc62374856823d15ad096612c8f6b025a1f74331877311be42bc18183bd964a4d2458743038c261384181846b0d8247dc07643038c26138438b8c590cb212441de824d0c5e18c42f88753051611bc18144e198b2196424882650bee4f143e9846b09da1a8c12680b5042d09669f1812d04b2184c24887dd0ee631643ef8717048a0d742704259825a09643b987890fb9096621486590c26124481091f70e3a1f7c38b82590eee) (ReplayFast.packedGroup 6 0x237449893010bee0c945ea85f7064a12ac337836d17491bb630086668cdf17dc19286010902209c382866311be42bc3da875d0e1226e42b688e10106238c3fd88dd120a24c40428425074e08140ae816b034606c412e851507e203cc29c812b0176149a2fbc309179916963fe8ac516324c3c587848d03fb10c40fe455580b215f42d2830915ad14ce211870e88571f3478e42678192099c2aa43ad8efa4d1a141c42b2729099e01b80590bee0dc41d6856d0c02198c470808311c61fec24587cd0b520ddcae390152042592420e879d0e721cfc3cb8fc3205640ec81b9033000a099c35786cb0dee1dd429985350fc623e4376872f010a0a0c10343ad806e01642be86010cc6237449893010bee15b41b8887711c61fec24587cd086e0ddc91a88850e5e2fec24f96b70f861dcc1d68bfd071a009414c875500f245e48c343ad8cc6237c8578481075a1ed22fbc567006e016430083710cc6237449893010b7a21522aac0c906e21f74300866311be42bc2aa856d0cde20a455e455581921f74300866311ba24c498083710aaa17dc3de87dd06e20d9c300866311ba24c498085550fc21f7c4738bb08fbf1f843e684370fbe16a44738bae8fc34ebc43047dfad6e1dcc33188df215e12043da87590f4517de30085f70cc5155633188df0ffa21549d7888f0aaa2af208ac61d02290eb632f88e10106238c41d8085074e109469083ad06720b723eec03700b11ef601b80590afa0dc407787cd10711dfe6608f5518291d963338c0e8e330da45e046678ace13a2207c5670efa027a147d30126222efa064c369051e00dc1bd80c90c02198c46e893106e6159c9888764819303241e98ca48193332424f965d2d02103c3eb400d81921dfc469800c851f0da401b828f06f62f845e085dd8c021c622d2cbe1173215f62508d18851f00dc1bd828f16ba180446f87fd215e4c3c9fa8373090e288464096d7104e1ed4b5b87050e121dd43bc85a4851f0dec3f08cc883b7127468c4037815e22245c087c9006d074e3a281918afa245a0b6c789095208bc2478431052e0e342c8869f03b6450c04381d303ba541c147802b07ae01ee18283cc806f22244398713111202bc01b88730fba05b4676849b08de328459185dd0cca1ef4b4988df11c21c7c3b990af01065ac43ac807b19fe09cc3018429032203cc08781110376085c2638c6908865542263c0850ccd064625695330346131c1b18c6880f71964256864f211a183441e8c5900f6064400081bb0f4a0c149ce844c82db2c8c7b5816d0e2603cc63480851a411f760578889185621cc2f8cb230e26007a2eec88910e611bc0578b2319421f249e88bdc8a534c3c66d44c7810a108c10242e3958e4c3c588426997364c3c60d41e184d22ed20a5cb6515624f3c59f40af8f92052c17180af03c10fcea908aae83c30b8c237814b11121f7a0d7c58110f905b60ec84c68297159c1718887006e1f740a581e106ce11bc64b846f06ce2bd433288dd11be238c470890510c642bc3fd80830f7a126c38f96930ee60fcc651816d0846069a0b6ca2102da02140d3c363188105b63018659095a081410381a3034e06bc294816d04ca02ec2b180f3112e177417e43f386ce1964256858b0c1a51942f8962b00f6323428a84e70346108424083810aba0fcc3da80f305361d641ab83050001052e171846f0fba00dc1b3814a911f2af49878af08fbb4f8c44342e3910e196423b80368297173417185950a2a1b7c0f088dd11be288464b8bb3126224143fe90af27da1ef424d84870f820fc4a3587b70e921c840a587dc911b15b40f0488b913e529a443c7c9110d22261b38036910f21cc444888b110e1992445c88910e611bc01b88df215e0d9c4148c0091131b7c439846f006e237446f90ad215e0d9ca6796a2910f15b468f488583c22fb243dc4a9229520e641c8f1d1572032c568487783c22ffa085c107021600aa439c369006d20d64148bb0900b4ebc60047f1a15e15ba06dc48701b51fbe0d58499100917a624b829d2ca9157e081801c84e320a438680cb04e10a969fa80cb054908d6242870d27ea032c4078815046a21d442492fc8713184c3f842878bd24752057c56d060500de3e480368083108c1fc40378fde00dc41a8041160a11bc05782871a1e3042020c0af0f9a1fbc41a846f006e320c58280ef00822f0a134d30f191d00de3f788350abe1acc439846f015e0a1c38c85fb0fe20b9424282fb093e2c6c56393110e56089c49a893910021ff4857885107120e1cb5790c90ae21edc19e8037017a1ac438382688abf0b942af47f18f121fc2439c2e515b121be134833c8fe310dc47d47ef8ace02bc41a846f0fde21cc29588df215e2374856886f050e15bc3f8428789160a1a439c1e115dd21bea90886186122eb2143c4a70cb20a1a41cc8391e390a1e1448ee12b060a1c2d4826122de091242ad3af15e520e606294ac906b0dec0574833890e12045ca47f18fe208f45fd474f8e9e030c0628bac8e9f504c55f415f82be0802389c56b0e9d0c064c78300825b11fc09643cd879a1c4a417c44b21351ece2ff87b28247126c091482d88de0162017c06b005d0a5e25482969057121c54f457d8d6215f204fc5fd013d048e0d98122904f1f24445455f88de2bda05cc6030abd02be05c80af0ace331440dcc2b1023)))) (q (q (ReplayFast.packedGroup 6 0x224e23181569123329c66580631861221e6538ccb19c230c4679849f05f608a437642d182a631ba167c887059e0b4416d8ee8859f41c41678ef8911f3b7413c8ca686733eb47a483391f79221e83f8eef05a641920f9cf831eee07cc757488590e631ba397c72f18111f8e66582fb00450ce619c87e290ef30243978c1e90e71094670486187ba231caeb4855a7be41f4330425b842218bc316826104be11a4084866104b6055a3f5c21b01361faa420d0b70bd11a8623e82fb0d4120fe21e845690734604b2847e38fc63152402c39302f64cc23f1c5532d711f8606c85428fbf2f8c29d82388fbb317c1c08c6687970f2c11c47bd897e24d23bbc70f2c9d10e604d8438839b10f40e64765994e2f8c29d822725911d5698b89388e771cac498884d27fa21d2397c27917f11c3e8c0936f0a89150e2a0854309c6146401546ed870220fc42087bb10ce4c8a350c72b22c11a1613c8c668ce7041404d8547043519c625584568bef060c12341cd839a17da106c20d27c119be0e385f78c2e088a2f6c6212762061c34c821e8b4b1884342408f811e00aa2b1c09d0c525a422afc0b727011556222809d2951151e0bc8189005514ee65380cb17c514ce39581030a8d14ae88d88288a530bec291c72b0abd140632c873a897b160c29d43f385f608d21e6c7630ce10eb62438a9482fb123ca42817d055f09d412542a5a2ee2e1c1b88b8706ce2e1c1578b53054a16a45bc42a596d62dd417d8b87171211f438683ad054a2d121d6cb6b08fa0e6417d848b0b7a0dec1bb8b7f093e2adc5af96490702031413c8dbf25910abe5b58b75170e2e241bd8ab72a2a55ac2804299819654b49fa4175967a2e0c0b98b76809712040254147828e05d20f0c3f31701069e2408801198a0bec650418f831e198208ac60109361df4a2e407ba60206cc1d640258f92078408a848f045e01ec01b84bd0c022d742be88dd11be238449888b7215e020c98080250b5233b41c684310956526467f82991646069c65096b10eb24d0c1eb83cd271a17743508cc4834f00640d38c6885330da42914025806e30ac61183e306e2304460196b72d621dcc3ac802505325a94339411580f600dc25e8b5d11ba24c4980811519b616f466b411596ba23744989301022a33b4245837706e21f34b248c632c4e326208acb5d11be42bc46e89310afa14a429585bd04e632842de82af0c0212045ae88df215e1ed43ac842518d20d8c66296b70ee60452157c6010902209c3838b5d11be42bc3da85bd01162c8c53588dd12624c04470808311c620ec299833506c631a413c80850d260b7417081b10da20abc2c3453396ba16f446e89310a4514ae6158c03086e0ddc3e68bf306f6109413c8ad920ae0214ad6452986e20d74291d311198912f602c847186f634020f0c7c903c109a61bd8bdc83c311c45ae88df215e1ff446e893111d21804134807b03c20e642d48a6b17ba4c04113848728d65204a11921b19da056c3588759019232849df830f0e0e2c8c171836919890b8e24f96b710fe1dd43bc819883c311c45ae88df215e1ff446e89310c0201ec25e87cd03c22f3c980848117ae1ed421b87590f461dccb5b8367178507861bd837105c64efc0f044bd8a522f72134c7c908e201ec5ae84bd11ba237c85689310ffa09a42be8c2b091207f49808c2284d3109c13444bd8afa2e6a238c03700f61146680837b0fb9113e2449314850b0e04142442d834611c21eec1b30efa433a0a6c2fb070211f413c82852cae2192045c5e30bda04140a683dd0116118c06b827504264cc21ecc29d1f590ebe1bd805887171d8cb0e407b8f9201ea064c48d046212ac218838d26864e341eb9539051a0f3408e80c885ef06cc17b42c7836612f2156c44f289d0a2e1b48c80850b125c29942678f3e3b6212cc97f0dbd08160819666834f0e34216828507aa55bc95b4199871614c2064c52324a102ee22d83ae80f7096405d848f006e03241338059051614ac46e89312602237c857856d045e06642be8601100a2024255838d086211448a195e503ba4e341ec83d700f6289a05dc0370192099c02c828b033215b430082ad08a24ebc2b6852b11ba24c4482851507e214ac46f90af11c2020c47187fb0ada18045108481104e1ed43828587034e021421283a7040a05ac0ae81b10ac602ec16344518ada1dda1e7c4512c350ab69d78c8c85170324133803700b20664300866311be42bcb514259833200dc064826700b2180433188df0ffa08042b683092089080657a93f5158906660648267040200dc02c860104b214ac46e893126020ab4145803700b21244117857d0c0210c41c69593051a06642559539023a49440ea81cf131e1a8ca4d86330269066611781990ec90ab61ae866719790a2e1ae803700b2096429588e10106237449888e30ff6237c85789050ada1244300828b196a0ab451c864f0902209c3da851507e21c142c383cf06da313a1e7c085084a0e9c102815902ba05ac0d8824d0ac602dc163c0f702550a2e01b86ed00b10966300866704b1080601b80c904ce01642aa86010cc6237c46e89312602169447080830bee08041848bd4840300641b68309174900662558431071a0a3424682312a72047494d81cf03aa068c89782c7010a08040ac934307aa1dbc1e7828b0032526a2fbc6010cc6) (q (ReplayFast.packedGroup 6 0x121ca40946b0f6e1ed4677816502b61ac41b984d519451ade85787fd090e5204a3587b7016e056438187508ce74c045bd44afa15e124a171c7c905c6009417284ae85c70b94988893b11420b8c257c5a9155d0b8e32d8b5d0bd600242d4836f164900a633188df0ffa4f54257866311be42bc3eb8227090e209c3da826b0051052624f82fb0906089c33187d72d6e209c46e88df11d21c8c3be870b10ea1ff413582e3029243222c9c6b10b25190e4188cb28c371d4c2ea8cb68beb1fc449a43c38aea0f0a1c7c5f50c02180c6674155871e06040aa89208beb2dc42fe8b728a6b4fd45b4453389560e349f0842f038a115c2f186728a27073c1c744e5a6221f545f244938c3a100223cc5fb0bfa10045a0409b888a19e4aae86212186026c93943f58c2e0fd212dd0c72702035c066825a87eb21540c48855038e025c10e43c38bf60bc21d8c77d2602231ca2c43a386be4c021cac48d088a08c4255838d0d9a0a34a9c811c870b1e0c1ca43838eb254d2070c1852702521407080d10c5a084412f955b04350cf69808b1c8677112c1be43398672468c30d4339a4be5a149c0431d8c9a20aa18bcb7f0efa2e3214fc47d01960a7c4148923125a21d4852936685cf0e0424b961b244d0b7e04d81c5043605dc0c1869685a3127498e414182821e8a167c57f26f50afe1c084970d6d0a7e38680cb063a20a20a1c5792ca504f639087270a690406a608316801b0dec00640a7a31e1c3a036c1bf2bf900b624090af0745005e28984cd0d8900366708369001a15e41bc8373014e329c6658c6f04f201b4080802d095604f45c380170c5a19341308d0703b21ecc6844017801a15e4053837306f2329c1b48ccb18de09e40368101005a04f45c3801717c6059c25582fb08fa4c443958935003a1ff407982391ed642cc05b86390eed00b603680a706f20034aa98cf3070200b468386bb26ae2e1c2698be2805b0da4665837918de33cc14e9553001a15e41b98ca704f201b40808839014e050c5c3844d1a6a40fc68493930cb2162c306802d0be9050e1c082fb093e11f42698be3044e21d43108923080101b61b98ca706f231bc13c836919960bec24f847d1502029c118800d0af20afc41c8fb5028612ac09e8b87002e21cc2498be3044e059c16787af0e0e1c2c1db938310b2217c1c28383109a20ec424806d216214e406380bd0a4e0a7c19d42cf844e34bc18b93771f1e212c1bf819b214a11e432682390c8654020a1c49f18de554c679814307021bb442c83b10f5e381a15fc373194e0de4637827906d2332c17d847d001a1c0c18b8843109224ac0a18141059e0afc68342cf8ec61ee215fc7c70f721d6430e87a0828731bcaa98cf3053a050a150c3e507850a1e25582e6802f12ac00b414387020fd200bc0dd01165b4435393412316014c1308017216504f686093e1026e4d02080c7330e7a4dbc3959060814f0dcc1b4889080db0a8419e86cb05bd00361bd837918de00341bd8ce106e60dec1b487e2801b00341b4837906f60dcc6708ca708fa340c036841d2aa6221425582a519964f84860845705f6127c38681370c5a0dfc231824b0ec901b61bd8d0306e6329c1b4837900da029c9b7926925c21c3416740a786f6340c1b98ca70e1a01b41bd8373194e338413c8369209e1ccc8b6905080db0dec6708373001a0da41bc806d26de0a4c344868b0f8e1cc42bf874280db0dec6818373194e1c34053837306f6329c1b481010afe029c1b9837b194e09e41b4837900da04e49f18926820309e4703847d199633cc24f86be80db09e43e38fb50e862254036929706aa41642a88f68814f0dcc1bd8ca708fa09e41b483790e0641dc053843d054a340c66582fb062e212c42490a512564d643b18d0701162f8c0b387de814f11f413c82bf199633cc24f82fb053a37fc376400d801a0da41bc837b06e6223a006c00d06d20de41bd83730f8e39fc6708ca704f2029c09e810124d204e40a189271f6a3d943c4904b0f4e4a5c143413d84f211f46818ccb1862127c17d870d04524ddc18b839f1092552a080c57f06e60de41b4810126de4b84443410186f60dcc1bc8369001a338473f8ca704f23a9c7da829b252e412c2998ea520ee56da053d55309c900361b4837906f60dcc44782d102860da41bc83730f8e00348a2806f0e8641dc160400d86e60dec1bc8369083a139416892690272050c6708e7f194e09e449387890b9a11f41f0813d06722a046818ccb1862127c17d870d04524ddc7b4905d208e3c8481883850706029c08086d100190ce6168814306f20dcc1bd8ce11cfe329c09c83690e6649a413c833885a30da41bc837b06e60b44447cc6f19c21f8e65382790fc51b562bf95d885a31b5414d82d10a670dec1bc8e7f06d20dcc2998ce10f8e1d0c38f8ca71a06332c23e8279093e0becb2a870d27151b56168836906f20dcc447918105261a24345857f0da91f8e65387e31a051b5636a879f0a21223e1b9837b06f231bc1688ce1112e223a299c565194e340c6658c31093e1454299488786f21f1c1b483730afe1d0c44396030525225e65388958e1a340a443c37b06f22252272cce109ca39fa35fc2fb0dd91396653847d110d0b461b4837906e61cfc83b82d1252e0b04007850b0d7e508427242d186f60dcc1bc873d26de0b4444ac3a91cfd) (ReplayFast.packedGroup 6 0x6400e805306f632d2029c37b0f9214cc65e83f51992096c5e0877d088a4c0449b87e705c6331c0c685a4803b0064008801d196a0dc40088019003a32d4a3b8cb9094e2bfc63e8053177a4efc407893108921f34750837708c620fc32140538022006400e85b5196900762d4801d16063314222805301c20322029cb03003a3314640805301930c245e0405396060074662856d091e09242598cc700b21f242fe93ae803b16a492f8b031782121c3e493d119020e544168cbd06661df49809693126a0d7c2b290af0926331a00cc01906f600640088cb50f922dbc012801d199215e408a8cbd16de017c5e08cc916ba237c857838d0ea6486ca118cc70eb21c0c32685130fc210c4064933f0d6d00763e4805f17821d4c2ea8cc68033004400c85a915fe2db401287c9003a2ef40298cb90c024f541b88c7c80a7004457f846f27a231f200ec0110f922db457f848b0ca20e1c02c90eb0c0202dc2b5832d06ee312a00cc011196a2dbc0128b0316de08c432d87c9003a0024300811516ba32f446f88e109560e3421888b7215e020c029848d01920a34a9c80190ed2021c08e8c4f056a259a029c431071a12ac3e48231190259849ea8571104e2f043ac8703091e1944a0b8ba72686059466381590b0616b4266854505f210ca00ecb0316de11bc640966108060ccc32c87c90ad64f443f996931782237c3b990af0ae21edc3ac870300a603cc00e825e80a74f445e0908d198e180c2b584c7189e110c105401d885219449e381d701da10ccaab40118f9200441b9801106f6014c00e8c8d003a00440bf8bcd0906089c17d849f0e561f0c49a880106fe0c7466a84ab087a0de422b431d893e1cac3e1893910a217a41bc8c5682ff134c66d85f52621014e008837b003a2ddc01280530f92127c39587d70c02337c8538bcd26221d4c49a831d19b9014e3e48011003a2ddc0298024814f022c1f2817f04ba56340a2405396ee4c44029893b19be22845ae4053893e4c4439589350ffa42bc646857916ee46542b887b70eb21c0c0298bcd2b1e5abc3eb946b19ba02dc2fd81592675014eb3686a713da0a848c5846100a61402008c01d07562c3c1b887c9014e004400e8b0f094e1f342248ea106ee118c5718457161a0fecb6240a78f9200441cb84a7003a1a443e680a701de0c845d788e7179d0c8678e80c30182323a053c011072e129c22487cd1d42118c1bb883f07f61a4400e83210c5a18e4053803b0ab50c860088397094e11243e68ea108c60ddc41f869128ee016400e90b301e60c841fd8fd9094e0074a81855b1e3a0a740608c8a86432ebc5d18bcb05f64c0485b8320872f00749f28c8c852345bc354892482a71794009d5af2429004600e83fd06e200741fe84a70462153421b844707f6004c3e48447086e1f34216801102a5004e1df952f242a1764034401185220a4c00880130d1a12d41cb85488a9b1f2400e83fd0f9a571c1bb855b09aa0fec2a6807580ea4f5a2adcae317461eac61e454d885a135416092470d2a1a24ad387a70c3a1dc22a4c003256a0a4a26ac32924d200ea216c2e515c50ff658783ab8f920b921c1ca19230d0206a409423016e19aa00ec01d01020dec3e483fd075614cc1b9844501364c4449a8937215e1f9c2168cef192e0b8c1c18570885b4c4449c8851126e1f9c395877d05c6328c2f4837918d50b8e11385830bfa0b8c04f43fd8f924c4449c88510e560fd4299837319e232942f4837918d90eae299825b17aa096c1fa8be10e56575c49c885106e6096c1d542e38a92177a040c5a9010102f62fe93d48103007404080bc8053127ca2e87d70eea1de4391802881031f241718059010212341ca82e516321cac988877d127622841b696cf15ce2c9414e9455134e0dfc234957f07f902061729311126a24ec85788a12d46508c59187032d9e020459242e3888a11bc20182e515ea2c643959311127221442f48ae7014219ba05ec5a90f9202f20f6c07b0cbd02f605e8ac505c611bc1ca8be117aa4c0449c87e903da58645ee41ed872a2f543be856b013e07b45ef42e3a7ca2eca06fd44307b502f60c294850c5a123c22280e12a1211a44178fa880f7237446f8931215e4c044048cec803b02f417185a90f92007459e949900be2e0432d86ab0db20dcc3368b62803b1f24012805f0af2135400e8bdf0ede19349888935215e1364249861d2d8e14fc24280df1765007602f8be10c02160c03d8bd5095610c4988893b1142197c3c282fb262224e442889370fce1cac24f9655003a0a6c2a8842d2b851356012805f08062f543959311127221441b983ab976617a41bc8ba4870f056c44442f9ace24f5a0adc651243a0eac12540bd8f9202f2063c515018d02f6171815b0b521cac9888935127224ec3f488a1017a00dc5c08b850ace145432f80c7a7da173c2ad40bd85c6056c2d4877b0af2121c9888935215e1ed43db893b114224e442887fd127a1cac24f822705f621fc05e849317061354395849f0bd2460c5bd854d08064fb42c18b84817b1d1c38382fb0d621c0c243865b0cbe0be45c186d90b4e100c11c8b7b018e02f41c3886e85f315e417c84d586f22d5a17cc64d0bd22dec28985e30fc1059632082f882b7089c32d80250b52127c39593110fae202c49a89390bf6180c2b287fd215e214417886d90806))) (q (ReplayFast.packedGroup 6 0x4947b04267895a19640e882f904c1037e1cc80c906ba0f8c06f848f03b6016418e874104fe0454b408fa70732032418e879f0a22143c93991d704cd0456630811516ad09fe1cc80c901be123c7d383990192037c9e3835d06061cf439b8741063a12b413f88a30a1e14448eb927309b60d5c3ed94ef042e1da4277830684ff4f1c18188a3063a076c2478799174e289c13f850b0b8652941a7427f895a08c493984db29de0d5ca6287012769037e1cc80c901be100c1c684312bca0a5c882835d095a1d0439e951d05ea19dc87e838283cb2b845758abb01222a9206fc39901920d741968205095a037c3a0873d06fe0e0ca5b80e90a824d0493990b3069a0ea206fc39901920d741f1865b065a081402c84ad0f5a198c3a087370e7a2374498828d06fe0e0ca5b80e90a82037c939879f04fe3b1c0938f1081bf43f406f879903ca2d5a1c1c25d04c245fc9a040dfa96e43f407480de86ff078c1309341009e170a102c4ad2a5e5644b1f857304c217e4316863904090cb61cc80c9095a19640e890b30e821cf418f8321805e537a18fc61327e10c761c684ad0462123c27a8309a2860772181c48f021e044410b838285f31374309850d0bde1e9a17ac50f0a161e7c3cc955e858b15ac181406f80de028a146d30115c90816024853e83b712b421493c70376228c17a40c98f92076c06480af003200441bd87cd088212242e68377262a12e41b8820508d21dbca7487a304bf1a34344878a84a71f34227420584a65b3c46e90ad126208149808b4a84a7094c5a74205a92e545455641db8f9202bc00c81db019212249b480c90022006405784410f9a0dc45ae88df215e180408a8bff2d6252f4b5b40c98f92006412f8011169a12744c480af0b9a196c10285fb0bfa1b64aa28b7b0456505c3b98b3d0f82466c45584872b12032212fc0af00321f242ee4253aa8a2df2070c115184102ce6008c2d01222e62057c0b3075e02cc070801100320fbc05741f7a7a64fd2057c7c906f611bc05781f704da0c2456840af88de146c0a380ae83ef2ae44738b9081c303843e481d681c302cc00c801104a60dec23780e115b2300c0a3825e81c31f24237843f01c21f34b5e85730a6e1d643b981f72d621d0c491871f12621efa12fc7ab1735094e059801900220dec3e68441091211bc3e48377097211a412f85fb0e2a53a43b7825284bf184c810425385ca59f2070c2e515a102ce00c801101c202cc61783ef1a01082e222856300b102ce070801900221f2440d8259006e082c08e80b3173230b411385670a2a4c442748935215e21e42cc921a816711143b7818d013a15fc05994e70bde5a2a105c46f2cca2b5a0fecda303eb121c2f340e18f92006435980e083af1acc00c40ab815600aa070c7c9002230bc1b78011003230b407081d70b3e2e620ebc11d169a1c942f540e185ca2b5a06dc025170900663e48009196a006400880091a1e302a004c0090022036c1b8837b028e075c0fa80e103f62c1c64287c90bc107eeaae867906ee49ca070c14703ae0dec070845915dd03860a381d703ea0dec24484450f921284070835f08121f020fac14706f6116455f41d786f62fec3e48ad30bc22e4a0dbd60b277d051e2448445030a1a44b72846906ee47fa06dc01100121f240a3848d0f92303c0db8cc728aa18843b793212d424234378858b17823314a3c80da836f0dcc2508229147212342228b03105a11bc2fe96cf0b065a84a2e87d71dca4f0c46f924b071a1dd43bc86fb036e06d407a88b703fa2f040c294d5265233140b2c759099e16aa0a3c165028e00220c8c38d091e06149c086990fd5051e6408147198e06343b79461178209b4a588cc4828f12841148147199217f4b6785830fae4f0c46e855710f9051e0c88445028e027416786d522020de41628c4e83a7209c33188dd11be094c3fe830f290106466878b0282cb0044607414786f221c208ec61708a5038624282290cc64f5446f87fd215e4c9411f87b706fe0e341878b0109322002064c061028e4322004c7c9001100661bd8afe801300640048b6d0022302c0648cb90c0206b418f837b01fa2bfa064c00900322db401280c926be186c5de40c9801200446058d0f15fd006665a80098f9200640088009168e0dec6878aa88013004400c865b004a03240708165023a18041c78bc70786002208ec6632d7e237408e90ad084e33020b2c0e1019200943e6844109124d7c27b8d19092a12e2070c0c9004a1f34220819102ca180c07084a11fd207ec0fa91c282cb198c08e837b02c90646012935f211a0e240b286031a1e2c1a0b2d6bf1a1e2c02064c025091205945c98753182619340648b5d02ff175460a41658f9a12249af8165182a045498a8c0c82cb1f34220908d08de304c5fd86030bd6237c85785710eb205943c487a282cb1f342208c0d093652aca2e411d91ba1104251838d25c903263a98c1311ba237c85681fd10561dfc08a8c0c80331f245b780110032303c0128bc10ea615f40644019804a303ca4c801881db1c1c0e94019845228e40768cc7094215f41f086030bd651743eb93c311be1b4c85780190aae1c841b9924b190259842c285710322209a076ccbd09325afc68c8603019103861b78bc4819333241b78cc680a71364a7c934d21d100762b58b0280331cb458140118022) (q (ReplayFast.packedGroup 6 0x10cc06982a90395045600180b50276051c08a8af482770614247822f071a12a41848d1a81c310bc0c840b5827602d41b483e315e902d61b480b5027600e407040b586d204ec05a83e3158902d61b480b50906198c46f87fd215e1edcb57830f2d2a2374114813b07320f8c5928163094251743eb81d3032902d605a813b00720da4070c3e315ad02d609d80e1016a0da456440b581c204ec2fd85fd07c6000c5628be120fa027436a84ed016a0f4c5ee40e182760f8c07085fd06d2055205ac0b527e200aa0aac1f506be09b41f18003088a06840aa8b23163215cca37938506a608f41f485531fbd04ee687816d07c604ea0b6c3e300724f445cc41558f121a6a09dc0391801049690d96b11721046e9e88bd4822b156464b4107a1b25ac2076c56b0b8103a607486751de503a607495a520ad03a616a890d20bd02669c0925f2d1e3c0c0f3403986d200e2023cd1708ee18e408680970596084201cc4ad000600e492f9381030a431c31690b323461114a544039800600e41c681c50c8a10bc99990c127c218dc0878547043e086c0ab85f9008e1b7201cc3630006041c04c8115095a4f6c1b38059088a2644076876d00724b747f490211f8617f407482d7205502660bc8189023500e60018107013200e40bc811b841217e201cc003095a4f6c1b38059088a041c08a89910eda4b7404c878d000a1da409d821f0fb606f40dd874106ae249c8eb80390bfa174c0748fff05ae3f7201ccfe10cc6405c16b8038822b18a4001410786c6000c2568445022a18a4112822302f206240e181bb00560c140839558822b000c25693db06ce01642228231022a0894111817903120f441e081c3037600ac859830522c904562fd87990cc63fa4769902b05b600e2083c73702360d5a076c3db008e0a5412f87a48073237c3fe88dd12620a3401c8831187d03a657587f311be1ff446e8931051a00e462240b384022c8a01cd3bf1749005641a8bd68007000c1cc835d0191000e3e480390f92000c1cc80c907c600545a68d0f06d22aba001c7c90006180c3008115002a0e6406480b301d2526468780e081d3045400186010c06005405985fb0732032407680e90ede041c254838d08620a5c97288dd0cca159426c8124820f2f542ea810681d317ec32d86d919de10c4074920881db045400186010c06005405985fb073203240d58f550a1220742b287fd01da0bc41b78be081db2f7c65193bf01c30da459240b3985a0dbc61740038006198c46f90af11ba42b4b5f8229022a0e6406484a10afa1f5ca2e8353047a1dcc36981a3034a03cc070949924ba228c10b80b3192e297c67784850ae203b441340e18ee60e6434f90af0ffa325c5ea819529020c3ca1140b389520adc3e74003822a00540598c010cc6237c85796b10eb2005492e9499091e08bc33188dd117e0e640648c2d01c23084254838d086205b40018c2f060a085c15b934f12ce068c3a640e1802a49740ac866311c2020c1f0849b01c251740cc807f293205542b98613054502ce08a866311be1ff400a80b317321dbca35815929210666ac08206832b1b4c857921b0e8a42bc2439423243609ac43a86b10dee06620c0c0f3098d041e2be8cf081c3038461740cf806e114429a8b42816b0c140838519019e02d20aac651231609ba001c38d10f6000c1eb411587320f8c06440158f920052074c2970eda1da40ee8069860e023409d8700802b0e64064835d002a00e6012839901920f8c1b48b63004a078200ac039073203243b784ad002a10c40ca806911b20bba034c399019212b412e8399019200e4256876f06d20054218819506c649ac177401586c61dbc256811501d20e3414b95e500d200ac0dd825d21660c140aa818103a20d8c3b7822b0f52444c00a41818e7a05020aac3630e821ce4a7187a281d31dbc1b18115095a06541b781bb01d10456326858f0302055408a85c881d312b412e84ad0ede06541b194b701d249cc08a94ef02aa00ac03c917106ad03a6a5b84ad06d20654326949901d242cc31c84ca824b1934b6196c7024a14f20cac64d09c6065487f85c903c63aa20e8c6390b863b54aaf40698c9a138c0ca80690b9204962c6808c822b49cc2dc83da81bf13642ba850680d3138c0ca95b122e900e61cc80c906d200e4012839901920f8c1ae81e116c500e61cc80c906d20e640648363073203241ae83e301be00e421881252a5e15cc0e881db278e0164034952b24ca028c13381152d020d3c493807103ca425c166906e83cb18dc2b9879d0f2e140c3ab85c30e661ba404641d18ae60d7425682050cb2164430981d12166012419093c90119049601c843101be0e6406483e3024a01640f2811484cf12b411889ad26fe0d220f2c4ad04623b4c81582d305b23f647e183471359049618f81d08073037c1cc80c906ba00e42478fa7073203241ae80df00724f1c18188a3063a076c24784ad046215cc092876d0ed204ec3a181e5011a0ca469983470576284a0f2c39901920d7406f803903b64f1c18e83030ae6016432d87ad0cc62374498828d1ec255b47694125891e1e8c513825f052a53a4a7783910276551c3c540399fd20494ac885731e3a29748158fc305ae1abc01c9288824b3fa47698267066a196c2b9902b202a0b6c34087ad11ee198c47588df24ae1ff47ec81e5069a) (ReplayFast.packedGroup 6 0x714860843d0c6e0434371418b8c3e0f1a0bdc00919420c94646410d844616cc08240a584c2097431b8111021e0294af341058bf205ec10f40bd8316138ca574015802a02f40c88047020a137c310809719ee32741388bd8802b005405e8191008e188404b810d04e20dec64b410d86f633b200ac369017a064402384df0c42025c00a8109924624c414740bd808e04140c880bd06d2137c084810d06f63292086c49b044e0044238829f05f60432084cbb909ca2f1a05ec37b06d200449808935215e0e0424d81951052011c26f8191021224e43f480bd19010656008804709be06448578109044e0dec0d3410984d20decb554105a7be042408280a5038e183c1ef40978992025a05ec0bd0e56159c0634097887a025a0c8c047031b188404e82b880bb12bc49a404780ba011c0c8818d0b6a065202ec047031a01742da8b24832b331c9f28ca2832306542b5818d008e00c402e85c500b200240c8848100e6199446e88df126242bc98087b719ea1c3464d419580ba063402380310b8a016457c8b2b0ade248c4988073067906465898c912a42338a0c6c05d031a06540c88059008e4f7c9ed8461299618bc9f1947706660044290877304a21f020c8c1910ad617f402a8010833f1ad498086c70f8506560c6805d008e171402c85fd095a01cc348871303d901ce86081c5087a01cc31681832bde091a0c8c5830bfa06440ca934926a2248c0ac89312602159c58d8629033310f447241958bfa01540c8c00915e219b4588418d80ba011c3288031031a4f7c9ed960f08c2092c219806b28ee0cec337418d808e017402c8031002217f402a858326a205642b280312c4619448ec909d01a61184108825d124a01ac03b95d88063588c01881bd09e60842018c4ad0bf209840bb80310c6e224a08ed60f08c2092c219833b2c6101ce86081c50c790176039805d06f6328a02ec04700e60174269869d0ade066202ec05d06f6331a05ec667194101ce023805d002202f4638805d00e604361bd8cc8817b011c02e801118e217f402380bd00ba0044269810d0dae32fa086c04700ba134c1bd840f198903661289300817b017486085e3095610f431682df08ae118c1c982ae80bb11dc68b810d0c5a18e40e181bd04ea01742fb802a808f0474a3b80d9017a064408e9477008e02f4592411d81b202f40c6819527a204720cac18d0022036411380bd008e002458381a115f22c940ca81c5086a4f84b0795830e56067c12184ba831b036405e818d032200249e8856b0fe632b464888dd11be11fc49887fd2602432464d8159038a10d49f0821b01e601fc6904191a7a2328a0c6c0bd008e058e1b38b24823b0b9464240d9817a011c5648bb7031a2f7a05ec04701b258140088191017a058c0e293e1023a1dcc02c96cf21ea0b8a0c8c00928ee2c3c0bcd3d11919058e004816302f24f446494179801217f49ea83a31915058e0c881a0817b002402c8b0f017a323206cc0d90022011c0b181bb28ee05e43f24163958a2afc395947702f212ea06cc0470b8a01642e2804702f2198c46f90af11ba24c406c93e1038a058c2e281790cc607149f0858311ba22fc498811d0ee61efc2ef854f013d047621a811c82c72b142b5809f0ee610f408ec34d082d0366004934926022f2a023c0470022036423f811d27c207140b18435012e17ec33188df0ffa43240ac81390435025e255809682c7047402381d3198e058c651411d83a6011c06c837b044e004408e8cc681b3074c1bd8bde808f074c2e280471a2e04340e181bd03b60d9406c8d05034a33fa0edc36517bd074e1b481d32c0a00420e9c37b06d2074c5f093df01e62ecc1f58bc083a70da40e8c01103971684b6741bb97664f945e041a5844e002466e8ca3019606942fd809d0376331c10186a101e64f8467741bb88fe345c26481a319de0e049808f43126a10743fe83ca834b159c274865f198e237426489312cfd06661bd8cfe832b2c743de833c83230e8c586418da7ca0d9c5e2414f8f9a053a0bcc5fd00b105b69888bc0812f071421c822308ae025c1c98696823b0474278416385f608320aac5fd00a9052625f95b2823b328c25f8cee81b303642bc8144822b0da400840af8d0e4c0204dc367002100e60dc83b08053237c3fe943c80130e6401c8011022a026c0148003015e1734004848f030a047433196cf0cca17ec2b28c2d1322505ca32858d0e2e0b0c3c5411d91ba237c49890af2d624c043ac8d1b184100261cc80390022045404d8029015e0024001811d0bfa30b40c6882f132104760a48b9881370dec00181fb073200e4057809b0bfa00a408a801100062b6c0a396bd0bae2e7204dc003028e0e6401c80af0cc62374498848900520454001801100124c043e681491dc62e5a014c029022a0e6401c80af00220024001811d0136301208ec7252d9d00a61cc8039022a00446008115073200e40088ad1022a0e640018039015e004400481fb028e30145c885fd005104561cc80390d66002205acb9128f6300201cc00300720d8c4c8403986d200e408a8003016a051c6008ad7111a497c6154115800602d40c2811506ca1a9c070811d02aa082c0014115816a000c0a3813b022a0164aa28d0f16310556aa2807b2d9e33ba08ac00320fa045405a8185091e11140a38d0f0c2e0f4c5918651049a))))) (q (q (q (ReplayFast.packedGroup 6 0x12143da96211245027601496bd0c521f340048449033a1af434586890eb2016c00a84850f6a24b4450810d01de1fcc24296bd0eb21ed44918931089214dc3b987cd013a51bc55c92fb15b1027604e8ad4821b1f342b986db0e85042e0ca95da82130d9c00c409d813a2c4456085fd01964fd40d0880f08920e247958263161902f60048ad5033e2e5204ecac103ee2c4202ed2e924d2089202dc37b0051013e48d87b48053016c0148015001202746508c01191a08a40278af50ada199446e88df215e12049a487b519461d6431091970b024d12027c09d00b632840048c8d0052017402784fb1945017604e8015180200246468029194a072c651805d2d3102761e9805b002a30ac2f8800900b6336c00a8c2b0052027468081cb19fe0174aa28cec813b02f4676809d039902f602782290932336c1c0847d19fe09cc3b18923125221d442e82fb198a023c1b08c68811f11f413c808e817702ec18a404f830e183c9e091d1009e03340e083de80bb10f42f6405b8052002400a805b00ba1fcc02e88dd215a533c46f90af18324d241798c2c813715cc7da405d95ae026c491892d11420174332409b85e60ef2047c41f22bd016e01480150012357402d8c01191a328c9a48923215a368c145405b8052357400a966d08ca11ec353817702b2588c06e80090af20de402d814301e6042c04780bd01361d8c9a48923125242b442e825508aa502413c83b4817b30b45f8876304f23efc09c8fc30f364642047c1d71831016e86a808f028900a600a805b017a05ec0868595044e00a407981e90012128411e88ab2cd24f0c40e90ad104620943fe88dd127604249c28f730a96058431585d10e9216240a7c8cb0c0d043605e805b001204343fe881911be24bc332856704e502f60a7805b032e02f20a7c18d017a016c113802901e600243738369032258146518cc7093a368c17d90ad104657ec22f40bd802a016c05e814f0af210420c8ccdd003207d4a89405b802a064400a8b9900b600240148bb30af22f3423e8015173203cc1b48bc1093a368c9e1881d0bf642bc200934917bd02ce0df88048053066400a80290e26064405e866511be1ff468780b282f300240bc419f80124f445fe4199802a00a40c880bd032f343c00a80bd00122c3c57a847d032a576c11f90c9164a02dc0ac864d0c42065c2b295e0832f1284113880b0cca59a446e88df0aae06bc1d64195901e1ff402e969e8323182c562414981420bba05ecc0127a22b5a02dc0bd17b900a600a805b06d200a40a481910d6609c4662419197820fbc5ee4029805230aa0bdcc0104e230aa0a4c6b3190100a601486de80b7063402d411b887a0724110405b829e016c1b4809b8d66331a02dc14f0136016a084c6df19b5026e1b496050235016e04d85fd029e00245e68bb317c202742bf95d9059e13ac276918106f22e9413c8369178221c4160810300b62f5204dc14f0cc62374856809b021102f61b481488137053c33188df0ffa237485680bd2bb6026a0a7c01500122e6460c96051859052612c8bc0823707f400c40bd8cc6237485680bc821b043465195db191904369fa969519fe05cc66d41099b460da466340bd9b461c6204dcda306d2006202ed0ad12621492023d543220d005600a805d017a011c02e801500b219640e391ab06ea026c2b587730f125a4c24d811b192d026e04d80150e26026c023805d002a016432c81c723561dcc307858b0be6139c9ef80f327b6171424a87c112721fa42b0872b05fa2c1205ed47700b1026e023805d002a016403dc1c7046219342c58659032e1c4428b86fc80bb017404d80bd0ad6011ca3d81870c42066403d8664817b026c02e8047002a061ca3d862103322c8cb51911b1631026e023863b00bb017404d80bd0ad600542b38af6817b02f49e880bd044e005402e80ef0012042408680cb0855043658884a708921f341b383771d420524231883e8213026c02e8567002a2c8a05ec09b0ad6005402e809b0ace2b1a04dc05d017a0424086809b08fe05ec192866511ba237c49887fd2602432464c8159029d05ee00a8190821b042405e805d002a05ec57a4109817a04245d940bd802a017407780bd044e4f3c08684a708921f341b383771d420044231883f0292032c3868f370e7e3cf20a4cb1b02922c12086c0bd279e017400a866511be1ff405940bd817a0426253836706ee11243e68ea108c620fc23d96bd0eb204243da40bd80ba02f44468bdc817b005402e8047158e15bc4918931260204343418ac280bb01742b5819f017a199446f84490f9a0d9c7f495dd002102f60cf805d0cca237c85788dd12620654023864d0012188437387b5075a1d6431b858f017a4c041728c97190207141a7419f832a1734023819f176506560ca80470b9a067e224862109b215cc2608536832b01742b58047002a0174004819508fa199446f90af0f6e1c0c0c54195a79e2f3202ec05d001200545788af5032311243e68ea108c6129c1b3837715de2b8422b819115e5017602e84a708921f341b383771d42118c22b80470c4200540cf8935215e5ac43ac87a883230fec37a405d8012011c00a86e7032201740238621083101762b2864d00b9064633288dd11be24c43fe90af26022b1458c96952d6243040ac87590c6e1884490405d80ba043631093011586) (ReplayFast.packedGroup 6 0x2e40e387c905d630b205cc0b9183903b605487c900c2042401d805501da042c59b85d50f9204240538b5082171f240308109015200ec06d80ed8f9204245a48c71169d02a63e480611022006405480ed00c22044085837b1781042e030881102161f2406dc0db00a9042e3e480a900320bac0ca930f178a071c66340a98f920154084810b167602a40ca946b014e0564af48b7282171f2408481c716dd02a600c87c90212042c5b840618f920184054801902ca2d1c01282eb182606d45c98d3902fd06d60548061003205945a387c905d603446094165815201843e4802906e2303a054c0610f920594054803b036a0b943e48aa315aa00943a98d3915b607262ea81a0836b1f241728ab881531f2417280a882cb1f241728061015200ec5518ad5004a200c0d38ada81530184054411b8f920772054c7c900520dc456b40618f92343c05480610f92204400c8abf155203b60ca930e81531f2468787c9005220441b88b0280c301843e488111a1e02a455480d1834e0092054c7c9094203b43e48029092218843278187049a03444169545160202cc35182a9023501863e48d0f00c21f244088019160e581455f40618f92343c03081d7102200645838803155101863e481c900b202a40b2802906e201820b2c1c900b21f24012803b1566072c55540a98f9200640e58b0680c32c943e480290922072402c9545094208a4b6785830bfa237c92593c31dca5adc3eb88b7215e02a437d8061036a1de43ba81e7030a2c8c58c895b02ca346a0f3c7c90779079600c87c916de0bac66341e1890210020aac7c902a90776887802883b71f2455782eb1649075e3e490a70051074e3e481cb1649011e5b78bc11ee619ec30f84d902b202dc02341cd967a24745c041c98f9200dc2378028838f1f249af805483871f241b88028828f0dc40a34103820613120dfc05d1f5d06f639596191152575a0ddc0f31a2506462b98190835f2414b0c41a78ae60bbc26c861d045a141c038843320021e1caf041a585f654b20cfc29d083e3c8a0ccd18f25d209320cbcd2d24d237fa0c8c61d09b2130447d418da14219ea0bdc6890ae618a4239416d883e101a0b0d18f25d2091a0adc47d04f210941db4151aace3dca0a2c38105f609e420f93828287089c1f9413984f20bec24b8381083e4ddc3d79382824b118cb5640e985f603a208ac5fd01bf160c1e640dd97662f3413c8ba481b715e406e82ef09b2187480080df00e21e1c8c440cfa4ea0ea2064cd35177d029e06480a7019e016c2be837b1831033e08a80a78b9a032430087b30cc6033c053848111be42bc02a935f0af215f42498c2c814f120405340cf86f60324300866311ba24c469c836902d9029e02a966d08c2429c9af80dd0af204241b480a71946331c24f93110e5624d449c90af10a21edc38191832682527a053d66d08c21a9c06e80a681930dec1b481090192075c09240c986d20de41b980cf0212000c02a80c901b62d5c13c8fc30e6e1cac7de40db82122dba067c10916c501561bd83690212009402a86b316dd01561bd8055021200945a6405586d20152063c1cb17050156084802501b60dcc0638055011604e433940558212009402a8124818f0dcc1b48109004a050c26880250cca237c3fe80cf1702031c59e4143804a2dba02ac109004a0dcc01b865b17021b6408480250ace01549d78b6682734364b2f40c78e5613a40639310824b00ec0088b48821b0d74014400b90ae21d400587d8818f24d449c87e9018d04261b98028815f1df405740db806e036a083c64d0a8503a6241829881c3122c1c340c986e6050a05ec2c5054902d66af80e0813b122c0ad409b899214ca04ac0191975016e0f4800280770e64064402583d2009201cc23302a100a60148039012a0f2431f921a807300e401d809b002a300c014947b176a016c57b96bd0eb2486c49190ad2a2a0d9c64140818aca199446f87fd215e020204dc095007215cc2084095805200e4a3d803b00b62af401c803b002a343c05a408181020eb201dc029089200ecb5e85370ee61d64083946e809f15ac04d403b80520ddc00a8029007251ec02d804f0012187c019809d08921f34b5e85370eb2049449690a5277e2b3c01d80e90dca02541b382c0813b2e3c22487cd0a6e0fb401d80e9172e444c04a83670946102c4a9404f805200e4a3d8015017900e600a804f0072301402d8d0f15f100e6027809d00b604240a280290212122c00484490f9a4c541b383772c9200e47f48fc3021a17f402c86c11fb20b2461f81392691043633196a711ba098c63f4039805211245778af315c200e420f829d021a01620a2c0290012051457841098212343cb028abc821300a40048af1175e07d4a8a8108821b1b04833409d809e00540048bfd005211243e6809d09160d9c98a837717f62ffcb248bed053a107c83394b501d1027600a802906f62b440048bfd172225f4aed404f8052013c086809d028b1a4424a80ec8273098c491409d8052013c2458449013a00540048c1d0f9a0ddc98a964917ea0fb4612410d813a00a4027848b0892016c0048b130f9a0ddc98a964915d60fb458e404f813a016c0148015001204e40868485009d04e656d8b1308fa013e22496bd0a6e1d643b9804e821b4f445ce409d8052112429b96bd0ee61d6404e8691092a)) (q (ReplayFast.packedGroup 6 0x2aba014c7c9004a00045508b3f111a2ce41b88b3c803b10f402d4003808e00a400a801d0f92198c46f87fd1ee6056498790af0002000c557921b039a1d64a48401d802a00dc00e800300320004008836301ba58a4027405b838a192408240378002009459e401d80022b12001c00100221f2433188df0ffa000c9878f732bb6005427093bf16ce0d6c0ba4003800200445ac836717bd0006023800101a20074000805b0022000c301836719b9000e01b80a700020094008835d003a016c3e4809f00b202a45258c8d232a15ac413870b0e0e02fc0018cd4817f00dc00e80a70002004402d80a90ad61f247b58363018d027e00883670f92000401b801106ba007402d8a4b19ba32348ca85eb0ad6209c47188e1013e1c2c38387fb01061de43ba853906c6315c04284c727ce03e407b80bf0a4e06a40af40c781e6131c62b40a78022000400e805b014e0d9c60c40a788b200de000801d00b600a4587401d80220d9c00e401f810a3b5a00ec001004a00443e4848106ba007408f801f0c02016401b87f311be42bc1e287b4806f1f24175805b004a00442b9856b06c6328cb5d8c6a803f00740088001004a0d740d384810f92198c46f90af0f6a1d84413811f05d600945398ca30e0e007c616856b006e01640538cef0007126c001945c814f00442b587c906c63dac0c08c6a806f1f241758011090215ac413870714e6198c46f90af0f6a238404188e310760d8c6358425010a0e9c3498279098e05ac0ae81b105c20b7407b86d10b45007e3e48120803b00740688000803b004400081e906d2076a001c5770ae6184c8484001802a000c000802916ed000600e856b0902005400e811f00221f2433288df215e1ed49a487590002016401b83672ba22e0a000c8dd1262000400a80110f920d9c339400180220d9c00e856b002a007408f80a700b2120400887c90cca007c46f8b4d215e3dac3da93490222043c3ac80011705029e00a801d0022031c2b680c906ce029a064c3671701031e008836700321f2433288df215e031c053c015034e029a063c01500221f241b3965e814f000c3e480c716ed007600e804786d2004200ec01d00530d9c008401d802a2aba00cc35d0021005600887c9021900463e48019002200740538061014e047c02380190052129c00e802503d2005400883990f920bac24087f3178a237c32690af0f6a1d640648bc70c1a00842c5883d03265b0a064c029002a011c00c80110f9200741758bc5004a173406484370321029e014837b003a029c3e48019002234e401281c90215029e0238029002a0dec55f4047803200a400e8025002a00443e481c70916194490e90eb0152220c069805902a634d402387cd0b7a0ddc76980851899011e01481c7003202a402c80110f92007469a80150b7a2c02014c029003a009400a801900221f245e0930f0ffa237c2f587f30cc6331c1e18b028053007401281e9002a069c0f2401d802a006400887c9003a00a45b98037008e02a459d96050baa2dc2023c015003a2dbc014c7c900520424416401d802a1f24053801d008e070c59d8aa927a20dc45b040478032007400a801107321f24023811516e25b241b887cd06ee2d848c7962716a9011e2da8018803b1f240538015003a0d2c554401d8f9200a400e811b0032029c00a8011160604fc3f9871b11be1ff4023413f8f922f041928cc48237005400e811b16dd00763e480a7002a006400e8010822b1f240e88018803b00740aa8cc68217005400c80110f920bac58340158f920b9400a40edabce570417740b98f92237c3fe930f05d62f7a00ac0150032004405c80ed06f600943e4810b0fda04fa085c7c902160152076c0150172006401287c9013a4d7c2ee81a08173005400c8011017205940bf87ed004a15e43e480ed0bf604520bfc7c90fda17ac3e4810b17bd059605c8015003200443e49311126a1ff49878ac4817302e400a802500320594008413f8cc619942fd8565022b4c4449a90af03c102e600a802503d200643e480b9014e59b4353918b08c21fb42f58d050a02011418f40ed8f92198a05cc7c90fda17ac59240558f920bac56440158f920b9402a80190022005405c811506f6127c3e48aa10e564c4423f80ed027d045600c8011002a015405c837b022904fe3e48ab104da0dc4553411595421f24b028ab281731f24014837100ab1f2417280150032004424f83990f9202e45578b3d0e564c4402a880b0fae24d42b285fb0ffa3dcc33d8159081a05d205cc49f0f92042405c8ac50e56202c2b284110e2503860e286f281731f240848029105a2b1408a8b24802b1f24172801900220e6400a81c70172075c06dc1a7007502e600a8019038e1f24253849f0d2202f454d4015803200443e48015021201540538b8526220a8449a859d1705005600c8011002a074c08d8aae815351dc0704015905a1f2400a8aae80c325f4987403b894e194424590ed243a220c14840198f9201840848055015200ec00c8b4701722e4c98787fd11be17ac33183c3182502e6054803b00c2071c607403b81521f2403081090076036c41980b9027e015206dc0b90f92036c0304165890204fe24f87c90e564c44076c80b126a159425740b981da02a43e48061021200ec05c813f183a1d4c5ca413f8f920bac5ce810b827e4c3a05cc49f0f92) (q (ReplayFast.packedGroup 6 0x327c3be8cb0801b0004006407780ee48ca047c03100b2185c06480d90172023a06cc1872bd1023e03380c90ca200c402c8617011e4f7c9ed85c50239023e018805900ce023a064c03100b2185c05c800100ce329c6708d030192341c0c3882f01a3024c03640c98e1a547c28e4017806201649ef801727b5023e0008d071862338465380010ec6533c40e885b215e4d243e3847519e6023c637800100c60d8c66540c78002329c68194dd199502fe00095e3194d024e0008ca72c6e3382034c00110ed019e1b8802586ba00c402c80690ee61e240498067004a112c02d80bd8002332c679865d18dd0096018805900d2024c03381f127be124430b95612c6219fc1b6805b257e55643e38001004a332a049c03100b2185c04980b98caa1412049c03100b201a43c486270922092430b811905fe024c225879123e602f402d4093800200c402c81c102321bbc111802b012652d4aa980b900b501a601880590dc2046401880590c4e0bfc0e086170fa64f14248909d0c2a01a205ec001199633846188cf31a0e31bc14e80fb0ec63dc205cc001199630c46798c6f01f654c204cc0011996567c6184069830605dc180404d8002332c3598c30806300440188185009a129492f90c706b610fcb7293890c5a026419c90b2809b000401893a500221114034938124be431c3168099095a42cc8b391a3009a0d8c1a68ea718dd026603480312702497cb478f03088a004409d81850b9a0264adf821f00860d8c92240318c3200c2053c6250c1100c6000801100620d9c670403180220d9c018406da94e521c888403180022ca40348ca700da02e468180a7000201b46798011165201a465380b91a0600c461880fd297e207442d808f2a3502e60008cf30e1a0314aef87590ec6341c310852b0f8e02a4637831910962204a5340a988961ea2053c763015101b6036800100d2329c59480a71a06069c0008b290f8e01a465380a71a0602ce21e80ad8b9a01ce314817b033901b60008011165201a465380a71a0619440398c31094210f425480ad124642b449887c10ee6592c036843301fa589497340ad800201a46538b29014e340c9a480a9834e341a053c43d111624ac9ac88290eb21f1caac409fa3020a4c934918f2392097c7968e9f1e4e29fc79d406986ba00468bb8001002201a404a8b0b0103000405640698022020403485b5028e000458b8cd9183e03eca5f882110a20dc41bb8c95098a317a044d11b0f6902062de80698002004402a80ad00b7000459440558002338200bc4612995004600b806700020154665800100aa005ca3d84a719a2004466193630f8e0362008c48b002e0044771404f8002013a02ac001002e16d4594805519e61df402d8ca700c30bec318405b8002429c0de8d0280ab000400b85b5165212ac0e293e1218210f4079862d2c1e015465382fb13c61dcc070841500ea118c8b5824a80ab000424890a7221e04d484e8d031a0e1a8c0ac96190b061d8c03588a7044622dc9de40478002011a008c449038a00449f0404f898633e2023d565004b000485384c31a05005e8bb800109020e6400b848b28f60dc43e6869108924c541bb84952c92009460b8c39181230a45fc872f0ec6107c7018144804b08a40128001008e1d8c6688cfb01f6013a023c0470002330c6448c5503720e043be841f011e4e641fb40478002120407d804f193e007417d8f9519f243b405b80299d7242c2012c00116162ccc3b18024803b00040144017800230c45948ccb045203ec24e8055194e0bec0278cf3087a00749d88d070b061d8c7ca8d030ca24764125815908c611840238763116e00b443c80170b6100760008c3119962ca407d8055009e33cc21e805b003a341c0c386210166090410f401d8002034cb118651016e332c59480fb00aa329c0278cf3087a0bec24085830ec600740ac817708663e5c0008845116e0c542d782790bf642ec637401d85f61274114909d08c6118400e8047903a213c12b401d8ec622dc023801d0b5e3d042fd8089043d016e00080b71996329c17d8b291862127407d82290902340ca82870d1f2a4b243b1839f074a341c0c38f4080ab000466590a70bb6340a027c49d045212040dc83810efa52fc9bc881d1042207c400885110ce0cdc519404785f6120442283a0806f000462a8c89108e330a014c685193d00960008afd16422bb423e8144803b21141e7401985f6278a00ac78905610046860862d21d64a9400980e10f26088a004c6210039000e230826080031f24000801900110006008836900220d9c0008019002a000c587401580061f240bc4001800600045e64003808e000c3e48015004a00a401b804f00b20154326882b12f10156027882d0f9258140308054809f1f24b0285fb0c02006402780558f924f445b3404f8c9a1f2426c808105e100de01487c9000600540129605002200dc02c85d502c500de2fd87c90c022acc178864d09b20202014c025002a000c014803700b217ec0088573009e015426c95d127921dac3b380690429015600080110f921fcc1b380b8809f00040088367167900de24080010f9218042b9883708f100a60018015004a17ec00080111542180402a80590b160bbc07683632a5d009600a80010f9200940148037064a006405e814a806f005401487c9004a2ac41368aa706e2) (ReplayFast.packedGroup 6 0x15408e960503b5053623f822705f6030443a880f25f1051608680c3021501063dd8040825b04b40c2413d83e604f40f581f91f3904f676381ef1d61009e0139370825b017c10d41238f36171a015c2132bfa00aa07cc2ab0cae192c17481830cc229c2076d17701da036c0bd816728d6203c85684271eaa074c0ba838902fd03b6076917701b64c3c06d814502d617ec1cc80f902fe05d41bb84370066055447d803d06ce01d492340f9902621744078863126203e410385fb08fe126c091812d045a07c43ac86b9119a1e843b9875d027a1f120a2c5ff03a64f8c0bf83810842439a090c399001903b6090862301d9048606d8167073207a47c1819b01da195c1a240f98f9a05d2076c1750732036c0b3837702aa10940068181010a4baca3540dba2ee048205dc7d1014d00661b3801881630434000814a813b120c9b0831a812b2054409884910ba02ea00cc37b06ee1f341b8809d09160064b17809d09161f3400c8ee303da0dc40fe837702ba025413c841f091659242248fae8033027400081fb04020dc40fe848b06ee05740fb808501020254b2482791d760064a9580fd1e91027e771843508c619c204ec20106e20ddc040809d03fa057404a8279040203dc0608483013e07b420f80b103ee112430b81be8163059cafb822c813f21c421b8064813b08043e6837103fa0ddc04080f7013a4c5421b846300ca19c40db81fa813b07b404a838106ee057420f80ed0efa126c100837103fa09e407b80c109060bdc0fb809f08923c7c82a80ef0c7e08ec829878f04be1c0c0c5819c80cf04cc84f823880cb03dc100815d03ee0214040809502ce1094030cf7d1d7e54bcae0404f8e9e03045e14045832a10940844013800207041018499045206542458481002604140338249030207843b1836706ee08040a28108802700040e08203032a06ac1b3820106ee0424142886b10460b42000c281094e0004a3b93e30cb20274130821b0346004c1b8837b040607d40c0870d06ee0d9c2d48109040205340ca403788420e043b1930c8027004c0009477013a086c32c828927c60a041b8836706ee03e40eb81fd018a1c3401b85a9012900de0b780368033011402196e480270cd408f80010bb203cc253865904c20a2404e93e328ee0a04245822f0e56560ca5d950301620914125916f0c660eec25c87c7009e0cfc1dc84c3053a05e41b5823c80030a041bd8059006216f41b38371002607dc082800100c20812009c3670b7a0dec02c82810026080c100877d0e56575c430893703c2219ca4c82c70329004e1b3837b00b216f400981a3050200643e380db00ca07b206dc0190f8e0dc42de837b00b20a0439593e502fe34d443081a92932095201dc0ff02b900661bd8059006216f400994b706e2078c2538367297618b490e90eb02a6122ca66864705de00ea009d21501e60dc41b385bd06f60164018828101b6004c0fb80010032081206dc23f091648541bd8371094e098431694cb06ce16f402c8031050207b40bf93e50f8e191c06d401380261f1c120837b00b206cc11f837105021df469a9301126e1f9c867825529324f940d44255a7ca05aa120c37b00b206cc1b3828100cb1df469a9301012a24dca4c87e7219e075a009c37b00b206cc11f9215094e0d9c130862d21d6004c079806506e20a04ae38377083a09040ae8085088205740fe92e9012a09e475942418efa1cac4f1845b22b908fe90a80f306e20d9c2de837b00b20a04101818104020bec3be89e283c716f41bd80590062129c24581e3110648542338260847b042c261815c809f013c10140e786e24f8c0e180d50362533c41087e901cb58641ae805681ab0dc40de811f0102015412080e7023a4c3c40790ad047a0dc40de808100aa0904073811d261e203c856823f01ca035438d93ff038612ac10982610c72077a120c371048608fc120425189563dac010873484871c6ca7c4241a14e047211fc371010201540de930f102622e440790ad023e076c1c5823d80b208ce9f18231a99e070a116c38102ce581a115c057053a0792000c001062d08960008be8844300043ee421f80021cba10dc0010549085e000853a842b000468e420d8002554a105c00129c908260008b52840f0004517420580022daa101c001164108060008b0a83fb000464441fb8002305a0fbc00116e907d60008b2e83e3000430241ed8002330a0f3c00117b507960008cf283c3000459941dd80022e2a0edc0011a0d075e0008cd083a7000465841d1800234220e6c0011741072e0008c348393000461441c78002307a0e1c001186107060008ade837b00045c341b580022a020d8c0011a0506a60008c9483430004673419580022c5a0c9c00116f106460008ce8830f00045bf418580022d120c0c00115f905fe0008c9e82f700046044179800232aa0bac001194d05ae0008cae82cb00045af4163800231ea0afc00118bd05760008c5482ab0004624414b80022fe209fc00118cd04ee0008c6e824300045dd411d80022f8a08dc00117cd04560008bd282230004566410f800231e2086c0011755042e0008c7482130004576410580022ada07cc001199903de0008bc881db000466940578002332a00dc4830c69003e007801b00ae04d2070d36d047103768638024809f00040278cc281b31884b2d40b98002)))) (q (q (ReplayFast.packedGroup 6 0x2540b8817303b6020c0e18ee71f6e3e4c07a80070372053a056c35d088a047c224800b01ba04740c8822b00ae52d40cb8219083a01541c090e703b602b477881c2815b015c08f80ad00b202f43be8fd90f2a00120cbc44903c90646224813a83031114006415188fe0542027c11f009d00ae255802a802b12a400a400f8922003a07cc17701f1032608f80c881bb4bb406e4011866a0042047c11f011d014e2b98052828f125c39d4139844e08d2090c1c300aa07940de87ef0239044607e80ff17dd042610d803f8fa200fa027c04f02ba320a082c11d036207440ed84bd290103ce93a850a80b706441b88081035203040c8805b02be0214ad580ff0031016e1bb8190808307740de402d9cfe075a013c0810027016c0098027005a123c2518282804f080c013801300b60f8c100802d028e041400081c103560ddc084844106e20604020949903c2108c14e80f300b2126c9ae87c70ee650fa020c9371272219c4288040804f080c02d80130882006419a802d00020704247822f0f9a051c1bb84b9020a0424235846d0356108c14e8fab004e419a009c05b005a16f400940e1908a1ff407040b382f6121417d848b073204440e4837700d2592409081c1016642c44218dbf25fd04460bd8111089e1f1c00c837b27ca0702088c377003205ec0e3806906f611f424581c1016642c44218931262a0cd43e38110816702dc87680b281ef043408a827908fa49a419a807f296a03dc0f38197027241220b6c17f02aa05b40d441e3818614ba0cac0ef005a032c0cd819483bb04ec2128054832b3c040c1c183030a064c0b981dc830708940c18114804b4cb49d2802482b702040164013802600b2088d31103f502f6040805507020cd473f820d053a439c0ed8621015a07c402c40ad8b1602f48cc404588fe09f2016c05b06e2016c1198105040e129c0168773015a094c1bb8195030204240228279086e1f3498a846306ce104c20a92e100f2242c0f140ad840e16a40c082330406126c08881050906089c0ca838106ee042413c822d10b202b443a402d80320ddc0c08233093e0bec3e681050222089c084823b040610dc39587c5042e24d414d885b089e06540b3802d02b61ebc26a423b85f60a74118423384660d9c02d4233822206042418207044e080402d84a708921f3425c85a906ee118c0ca8109107e080c1fd829d083e04e483342318e56085e24f87550f89040613d875f0e160402103c2070032016a103c1c100b60dc4031818083fb04340af86ad021507de10b81b081ef079c14e80f6825b07940fb837303f204b41bc820a83f312140ba412d83ee017c0d881f70d560dcca4c8237025a074424781b303b605d436c85830e1a126c1ee877d1182232442288b710da0fdc22d845d063621e405b851f26aa09120fbc08100b507d602a847f023907ce18a92ff108507c60f280570efa56620e9c36d01dd032e08f80ca838b047c07780cb1e110676266937a825f03fc02b40cb82ba032c0bc40f387ba43bcaba40ed844e030417d881681cf05ec00080da81cb071c00081148167032c0628001039502b617d8018814b03b40d440a186c60832041c621095a0292005c00b0c9e076c02d808100aa1d8c04781bd02de020c0f28381090210841d98651036200dc386817510b22414072408380b6020402a800b0c9e076c04787630ca206c404181d127c6039c0e181752a6e4d62041c08100aa193c0ed81bd0ca206c41c588b5117a241440681d3016604ea005c05b015a07940408055023a002c3e3808303a211d40de930f101e42b40e24083815a0794041843b00b6020408e848700161f1c05081db0c9a06c4a27880f120a02ce1b1961900ad02862e68055023a16543b18653025e17ec36c96b50ae602840ce86c30a21020e02d80ad03ca020402a811d00161f1c09d80f3036219340ed95db101e204c8568083038a07440e980b303790716119805a81e718b405681e5023a121c02d944f101e42b4118813b00b6020402a811d095603cc0de8167084a021413081a325ed03ce255848700b6513c40a80c3038a18a40dd8264817b1dcc05e40ad80161f1c0f883e1023a18bc02d808100aa0e04079865303b6439caed841d041a203c4988421037a02b40e8861723321dcc24d87c50e560d8c02b40f38c5a19340d8811d00b6121ca2788150ff6030c2b495a300ae12b485980f309fd07c602d81c30932047424381f10c9a55540d841f18102015408e81db03db582caed400b801607440f6811d090e089c316805b0102054c02a864d0362513c136880f102620640ba90ad1262241404185150ad2515ca6781c32602130c0f28057218212ac1ac81bd216604ec0b383a701e6173c2ae400b83da016c2e6811d090e089c316862f036a02040a980550b2a193430681b10186513c13683ff101e2064382870912622414a3c892f03861ed49f1875d03ca14542b484c328ae0fc41c0849b0b0e002c29841ef86da05d20a9c08102a507b6328805b036202fc1ae84c300ad07ae0e3814b084a08220f1d65920ad075e0aa810d04da042a0e9c16f0bfe0e9a0dbc11f011e04740db81bf909642949df41b78616024c888409588fa025411c419181020152065c19103ea032c0884191818a030408d418b893e015a0c1c1690321057606180c501b5010602085e882a7) (q (ReplayFast.packedGroup 6 0x27c086815502ca018c11382fb01824efc04e880f10261c0c97f88b9027e0294056810f0ec658741c48162815b0ddc086837102aa013c9df8819125e120400d836706f6014cb4e915100763cfa052c8cf29f2066a04fc09f009e0e6413c8371014a081204fc04f09020e6400c801b06e20d9c1bb837b013e594c7da80ad1d7654bcae08f79030657a41df8926814f030405340ad824e02b408680a702a902b60428205030a029e0df90b0813f15cc00d4063821a059c0b2404f86f6009c027801906ce0ddc1bd815f0326021402d80ad022a03eca8a88210ff6018a027c37b009e0064008805900360246b1190ed01a649040bb84490dd5013e00c837106f6056c08a9511035100a686093e1013e53ccac1862d22fe1d04a7d401ba2ee0dec013837706ce0dc4014837b01de006c0ae804f22ee00643e680a7049e4e5c3ac96bd0436127c04880ad80b60392048c2fb02ba024409c810c814f055405281a90436112404f83fb033e05fa048c279014d013e8bb804f06e2006c014815d06f603bc1b38377003202440ad80a79e0a4b849348f071e260b4c74d4091821a03a40aa404f809e0dc400d802902ba0dec077836706ee046408880910ad215ec77f4091803208540a5849f03f9013e00d837b06e200a4077815d009e1f44048857b0ad23a7479882cd05ae3c9479482ed115a1a92048c7d1010a029c10d404f86e20ddc04080690052006407d801b02ba0dec07783672be900a61bd804f004e0064245800100360dc41b383772c9215a407f8029023212747a486690eb603147ab82d902a9018e0008129026202dc2b296e52d920f9c0898eec809f013c1bd837106ce00049719505003615a407f857b1ea5013e1bd87d1009e086c1bb837125c60d9c000801b00c62fbc3ff8bfa80c702dc27c404f8c9602b2014c23729ba039a00dc37b06ce006c0008119009e03fc014821b06e20ddc0578085012205e403181ca81230244971406380c6013a057cc4300c62fca00dc377003645dc085401b80520dc4027821b22ee05e4065811b0906016c0b38279034a006a014c371017605e404081a106ee042c13c804f06ce0dec07f80290002122cb24809b82323d22014c04f06e202ec0bc8081034211f41bb810b04f20bec0658028809f0dc41b3837706f6006462887d1009e2f0c00092e30c96304408c80fd01360424056c0310c22016204dc1e9010a02468c98ea2809f08dc048837106ce013c1bd80ef00321f441bb857b0cfa3c3c10d809b010a3a6c1df84fd1dfa1544786409b8ad23142048c0bb0031008e1b3837b0231003600680bd013602b4048837306f60de41b481b102ea04ec02b81f90e1a20a417d8923125224ac0118101126222e44248277015e123c05a80f50436070c114849d10ea06d41c683e108620f5c1ea875902b24e14a3787230e524edc3a58596817b026c048800d06e60dec05e81f9036205d40e1870d10520da4495805710920bec18d81f704b604b205ec0dd01c20dec04d809106f206c40f2813b105202f449140e186f60da402b40dd86e60dec0ba409b815a0dec04d81bd01c2206406e946d02390386048837b127a0da4988805681370dec1b48057001a03840c4837b01220dcc0ba82fb0136074442a81028137026c1bc837b02760da411581e506e605d417d872b0efa085a04dc37306f605d417d800d0122026c081c523038503862aa800c81bb017c00640ad86f202b2057c05703ee4eb2056c37b015a0244006837302560da4201813b02ea015c0f293110e562102056c091001a0dcc1bd8369015a02bc06e843102ea015c0ed811d03f20bec3b785130bc64c4449a90af01c2508c05b81f70e0615e408340dd82ea015c29481c2815f0034a4c81da815b0da41bd8091001a0dcc09d81e503b607441158991041606f40d980ae81230dec1bc8e7f06d2040c1b9800d045605d40f2805705f6024422282310f8e1dcc3be81d10c2e1e9a048c00d06f6040c1b480ad03ca06f406e805706e605d40fc809100be0472048c2fb044e050404840dd86d20dec02b837302ea0bec08181e506f239fc056800d03621c3406e820b037a04dc09681c303563d54410881f10a2219c0a340dd86e60dec0ba836900ae0bec3e3800d088a03743ac955881bb05d40d8870d01ba157ca92413782ea04740fb8169013902b61bd810306e607e41b4800d02ea079402b81db05f6526408e81370159051e2f487bb07f104de113813702b251ac0a0c147101d04de3b794908207040c00680f506f604aa081c37b020604ae0e1836900ae0dcc0318174820700341c6843106f655a40e881030b061654255800d013610c41c6956906f60da43e3811d044e062c1b981f902ea015c0de86d905f605a4395812b101e22d411c8ead0b5a02dc0fb8759099a15e40a08540820700341bd837306f20da40fc8431031604740ed876f00ae05d417d84ab044e1cac095880f015a51aca408579020504ae498884d2bda21d2081c0b702b2557c87440f58956178c0be862d04c242cc0e78137031d03760ba81b103ee59aa05ec84d020502b60ba81b1100e015a003d177000d020e06180fd0ad204ac3fb87f9215a1ff4156949c800f10f400381810025001e08f8449015a0df42228449015a05d40cb820f0432107403f808f00aa024c93481b70362047406081b503d2) (ReplayFast.packedGroup 6 0xd432890a702c20df41a683a9027500d60078013000602448ec808300d6172a017c0030ca2429c0b08001001e007c0ee802581263eba00fc0030002003c0de80178002134c0478012801f00d4001c001001e007c01286570c96005c07c8919213a035c06682110005007e007800100c60192007d17700ee45dc000801f023e003c10d81dd005e113404a80851d7e464c021806f064e00f2017c21b0002077400f811f001e01e40178ebf010a0252017c02f27ae214a03cc4ab0002007c08f800f0436024404a808500f2463c04dc0931d750256000813a812300bc021926b04b9007e006801e801f45dc0488491048a04d43279613001a003c8ee801300663bb41ae811681230004006801300db05d4049806d0361020e859825d0c5a091c26b8eec80fb01f401d400da2ee003203ec16700b501de006802680d31c0c30e80a500f90196006801280a307940ba849907020c3418892d0807f00fc0de404fa436508c9df8592807300cc01c81b10026030c2b481d31e1d00e600c8013007201262b481b08073006401c8033004e00ec0fa81b100261454061944f102a1fec44f81330a5a01fc0ce403b8032047201cc019006600e40098027043604ec042803b2b0a54bcae080490362020c08e40498026009c10d81c7039a072c0b3868e8077086c009802703ba021475f844d00923a6c77687b1019500e600c821b0026009c0ee803300721c0c09d8085009e00ec75f8eed089a012603c80ee8077086c0098085004e0774ac29043089a12ac9eb825d014658f40d184050092534c028803b0686046a027c21b0026006401381dd0276021402793e3089a071475f835d077d013e0138033009e1d0c1a8835500ee0efc07983a8809f086c00980850032009c0ee8033009e54bcae083bf2a560d740248195038a1874091404f9d7e1e7c02785112206033a027c50f0e3a236201dc569034100ce00c857b0afe15cc03480330026159409d81b1004e023c10d8085007604bc02b8131035e1fda01dc013004e0d740688174806715fc2bd80130ae600cc0d880c3023900ce019857b0afe009c03480130ae600ec0ba81b7036100ee2bd857f0aca0d7408e802700260154097818c806715ec2bf802700d2004c2b9821b03ba00cc0e2835d009e3c24ac280eb064e45448c8803b1e99013e032821b002605140428ebf077e1fd2019c0690af615fc2b98033009e047400980c30361013e013844d043607d4009804f2b0a04ec03cc0851a5634a4193832b06460cc41d4404f8aca1d0478e8e7f023a0214027805a806701a42bd857f004e15cc00980ef0196065430e803301263c12034c57b0ae615fc009836d06ee019e1b180c680c70204064404f82ce019a01fc1e50842015201cc11d00b64c3c40a889f03c606c2014c03100b1008e0d8811d0186047c01381f5289e2054113810501e2185c0dd401986f6006400fd1770025007606080948033004401f801a8023006c1b883770032013c1cc801f003a00e4008845b05f6008c12794770052039c05c817f02da107c14e886510d2216c41d8a0b05ba0c4c0b540238032004417d801d009e0e6400d837106ee01a40bd80fb00463d22008c01f00360dec008837706e2006c0278399003e018c0148069086a128c00e848100323ebc03c80db02f603ec3e6931508c6230cabe839d101e51aa03cc37b06ee0d9c1b8801b009e0e6400f8063005201a400e84810032029c0e680fb0135018e00f804f0732006c1b8837706f6004403180698ae6594a031c37706e20064027801f003a00e4240839906ce1f34224806900c6464405380f680d352d415e80792c6a0364111406387b205fa008c0190022024402c4039803a007c02784810032006c1b8837702aa0bec01c824f005202c409f8227018207ca01cc01906ee0dc40aa82fb003a007c027848107320d9c1bd814b0452127407d87cd089200e4245947b1dc6043c110876310ea210c42c8315076a02dc06081592dca043200ec01f0892007201cc155021a030452993a0803b1f3400c837706e2013c00e821f01f600e40aa82fb003e018c2518ee30d22118c086957d2b35018e00c837706e2013c00e821f093a08a401c815505f60e64110961b1f2d007600c837706e200e40aa82fb003e013c240839900360dec1279477005202c402c801d0442089c060849725fe0534529880f021e08e40ac877d05ce1124afc4039803e013c00c801b06e20d9c1bb8039089200a41fd950f003900a6253800106e20d9c1bb837b005100e613b804f00320dc41b383770072128c258801d232252d4a87403986ee0dc4027821f04f2007c00c801b2a2a20743fe90af0d22036c7b98159007202dca40924101b500e624096e501b6576c029816a803f006c0318651243a0dc4031848b009e0e6400d865106ee0664000801906ce0dec0ac801f02ca081410480fb0072069c1f381131d4900e60008209045209e400c82fb0902107415f8437030d007e1bd80630002013c1cc836700d2044c354837707ce05641b8848b003619440cc8019013a007c25b84b121da16fc059857301f635c401c859b0e221bfc3a1409d80c60004027839900320ddc1bd8425084207ac087813f093a1d8c548838900b1007e1cd801e80d3018c0d3801a803f052c034801e80c7013c24083990032006c1b8837706f6))) (q (ReplayFast.packedGroup 5 0x15c0c58009003a1f1c00a401d80060d8c02b800f011600743b9803110a224e49ae401d800610ec32783850f461e9c3b585b70b7600742318393049a038c21980d303aa007a00ec00309564cfc2098415056a073c043808d08661e02006c017001e00240de803b261e20544248021003a0034011c05700760e640fc81750026030403493ac803b06f40b3839902ea0da41b180130082024c00e4021801206f401d930f102a212400b817503ee06c4386802106c60c6401640218316050c02b4017802e019200fd3bb0055005e00b811f0e36003c255835d29e6077a00bc017023e00e401d400980120d74004800f0c42025c36780290076004c00f80b70186090c0d8401f801e188404b86cf005200ec0099481102a1fec02b812f2b4604a418981b0801300240078621012e1b3c014803b0026007c0608174803f5204407884d003e015a004c009001d0056007808b00260004023400f80ca047c0088005804e01540078027000a0054255800b005e000c21d8363004601640ec8f6b0f12475401082512b06049415980ab049900c6001836300ae004c06a801e8047076c00781bd02de1d8c9db88b5120a213400a8005005e000c1b18057002658640d880d5004500be0ed803b27c6016436c80de8047015c009801fa33e05d200ac481004e003c01f80050026076c0f281bd0ec6126c1c0816f07662164426801500ae04bc395918302ea439c08e801786da000a00ac03f03ca0e04873811d06c6000a007c0270026023c01d800f002a01540ed81e5070202848734015804e01540138013011e003c0c581f50076076c02b81e502e60e0487380ed03de0832007c0050956009c009808f087a008c0a987c708ea01ca002c0270026003c0ed80550026023c0de816f0386005c02c800b09021d8c002909d1f12091c231846109220cbc7bc8093003e1e2421d8413002a0acc02b916901f63cfa00fc0550ec606f40b78229007e07940288036800b001402b8013011e01540ed8763037a0d8c09d83e7010a3b3c95f8ebb06ba024a002c013011e01540ed8763090206f40b781c30942005c02c833501f65454089881d1042216c857885126921f1c002841d007e1e24a1f40059eba3d341d9879108b60d040024017802e00c402a81db038606f4213881d116e0e2a00bc013001f00ec02a81db03da070a001c003001e005c02f8026802f0034019801f0006003c00b802f0002113425580350ca250ec8c5803d23b24274071846304260a1c09e86370f2e055c20d8075086500f6001800f002e00bc000844d095600d4a1d8013007a097477680e322dd00f6001800f002e00bc000844d0956) (q (ReplayFast.packedGroup 4 0x20402a8481000a527440e87fd215e002c047803b0d5a51aca4081b102b202dc029400b823e1284a4e881d0ffa020402a80010276002c002800d00820214987803b002600cc0248ec5001e3f7c00a93f88027047c250949d103a1ff40408055261e004c01d4015894218740d3800f02b2172c26b81ff00e206b48e98058801f091c84e8491232500060408001001e1f1c1b1804c8003003c08f87c7000a000400a807b06da02fa00ac00f0f8e0004047803b044e112c08f80050c4200240f2849b00aa12040da800b00b24c0404489350eb21d743fe90af00961e94a1186f9075a513c2c6804f0d921e2a000c0090001003e007801500120204000c00103c9005600a843b002e1e9c3b983630131005e08f861d000900561b68067023e001400781a7023e009c090400f823e001431080a90ede023c08f803b000a052401c4001801e00ec0018001002a0d8c1b680c6802b003c01d811f0002004e0d38004801f003408f823700b6059c98783810842054440a8849001e004c008800501260d8c011400f801e004e00d811f046e00e2007c00d00b60e042108167008a1d6408f871b00220a9c002400d802206f2004c0190012003403b80548013003c00b81750116000c009843b06c6015c00481b111ce4e5c3e387590c3a1ea2004c00306c6) (ReplayFast.packedGroup 3 0x18033000a19f400040058c460002001c7cb00030194008800f001a020400581c30012000409d811f000a000c03f803326f6508493a91d70751000e08f8005001e0034310800b038600240008081041a000c003801300ba0092001c00302b2047c002800f001a188404080010016070c004821d002a0d7403696290135005609d822b26e23af2001c00b038600240f2808100aa0e04000820d000600ec09d946b02a2203c049884d06ba015c11589e8802704ec75f835d296a08ac7e2400f8016070c004800101020834001813b023e07a4042807d089a0182005c4a1023e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38063 : (runProg 6 (evenMask 217) (s38063,get4 s38063 0) p38063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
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
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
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
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h39 h46 h62 h63 h80 h88 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s38063 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3410,(R (R Z7456 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z587 u16 16),Z4262,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1389,(R Z5211 u32 32),Z1389,Z1389⟩,⟨Z2249,Z6352,Z2249,Z2249⟩⟩,⟨⟨Z146,Z3613,(R Z7722 u116 116),Z146⟩,⟨Z907,(R Z4533 u32 32),Z907,Z907⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5420 u32 32),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2490 49),(R Z6656 u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z317,Z3800,Z317,Z317⟩,⟨(R u93 Z1076 93),Z4814,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1857 100),(R Z5719 u32 32),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2731,(R (R Z6902 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z495,Z4063,Z495,Z495⟩,⟨(R u29 Z1255 29),(R Z5003 u32 32),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z6156,Z2083,Z2083⟩,⟨(R u124 Z3028 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3464,(R (R Z7473 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z615,(R Z4325 u32 32),Z615,Z615⟩,⟨Z1416,(R Z5247 u32 32),Z1416,Z1416⟩,⟨(R u124 Z2284 124),Z6444,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R u100 Z187 100),Z3677,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z943,Z4733,Z943,Z943⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5455 u32 32),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2518 113),Z6732,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z354,Z3868,Z354,Z354⟩,⟨(R u88 Z1122 88),Z4844,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1934,Z5960,Z1934,Z1934⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6954,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z511,Z4123,Z511,Z511⟩,⟨Z1315,Z5068,Z1315,Z1315⟩,⟨Z2146,Z6232,Z2146,Z2146⟩,⟨(R u124 (R Z3099 u116 116) 124),(R (R Z7305 u16 16) u80 80),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,Z7491,(R u1 Z45 1)⟩,⟨Z714,Z4386,Z714,Z714⟩,⟨(R u124 Z1452 124),(R Z5316 u32 32),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2325 109),Z6541,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z261,Z3718,Z261,Z261⟩,⟨Z985,Z4755,Z985,Z985⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5526,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u88 Z395 88),Z3975,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R Z1172 u24 24),Z4914,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1973,Z6020,Z1973,Z1973⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7042,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z542,Z4154,Z542,Z542⟩,⟨Z1343,(R Z5104 u32 32),Z1343,Z1343⟩,⟨Z2183,(R (R Z6294 u16 16) u80 80),Z2183,Z2183⟩,⟨(R u63 (R (R Z3234 u47 47) u61 61) 63),(R (R Z7409 u16 16) u80 80),(R u63 (R (R Z3234 u47 47) u61 61) 63),(R u63 (R (R Z3234 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3570,Z7563,(R u1 Z99 1)⟩,⟨(R Z773 u80 80),(R Z4470 u32 32),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5352 u32 32),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6596,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩⟩,⟨⟨Z290,Z3760,Z290,Z290⟩,⟨(R Z1015 u24 24),Z4784,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1755,(R Z5603 u32 32),Z1755,Z1755⟩,⟨(R u113 Z2614 113),Z6807,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z465,(R Z4008 u32 32),Z465,Z465⟩,⟨(R u88 Z1233 88),Z4952,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z6080 u116 116),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u62 Z2964 62),(R (R Z7081 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z561,(R Z4209 u32 32),Z561,Z561⟩,⟨Z1360,(R Z5142 u32 32),Z1360,Z1360⟩,⟨(R Z2211 u47 47),(R (R Z6324 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3327,(R (R Z7437 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3433,(R (R Z7461 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z593,Z4277,Z593,Z593⟩,⟨Z1400,Z5217,Z1400,Z1400⟩,⟨(R (R Z2267 u36 36) u60 60),Z6384,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩⟩,⟨⟨(R Z165 u36 36),Z3635,Z7750,(R Z165 u36 36)⟩,⟨Z924,Z4594,Z924,Z924⟩,⟨(R u93 Z1527 93),Z5426,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),(R Z6672 u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z331,Z3830,Z331,Z331⟩,⟨Z1091,Z4820,Z1091,Z1091⟩,⟨(R u100 Z1866 100),(R Z5738 u32 32),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 Z2751 62),(R (R Z6935 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z499,(R Z4077 u32 32),Z499,Z499⟩,⟨(R u29 Z1267 29),Z5024,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2107,Z6172,Z2107,Z2107⟩,⟨(R u124 Z3035 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R (R (R Z7477 u16 16) u80 80) u116 116),(R u65 Z32 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4334,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1439 u32 32) u60 60),Z5253,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6504,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩⟩,⟨⟨(R u1 Z207 1),Z3684,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z958,Z4737,Z958,Z958⟩,⟨(R u93 Z1590 93),Z5475,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6737,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3876,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1134 88),(R Z4854 u32 32),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1943,(R (R Z5970 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u63 Z2805 63),Z6984,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z516,Z4131,Z516,Z516⟩,⟨Z1322,Z5082,Z1322,Z1322⟩,⟨Z2156,Z6252,Z2156,Z2156⟩,⟨(R u124 (R Z3104 u116 116) 124),Z7345,(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,Z7500,(R u65 Z65 65)⟩,⟨(R Z720 u80 80),Z4404,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u124 Z1458 124),Z5322,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2357 109),Z6552,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z266,Z3724,Z266,Z266⟩,⟨Z991,Z4761,Z991,Z991⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5536 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,(R (R (R Z6787 u16 16) u80 80) u116 116),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z414 1),Z3983,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u88 Z1178 88),Z4924,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u39 Z1978 39),Z6036,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u49 Z2907 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z546,Z4164,Z546,Z546⟩,⟨Z1348,Z5110,Z1348,Z1348⟩,⟨Z2187,(R (R Z6305 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u63 (R u62 Z3267 62) 63),(R (R Z7414 u16 16) u80 80),(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3577,Z7607,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4495,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1489 93),(R Z5364 u32 32),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2466,(R Z6608 u116 116),Z2466,Z2466⟩⟩,⟨⟨Z294,Z3764,Z294,Z294⟩,⟨(R u88 Z1020 88),Z4790,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1789 u36 36),Z5633,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2626 u116 116),Z6813,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z472,Z4023,Z472,Z472⟩,⟨(R u120 (R u88 Z1237 88) 120),Z4960,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨(R u39 Z2034 39),Z6096,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z2976 124),Z7090,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z565,Z4218,Z565,Z565⟩,⟨Z1370,Z5173,Z1370,Z1370⟩,⟨Z2224,(R (R Z6332 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3335,(R (R Z7443 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R (R Z7465 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z600,Z4292,Z600,Z600⟩,⟨Z1407,Z5226,Z1407,Z1407⟩,⟨Z2275,Z6412,Z2275,Z2275⟩⟩,⟨⟨(R u100 Z174 100),Z3644,(R Z7797 u116 116),(R u100 Z174 100)⟩,⟨Z930,Z4602,Z930,Z930⟩,⟨(R u93 Z1534 93),Z5436,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),Z6696,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z343,Z3847,Z343,Z343⟩,⟨Z1113,Z4829,Z1113,Z1113⟩,⟨(R (R u100 Z1870 100) u116 116),Z5886,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u120 Z2763 120),(R (R Z6939 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z503,Z4086,Z503,Z503⟩,⟨(R u93 Z1287 93),Z5058,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z6200,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3082 124),Z7265,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,(R (R Z7481 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4351,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1443 124),(R Z5263 u32 32),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2315 109),Z6520,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3703,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z967,Z4742,Z967,Z967⟩,⟨(R u88 Z1637 88),Z5494,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2527 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3880,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1140,Z4883,Z1140,Z1140⟩,⟨(R Z1949 u46 46),Z5988,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7010 u116 116),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z521,Z4138,Z521,Z521⟩,⟨Z1329,Z5090,Z1329,Z1329⟩,⟨(R Z2161 u46 46),Z6264,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 Z3176 62),(R (R Z7401 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,Z7518,(R u65 Z69 65)⟩,⟨(R (R Z746 u16 16) u47 47),(R Z4428 u32 32),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u29 Z1469 29),Z5331,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2364 109),Z6568,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z281,Z3733,Z281,Z281⟩,⟨Z998,Z4769,Z998,Z998⟩,⟨Z1730,Z5567,Z1730,Z1730⟩,⟨(R u49 Z2579 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3994,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u88 Z1184 88),Z4931,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u39 Z1984 39),(R (R Z6044 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2927 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z551,Z4190,Z551,Z551⟩,⟨Z1352,Z5121,Z1352,Z1352⟩,⟨Z2192,(R (R Z6312 u16 16) u80 80),Z2192,Z2192⟩,⟨(R u120 Z3310 120),(R (R Z7418 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3582,(R Z7618 u116 116),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4520 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1495 93),Z5383,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2473,Z6624,Z2473,Z2473⟩⟩,⟨⟨Z299,Z3771,Z299,Z299⟩,⟨(R u88 Z1027 88),Z4800,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1817 u103 103),(R Z5657 u32 32),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2652 u36 36) u60 60),Z6835,(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨Z476,Z4031,Z476,Z476⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4972,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u100 Z2067 100),(R (R Z6112 u16 16) u80 80),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2997 u126 126),Z7104,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z573,Z4230,Z573,Z573⟩,⟨Z1380,(R Z5197 u32 32),Z1380,Z1380⟩,⟨Z2236,(R (R Z6340 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3352,(R (R (R Z7447 u16 16) u80 80) u116 116),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R (R Z7469 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z611,Z4296,Z611,Z611⟩,⟨Z1411,(R Z5236 u32 32),Z1411,Z1411⟩,⟨(R u100 Z2279 100),(R Z6428 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨(R u100 Z182 100),Z3671,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z934,Z4655,Z934,Z934⟩,⟨(R u29 Z1565 29),Z5445,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z6708,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3854,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1118 u24 24),(R Z4838 u32 32),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z1906 109),Z5922,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2773 120),(R (R Z6943 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z507,Z4099,Z507,Z507⟩,⟨Z1307,(R Z5062 u32 32),Z1307,Z1307⟩,⟨Z2139,Z6216,Z2139,Z2139⟩,⟨(R u124 Z3090 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3508,(R (R Z7486 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z692 u16 16),(R Z4377 u32 32),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1447,Z5293,Z1447,Z1447⟩,⟨(R u109 Z2319 109),Z6533,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z249,Z3710,Z249,Z249⟩,⟨Z980,Z4751,Z980,Z980⟩,⟨(R Z1655 u80 80),Z5515,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2531 49),Z6770,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3884,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1167,Z4906,Z1167,Z1167⟩,⟨Z1963,Z6004,Z1963,Z1963⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7021,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z531,(R Z4145 u32 32),Z531,Z531⟩,⟨Z1335,Z5096,Z1335,Z1335⟩,⟨Z2177,Z6280,Z2177,Z2177⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3563,Z7534,(R u1 Z89 1)⟩,⟨Z767,Z4450,Z767,Z767⟩,⟨(R u29 Z1475 29),Z5343,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2421 109),(R Z6580 u116 116),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z286,Z3741,Z286,Z286⟩,⟨Z1005,Z4775,Z1005,Z1005⟩,⟨(R u100 Z1749 100),Z5593,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2590 49),Z6799,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z459,Z4002,Z459,Z459⟩,⟨(R u88 Z1228 88),Z4943,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u39 Z1996 39),Z6068,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2946,(R (R Z7077 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z557,Z4198,Z557,Z557⟩,⟨Z1356,Z5132,Z1356,Z1356⟩,⟨Z2203,(R (R Z6318 u16 16) u80 80),Z2203,Z2203⟩,⟨Z3323,(R (R Z7422 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,Z7690,(R u65 Z128 65)⟩,⟨Z894,(R Z4528 u32 32),Z894,Z894⟩,⟨(R u93 Z1499 93),Z5398,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2484 u80 80),Z6640,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u39 Z307 39),Z3794,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1042,Z4806,Z1042,Z1042⟩,⟨(R u100 Z1849 100),Z5675,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2688 49),(R Z6869 u116 116),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z488,Z4054,Z488,Z488⟩,⟨(R u120 (R u88 Z1246 88) 120),Z4986,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨(R u120 Z2072 120),Z6136,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u63 Z3016 63),(R (R Z7188 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z580,Z4236,Z580,Z580⟩,⟨Z1384,Z5203,Z1384,Z1384⟩,⟨Z2240,(R (R Z6345 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3393,(R (R Z7451 u16 16) u80 80),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R (R Z7457 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z588 u16 16),Z4266,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1391,Z5213,Z1391,Z1391⟩,⟨Z2255,Z6357,Z2255,Z2255⟩⟩,⟨⟨Z147,Z3620,Z7734,Z147⟩,⟨Z908,(R Z4534 u32 32),Z908,Z908⟩,⟨(R u29 Z1508 29),Z5422,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2496 49),(R Z6660 u116 116),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3811,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1077 93),(R Z4815 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1859 100),(R Z5720 u32 32),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2734,Z6921,Z2734,Z2734⟩⟩,⟨⟨Z496,Z4067,Z496,Z496⟩,⟨(R u29 Z1260 29),(R Z5005 u32 32),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2084 45),Z6160,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3029 124),(R (R Z7195 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,(R (R (R Z7474 u16 16) u80 80) u116 116),(R u65 Z29 65)⟩,⟨(R Z616 u80 80),(R Z4326 u32 32),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1421,Z5249,Z1421,Z1421⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6448,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩⟩,⟨⟨Z188,Z3679,Z188,Z188⟩,⟨Z953,Z4734,Z953,Z953⟩,⟨(R u93 Z1580 93),(R Z5457 u32 32),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z357,Z3873,Z357,Z357⟩,⟨(R u88 Z1124 88),(R Z4850 u32 32),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1936,Z5964,Z1936,Z1936⟩,⟨(R u63 Z2802 63),Z6960,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,⟨Z1316,Z5075,Z1316,Z1316⟩,⟨Z2150,(R (R Z6234 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u124 (R Z3100 u116 116) 124),(R (R Z7306 u16 16) u80 80),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,Z7494,(R u65 Z62 65)⟩,⟨Z715,Z4395,Z715,Z715⟩,⟨(R u124 Z1454 124),Z5318,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2326 109),Z6542,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z262,Z3719,Z262,Z262⟩,⟨Z986,Z4756,Z986,Z986⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5527,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u88 Z398 88),Z3978,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R Z1173 u24 24),Z4915,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1974,Z6024,Z1974,Z1974⟩,⟨(R u120 (R Z2887 u116 116) 120),(R (R Z7053 u16 16) u80 80),(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z543,Z4155,Z543,Z543⟩,⟨Z1344,Z5106,Z1344,Z1344⟩,⟨Z2184,(R (R Z6296 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u63 (R (R Z3235 u47 47) u61 61) 63),(R (R Z7410 u16 16) u80 80),(R u63 (R (R Z3235 u47 47) u61 61) 63),(R u63 (R (R Z3235 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,(R Z7582 u116 116),(R u1 Z100 1)⟩,⟨(R Z774 u80 80),(R Z4472 u32 32),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1485 93),Z5354,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u47 47),Z6600,(R (R (R Z2458 u16 16) u46 46) u47 47),(R (R (R Z2458 u16 16) u46 46) u47 47)⟩⟩,⟨⟨Z291,Z3761,Z291,Z291⟩,⟨(R u88 Z1016 88),Z4786,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1756,Z5618,Z1756,Z1756⟩,⟨(R u113 Z2615 113),Z6809,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z466,Z4014,Z466,Z466⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z4955 u32 32),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R (R u39 Z2003 39) u47 47),Z6084,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u62 Z2965 62),Z7082,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z562,(R Z4210 u32 32),Z562,Z562⟩,⟨Z1362,(R Z5143 u32 32),Z1362,Z1362⟩,⟨(R Z2212 u47 47),(R (R (R Z6326 u16 16) u80 80) u116 116),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3328,(R (R (R Z7438 u16 16) u80 80) u116 116),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,(R (R (R Z7462 u16 16) u80 80) u116 116),(R u1 Z12 1)⟩,⟨Z594,Z4278,Z594,Z594⟩,⟨Z1401,Z5222,Z1401,Z1401⟩,⟨(R u100 Z2270 100),Z6397,(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨(R Z166 u36 36),Z3639,Z7753,(R Z166 u36 36)⟩,⟨Z926,Z4595,Z926,Z926⟩,⟨(R u93 Z1529 93),Z5431,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),Z6676,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z332,Z3837,Z332,Z332⟩,⟨Z1095,Z4821,Z1095,Z1095⟩,⟨(R (R u100 Z1867 100) u116 116),Z5802,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u62 Z2752 62),(R (R Z6936 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z500,(R Z4078 u32 32),Z500,Z500⟩,⟨Z1278,Z5037,Z1278,Z1278⟩,⟨(R u109 Z2110 109),Z6184,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3051 u127 127),(R (R Z7200 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R (R (R Z7478 u16 16) u80 80) u116 116),(R u65 Z34 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4343,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1440,(R Z5259 u32 32),Z1440,Z1440⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z6508,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩⟩,⟨⟨(R u65 Z221 65),Z3688,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z959,Z4738,Z959,Z959⟩,⟨(R u93 Z1591 93),Z5476,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),(R Z6742 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3877,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u88 Z1135 88),Z4869,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1945 u46 46),(R (R Z5972 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6991,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z518,Z4132,Z518,Z518⟩,⟨Z1323,Z5083,Z1323,Z1323⟩,⟨(R Z2157 u46 46),Z6256,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7352,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3533,Z7513,(R u65 Z66 65)⟩,⟨(R Z721 u80 80),(R Z4425 u32 32),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u124 Z1459 124),Z5327,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2359 109),Z6556,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z267,Z3725,Z267,Z267⟩,⟨Z992,Z4762,Z992,Z992⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5537 u32 32),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3984,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u88 Z1179 88),Z4925,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u39 Z1980 39),Z6040,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u49 Z2908 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z547,Z4167,Z547,Z547⟩,⟨Z1349,Z5115,Z1349,Z1349⟩,⟨Z2188,(R (R Z6308 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7415 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,Z7611,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4517 u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1490 93),(R Z5366 u32 32),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2467,Z6612,Z2467,Z2467⟩⟩,⟨⟨Z295,Z3765,Z295,Z295⟩,⟨(R u88 Z1021 88),Z4792,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u100 Z1799 100),Z5638,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z6817,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z473,Z4024,Z473,Z473⟩,⟨(R u88 Z1238 88),Z4961,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u39 Z2039 39),Z6104,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z2986 124),Z7096,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z567,Z4219,Z567,Z567⟩,⟨Z1374,Z5178,Z1374,Z1374⟩,⟨Z2225,(R (R Z6334 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3337,(R (R Z7444 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R (R Z7466 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z605,Z4293,Z605,Z605⟩,⟨Z1408,Z5228,Z1408,Z1408⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6416,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩⟩,⟨⟨Z175,Z3647,(R Z7807 u116 116),Z175⟩,⟨Z931,Z4603,Z931,Z931⟩,⟨(R Z1552 u126 126),Z5437,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2511 113),Z6700,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z347,Z3848,Z347,Z347⟩,⟨Z1114,Z4831,Z1114,Z1114⟩,⟨Z1871,Z5890,Z1871,Z1871⟩,⟨(R u120 Z2764 120),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z504,Z4087,Z504,Z504⟩,⟨(R u93 Z1292 93),Z5059,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z6204,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3084 124),(R (R Z7293 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,(R (R Z7482 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4352,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1444,Z5279,Z1444,Z1444⟩,⟨(R u109 Z2316 109),Z6524,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3704,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z970,Z4744,Z970,Z970⟩,⟨(R u88 Z1641 88),Z5509,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2528 49),Z6765,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3881,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1146,Z4884,Z1146,Z1146⟩,⟨(R Z1950 u46 46),Z5992,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7012,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z522,Z4139,Z522,Z522⟩,⟨Z1330,(R Z5091 u32 32),Z1330,Z1330⟩,⟨(R Z2162 u46 46),Z6268,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R (R Z3179 u46 46) u61 61) 62),(R (R Z7402 u16 16) u80 80),(R u62 (R (R Z3179 u46 46) u61 61) 62),(R u62 (R (R Z3179 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,Z7519,(R u65 Z70 65)⟩,⟨(R (R Z747 u16 16) u47 47),Z4434,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u29 Z1470 29),Z5334,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2381 u126 126),Z6572,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z282,Z3735,Z282,Z282⟩,⟨Z999,Z4770,Z999,Z999⟩,⟨(R Z1733 u36 36),Z5572,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2586 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3996,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1186,Z4932,Z1186,Z1186⟩,⟨(R u39 Z1987 39),Z6052,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2928 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z554,Z4194,Z554,Z554⟩,⟨Z1353,Z5122,Z1353,Z1353⟩,⟨Z2197,(R (R Z6313 u16 16) u80 80),Z2197,Z2197⟩,⟨Z3317,(R (R Z7419 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,(R Z7622 u116 116),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4525 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1496 93),Z5384,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2475,Z6628,Z2475,Z2475⟩⟩,⟨⟨Z300,Z3773,Z300,Z300⟩,⟨Z1029,Z4801,Z1029,Z1029⟩,⟨(R u100 Z1845 100),(R Z5658 u32 32),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R Z2653 u36 36) u56 56) u60 60),Z6838,(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z2653 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z478,Z4032,Z478,Z478⟩,⟨(R u120 (R u88 Z1243 88) 120),Z4973,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6120,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨Z2999,(R Z7122 u116 116),Z2999,Z2999⟩⟩,⟨⟨Z574,Z4231,Z574,Z574⟩,⟨Z1381,Z5199,Z1381,Z1381⟩,⟨Z2237,(R (R Z6341 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3357,(R (R Z7448 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R (R Z7470 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z612 u80 80),Z4314,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1412,Z5238,Z1412,Z1412⟩,⟨(R u124 Z2280 124),Z6432,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨Z184,Z3672,Z184,Z184⟩,⟨Z936,Z4656,Z936,Z936⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5447,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2515 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3855,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1119 u24 24),Z4840,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1924,Z5942,Z1924,Z1924⟩,⟨(R u120 Z2776 120),(R (R Z6944 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z508,Z4103,Z508,Z508⟩,⟨Z1309,Z5064,Z1309,Z1309⟩,⟨Z2140,Z6220,Z2140,Z2140⟩,⟨(R u124 Z3091 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3512,(R (R Z7487 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R (R Z693 u16 16) u46 46),(R Z4378 u32 32),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u124 Z1448 124),Z5298,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2320 109),Z6536,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z251,Z3712,Z251,Z251⟩,⟨Z981,Z4752,Z981,Z981⟩,⟨Z1659,Z5516,Z1659,Z1659⟩,⟨(R u49 Z2532 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u88 Z389 88),Z3885,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R Z1169 u24 24),Z4907,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1969,(R Z6008 u116 116),Z1969,Z1969⟩,⟨(R u120 Z2880 120),(R Z7025 u116 116),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z536,(R Z4146 u32 32),Z536,Z536⟩,⟨Z1336,Z5097,Z1336,Z1336⟩,⟨Z2178,Z6284,Z2178,Z2178⟩,⟨(R u63 Z3216 63),(R (R Z7406 u16 16) u80 80),(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,(R Z7546 u116 116),(R u1 Z90 1)⟩,⟨Z768,Z4451,Z768,Z768⟩,⟨(R u29 Z1477 29),Z5345,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,Z6584,Z2435,Z2435⟩⟩,⟨⟨Z287,Z3756,Z287,Z287⟩,⟨Z1009,Z4777,Z1009,Z1009⟩,⟨(R u100 Z1750 100),(R Z5599 u32 32),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2591 49),(R Z6800 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z460,(R Z4005 u32 32),Z460,Z460⟩,⟨(R u88 Z1229 88),Z4945,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6072,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u62 Z2952 62),(R (R Z7078 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z558,Z4199,Z558,Z558⟩,⟨Z1357,Z5133,Z1357,Z1357⟩,⟨Z2205,(R (R Z6320 u16 16) u80 80),Z2205,Z2205⟩,⟨Z3324,(R (R Z7434 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3594,Z7692,(R u65 Z129 65)⟩,⟨Z896,(R Z4529 u32 32),Z896,Z896⟩,⟨Z1500,Z5403,Z1500,Z1500⟩,⟨(R Z2485 u80 80),Z6644,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z308,Z3795,Z308,Z308⟩,⟨(R u29 Z1044 29),Z4807,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1851 100),Z5688,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2693 49),(R Z6873 u116 116),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z489,Z4055,Z489,Z489⟩,⟨(R u120 (R u88 Z1247 88) 120),(R Z4991 u32 32),(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6140,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u63 Z3017 63),(R (R Z7189 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z581,Z4253,Z581,Z581⟩,⟨Z1385,Z5208,Z1385,Z1385⟩,⟨Z2242,(R (R Z6346 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3395,(R (R Z7452 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3427,(R (R Z7459 u16 16) u80 80),(R u1 Z6 1)⟩,⟨(R Z590 u16 16),(R Z4269 u32 32),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1394,Z5215,Z1394,Z1394⟩,⟨(R (R Z2263 u36 36) u60 60),(R Z6380 u116 116),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩⟩,⟨⟨Z158,Z3632,Z7747,Z158⟩,⟨Z920,(R Z4535 u32 32),Z920,Z920⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5424,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2499 49),(R Z6664 u116 116),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z328,Z3813,Z328,Z328⟩,⟨(R u93 Z1082 93),Z4817,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1862 100),(R Z5732 u32 32),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u62 Z2742 62),(R (R Z6932 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z497,Z4071,Z497,Z497⟩,⟨(R u29 Z1261 29),(R Z5006 u32 32),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2089 45),Z6164,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z3033 124),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R (R (R Z7475 u16 16) u80 80) u116 116),(R u65 Z30 65)⟩,⟨(R Z617 u80 80),(R Z4327 u32 32),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1427,Z5251,Z1427,Z1427⟩,⟨(R u100 Z2286 100),Z6496,(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨Z194,Z3680,Z194,Z194⟩,⟨Z954,Z4735,Z954,Z954⟩,⟨(R u93 Z1581 93),(R Z5458 u32 32),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z6734,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z360,Z3874,Z360,Z360⟩,⟨(R u88 Z1132 88),(R Z4852 u32 32),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1937,Z5968,Z1937,Z1937⟩,⟨(R u39 Z2803 39),Z6963,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z513,Z4126,Z513,Z513⟩,⟨Z1317,(R Z5077 u32 32),Z1317,Z1317⟩,⟨Z2151,(R (R Z6236 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u124 (R Z3102 u116 116) 124),Z7323,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,(R Z7495 u116 116),(R u65 Z63 65)⟩,⟨(R Z718 u80 80),Z4399,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u124 Z1455 124),Z5320,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2328 109),Z6544,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z263,Z3721,Z263,Z263⟩,⟨Z988,(R Z4757 u32 32),Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5533 u32 32),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3979,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1174,Z4916,Z1174,Z1174⟩,⟨Z1975,Z6028,Z1975,Z1975⟩,⟨(R u49 Z2895 49),Z7057,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z544,Z4156,Z544,Z544⟩,⟨Z1345,Z5108,Z1345,Z1345⟩,⟨Z2185,(R (R Z6298 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7412 u16 16) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3574,Z7583,(R u1 Z102 1)⟩,⟨Z776,Z4479,Z776,Z776⟩,⟨(R u93 Z1486 93),Z5357,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u47 47),Z6601,(R (R (R Z2459 u16 16) u46 46) u47 47),(R (R (R Z2459 u16 16) u46 46) u47 47)⟩⟩,⟨⟨Z292,Z3762,Z292,Z292⟩,⟨Z1017,Z4787,Z1017,Z1017⟩,⟨Z1763,Z5619,Z1763,Z1763⟩,⟨(R u113 Z2616 113),Z6811,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z470,Z4015,Z470,Z470⟩,⟨(R u88 Z1235 88),Z4957,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2030,Z6088,Z2030,Z2030⟩,⟨(R Z2970 u60 60),Z7084,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z563,(R Z4211 u32 32),Z563,Z563⟩,⟨Z1368,Z5159,Z1368,Z1368⟩,⟨(R Z2215 u47 47),(R (R (R Z6328 u16 16) u80 80) u116 116),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3331,(R (R Z7441 u16 16) u80 80),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3439,(R (R Z7463 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z595,Z4280,Z595,Z595⟩,⟨Z1403,Z5223,Z1403,Z1403⟩,⟨(R u124 Z2271 124),Z6400,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨(R Z167 u36 36),Z3641,(R Z7754 u116 116),(R Z167 u36 36)⟩,⟨Z927,Z4596,Z927,Z927⟩,⟨(R u93 Z1531 93),(R Z5432 u32 32),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z6680,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z334,Z3842,Z334,Z334⟩,⟨Z1102,Z4826,Z1102,Z1102⟩,⟨(R (R u100 Z1868 100) u116 116),Z5838,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u62 Z2754 62),(R (R Z6937 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z501,(R Z4079 u32 32),Z501,Z501⟩,⟨(R u93 Z1281 93),Z5042,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z6192,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3079 124),(R (R Z7201 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨Z35,Z3496,(R (R Z7479 u16 16) u80 80),Z35⟩,⟨(R u45 (R u29 Z638 29) 45),Z4347,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1441,(R Z5261 u32 32),Z1441,Z1441⟩,⟨(R u109 Z2313 109),(R Z6512 u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3691,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z960,Z4739,Z960,Z960⟩,⟨(R u93 Z1593 93),Z5488,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),Z6744,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3878,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u88 Z1137 88),Z4870,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1946 u46 46),Z5977,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2817 120),Z6999,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z519,Z4134,Z519,Z519⟩,⟨Z1327,Z5088,Z1327,Z1327⟩,⟨(R Z2158 u46 46),Z6257,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7398 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,(R Z7516 u116 116),(R u65 Z67 65)⟩,⟨Z722,(R Z4426 u32 32),Z722,Z722⟩,⟨Z1460,Z5328,Z1460,Z1460⟩,⟨(R u109 Z2360 109),Z6560,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z275,Z3726,Z275,Z275⟩,⟨Z993,Z4763,Z993,Z993⟩,⟨Z1712,Z5554,Z1712,Z1712⟩,⟨(R u49 Z2577 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z429,Z3986,Z429,Z429⟩,⟨(R u88 Z1180 88),(R Z4926 u32 32),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u39 Z1981 39),(R (R Z6041 u16 16) u80 80),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R Z2916 u61 61),(R (R Z7071 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z548,Z4171,Z548,Z548⟩,⟨Z1350,(R Z5116 u32 32),Z1350,Z1350⟩,⟨Z2189,(R (R Z6309 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7416 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,(R Z7612 u116 116),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4518 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1492 93),(R Z5367 u32 32),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2469,Z6616,Z2469,Z2469⟩⟩,⟨⟨Z296,Z3767,Z296,Z296⟩,⟨Z1023,Z4794,Z1023,Z1023⟩,⟨(R u100 Z1800 100),(R Z5654 u32 32),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6833 u116 116),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z474,Z4027,Z474,Z474⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4966,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2045,Z6108,Z2045,Z2045⟩,⟨(R u124 Z2987 124),(R Z7101 u116 116),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z568,Z4220,Z568,Z568⟩,⟨Z1375,Z5193,Z1375,Z1375⟩,⟨Z2230,(R (R Z6336 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3339,(R (R Z7445 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,(R (R Z7467 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z606,Z4294,Z606,Z606⟩,⟨Z1409,Z5229,Z1409,Z1409⟩,⟨(R u100 Z2277 100),Z6420,(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨(R u100 Z176 100),Z3649,Z7811,(R u100 Z176 100)⟩,⟨Z932,Z4604,Z932,Z932⟩,⟨Z1553,Z5438,Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6704,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3850,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1116 u24 24),Z4832,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5902,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2770,(R (R Z6941 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z505,Z4088,Z505,Z505⟩,⟨(R u93 Z1293 93),Z5060,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z6208,Z2136,Z2136⟩,⟨(R u124 Z3085 124),(R (R Z7294 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R (R Z7484 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4370,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1445,Z5280,Z1445,Z1445⟩,⟨(R u109 Z2317 109),Z6528,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z244,Z3707,Z244,Z244⟩,⟨Z971,Z4745,Z971,Z971⟩,⟨(R u88 Z1643 88),(R Z5510 u32 32),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2529 49),Z6766,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z380,Z3882,Z380,Z380⟩,⟨Z1148,Z4889,Z1148,Z1148⟩,⟨Z1961,Z5996,Z1961,Z1961⟩,⟨(R u120 Z2874 120),Z7014,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z525,Z4142,Z525,Z525⟩,⟨Z1332,Z5093,Z1332,Z1332⟩,⟨Z2170,(R Z6272 u116 116),Z2170,Z2170⟩,⟨(R u62 (R (R Z3181 u46 46) u61 61) 62),(R (R Z7403 u16 16) u80 80),(R u62 (R (R Z3181 u46 46) u61 61) 62),(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3543,Z7520,(R u65 Z71 65)⟩,⟨(R (R Z748 u16 16) u47 47),Z4435,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u29 Z1473 29),Z5335,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2409 109),Z6573,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z283,Z3737,Z283,Z283⟩,⟨Z1003,Z4771,Z1003,Z1003⟩,⟨(R Z1735 u36 36),(R Z5587 u32 32),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2588 49),Z6793,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3998,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1193,Z4938,Z1193,Z1193⟩,⟨(R u39 Z1989 39),Z6060,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2933 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z555,Z4195,Z555,Z555⟩,⟨Z1354,(R Z5127 u32 32),Z1354,Z1354⟩,⟨Z2198,(R (R Z6316 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3318,(R (R Z7420 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,Z7623,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4526 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1497 93),Z5385,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2478,(R Z6632 u116 116),Z2478,Z2478⟩⟩,⟨⟨Z302,Z3774,Z302,Z302⟩,⟨(R u88 Z1032 88),(R Z4802 u32 32),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u100 Z1846 100),Z5673,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R (R Z2654 u36 36) u56 56) u60 60),Z6862,(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z2654 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z483,Z4050,Z483,Z483⟩,⟨(R u88 Z1244 88),Z4974,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u100 Z2069 100),Z6128,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u63 Z3011 63),(R Z7158 u116 116),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z575,Z4234,Z575,Z575⟩,⟨Z1382,Z5201,Z1382,Z1382⟩,⟨Z2238,(R (R Z6342 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3359,(R (R Z7449 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,(R (R Z7471 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z613 u80 80),Z4322,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1413,Z5240,Z1413,Z1413⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6436,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩⟩,⟨⟨(R u100 Z185 100),Z3674,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z941,Z4675,Z941,Z941⟩,⟨(R u29 Z1567 29),Z5448,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),Z6723,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3861,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1120,Z4842,Z1120,Z1120⟩,⟨Z1930,Z5946,Z1930,Z1930⟩,⟨(R Z2785 u126 126),(R (R Z6945 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z509,Z4104,Z509,Z509⟩,⟨Z1310,Z5066,Z1310,Z1310⟩,⟨Z2144,Z6224,Z2144,Z2144⟩,⟨(R u124 Z3094 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3514,(R (R Z7488 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R (R Z694 u16 16) u46 46),(R Z4379 u32 32),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u124 Z1449 124),Z5314,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2322 109),Z6537,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z255,Z3715,Z255,Z255⟩,⟨Z983,Z4753,Z983,Z983⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5521 u32 32),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3886,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1170 u24 24),(R Z4910 u32 32),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1971,Z6012,Z1971,Z1971⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7030,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z539,(R Z4147 u32 32),Z539,Z539⟩,⟨Z1341,Z5102,Z1341,Z1341⟩,⟨Z2179,Z6288,Z2179,Z2179⟩,⟨(R u63 Z3229 63),(R (R Z7407 u16 16) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R Z7552 u116 116),(R u1 Z91 1)⟩,⟨(R Z771 u80 80),Z4452,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1478 29),Z5346,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2452,Z6588,Z2452,Z2452⟩⟩,⟨⟨Z288,Z3758,Z288,Z288⟩,⟨(R Z1010 u24 24),Z4778,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u100 Z1751 100),(R Z5601 u32 32),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2612 113),Z6801,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z462,(R Z4006 u32 32),Z462,Z462⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4946,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6074,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u62 Z2953 62),(R (R Z7079 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z559,Z4203,Z559,Z559⟩,⟨Z1358,(R Z5139 u32 32),Z1358,Z1358⟩,⟨Z2209,(R (R Z6321 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3325,(R (R Z7435 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,Z7707,(R u65 Z130 65)⟩,⟨Z901,(R Z4531 u32 32),Z901,Z901⟩,⟨(R u29 Z1505 29),Z5418,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2486 u80 80),Z6648,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u39 Z309 39),Z3797,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1065,Z4808,Z1065,Z1065⟩,⟨(R u100 Z1853 100),Z5693,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2719 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z491,Z4058,Z491,Z491⟩,⟨(R u88 Z1248 88),Z4995,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u100 Z2074 100),(R Z6148 u116 116),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u63 Z3018 63),(R (R Z7191 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z585,Z4254,Z585,Z585⟩,⟨Z1386,Z5209,Z1386,Z1386⟩,⟨Z2243,(R (R Z6348 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3397,(R (R Z7453 u16 16) u80 80),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3432,(R (R Z7460 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R Z591 u16 16),(R Z4270 u32 32),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1395,Z5216,Z1395,Z1395⟩,⟨(R (R Z2266 u36 36) u60 60),Z6381,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩⟩,⟨⟨(R Z164 u36 36),Z3633,(R Z7748 u116 116),(R Z164 u36 36)⟩,⟨Z923,(R Z4536 u32 32),Z923,Z923⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5425,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2505 49),(R Z6668 u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z329,Z3823,Z329,Z329⟩,⟨(R u93 Z1083 93),Z4819,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5733 u32 32),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u62 Z2743 62),(R (R Z6933 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z498,Z4075,Z498,Z498⟩,⟨(R u29 Z1266 29),(R Z5007 u32 32),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2095 45),Z6168,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3034 124),(R (R Z7197 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R (R (R Z7476 u16 16) u80 80) u116 116),(R u65 Z31 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4328 u32 32),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1437 u60 60),Z5252,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u124 Z2287 124),Z6500,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3682,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z957,Z4736,Z957,Z957⟩,⟨(R u93 Z1582 93),(R Z5459 u32 32),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6735,Z2522,Z2522⟩⟩,⟨⟨Z366,Z3875,Z366,Z366⟩,⟨(R u88 Z1133 88),(R Z4853 u32 32),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1940,(R (R Z5969 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u63 (R u39 Z2804 39) 63),Z6969,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z515,Z4130,Z515,Z515⟩,⟨Z1321,Z5079,Z1321,Z1321⟩,⟨Z2152,Z6244,Z2152,Z2152⟩,⟨(R u124 (R Z3103 u116 116) 124),Z7344,(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3530,Z7496,(R u65 Z64 65)⟩,⟨(R Z719 u80 80),Z4403,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u124 Z1457 124),Z5321,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2356 109),(R Z6548 u116 116),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z264,Z3722,Z264,Z264⟩,⟨Z989,Z4759,Z989,Z989⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5535 u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3980,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1175 88),Z4923,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1976,Z6032,Z1976,Z1976⟩,⟨(R u49 Z2902 49),(R Z7062 u116 116),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z545,Z4163,Z545,Z545⟩,⟨Z1347,Z5109,Z1347,Z1347⟩,⟨Z2186,(R (R Z6300 u16 16) u80 80),Z2186,Z2186⟩,⟨Z3264,(R (R Z7413 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,Z7587,(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4487,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1488 93),Z5358,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2460 u16 16) u47 47),Z6604,(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩⟩,⟨⟨Z293,Z3763,Z293,Z293⟩,⟨Z1018,(R Z4788 u32 32),Z1018,Z1018⟩,⟨Z1765,Z5620,Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R Z6812 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z471,Z4016,Z471,Z471⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4959,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u39 Z2032 39),Z6092,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2975 124),(R Z7089 u116 116),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z564,(R Z4212 u32 32),Z564,Z564⟩,⟨Z1369,Z5160,Z1369,Z1369⟩,⟨Z2223,(R (R Z6330 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3333,(R (R Z7442 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,(R (R Z7464 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z599,Z4289,Z599,Z599⟩,⟨Z1406,(R Z5224 u32 32),Z1406,Z1406⟩,⟨Z2272,Z6408,Z2272,Z2272⟩⟩,⟨⟨Z172,Z3642,Z7775,Z172⟩,⟨Z929,Z4599,Z929,Z929⟩,⟨(R u93 Z1532 93),Z5434,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),Z6692,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z340,Z3843,Z340,Z340⟩,⟨Z1105,(R Z4827 u32 32),Z1105,Z1105⟩,⟨(R (R u100 Z1869 100) u116 116),Z5874,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R Z2757 u56 56),(R (R Z6938 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z502,(R Z4080 u32 32),Z502,Z502⟩,⟨(R u93 Z1286 93),Z5057,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z6196,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3081 124),Z7210,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,(R (R Z7480 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4349,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1442,(R Z5262 u32 32),Z1442,Z1442⟩,⟨(R u109 Z2314 109),Z6516,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3697,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z962,(R Z4740 u32 32),Z962,Z962⟩,⟨(R Z1604 u127 127),Z5489,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2526 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3879,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1138,Z4871,Z1138,Z1138⟩,⟨(R Z1948 u46 46),Z5980,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2820 120),Z7009,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z520,Z4135,Z520,Z520⟩,⟨Z1328,Z5089,Z1328,Z1328⟩,⟨(R Z2159 u46 46),Z6260,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 Z3169 62),(R (R Z7400 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,Z7517,(R u65 Z68 65)⟩,⟨Z724,(R Z4427 u32 32),Z724,Z724⟩,⟨(R u29 Z1468 29),(R Z5329 u32 32),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2362 109),Z6564,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z277,Z3729,Z277,Z277⟩,⟨Z997,Z4768,Z997,Z997⟩,⟨Z1729,Z5566,Z1729,Z1729⟩,⟨(R u49 Z2578 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3990,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1181 88),Z4930,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u39 Z1983 39),(R (R Z6042 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2921 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z550,Z4172,Z550,Z550⟩,⟨Z1351,Z5118,Z1351,Z1351⟩,⟨Z2191,(R (R Z6310 u16 16) u80 80),Z2191,Z2191⟩,⟨(R u124 Z3309 124),(R (R (R Z7417 u16 16) u80 80) u116 116),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3581,Z7617,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4519 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),(R Z5368 u32 32),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2472,Z6620,Z2472,Z2472⟩⟩,⟨⟨Z297,Z3769,Z297,Z297⟩,⟨(R u88 Z1026 88),Z4799,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u100 Z1801 100),(R Z5656 u32 32),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R (R Z2651 u36 36) u56 56),Z6834,(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨Z475,Z4030,Z475,Z475⟩,⟨(R u88 Z1241 88),(R Z4968 u32 32),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R (R Z2056 u36 36) u56 56),(R (R Z6110 u16 16) u80 80),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u124 Z2988 124),Z7102,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z569,Z4227,Z569,Z569⟩,⟨Z1376,Z5194,Z1376,Z1376⟩,⟨Z2235,(R (R Z6338 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3351,(R (R Z7446 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R (R (R Z7468 u16 16) u80 80) u116 116),(R u65 Z23 65)⟩,⟨Z607,Z4295,Z607,Z607⟩,⟨Z1410,Z5230,Z1410,Z1410⟩,⟨(R u124 Z2278 124),Z6424,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z178,Z3651,(R Z7822 u116 116),Z178⟩,⟨Z933,Z4651,Z933,Z933⟩,⟨(R u29 Z1564 29),(R Z5443 u32 32),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),Z6705,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3852,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1117 u24 24),Z4833,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1905 109),Z5910,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2772 120),(R (R Z6942 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z506,Z4095,Z506,Z506⟩,⟨Z1304,Z5061,Z1304,Z1304⟩,⟨Z2138,(R Z6212 u116 116),Z2138,Z2138⟩,⟨(R u124 Z3088 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R (R Z7485 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z671,Z4375,Z671,Z671⟩,⟨(R u124 Z1446 124),Z5292,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2318 109),Z6532,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z247,Z3708,Z247,Z247⟩,⟨Z979,Z4746,Z979,Z979⟩,⟨(R u88 Z1650 88),Z5514,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2530 49),Z6768,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3883,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1161,Z4904,Z1161,Z1161⟩,⟨Z1962,Z6000,Z1962,Z1962⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7015,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z530,Z4143,Z530,Z530⟩,⟨Z1333,Z5095,Z1333,Z1333⟩,⟨Z2176,Z6276,Z2176,Z2176⟩,⟨(R u62 (R (R Z3182 u46 46) u61 61) 62),(R (R Z7404 u16 16) u80 80),(R u62 (R (R Z3182 u46 46) u61 61) 62),(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨Z88,Z3559,Z7521,Z88⟩,⟨(R Z750 u47 47),Z4443,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u29 Z1474 29),(R Z5341 u32 32),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2412 109),Z6576,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z284,Z3739,Z284,Z284⟩,⟨Z1004,(R Z4773 u32 32),Z1004,Z1004⟩,⟨(R Z1736 u36 36),Z5589,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2589 49),Z6795,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z455,Z3999,Z455,Z455⟩,⟨Z1200,(R Z4941 u32 32),Z1200,Z1200⟩,⟨(R u39 Z1993 39),Z6064,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2942,(R (R (R Z7076 u16 16) u80 80) u116 116),Z2942,Z2942⟩⟩,⟨⟨Z556,Z4196,Z556,Z556⟩,⟨Z1355,Z5129,Z1355,Z1355⟩,⟨Z2199,(R (R Z6317 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3320,(R (R Z7421 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,Z7689,(R u65 Z127 65)⟩,⟨Z883,(R Z4527 u32 32),Z883,Z883⟩,⟨(R u93 Z1498 93),Z5397,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2483 u80 80),Z6636,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u39 Z304 39),Z3793,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R Z1039 u116 116),Z4804,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u100 Z1848 100),Z5674,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2682 49),(R Z6863 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z486,Z4051,Z486,Z486⟩,⟨(R u120 (R u88 Z1245 88) 120),(R Z4980 u32 32),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u120 Z2070 120),Z6132,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u63 Z3012 63),(R (R Z7173 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z579,Z4235,Z579,Z579⟩,⟨Z1383,Z5202,Z1383,Z1383⟩,⟨Z2239,(R (R Z6344 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3392,(R (R Z7450 u16 16) u80 80),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,(R (R Z7472 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z614 u80 80),Z4323,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1415,Z5242,Z1415,Z1415⟩,⟨(R u100 Z2283 100),Z6440,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨(R u100 Z186 100),Z3675,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z942,Z4676,Z942,Z942⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5449,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2517 113),Z6729,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z353,Z3866,Z353,Z353⟩,⟨(R Z1121 u24 24),Z4843,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1931,Z5956,Z1931,Z1931⟩,⟨Z2787,Z6948,Z2787,Z2787⟩⟩,⟨⟨Z510,Z4122,Z510,Z510⟩,⟨Z1311,Z5067,Z1311,Z1311⟩,⟨Z2145,Z6228,Z2145,Z2145⟩,⟨(R u124 Z3097 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,Z7490,(R u1 Z44 1)⟩,⟨(R (R Z695 u16 16) u46 46),(R Z4380 u32 32),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1451,Z5315,Z1451,Z1451⟩,⟨(R u109 Z2323 109),Z6540,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z259,Z3716,Z259,Z259⟩,⟨Z984,Z4754,Z984,Z984⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5523,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z392,(R Z3930 u32 32),Z392,Z392⟩,⟨(R Z1171 u24 24),Z4912,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1972,Z6016,Z1972,Z1972⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (R Z7038 u16 16) u80 80),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z541,(R Z4148 u32 32),Z541,Z541⟩,⟨Z1342,Z5103,Z1342,Z1342⟩,⟨Z2182,(R (R Z6293 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u63 (R (R Z3232 u47 47) u61 61) 63),(R (R Z7408 u16 16) u80 80),(R u63 (R (R Z3232 u47 47) u61 61) 63),(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3568,(R Z7556 u116 116),(R u1 Z92 1)⟩,⟨(R Z772 u80 80),(R Z4469 u32 32),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5347,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2456 u46 46) u47 47),Z6592,(R (R Z2456 u46 46) u47 47),(R (R Z2456 u46 46) u47 47)⟩⟩,⟨⟨Z289,Z3759,Z289,Z289⟩,⟨(R Z1011 u24 24),Z4779,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u100 Z1753 100),(R Z5602 u32 32),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2613 113),Z6805,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z463,(R Z4007 u32 32),Z463,Z463⟩,⟨(R u88 Z1232 88),Z4947,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6076,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u62 Z2963 62),(R (R Z7080 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z560,Z4206,Z560,Z560⟩,⟨Z1359,(R Z5141 u32 32),Z1359,Z1359⟩,⟨(R Z2210 u47 47),(R (R Z6322 u16 16) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3326,(R (R Z7436 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3596,(R Z7718 u116 116),Z141⟩,⟨Z906,(R Z4532 u32 32),Z906,Z906⟩,⟨(R u29 Z1506 29),Z5419,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2487 u80 80),Z6652,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u39 Z310 39),Z3799,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1070 93),Z4813,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1855 100),(R Z5718 u32 32),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2720 113),Z6893,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z492,Z4062,Z492,Z492⟩,⟨Z1254,Z4997,Z1254,Z1254⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6152,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R Z3023 u60 60),(R (R Z7192 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4258,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1388,Z5210,Z1388,Z1388⟩,⟨Z2246,Z6349,Z2246,Z2246⟩,⟨Z3399,(R (R (R Z7455 u16 16) u80 80) u116 116),Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38063 ok38063)
