import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s36149 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140753462083774) (lf 17181573200) (lf 57349)) (node (lf 10551960965571011592206) (lf 13423370312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845495992488) (lf 116559507521576) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311441748167) (lf 127557845606504) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 79791760605869319544422404) (lf 3457327) (lf 118760543928368) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 100065759117336) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441187618913452080) (lf 1008901980485697582) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15101304989) (lf 6051171644292049518604) (lf 15101304989) (lf 15101304989))) (node (node (lf 5436219407) (lf 3162467) (lf 1071975472529522768) (lf 5436219407)) (node (lf 61026184060967) (lf 7379562406379015110684) (lf 61026184060967) (lf 61026184060967)) (node (lf 12101424440460528091144) (lf 954873077803106376) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 6778560549) (lf 101164599672846) (lf 6778560549) (lf 6778560549))) (node (node (lf 100615582834823) (lf 878301993499017246) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424759972) (lf 864777995108745246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 100948774286038799349235726) (lf 140747891392526) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958123) (lf 114359276273686) (lf 1958123) (lf 1958123)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 17181818990) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 14362632278) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564861) (lf 98967589650476) (lf 1564861) (lf 1564861)) (node (lf 9076770979996205891734) (lf 1153003977105915912) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 80396297311661228071944203) (lf 3350935) (lf 140753461166128) (lf 80396297311661228071944203)) (node (lf 101716168335525) (lf 6198817663272125448220) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728707) (lf 900818886755680308) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 14496661516) (lf 14967038111) (lf 14967038111))) (node (node (lf 14161207443) (lf 3309935) (lf 1153055660595642472) (lf 14161207443)) (node (lf 855780147877691534) (lf 10469621788) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 128107668971721) (lf 117661971955796) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986864231) (lf 891790796242944014) (lf 7986864231) (lf 7986864231))) (node (node (lf 1253401) (lf 11275624488) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 123155906297886) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206729) (lf 1769595) (lf 15101206729) (lf 15101206729)) (node (lf 17248886993) (lf 11140464678) (lf 17248886993) (lf 17248886993)))) (node (node (node (lf 11074117765) (lf 3162391) (lf 1044953871812460580) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 7084261376612771282968) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094074909) (lf 8265060173910305767468) (lf 4094074909) (lf 4094074909)) (node (lf 1008925627905540248) (lf 8560027915313891016712) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 112711552835723) (lf 3342663) (lf 140751985377336) (lf 112711552835723)) (node (lf 1400875) (lf 7084306414808068325404) (lf 1400875) (lf 1400875)) (node (lf 125907840311429) (lf 8265006136212335362102) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005191888) (lf 891789696731316236) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 117110136283283) (lf 810737553325326360) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 6420241643651337650206) (lf 1466419) (lf 1466419)) (node (lf 15772246155) (lf 1062934733338279944) (lf 15772246155) (lf 15772246155)) (node (lf 13282128667113555558440) (lf 1044953870336065550) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 119309428007061) (lf 13087637548) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653868811560468630) (lf 7822203205952626606120) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 1044925283906158628) (lf 64327135043605) (lf 64327135043605)) (node (lf 134705544077493) (lf 16375513136) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 140751985229862) (lf 10134560903)) (node (lf 127005875314855) (lf 94568200896536) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575607) (lf 819750794927980590) (lf 12953575607) (lf 12953575607)) (node (lf 1827027) (lf 972885280778911752) (lf 1827027) (lf 1827027))) (node (node (lf 5301985295) (lf 3408215) (lf 1071975471724216388) (lf 5301985295)) (node (lf 90671650296583557193433100) (lf 7084333436405832597532) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575462789314) (lf 109964048269376) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892515) (lf 1153030365653811212) (lf 1892515) (lf 1892515))) (node (node (lf 7822230220957885309060) (lf 900805692213452828) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568025198314593337380) (lf 6715425577628246376478) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306155323533) (lf 1098963530625744908) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639370194860933196) (lf 135249863294996) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 1269899) (lf 12080930868) (lf 1269899) (lf 1269899)) (node (lf 3825639449) (lf 7822284270745919422504) (lf 3825639449) (lf 3825639449)) (node (lf 134704470204565) (lf 127553751547952) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913385) (lf 127556503011396) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1204357) (lf 17248821441) (lf 16376332404) (lf 1204357)) (node (lf 855771350710796430) (lf 13690830915) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864792845361676440) (lf 7084333445201925619756) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 122610110881943) (lf 140753327317100) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 92919001325701) (lf 3391797) (lf 1062963868517138480) (lf 92919001325701)) (node (lf 26940786647049) (lf 7822320290746845429784) (lf 26940786647049) (lf 26940786647049)) (node (lf 1153027620231151800) (lf 8265105211006091182126) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1008927826794610844) (lf 972855594232954892) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 5436219401) (lf 3228009) (lf 1153055658985029712) (lf 5436219401)) (node (lf 61026049777679) (lf 105563585773596) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 117661166649416) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 14496677902) (lf 15638241445) (lf 15638241445))) (node (node (lf 118208171532435) (lf 86866653634590) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 105563719991326) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712209) (lf 891797948303196180) (lf 1712209) (lf 1712209)) (node (lf 1958063) (lf 17181098006) (lf 1958063) (lf 1958063)))) (node (node (node (lf 2483101701) (lf 3293449) (lf 747687701318516772) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 15033720928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564851) (lf 100067101294636) (lf 1564851) (lf 1564851)) (node (lf 119311441764553) (lf 101164197019656) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 11476787339) (lf 3473729) (lf 972886383511781432) (lf 11476787339)) (node (lf 128105521160359) (lf 6715326497336932417564) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115943860034904130) (lf 8265060178308352278580) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585320401457348688) (lf 134149814779916) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 29139004497941) (lf 3375481) (lf 29139004497941) (lf 29139004497941)) (node (lf 1071961176664227982) (lf 123155772080156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8560262142083443769540) (lf 10402881584) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 1098956382188994574) (lf 16040927463) (lf 16040927463))) (node (node (lf 31337759285257) (lf 810742501865848876) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 7084324435803647606824) (lf 101717107859607) (lf 101717107859607)) (node (lf 7718232147) (lf 16509747227) (lf 7718232147) (lf 7718232147)) (node (lf 140753327947984) (lf 127554489745446) (lf 140753327947984) (lf 140753327947984)))) (node (node (node (lf 13221798021) (lf 3391773) (lf 828753594659766310) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 7822131139562495524888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559197) (lf 11543363628) (lf 12953559197) (lf 12953559197)) (node (lf 761931) (lf 972868788104249352) (lf 761931) (lf 761931))) (node (node (lf 112711552966797) (lf 3457357) (lf 1153055657374416952) (lf 112711552966797)) (node (lf 15772000427) (lf 92369446043676) (lf 15772000427) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 7896125297933001785398) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564909264) (lf 1062926485121531916) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 99516071190661) (lf 954852741401444376) (lf 99516071190661) (lf 99516071190661)) (node (lf 16308936883) (lf 774706002561171486) (lf 16308936883) (lf 16308936883)) (node (lf 59928820162629) (lf 10403020812) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241449) (lf 1153049057485979662) (lf 15638241449) (lf 15638241449))) (node (node (lf 972878684850667668) (lf 900827139535339566) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 31339772813337) (lf 7084360464600666636328) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311307530437) (lf 891803996086911014) (lf 119311307530437) (lf 119311307530437)) (node (lf 1103514964915290292) (lf 108863999754296) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 882806686598234160) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 7527055291976643887128) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819292335) (lf 7527136368864564609070) (lf 12819292335) (lf 12819292335)) (node (lf 1728667) (lf 972886380290555912) (lf 1728667) (lf 1728667))) (node (node (lf 96217938911367) (lf 3359067) (lf 1153055658179723332) (lf 96217938911367)) (node (lf 130303739125901) (lf 95667980976156) (lf 130303739125901) (lf 130303739125901)) (node (lf 1035945575395639430) (lf 8265060184905422045248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 1062968268711362572) (lf 1990851) (lf 1990851))) (node (node (lf 47832447000599) (lf 954852741669879836) (lf 47832447000599) (lf 47832447000599)) (node (lf 99517816152213) (lf 810734799580200990) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117504253868195217548) (lf 698140415144149006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 1153022669609173012) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10478164998020038606868) (lf 12214362166) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 3825541145) (lf 900812289685913640) (lf 3825541145) (lf 3825541145)) (node (lf 9002984002601856041108) (lf 1062950677531951160) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716105818216) (lf 114362497499206) (lf 206716105818216) (lf 206716105818216))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 134155988795496) (lf 1204359)) (node (lf 8191210140077751713934) (lf 123156241842254) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 499739) (lf 8264925065921484406828) (lf 499739) (lf 499739)) (node (lf 135804116164807) (lf 1152998479547695112) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 756688309476966532) (lf 3424567) (lf 127557845188656) (lf 756688309476966532)) (node (lf 57727112224777) (lf 112160387203096) (lf 57727112224777) (lf 57727112224777)) (node (lf 140750441906360) (lf 7527091336166825705524) (lf 140750441906360) (lf 140750441906360)) (node (lf 6510338079) (lf 82472767504396) (lf 6510338079) (lf 6510338079))) (node (node (lf 1225023082331226120) (lf 3195245) (lf 1108013066178445416) (lf 1225023082331226120)) (node (lf 91277957943850287122169870) (lf 109961632350236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119310502125705) (lf 13690847308) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547845) (lf 135249460641806) (lf 16443547845) (lf 16443547845))) (node (node (lf 118209782210711) (lf 10603749406) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239992635415) (lf 112160789856286) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510223439) (lf 11007123492) (lf 6510223439) (lf 6510223439)) (node (lf 17248936173) (lf 11006246948) (lf 17248936173) (lf 17248936173)))) (node (node (node (lf 2483200005) (lf 3522827) (lf 1153012775078117412) (lf 2483200005)) (node (lf 95119098552453) (lf 6420169582758764707864) (lf 95119098552453) (lf 95119098552453)) (node (lf 1466523) (lf 7822284272944942678060) (lf 1466523) (lf 1466523)) (node (lf 119311441666201) (lf 14496628744) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 1155085) (lf 3178821) (lf 972891881070002232) (lf 1155085)) (node (lf 128104447385737) (lf 711654508266242076) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747322053) (lf 12080234548) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556802128) (lf 8707601870102859120652) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622121) (lf 6715371534432717832222) (lf 35737416622121) (lf 35737416622121)) (node (lf 8560262142083443769480) (lf 10402988040) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 9002839848374808018958) (lf 16577847527) (lf 16577847527))) (node (node (lf 84122774184073) (lf 900827139401121836) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968418967) (lf 8264916056523206393896) (lf 135801968418967) (lf 135801968418967)) (node (lf 14295916691) (lf 2097307) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 17181229094) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1543577607) (lf 3522845) (lf 140748628820006) (lf 1543577607)) (node (lf 88859811120685952419553314) (lf 7084306412609045069848) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 864795044384964764) (lf 117659287601196) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1007711) (lf 1098953083654111240) (lf 1007711) (lf 1007711))) (node (node (lf 918828892453707914) (lf 3490127) (lf 8560181070686570725444) (lf 918828892453707914)) (node (lf 8633859947400709554314) (lf 7084324429206577840156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 43435608825863) (lf 12214452278) (lf 43435608825863) (lf 43435608825863)) (node (lf 1892581) (lf 7305739392490930634764) (lf 1892581) (lf 1892581))) (node (node (lf 117108525670533) (lf 711654507528044572) (lf 117108525670533) (lf 117108525670533)) (node (lf 8929043885775664726162) (lf 6715398556030482104350) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344237589254090412032012) (lf 828747552983023628) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 1153003977911222292) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269787) (lf 1008901984982138926) (lf 1269787) (lf 1269787)) (node (lf 4362543159) (lf 98967321215016) (lf 4362543159) (lf 4362543159)) (node (lf 117112149942421) (lf 1071947981182058534) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 129754720993336) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 1044936275599491120) (lf 13356032135)) (node (lf 1384489) (lf 7084360455804573614104) (lf 1384489) (lf 1384489)) (node (lf 1564847) (lf 105564793733166) (lf 1564847) (lf 1564847)) (node (lf 6510321749) (lf 8560226073697495678984) (lf 6510321749) (lf 6510321749))) (node (node (lf 95668115988618) (lf 3318163) (lf 1153035867104346182) (lf 95668115988618)) (node (lf 846771849111306380) (lf 7527082315773431414812) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 40136939708425) (lf 12885540928) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 1153051256375050252) (lf 7315726437) (lf 7315726437))) (node (node (lf 47832447049751) (lf 13087506460) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973625493) (lf 7084369466302363254814) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854109071898083468) (lf 85221681004558) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 7674737328758622568468) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 121506572181645) (lf 12885450816) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288719529) (lf 918826688195428392) (lf 106115288719529) (lf 106115288719529)) (node (lf 47834326425623) (lf 1044942876092203076) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007723) (lf 135253218738246) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 135255768875116) (lf 1335435)) (node (lf 1368227) (lf 14227767331) (lf 1368227) (lf 1368227)) (node (lf 516123) (lf 7527082324569524437036) (lf 516123) (lf 516123)) (node (lf 135804116066455) (lf 1152999579059339272) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 900812294652502150) (lf 3359035) (lf 135254426697776) (lf 900812294652502150)) (node (lf 57728185999369) (lf 116558433779736) (lf 57728185999369) (lf 57728185999369)) (node (lf 680003) (lf 864790089736650804) (lf 680003) (lf 680003)) (node (lf 15101321431) (lf 101164465455116) (lf 15101321431) (lf 15101321431))) (node (node (lf 10134659219) (lf 3162479) (lf 140753462034542) (lf 10134659219)) (node (lf 131403384971407) (lf 8265060165114212745244) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455598217) (lf 14227767374) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 972868788506902542) (lf 1892455) (lf 1892455))) (node (node (lf 7896026205551489900690) (lf 878296496611885096) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104730989123407855654) (lf 10603839518) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510223433) (lf 13288824902) (lf 6510223433) (lf 6510223433)) (node (lf 17248936145) (lf 127554355527716) (lf 17248936145) (lf 17248936145)))) (node (node (node (lf 10000343173) (lf 3490065) (lf 140748494602276) (lf 10000343173)) (node (lf 125905424130181) (lf 8264843990133075312664) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575925) (lf 900814488709169196) (lf 4362575925) (lf 4362575925)) (node (lf 123709622395033) (lf 17180983304) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 5167751181) (lf 3162439) (lf 1153035866164822072) (lf 5167751181)) (node (lf 1044928033423917192) (lf 6346436651858344083484) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 117111478853765) (lf 117659824472116) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709890961617) (lf 8707610877302113878028) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 99516071190675) (lf 734172511369134104) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703017) (lf 756691604051656734) (lf 3288703017) (lf 3288703017)) (node (lf 7181295691) (lf 891797947497889800) (lf 7181295691) (lf 7181295691)) (node (lf 16577781927) (lf 972886380693209102) (lf 16577781927) (lf 16577781927))) (node (node (lf 119307280507017) (lf 107213927071788) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651925158) (lf 7084333443002902364200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929188018558074372242) (lf 828752501791981604) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679221) (lf 1769520) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4764852231) (lf 3473695) (lf 8781541983078813581350) (lf 4764852231)) (node (lf 100617059377319) (lf 92369177608216) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592287) (lf 8264952088618760306734) (lf 4362592287) (lf 4362592287)) (node (lf 1827037) (lf 9002839845076273135624) (lf 1827037) (lf 1827037))) (node (node (lf 3154239499) (lf 3424597) (lf 8560226106682844512324) (lf 3154239499)) (node (lf 26941055082509) (lf 7822194192156302082076) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217785703672605851654) (lf 123157516910646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 1153022669072302092) (lf 1876131) (lf 1876131))) (node (node (lf 7822122132367603810436) (lf 878296495806578716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339638464533) (lf 7822203200455068467230) (lf 31339638464533) (lf 31339638464533)) (node (lf 112713566560397) (lf 118757658820620) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071986469458493610) (lf 114359142055956) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 221195) (lf 13087653934) (lf 221195) (lf 221195)) (node (lf 35737953542169) (lf 819747496393097256) (lf 35737953542169) (lf 35737953542169)) (node (lf 134704738771141) (lf 107762541953072) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781975) (lf 17181376568) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1677795333) (lf 3457325) (lf 140749836845104) (lf 1677795333)) (node (lf 57727112241189) (lf 8264952076524132401176) (lf 57727112241189) (lf 57727112241189)) (node (lf 11806208975238779568176) (lf 8265060175009817395246) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6241820701) (lf 140751984984072) (lf 6241820701) (lf 6241820701))) (node (node (lf 3288457229) (lf 3473761) (lf 9003056051943247773766) (lf 3288457229)) (node (lf 8707709974640019669132) (lf 7084369465202851627036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 117660629778496) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 1153003977508569102) (lf 7315693637) (lf 7315693637))) (node (node (lf 118207768879251) (lf 783715955963707422) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702859460773) (lf 8264961087021922041886) (lf 134702859460773) (lf 134702859460773)) (node (lf 61028197556295) (lf 118757658837006) (lf 61028197556295) (lf 61028197556295)) (node (lf 61029808201775) (lf 91269531746326) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 990895282651873420) (lf 109956397858883) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115288703129) (lf 954855485617061928) (lf 106115288703129) (lf 106115288703129)) (node (lf 12617996332616565440534) (lf 118760544624710) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577847487) (lf 129756331606096) (lf 16577847487) (lf 16577847487)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 135255903944894) (lf 15571026024) (lf 77978150488493595035746308)) (node (lf 10551960982613777399830) (lf 112155421147203) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864792845495992472) (lf 8265105207707556298792) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804250415315) (lf 1062977065811017832) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 92919001325703) (lf 3506479) (lf 140750776483888) (lf 92919001325703)) (node (lf 57728185999399) (lf 864774696573861912) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197744825) (lf 11677581358) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832804045) (lf 639588116121894924) (lf 14832804045) (lf 14832804045))) (node (node (lf 3288440841) (lf 3309923) (lf 1108004269548552272) (lf 3288440841)) (node (lf 61026184060943) (lf 864776895597117468) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614661) (lf 963880277192065096) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 107761669537806) (lf 15906709733) (lf 15906709733))) (node (node (lf 118207768879239) (lf 900827138461597726) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424759956) (lf 7822284265248361283614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 100949364644900102929465358) (lf 738675560972320788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 14496743446) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1089541) (lf 3383707) (lf 135256305746036) (lf 1089541)) (node (lf 29140078338053) (lf 14362001475) (lf 29140078338053) (lf 29140078338053)) (node (lf 1548467) (lf 7084369473998944649260) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061472918) (lf 90169080578056) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 9597722763) (lf 3375425) (lf 140753863868464) (lf 9597722763)) (node (lf 92919941079177) (lf 6346391615862070296604) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 7822320306140008218676) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 127552744914956) (lf 1826975) (lf 1826975))) (node (node (lf 7748434236364146507923) (lf 3342703) (lf 1153056760107286632) (lf 7748434236364146507923)) (node (lf 1071961176664260774) (lf 8265096193911231774748) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311039013001) (lf 123159530176596) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927751) (lf 936826793187737614) (lf 7449927751) (lf 7449927751))) (node (node (lf 13745439023113) (lf 13087604776) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669491) (lf 6420241649148895789096) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159329734856) (lf 15570526312) (lf 123159329734856) (lf 123159329734856)) (node (lf 140753462198504) (lf 101166210285606) (lf 140753462198504) (lf 140753462198504)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 1062968270321975332) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 7379409281792660979736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4094009373) (lf 112161729380396) (lf 4094009373) (lf 4094009373)) (node (lf 1008925627771322520) (lf 1153011673687425032) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 95118293049477) (lf 3457353) (lf 9003056044246666379320) (lf 95118293049477)) (node (lf 3154485291) (lf 7379454319987958022172) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172896167502018) (lf 105565330604086) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976714764496) (lf 936825693676109836) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 86321931657349) (lf 918841536568459288) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691421747) (lf 6641602572536254922782) (lf 3691421747) (lf 3691421747)) (node (lf 1053954476615417994) (lf 698136016963354636) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257865) (lf 1062968268845580302) (lf 15638257865) (lf 15638257865))) (node (node (lf 119309428007049) (lf 810743601377476654) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515577) (lf 8264925063722461151272) (lf 1515577) (lf 1515577)) (node (lf 12544308438262509879364) (lf 1062939682415673380) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 134706416615636) (lf 16509747248) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 1153049059096592422) (lf 11208302727)) (node (lf 100617059360903) (lf 6715398552731947221016) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575599) (lf 8264961095818015064110) (lf 12953575599) (lf 12953575599)) (node (lf 1827019) (lf 8560172030501967134728) (lf 1827019) (lf 1827019))) (node (node (lf 43432789794823) (lf 3424599) (lf 140751985475652) (lf 43432789794823)) (node (lf 90673421238059478307651596) (lf 7527055294175667142684) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 963880284776317062) (lf 918839882334961728) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990891) (lf 8707800028486463782924) (lf 1990891) (lf 1990891))) (node (node (lf 1237015) (lf 900827138327379996) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 7084360459103108497438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130305886822541) (lf 1107970729880502284) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429720636300764741676) (lf 17181081620) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1286173) (lf 12080144436) (lf 1286173) (lf 1286173)) (node (lf 35737953443865) (lf 8265006128515753967656) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002018649834406084) (lf 129752774836272) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913337) (lf 134153572876356) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1335429) (lf 17248821441) (lf 16510550134) (lf 1335429)) (node (lf 999886538786652302) (lf 13691805772) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516157) (lf 7527055302971760164908) (lf 516157) (lf 516157)) (node (lf 135804250415303) (lf 76974940848136) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 110511187370117) (lf 3424565) (lf 1098992666072973360) (lf 110511187370117)) (node (lf 57727649128485) (lf 109961363914776) (lf 57727649128485) (lf 57727649128485)) (node (lf 1153027620231151800) (lf 117659421818926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1826911) (lf 8707502790911056789516) (lf 1826911) (lf 1826911))) (node (node (lf 1225005487863463944) (lf 3309929) (lf 1062977069904658536) (lf 1225005487863463944)) (node (lf 91276186993368266130636814) (lf 7527172387765978988572) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311039013063) (lf 123158724870216) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443613413) (lf 127552879132686) (lf 16443613413) (lf 16443613413))) (node (node (lf 118209782145171) (lf 107212987547678) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 900806792127774750) (lf 1499191) (lf 1499191)) (node (lf 53331750412365) (lf 936833944576983060) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943791) (lf 1153012774138593302) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 6789149506826970382372) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 15033172035) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564843) (lf 7379562415175108132908) (lf 1564843) (lf 1564843)) (node (lf 119311441764505) (lf 107761266884616) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 13624270987) (lf 3506497) (lf 8781541992974418231352) (lf 13624270987)) (node (lf 128104447402121) (lf 7084261378811794538524) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681079912863791333380) (lf 112162266251316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556818524) (lf 135249326424076) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 46731190542357) (lf 3424633) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189365801) (lf 6346436652957855711262) (lf 26941189365801) (lf 26941189365801)) (node (lf 7969930299079227113608) (lf 129752774959212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 140747018207246) (lf 16577798375) (lf 16577798375))) (node (node (lf 1261038683667218452) (lf 810742495423397932) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 135802102669479) (lf 7379472340983537303592) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151123) (lf 16510050422) (lf 5839151123) (lf 5839151123)) (node (lf 1990771) (lf 129753513033766) (lf 1990771) (lf 1990771)))) (node (node (node (lf 7231862348606289805445) (lf 3440925) (lf 118758396264486) (lf 7231862348606289805445)) (node (lf 1368103) (lf 86871619387416) (lf 1368103) (lf 1368103)) (node (lf 12685058221) (lf 8265096202707324796972) (lf 12685058221) (lf 12685058221)) (node (lf 1007709) (lf 8560036922513145774088) (lf 1007709) (lf 1007709))) (node (node (lf 774704907278172292) (lf 3359055) (lf 1153056756886061112) (lf 774704907278172292)) (node (lf 11745452171) (lf 6420241642551826022428) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172895966150788) (lf 112162400469046) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214430691536) (lf 1071933684510490636) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 117108257235077) (lf 10939990040) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388627) (lf 7822194193255813709854) (lf 12282388627) (lf 12282388627)) (node (lf 44535388872717) (lf 738675560435449868) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638012073) (lf 1153052356020912142) (lf 15638012073) (lf 15638012073))) (node (node (lf 7969822186296669536392) (lf 918841538044854318) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825655861) (lf 7379508369780556333096) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771155) (lf 936839992360697894) (lf 134704738771155) (lf 134704738771155)) (node (lf 134705476960436) (lf 114361557975096) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 891813885987192880) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 783709903281045528) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819292319) (lf 864786791201767470) (lf 12819292319) (lf 12819292319)) (node (lf 1663131) (lf 8560181037701221892104) (lf 1663131) (lf 1663131))) (node (node (lf 783713206178758790) (lf 3391835) (lf 972891882009526342) (lf 783713206178758790)) (node (lf 103915460010125) (lf 6715425576528734748700) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646665) (lf 112163071557696) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 1071975467966119948) (lf 1990819) (lf 1990819))) (node (node (lf 47830836371475) (lf 963856087936163868) (lf 47830836371475) (lf 47830836371475)) (node (lf 103916265447589) (lf 7822230222052832739358) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707800064226900869260) (lf 10403037198) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 7305793440084505690132) (lf 15906676941) (lf 15906676941))) (node (node (lf 10478164998020038606860) (lf 13087719478) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288719541) (lf 7822320299542938452008) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002017000365523092) (lf 891820488761327684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716105818168) (lf 14497136710) (lf 206716105818168) (lf 206716105818168))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 135255500439656) (lf 1335431)) (node (lf 303139) (lf 1335374) (lf 303139) (lf 303139)) (node (lf 1007677) (lf 95669054717996) (lf 1007677) (lf 1007677)) (node (lf 118211661586583) (lf 78074452492296) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 900803497552822404) (lf 3473719) (lf 129756868476976) (lf 900803497552822404)) (node (lf 31339370061833) (lf 963853888912998424) (lf 31339370061833) (lf 31339370061833)) (node (lf 565315) (lf 819754093462863924) (lf 565315) (lf 565315)) (node (lf 6376054863) (lf 90169349013516) (lf 6376054863) (lf 6376054863))) (node (node (lf 1225023082331209736) (lf 3244397) (lf 140753059381352) (lf 1225023082331209736)) (node (lf 91277957943850287122137102) (lf 918820091125661724) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595147913) (lf 116561923440716) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 17181032462) (lf 16443547813) (lf 16443547813))) (node (node (lf 118209782145159) (lf 13087522846) (lf 118209782145159) (lf 118209782145159)) (node (lf 34638307581975) (lf 954849988058923038) (lf 34638307581975) (lf 34638307581975)) (node (lf 53331750395977) (lf 1269808) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960209) (lf 101166076067876) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 4630683653) (lf 3375377) (lf 828752495148138532) (lf 4630683653)) (node (lf 125905692598437) (lf 6641530511643681980440) (lf 125905692598437) (lf 125905692598437)) (node (lf 1400987) (lf 8265006130714777223212) (lf 1400987) (lf 1400987)) (node (lf 123709622493385) (lf 127552476479496) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 1946263563) (lf 3195205) (lf 8560226100085774745656) (lf 1946263563)) (node (lf 128105521160329) (lf 7822131141761518780444) (lf 128105521160329) (lf 128105521160329)) (node (lf 125907840344261) (lf 8265096207105371308084) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025179345) (lf 1153011673955860492) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 46732801122309) (lf 3219847) (lf 46732801122309) (lf 46732801122309)) (node (lf 3288719401) (lf 7084306415907579953182) (lf 3288719401) (lf 3288719401)) (node (lf 8560262142083443753096) (lf 85221278351368) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 1153022669206519822) (lf 16040911047) (lf 16040911047))) (node (node (lf 101715094462613) (lf 918828892922937388) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505322663) (lf 94569274638376) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309215443) (lf 2097275) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 12348489776) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 8560118003799113007142) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 7379454317788934766616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564735) (lf 123156845821996) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 140746615554056) (lf 680011) (lf 680011))) (node (node (lf 7527046286980775231620) (lf 3539279) (lf 9002902928456405270596) (lf 7527046286980775231620)) (node (lf 1417261) (lf 7379472334386467536924) (lf 1417261) (lf 1417261)) (node (lf 47833655336967) (lf 8265096208204882935862) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925349) (lf 7674674273965792755724) (lf 1925349) (lf 1925349))) (node (node (lf 117110136348821) (lf 756690503801831452) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 7084333437505344225310) (lf 1482805) (lf 1482805)) (node (lf 100344827939109294114947084) (lf 882790748511567884) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 91269397528596) (lf 15906726091) (lf 15906726091))) (node (node (lf 237595) (lf 11677319203) (lf 237595) (lf 237595)) (node (lf 3825655849) (lf 7084369471799921393704) (lf 3825655849) (lf 3825655849)) (node (lf 121510599237829) (lf 101158828245019) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986667575) (lf 130854232637496) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 1062950674377408560) (lf 7305658333200028598407)) (node (lf 26940786663461) (lf 7379508360984463310872) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564831) (lf 900815588220796974) (lf 1564831) (lf 1564831)) (node (lf 6510321741) (lf 1153035862943596552) (lf 6510321741) (lf 6510321741))) (node (node (lf 95668115988614) (lf 3375457) (lf 1044953874094161990) (lf 95668115988614)) (node (lf 1062952877763674276) (lf 810733700068573212) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729796874311) (lf 8265096213702441074752) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 81373390077966) (lf 7852597349) (lf 7852597349))) (node (node (lf 84023517546404981246148614) (lf 878294296917508126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025317) (lf 7527091324072197799966) (lf 134702591025317) (lf 134702591025317)) (node (lf 61028331806791) (lf 882790748645785614) (lf 61028331806791) (lf 61028331806791)) (node (lf 1067481769849749676) (lf 8560181044298291658772) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 846763051944411276) (lf 13087801408) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288719513) (lf 7822338313941447966760) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232641372183) (lf 1062957274601717828) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249001711) (lf 17181491270) (lf 17249001711) (lf 17249001711))))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 17181802604) (lf 1597579)) (node (lf 1400995) (lf 14228414548) (lf 1400995) (lf 1400995)) (node (lf 1007679) (lf 810742496161595436) (lf 1007679) (lf 1007679)) (node (lf 9076798002144061571270) (lf 81372987424776) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 900812294652502148) (lf 3391803) (lf 17181638704) (lf 900812294652502148)) (node (lf 89462576903014139050622984) (lf 8265105198911463276568) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1614019) (lf 8265006135112823734324) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 107761535320076) (lf 1843423) (lf 1843423))) (node (node (lf 12013707411) (lf 3211631) (lf 1108019663248212084) (lf 12013707411)) (node (lf 105015105872015) (lf 112160655638556) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668906181) (lf 1008923970718318670) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 1153012773601722382) (lf 7449944167) (lf 7449944167))) (node (node (lf 7896026202252887867526) (lf 878297596123529256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 116558836432926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556937) (lf 13288562758) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248919785) (lf 129753378816036) (lf 17248919785) (lf 17248919785)))) (node (node (node (lf 11074084997) (lf 3522833) (lf 8560118002699601379364) (lf 11074084997)) (node (lf 99517413499013) (lf 85772107743256) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575917) (lf 109962706092076) (lf 4362575917) (lf 4362575917)) (node (lf 1008925627905638600) (lf 6125057697579801018376) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 42334217805837) (lf 3211591) (lf 1044953873154637880) (lf 42334217805837)) (node (lf 8560118005452542083208) (lf 6420223628153316507676) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 125907571875973) (lf 123157382692916) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345474265) (lf 1153012773467504652) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 117108257235091) (lf 702645109250031640) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362477613) (lf 7822176178857304195102) (lf 4362477613) (lf 4362477613)) (node (lf 5302214667) (lf 936833943771676680) (lf 5302214667) (lf 5302214667)) (node (lf 15503777959) (lf 1153030365788028942) (lf 15503777959) (lf 15503777959))) (node (node (lf 119309428007063) (lf 1008900885470511148) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653869361651925142) (lf 7379481348182792060968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 882795697320525860) (lf 1744981) (lf 1744981)) (node (lf 7852564533) (lf 15570108464) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 2617434119) (lf 3490079) (lf 1044953871946678310) (lf 2617434119)) (node (lf 96218610196615) (lf 6420241640352802766872) (lf 96218610196615) (lf 96218610196615)) (node (lf 4228309039) (lf 98967723868206) (lf 4228309039) (lf 4228309039)) (node (lf 1810643) (lf 1153022668803866632) (lf 1810643) (lf 1810643))) (node (node (lf 3154239495) (lf 3473749) (lf 9002947964452679057476) (lf 3154239495)) (node (lf 59926672416805) (lf 8264916049926136627228) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217821732469624815622) (lf 7527172407557188288576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 8707745985290935238668) (lf 1925351) (lf 1925351))) (node (node (lf 7822230220957885309074) (lf 783712101566103580) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 64325255864357) (lf 7895990176750040891422) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510062301381) (lf 1044920335097200652) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 14496727060) (lf 1941613) (lf 1941613))) (node (node (lf 1286299) (lf 819754099167117364) (lf 1286299) (lf 1286299)) (node (lf 4362543157) (lf 8264961092519480180776) (lf 4362543157) (lf 4362543157)) (node (lf 119311307415701) (lf 108862053597232) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 108864805060676) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2751668233) (lf 3359023) (lf 118760409694256) (lf 2751668233)) (node (lf 31339370061863) (lf 98966247473176) (lf 31339370061863) (lf 31339370061863)) (node (lf 1441187619047702584) (lf 112161863598126) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241755165) (lf 1153049057083326472) (lf 6241755165) (lf 6241755165))) (node (node (lf 5435940877) (lf 3490145) (lf 1153049061244076102) (lf 5435940877)) (node (lf 1062952877763625100) (lf 7527091322972686172188) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535120437257) (lf 123158187999296) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 90169483231246) (lf 7315693605) (lf 7315693605))) (node (node (lf 87421443301511) (lf 783713201077731358) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702859460757) (lf 100066161770526) (lf 134702859460757) (lf 134702859460757)) (node (lf 61029271330887) (lf 1044920335231418382) (lf 61029271330887) (lf 61029271330887)) (node (lf 1648378493627318350) (lf 10066722838) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 8117414155484147122316) (lf 109964249645128) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101716973658265) (lf 1008898681950814248) (lf 101716973658265) (lf 101716973658265)) (node (lf 12618104422856248672278) (lf 1062958374113345606) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140753999085790) (lf 130855843250256) (lf 140753999085790) (lf 140753999085790)))))) (node (node (node (node (node (lf 1106053) (lf 2105569) (lf 15839461484) (lf 1106053)) (node (lf 10551960982613777399822) (lf 112163272900684) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 833265998702641304) (lf 117659019165736) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441748119) (lf 1071986464089030764) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 110511187370119) (lf 3522863) (lf 118761215098928) (lf 110511187370119)) (node (lf 57727112241161) (lf 105563317338136) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197728441) (lf 8265096203806836424750) (lf 141300197728441) (lf 141300197728441)) (node (lf 14832803997) (lf 6789041407241773760524) (lf 14832803997) (lf 14832803997))) (node (node (lf 5435924489) (lf 3178857) (lf 140751985573968) (lf 5435924489)) (node (lf 25841409253391) (lf 7822284264148849655836) (lf 25841409253391) (lf 25841409253391)) (node (lf 119310502125765) (lf 13422411848) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443580645) (lf 108861181181966) (lf 16443580645) (lf 16443580645))) (node (node (lf 118209782161559) (lf 918841536971112478) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 7896071241543333707806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 100949364644900102929432590) (lf 747682760227078164) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958119) (lf 127553416003606) (lf 1958119) (lf 1958119)))) (node (node (node (lf 872488965) (lf 3178761) (lf 17181868148) (lf 872488965)) (node (lf 55528894341157) (lf 14362894422) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548459) (lf 7527091331768779194412) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 91268592222216) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 11476770955) (lf 3408193) (lf 972885284000137272) (lf 11476770955)) (node (lf 128104447402149) (lf 6420178592157042720796) (lf 128104447402149) (lf 128104447402149)) (node (lf 46734412161093) (lf 8265042163909842763828) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 129751768203276) (lf 1843297) (lf 1843297))) (node (node (lf 1220629) (lf 3482023) (lf 1153056760912593012) (lf 1220629)) (node (lf 1071952929991475342) (lf 116558702215196) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 128107132035209) (lf 123159664394326) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 118756785651726) (lf 7449927719) (lf 7449927719))) (node (node (lf 31337759301653) (lf 783720904101576748) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015777091751) (lf 6641602578033813061672) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 15838961772) (lf 1728595) (lf 1728595)) (node (lf 130857723298000) (lf 114360350015526) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 11074183301) (lf 3522841) (lf 140751985213476) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 7526983234382605828120) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559221) (lf 954857684640317484) (lf 12953559221) (lf 12953559221)) (node (lf 778333) (lf 747672308155727880) (lf 778333) (lf 778333))) (node (node (lf 112710479093893) (lf 3539273) (lf 1153049060304551992) (lf 112710479093893)) (node (lf 11745468587) (lf 7527028272577902870556) (lf 11745468587) (lf 11745468587)) (node (lf 7822338331541218279556) (lf 109963377180726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564942040) (lf 118756651433996) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 99516339658901) (lf 83568118751256) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282405043) (lf 7084324430306089467934) (lf 12282405043) (lf 12282405043)) (node (lf 1679437) (lf 698139315498287116) (lf 1679437) (lf 1679437)) (node (lf 15638257833) (lf 1071975468100337678) (lf 15638257833) (lf 15638257833))) (node (node (lf 828746454143238280) (lf 878301994572759086) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558581) (lf 95668786282536) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544200348022960848916) (lf 91269867372582) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 134706416615604) (lf 2097200) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 13355786375) (lf 3260709) (lf 1153052357631524902) (lf 13355786375)) (node (lf 127005875364007) (lf 7084333434206809341976) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575583) (lf 100067235512366) (lf 12953575583) (lf 12953575583)) (node (lf 1826971) (lf 1153029265873731592) (lf 1826971) (lf 1826971))) (node (node (lf 43433863667727) (lf 3473751) (lf 9003056050843736145988) (lf 43433863667727)) (node (lf 95119232770189) (lf 783712102304301084) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035937878814244998) (lf 7822338327135587500096) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925315) (lf 1153035863212032012) (lf 1925315) (lf 1925315))) (node (node (lf 30238650343447) (lf 918841536836894748) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973740197) (lf 7379508364282998194206) (lf 101716973740197) (lf 101716973740197)) (node (lf 130306960629901) (lf 140747891376140) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726093) (lf 118757188304916) (lf 15906726093) (lf 15906726093))) (node (node (lf 10478020865789331144716) (lf 13087703092) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362543145) (lf 105564391079976) (lf 4362543145) (lf 4362543145)) (node (lf 8117540287063797563540) (lf 130852286480432) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986815033) (lf 135253084520516) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 2097368) (lf 1597573)) (node (lf 999903581552459926) (lf 117653516173379) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499763) (lf 783720898397323308) (lf 499763) (lf 499763)) (node (lf 119311441649815) (lf 630578717843881992) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 110512261111941) (lf 3359031) (lf 1107999865461932080) (lf 110512261111941)) (node (lf 31338833158153) (lf 918817892102406168) (lf 31338833158153) (lf 31338833158153)) (node (lf 140750441922748) (lf 123156980039726) (lf 140750441922748) (lf 140750441922748)) (node (lf 6510338135) (lf 1152999579327774732) (lf 6510338135) (lf 6510338135))) (node (node (lf 1225023080049508360) (lf 3342697) (lf 1071984269159415912) (lf 1225023080049508360)) (node (lf 91277957943850287122169894) (lf 900805692616146972) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035271) (lf 954875276826361932) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 130851414065166) (lf 15906676933) (lf 15906676933))) (node (node (lf 100615985488007) (lf 1008895937332641822) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772796967) (lf 109961766567966) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436465229) (lf 1044920335634071572) (lf 5436465229) (lf 5436465229)) (node (lf 16040911023) (lf 1153022669743390742) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2483134469) (lf 3358987) (lf 972868789983297572) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 15033983072) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564827) (lf 7527136367765052981292) (lf 1564827) (lf 1564827)) (node (lf 123709622509769) (lf 108860778528776) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 13624500363) (lf 3522881) (lf 9002902921859335503928) (lf 13624500363)) (node (lf 101716168319113) (lf 7379409283991684235292) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681115941660810297348) (lf 954862082686828596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348688) (lf 17181016076) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622125) (lf 6420223629252828135454) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560226109437932765320) (lf 698134917183275016) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 7674674275065304383502) (lf 15638257863) (lf 15638257863))) (node (node (lf 1261038683667218440) (lf 864785697394393132) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 135802102669463) (lf 7527046293573482151976) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 16509788278) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 130853024677926) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1105927) (lf 3473693) (lf 1044926379994775590) (lf 1105927)) (node (lf 30239724216359) (lf 6641584554839210524696) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685058205) (lf 116559775957036) (lf 12685058205) (lf 12685058205)) (node (lf 761883) (lf 1153012773199069192) (lf 761883) (lf 761883))) (node (node (lf 918820095354028164) (lf 3408207) (lf 7674737355146901635140) (lf 918820095354028164)) (node (lf 15772016811) (lf 6641602571436743295004) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 954863182198456374) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 1098955282677366796) (lf 876647) (lf 876647))) (node (node (lf 117110136316053) (lf 10201096216) (lf 117110136316053) (lf 117110136316053)) (node (lf 16308953267) (lf 8264916051025648255006) (lf 16308953267) (lf 16308953267)) (node (lf 59928820162573) (lf 747682759690207244) (lf 59928820162573) (lf 59928820162573)) (node (lf 1049465172316979368) (lf 1153055654555844622) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 972878684850667656) (lf 95668451000366) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737953558569) (lf 810740297138339880) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311307530389) (lf 1044926383417786406) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 14497022008) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 936849882931986480) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 95667712540696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564855) (lf 7822284274044454305838) (lf 1564855) (lf 1564855)) (node (lf 999920077649821850) (lf 1153030365385375752) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 86871016292486) (lf 3440987) (lf 8560226107782356140102) (lf 86871016292486)) (node (lf 130304812884133) (lf 7084360458003596869660) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120453701) (lf 954868679756595264) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 140751985016844) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 47832446984211) (lf 10940022812) (lf 47832446984211) (lf 47832446984211)) (node (lf 103916265447573) (lf 8264952079822667284510) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854109071898132620) (lf 738675560569667598) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 7674728321559367811092) (lf 15906676909) (lf 15906676909))) (node (node (lf 85837127663780156267462668) (lf 12885426211) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717107974313) (lf 7896107275837910876200) (lf 101717107974313) (lf 101717107974313)) (node (lf 9003002018649834291348) (lf 936856485035114564) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206716105719864) (lf 127556637229126) (lf 206716105719864) (lf 206716105719864))))) (node (node (node (node (lf 1597575) (lf 3293443) (lf 17181769832) (lf 1597575)) (node (lf 319523) (lf 639043) (lf 319523) (lf 319523)) (node (lf 516147) (lf 6715425585324827770924) (lf 516147) (lf 516147)) (node (lf 135804116164759) (lf 639585917098639368) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 900812293645844612) (lf 3506487) (lf 130856380121136) (lf 900812293645844612)) (node (lf 57728186064937) (lf 10201186328) (lf 57728186064937) (lf 57728186064937)) (node (lf 581699) (lf 8264961099116549947444) (lf 581699) (lf 581699)) (node (lf 6376054815) (lf 91268860657676) (lf 6376054815) (lf 6376054815))) (node (node (lf 1543675923) (lf 3309933) (lf 140753327816812) (lf 1543675923)) (node (lf 96218744414351) (lf 7822338307344378200092) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311039013061) (lf 117661435084876) (lf 119311039013061) (lf 119311039013061)) (node (lf 15369543845) (lf 738668407435853838) (lf 15369543845) (lf 15369543845))) (node (node (lf 6715326495144419672198) (lf 774711505823563816) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633159703) (lf 963857187447881758) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436448841) (lf 13154607172) (lf 5436448841) (lf 5436448841)) (node (lf 17248936169) (lf 114360215797796) (lf 17248936169) (lf 17248936169)))) (node (node (node (lf 4630814725) (lf 3408145) (lf 118758262046756) (lf 4630814725)) (node (lf 99517145063557) (lf 7379400274593406222360) (lf 99517145063557) (lf 99517145063557)) (node (lf 855787295240175770) (lf 105564659515436) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123709622493337) (lf 134149546344456) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 3020136461) (lf 3293509) (lf 9002947957855609290808) (lf 3020136461)) (node (lf 828755251310133384) (lf 8264852999531353325596) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 112713432342661) (lf 116560312827956) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345490649) (lf 7305658327697637818380) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 83418980840614172431630340) (lf 3416479) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362477615) (lf 7379454321087469649950) (lf 4362477615) (lf 4362477615)) (node (lf 1663051) (lf 828747552714588168) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 972885281181564942) (lf 16040911015) (lf 16040911015))) (node (node (lf 119307280507029) (lf 918841537910636588) (lf 119307280507029) (lf 119307280507029)) (node (lf 135801968320663) (lf 6641611585233067819048) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 747687708499165220) (lf 14430134419) (lf 14430134419)) (node (lf 1108019665060905138) (lf 13288128560) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 4764803079) (lf 3408159) (lf 1153022670817132582) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 7895963151853741735960) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592311) (lf 7379508373079091216430) (lf 4362592311) (lf 4362592311)) (node (lf 1007699) (lf 972878683709046792) (lf 1007699) (lf 1007699))) (node (node (lf 918828892453707908) (lf 3375445) (lf 1153030369411907652) (lf 918828892453707908)) (node (lf 26941055131685) (lf 7527046286976412385308) (lf 26941055131685) (lf 26941055131685)) (node (lf 56630687948871) (lf 116560447045686) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990885) (lf 972878683977482252) (lf 1990885) (lf 1990885))) (node (node (lf 117110136283269) (lf 878294296783290396) (lf 117110136283269) (lf 117110136283269)) (node (lf 29140480991253) (lf 7527055295275178770462) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724082885) (lf 891797947766325260) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 9932505108) (lf 15906726059) (lf 15906726059))) (node (node (lf 253979) (lf 11678277678) (lf 253979) (lf 253979)) (node (lf 3825655833) (lf 7379517376979811090472) (lf 3825655833) (lf 3825655833)) (node (lf 134705007239381) (lf 101165472088112) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880279) (lf 134152767569976) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1122313) (lf 3457321) (lf 1071957873766367280) (lf 1122313)) (node (lf 31338833174565) (lf 7527082313574408159256) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581121) (lf 109962840309806) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 1044953869933412360) (lf 6510321693) (lf 6510321693))) (node (node (lf 783713206178758790) (lf 3408225) (lf 1062968272603676742) (lf 783713206178758790)) (node (lf 1062944631225090188) (lf 8264952078723155656732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535120453641) (lf 116561118134336) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 82472901722126) (lf 7047258181) (lf 7047258181))) (node (node (lf 87421443301523) (lf 774708756708950046) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702591025301) (lf 819741998834958366) (lf 134702591025301) (lf 134702591025301)) (node (lf 44535523106831) (lf 891797947900542990) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 8560226080294565445652) (lf 1957999) (lf 1957999))) (node (node (lf 990878240020267148) (lf 918844280247222339) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101717107875993) (lf 8265060171711282511912) (lf 101717107875993) (lf 101717107875993)) (node (lf 65426780905495) (lf 140750642962500) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001663) (lf 14497218640) (lf 17249001663) (lf 17249001663))))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 134156391448686) (lf 1335443)) (node (lf 1466531) (lf 14227767363) (lf 1466531) (lf 1466531)) (node (lf 417835) (lf 7822230229749414133804) (lf 417835) (lf 417835)) (node (lf 8191327264458147414166) (lf 1153002877594271752) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 1138699) (lf 3473723) (lf 1099005860212703280) (lf 1138699)) (node (lf 89464347826477860678582280) (lf 117657945423896) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1630403) (lf 105565196386356) (lf 1630403) (lf 1630403)) (node (lf 15101321375) (lf 108861046964236) (lf 15101321375) (lf 15101321375))) (node (node (lf 14161191059) (lf 3244399) (lf 140753864687732) (lf 14161191059)) (node (lf 131404458746023) (lf 954848888547295260) (lf 131404458746023) (lf 131404458746023)) (node (lf 119310502109321) (lf 14362001486) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274567) (lf 828740400520232974) (lf 7047274567) (lf 7047274567))) (node (node (lf 7896026205551489900678) (lf 900812289282998307) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104703966975552176150) (lf 8265105202209998159902) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027432137) (lf 13959913552) (lf 14027432137) (lf 14027432137)) (node (lf 15906709713) (lf 135250937036836) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 13221568645) (lf 3358995) (lf 9002839860469435924516) (lf 13221568645)) (node (lf 125906229502117) (lf 6420178589958019465240) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575901) (lf 918828887218683948) (lf 4362575901) (lf 4362575901)) (node (lf 1008925627905638552) (lf 6789140484234552836104) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 95118293049483) (lf 3227975) (lf 1098997068683182136) (lf 95118293049483)) (node (lf 1044936279962468488) (lf 6641584557038233780252) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 125908377247941) (lf 7379562420672666271798) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345474257) (lf 828739301008605196) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 99516339626131) (lf 783715955561054232) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362477609) (lf 8264898036627138740254) (lf 4362477609) (lf 4362477609)) (node (lf 15772262603) (lf 118757658787848) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 972891878251429902) (lf 1908841) (lf 1908841))) (node (node (lf 101715094446217) (lf 11544059948) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 7527055300772736909352) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135158341) (lf 891802896575283236) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852433461) (lf 15838576688) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4765048839) (lf 3522847) (lf 1062968270456193062) (lf 4765048839)) (node (lf 127005338443943) (lf 7527046284777389129752) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228309023) (lf 7084369475098456277038) (lf 4228309023) (lf 4228309023)) (node (lf 1810635) (lf 7305793433487435923464) (lf 1810635) (lf 1810635))) (node (node (lf 3154370575) (lf 3539285) (lf 1044953873959944260) (lf 3154370575)) (node (lf 59926672416781) (lf 94568469331996) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217821735768159698950) (lf 900825483825446976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990887) (lf 1153029266142167052) (lf 1990887) (lf 1990887))) (node (node (lf 7822230218758660702340) (lf 878297595318222876) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64324987297813) (lf 8264925058224903012382) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306155323589) (lf 1062934733606715404) (lf 130306155323589) (lf 130306155323589)) (node (lf 59930564993069) (lf 129752305074196) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1302683) (lf 98961281540148) (lf 1302683) (lf 1302683)) (node (lf 31339638497305) (lf 100066832859176) (lf 31339638497305) (lf 31339638497305)) (node (lf 134705007206597) (lf 114359611818032) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577650871) (lf 114362363281476) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4899151881) (lf 3408175) (lf 1098986069003108400) (lf 4899151881)) (node (lf 26940786663433) (lf 7084369463003828371480) (lf 26940786663433) (lf 26940786663433)) (node (lf 1441187619047702576) (lf 954858784151945262) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305045) (lf 1153055654153191432) (lf 15101305045) (lf 15101305045))) (node (node (lf 3288457225) (lf 3514795) (lf 1153055658313941062) (lf 3288457225)) (node (lf 1433647) (lf 8264961085922410414108) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 918844280381472840) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 91268994875406) (lf 7852564549) (lf 7852564549))) (node (node (lf 100615985504407) (lf 878297595452440606) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322458773) (lf 7379562407478526738462) (lf 134702322458773) (lf 134702322458773)) (node (lf 61028197523471) (lf 1062934733740933134) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648378493627318318) (lf 101165136543766) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1302559) (lf 13423108168) (lf 1302559) (lf 1302559)) (node (lf 106115288604825) (lf 11274928168) (lf 106115288604825) (lf 106115288604825)) (node (lf 12618104419007622332438) (lf 1071965573368102982) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140753999085758) (lf 134154378182736) (lf 140753999085758) (lf 140753999085758)))))) (node (node (node (node (node (lf 1138821) (lf 2105537) (lf 15973679214) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 13691543628) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864792845495894168) (lf 123156577386536) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 122610110881991) (lf 1108015261108060268) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 110512261111943) (lf 3326257) (lf 1044949469739221040) (lf 110512261111943)) (node (lf 31339370061861) (lf 900803493592891416) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115624304824) (lf 116559910174766) (lf 106115624304824) (lf 106115624304824)) (node (lf 14832738461) (lf 7305550241306580729868) (lf 14832738461) (lf 14832738461))) (node (node (lf 5436219405) (lf 3211625) (lf 9003056057440805912656) (lf 5436219405)) (node (lf 61026049810471) (lf 8265006121918684200988) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147973) (lf 116561655005256) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 114358739402766) (lf 15638241477) (lf 15638241477))) (node (node (lf 100615985488019) (lf 89620801503262) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857884217955877012) (lf 8265006123018195828766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 100949364644899552838074382) (lf 882790749048438804) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 135249997512726) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1409359877) (lf 3211529) (lf 17181884534) (lf 1409359877)) (node (lf 88255274414894044227608610) (lf 15033172003) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1548443) (lf 7822239236948668891180) (lf 1548443) (lf 1548443)) (node (lf 123709622509781) (lf 9127198728) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 13624254603) (lf 3440961) (lf 9002893914660080746552) (lf 13624254603)) (node (lf 101716168335497) (lf 6641539521041959993372) (lf 101716168335497) (lf 101716168335497)) (node (lf 42336097181701) (lf 109963242962996) (lf 42336097181701) (lf 42336097181701)) (node (lf 1585320401457348688) (lf 130851279847436) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 29139004465171) (lf 3252619) (lf 29139004465171) (lf 29139004465171)) (node (lf 1071961176664260750) (lf 117658213859356) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 128107668906121) (lf 85221681618958) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 1044913185855242254) (lf 6912794663) (lf 6912794663))) (node (node (lf 31337759301641) (lf 878297596391964716) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802505339063) (lf 6715389554328785485864) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839167571) (lf 15973179502) (lf 5839167571) (lf 5839167571)) (node (lf 140753462165712) (lf 14496874534) (lf 140753462165712) (lf 140753462165712)))) (node (node (node (lf 13221666949) (lf 3375389) (lf 1153049058962374692) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 711652309242986520) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559213) (lf 1008900880974069804) (lf 12953559213) (lf 12953559213)) (node (lf 761939) (lf 6789149491433807593480) (lf 761939) (lf 761939))) (node (node (lf 112711552835717) (lf 3391821) (lf 9003083065844430651448) (lf 112711552835717)) (node (lf 11611234443) (lf 8264898035527627112476) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 918834384776822838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564942032) (lf 1044912086343614476) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 117108525703317) (lf 107212584894488) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170899) (lf 7527046288075924013086) (lf 12148170899) (lf 12148170899)) (node (lf 42336231399437) (lf 698140415009931276) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241481) (lf 140751985033230) (lf 15638241481) (lf 15638241481))) (node (node (lf 972861642219094152) (lf 864786796906020910) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772813353) (lf 6715425583125804515368) (lf 31339772813353) (lf 31339772813353)) (node (lf 12544308438262509879316) (lf 882796796832153638) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 134706416484532) (lf 107764488110136) (lf 134706416484532) (lf 134706416484532)))) (node (node (node (lf 10134610055) (lf 3309861) (lf 1153055656166457382) (lf 10134610055)) (node (lf 6715398561535624495238) (lf 7379481339386699038744) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1581247) (lf 7379562416274619760686) (lf 1581247) (lf 1581247)) (node (lf 1728715) (lf 7674737322161552801800) (lf 1728715) (lf 1728715))) (node (node (lf 96217938911371) (lf 3539287) (lf 1153049061109858372) (lf 96217938911371)) (node (lf 130303739125925) (lf 8264925057125391384604) (lf 130303739125925) (lf 130303739125925)) (node (lf 8486466154191170060422) (lf 7896125303430559924288) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925283) (lf 1044953870201847820) (lf 1925283) (lf 1925283))) (node (node (lf 47830836387863) (lf 85767142006812) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973740181) (lf 7527082316872943042590) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898132676) (lf 698139315632504846) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726061) (lf 9002839851673342902292) (lf 15906726061) (lf 15906726061))) (node (node (lf 10478164980977407000588) (lf 12215148598) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362543129) (lf 7527172394363048755240) (lf 4362543129) (lf 4362543129)) (node (lf 9003002018649834406036) (lf 1044936279022436408) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852597305) (lf 17181474884) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 130857453863016) (lf 1138823)) (node (lf 999903581552459918) (lf 117660831105102) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 499755) (lf 7822203208151649861676) (lf 499755) (lf 499755)) (node (lf 135804250415255) (lf 972854494452875272) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 110512261243017) (lf 3408183) (lf 140751447654448) (lf 110512261243017)) (node (lf 57728185999397) (lf 7822338305145354944536) (lf 57728185999397) (lf 57728185999397)) (node (lf 140750441922744) (lf 7084369478396991160372) (lf 140750441922744) (lf 140750441922744)) (node (lf 6510338127) (lf 666609713886167052) (lf 6510338127) (lf 6510338127))) (node (node (lf 1225023082331226124) (lf 3178861) (lf 1099005866923688040) (lf 1225023082331226124)) (node (lf 91277957880799342247591950) (lf 7822320292945868685340) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912455614601) (lf 963882476215320652) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 134149948997646) (lf 15906676901) (lf 15906676901))) (node (node (lf 118208171532423) (lf 10940039198) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772698647) (lf 918821190637289502) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436465225) (lf 738675561106538518) (lf 5436465225) (lf 5436465225)) (node (lf 16040960233) (lf 91270471270436) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 4630618117) (lf 3457291) (lf 8560036937906308562980) (lf 4630618117)) (node (lf 99517413531813) (lf 6346382606463792283672) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466539) (lf 864785691690139692) (lf 1466539) (lf 1466539)) (node (lf 123709622509721) (lf 114358336749576) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 1153030368606601272) (lf 7453250302387237781643)) (node (lf 128105521160357) (lf 7526983236581629083676) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681115943859833552900) (lf 1008905279020580916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 193520556818512) (lf 972867688861040652) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 29139004465157) (lf 3539321) (lf 29139004465157) (lf 29139004465157)) (node (lf 3288719405) (lf 6641584558137745408030) (lf 3288719405) (lf 3288719405)) (node (lf 8560262138234951729288) (lf 698139315229851656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 972878684111699982) (lf 15638257831) (lf 15638257831))) (node (node (lf 1261038683667202056) (lf 900814488306286627) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 135801968418983) (lf 7822194198753371848744) (lf 135801968418983) (lf 135801968418983)) (node (lf 16309199059) (lf 2097179) (lf 16309199059) (lf 16309199059)) (node (lf 16443662547) (lf 135251071254566) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 1098969576328527910) (lf 1006706695)) (node (lf 56628540203047) (lf 6715371531134182948888) (lf 56628540203047) (lf 56628540203047)) (node (lf 12684992669) (lf 8265105209906579554348) (lf 12684992669) (lf 12684992669)) (node (lf 778323) (lf 118756382998536) (lf 778323) (lf 778323))) (node (node (lf 918828891447050372) (lf 3457359) (lf 972886384317087812) (lf 918828891447050372)) (node (lf 15771984011) (lf 6715389547731715719196) (lf 15771984011) (lf 15771984011)) (node (lf 47834058006599) (lf 1008906378532208694) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 140746883989516) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 99516339626117) (lf 13087473688) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308920467) (lf 94568603549726) (lf 16308920467) (lf 16308920467)) (node (lf 59928551661581) (lf 85221546786828) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 82473304375316) (lf 7449976939) (lf 7449976939))) (node (node (lf 972878684850651272) (lf 107214061289518) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953558553) (lf 8264952085320225423400) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470319301) (lf 1062940781927301158) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986896983) (lf 127555697705016) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 13355901063) (lf 3227943) (lf 118759604289584) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 6715425574329711493144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819226783) (lf 8265006131814288850990) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 972891877848776712) (lf 1810525) (lf 1810525))) (node (node (lf 95667109314694) (lf 3473755) (lf 9002947965552190685254) (lf 95667109314694)) (node (lf 130303739076749) (lf 7379508363183486566428) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259987013) (lf 1008911876090347584) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 1153049057351761932) (lf 1876069) (lf 1876069))) (node (node (lf 47830836371463) (lf 10469531676) (lf 47830836371463) (lf 47830836371463)) (node (lf 134702859493557) (lf 98966650126366) (lf 134702859493557) (lf 134702859493557)) (node (lf 8707854107422429315212) (lf 747682759824424974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 8560172037099036901396) (lf 15906480301) (lf 15906480301))) (node (node (lf 103914386137229) (lf 12886237248) (lf 103914386137229) (lf 103914386137229)) (node (lf 101717107974297) (lf 109962437656616) (lf 101717107974297) (lf 101717107974297)) (node (lf 1761367) (lf 118760410406980) (lf 1761367) (lf 1761367)) (node (lf 1007731) (lf 134153707094086) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1204363) (lf 3326211) (lf 134156257230956) (lf 1204363)) (node (lf 1351843) (lf 1597518) (lf 1351843) (lf 1351843)) (node (lf 516139) (lf 7084360466799689891884) (lf 516139) (lf 516139)) (node (lf 135804653068487) (lf 972855593964519432) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 7379454317793297612932) (lf 3522871) (lf 134154915053616) (lf 7379454317793297612932)) (node (lf 57727649128457) (lf 8265096191712208519192) (lf 57727649128457) (lf 57727649128457)) (node (lf 614467) (lf 100067638165556) (lf 614467) (lf 614467)) (node (lf 6375989279) (lf 9395634188) (lf 6375989279) (lf 6375989279))) (node (node (lf 82814444134824463330082835) (lf 3342701) (lf 1099009165458571374) (lf 82814444134824463330082835)) (node (lf 131403384971431) (lf 7896125283639350624284) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035269) (lf 123158993305676) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003074085041038983332) (lf 747675606690611214) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7895918115861830975622) (lf 774711499381112872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93694038668630720082395158) (lf 1008893184392675358) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510223437) (lf 13154345028) (lf 6510223437) (lf 6510223437)) (node (lf 16040927441) (lf 14496858148) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 9463472261) (lf 3457297) (lf 1044925280483147812) (lf 9463472261)) (node (lf 125906229469349) (lf 7526974227183351070744) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548349) (lf 7527172396562072010796) (lf 1548349) (lf 1548349)) (node (lf 119311307448473) (lf 135249057988616) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 5167620109) (lf 3342661) (lf 9076734934150581715000) (lf 5167620109)) (node (lf 1044936279962468516) (lf 86871887822876) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 125908377215173) (lf 8265105214304626065460) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345490641) (lf 972868788372684812) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 86321931657363) (lf 3383707) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416605737) (lf 7527028273677414498334) (lf 35737416605737) (lf 35737416605737)) (node (lf 5302231115) (lf 882790748243132424) (lf 5302231115) (lf 5302231115)) (node (lf 16577781959) (lf 1153029266276384782) (lf 16577781959) (lf 16577781959))) (node (node (lf 101715094462601) (lf 94568939372588) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 6715398561528040243240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309182611) (lf 90170355744804) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 13959299120) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 972885282792177702) (lf 2617368583)) (node (lf 88859811120685952352403462) (lf 8264898033328603856920) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 7527082325669036064814) (lf 4362592303) (lf 4362592303)) (node (lf 104576584825608356753915930) (lf 8560117987306438590472) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1171471) (lf 3391829) (lf 972891881875308612) (lf 1171471)) (node (lf 33538393350181) (lf 774704903049543708) (lf 33538393350181) (lf 33538393350181)) (node (lf 47834057990151) (lf 117659958689846) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876163) (lf 9002839847275296391180) (lf 1876163) (lf 1876163))) (node (node (lf 6641530511650192507012) (lf 774708756574732316) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64324987412517) (lf 783713201815928862) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724082829) (lf 936833944040112140) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 101165002326036) (lf 16040943819) (lf 16040943819))) (node (node (lf 221203) (lf 11677491246) (lf 221203) (lf 221203)) (node (lf 35737953542185) (lf 7527091329569755938856) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510599237781) (lf 101163324604464) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880247) (lf 135252279214136) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1677795335) (lf 3391789) (lf 1098979471933243440) (lf 1677795335)) (node (lf 22542605918217) (lf 810731501045317656) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806208975238779568176) (lf 918829986730311726) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6241820749) (lf 1098997065461956616) (lf 6241820749) (lf 6241820749))) (node (node (lf 1006739465) (lf 3440993) (lf 140751985492038) (lf 1006739465)) (node (lf 1062952877763674252) (lf 98966515908636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 57729259986953) (lf 8265105220901695832128) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 972859992413749262) (lf 7047258149) (lf 7047258149))) (node (node (lf 100615582834835) (lf 878296495940796446) (lf 100615582834835) (lf 100615582834835)) (node (lf 103915996881045) (lf 7822239229252087496734) (lf 103915996881045) (lf 103915996881045)) (node (lf 61028331806735) (lf 936833944174329870) (lf 61028331806735) (lf 61028331806735)) (node (lf 61030076637231) (lf 90170020102166) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 990895282651873428) (lf 918844288233209928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288703145) (lf 112161460944936) (lf 106115288703145) (lf 106115288703145)) (node (lf 12618104422856248672326) (lf 936857584546742342) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248936159) (lf 127557308317776) (lf 17248936159) (lf 17248936159))))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 135255903092846) (lf 1597587)) (node (lf 1351717) (lf 14228676692) (lf 1351717) (lf 1351717)) (node (lf 94905178124558540946620442) (lf 8264952087519248678956) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798002144061571222) (lf 82472499068936) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1006739467) (lf 3506491) (lf 140753058463792) (lf 1006739467)) (node (lf 89464347826477860678565896) (lf 123155503644696) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1663171) (lf 7527172400960118521908) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 114358605185036) (lf 1827031) (lf 1827031))) (node (node (lf 12013723795) (lf 3285391) (lf 140753998905462) (lf 12013723795)) (node (lf 131403384938639) (lf 1008892084881047580) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595131529) (lf 15033172046) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 882783596853985294) (lf 7047274535) (lf 7047274535))) (node (node (lf 7896026205551422750854) (lf 107213658636328) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407757334) (lf 117658348077086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206733) (lf 1769627) (lf 15101206733) (lf 15101206733)) (node (lf 17248919761) (lf 17181212708) (lf 17248919761) (lf 17248919761)))) (node (node (node (lf 10000375941) (lf 3277077) (lf 972885282657959972) (lf 10000375941)) (node (lf 125906229436549) (lf 6641539518842936737816) (lf 125906229436549) (lf 125906229436549)) (node (lf 4094074925) (lf 7822338316140471222316) (lf 4094074925) (lf 4094074925)) (node (lf 977398781112287384) (lf 972867688592605192) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 112710479093899) (lf 3293511) (lf 1108004267937939512) (lf 112710479093899)) (node (lf 1044936279962452104) (lf 6715371533333206204444) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 117111747289221) (lf 7527136373262611120182) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345441489) (lf 882782497342357516) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 117108525670547) (lf 878297595049787416) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215908654132681343016) (lf 92369580261406) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 13758980235) (lf 1044920334828765192) (lf 13758980235) (lf 13758980235)) (node (lf 7047028777) (lf 1153035863346249742) (lf 7047028777) (lf 7047028777))) (node (node (lf 119307280490633) (lf 11543273516) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651826838) (lf 783718699374067752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 46734814781461) (lf 118758262923300) (lf 46734814781461) (lf 46734814781461)) (node (lf 134706483601589) (lf 15972810800) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 1071975469710950438) (lf 9597689991)) (node (lf 100616656707719) (lf 774702704026288152) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228243487) (lf 7527091332868290822190) (lf 4228243487) (lf 4228243487)) (node (lf 1810587) (lf 7674728314962298044424) (lf 1810587) (lf 1810587))) (node (node (lf 5301854223) (lf 3359063) (lf 1062968272469459012) (lf 5301854223)) (node (lf 59926403915789) (lf 6715398554930970476572) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 8265042170506912530496) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 972886380558991372) (lf 1892547) (lf 1892547))) (node (node (lf 7822230220957683957892) (lf 810737553593761820) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93089501971846011145191444) (lf 95668115193886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724033677) (lf 1071941932861472780) (lf 114912724033677) (lf 114912724033677)) (node (lf 59930162339885) (lf 134150351650836) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1269907) (lf 954862087988478004) (lf 1269907) (lf 1269907)) (node (lf 3825639465) (lf 7379562412976084877352) (lf 3825639465) (lf 3825639465)) (node (lf 121510330671253) (lf 14496784432) (lf 121510330671253) (lf 121510330671253)) (node (lf 1112522164304265398) (lf 14497120324) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4899282953) (lf 3440943) (lf 140750642249776) (lf 4899282953)) (node (lf 57727649128487) (lf 8264961083723387158552) (lf 57727649128487) (lf 57727649128487)) (node (lf 1441187619047669808) (lf 963865983540903982) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305037) (lf 78074720927756) (lf 15101305037) (lf 15101305037))) (node (node (lf 5435940873) (lf 3539297) (lf 1044953874765250640) (lf 5435940873)) (node (lf 26941189316623) (lf 100066027552796) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874249) (lf 112163608428616) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 9529851918) (lf 7852564517) (lf 7852564517))) (node (node (lf 118208171548823) (lf 819744752982736926) (lf 118208171548823) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 7527136360068471586846) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 100949364644900102929465414) (lf 1071941932995690510) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503516619794991923246) (lf 107762206408726) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10551816850382935736334) (lf 13422362691) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 7084382990303170461848) (lf 8265096200508301541416) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 12618104422856248573974) (lf 1071971070926241872) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140753998954686) (lf 135253889826896) (lf 140753998954686) (lf 140753998954686)))))))
set_option maxRecDepth 524288 in
private def p36149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a46159852701310e2603584e4870b0e242118384a34701c48d1528f82fe1a8430f528d828e1a142f3528b8c161382944cc9d250f10e421d8c20833b11b43ff4199833a00440cc4f99a50e4a247cc828d1f9d4a2614882991f254a1e7198e29051e388a942d0251f3e0d747b152839c3638d41ae8e22a503085c0208240a4ff11643489210a4fb0fa41f28a70a4f704640ab47cb8cfa18cc36147c78f961b543e35279802e02fc8ac4879924a21e293bc7bd19e949d61618310a4e71c5412452718ba219b2937c0a3019549b63d687c4874f1eb438887c4841f109c210869d041d0e8e1d383a3086909be235846f04dd49ae23483b6a4d320143644229842600b416f8228a4cf1d443b95265814603ba931c0a301d5498605180cea4bf201c246517183ba45c43365257827e495a92ec73904dd496e23191baa4b303bc16380a305f11b2e223846709191b2636586590d9122464968890a4af1a1424041f983b607e292ac0a30199494e0f081db01991ed62d787b4a4a3028c076508da11a421a837d06f2121493e10d82c70041493689f83fd02ad446e39384d9892a136285fd11b0fce42fa925c49500ba136a924c3450869491e3f190baa48b086439a86eca487048430285b8a4830a9c39a806304d52186430923f9266209a91ec5c90cd948ee3a08253247321ac48252378022005c07648d9925a2362846d08b0fc2423291ac49b0a3a00f426452338dda1ec4336422d8426466c116492b88ae11e240dc81b125512ae24984aa917324c445c5231a46248cc7d482731f3148ce145827f1f1d48c67c88fbb04f23e82917c213045148b60308092a457124c37a84f9095548a63d7866ca44f0d6437b803104554896912810701f23c1a912ce7f02023a7a911c11902b1488629b86730aa1487e0bf86a104210356351847310010346068800701a9454e2359152a4234844355521d8d0612c42b4521b8d3e1f743ff52198ffa0eac194521783aa11740b28202a42b075422f80e50409484e356921188fa483e47d88fd115508360ee820ca41b1a6c404920b88ce2002248c5fb02c3467c42b415b82b600240b0448f842e00ec3898373055a091a04dc4910842123a04cc09b000a0262409c0470989007e2da801f0022187c30e873709c920460018813102142663ab854289d301bc2744843925a210a274c49d0c321cdc274506fa0de1f9484c520988e2200a903c7070985481610c83a9055209b2026c055020601347da51f78dee08a2026c103020a3edc0818053009a47da434c49d10d147de7d0873b23ed177623687fc8b9f173c2ee866ca40702a418a80ea8ba717242e9866ca4030d3421a51ff8d0615b28fec3450771440e023815ca16342c487f87e5220547ee08c819aa3f3140c8f051f7a3c2142c7dc51f58936085c0248020a3e716b433651f18a0e478a8f7c905123324c448c4d7f9afe19b28f6d1e9120d47ae38a8049098d22d647888b4a3d324cc43051e78f5a1f7a8f2c50d23c71cb48f048698c1a142c2734819903221a2057c1e1015d138e24e84e2a3c3127427251df8e66477639d8322a3a712748e951c1a32635c2410c85d0d5a208447f4853a382214a8edc58123b3207442c51d784de1cd48eac7391005474e39d84e4a3a31ce413651cf843209ba8e6c1190329472e2cd86c2a26f1a0489b51c9889e07da8e3c68f0cea47162c091c38d5a232e46591c1926e23ca8dfc151027e00820a5c13b029600828dec4350f661f7a8ddc2c5064d07de34281f6a3731a0c2f251b7893a13a28dac49d0e7613a28d9c2190e7609ba8d8c67f0b3615a28d7c80719f546b62d685eaa33b076c8ce51ab900a345a48fc937119520fe48f883e9227249c48951a98f5a1f0a8d3c76f18a5469649988b2a3471cec13651a191e6237e49b88de919f212447a481d903a233a43bc93510ed467e40d88e2a33b11240fc519b916a23c44335199888e461a89cc6872271465e445892d109546564598933120d464e0ee81e101d946461628322a31f111c243518d87f244f28c5c0c503f1462610d821d0869461e16282f6a30b109419151838fc2400a8c0c05f012a001c076517f88aa455a8bec81d106e043a8bdc8a5109324d442448399156043c40fc81f107145e63ba8802a2ef100c7d95175845e112c178517381d2083a8b8c1210419222649a8888a2df127c250866ca2db155c336516b8b4e171a8b4c5a70bf5459e063823b05f145961b29160a2c70d148b0c2c5089610d28afc5a50cd94576226915b828a1202411c82311be17ea8acc1f903ea11340ae515786860e6a8aac14d039d454e0ee817d0419454638884c89203217c435c93110d503ce06e8efe81e303c400780f2915b2084456488590422212407c80f12021b3a440c925110121ee49b887aa29f0464010514d83ba083a8a5c5ad0bcd452611a82baa28f017c07651459146450e49b885290b723f442d51418c92160a89fc3f7227b1114243513b88960bca89cc1db019244de22781f8909f115c21e81d3065a11f405a88ab03d6207c427513583a602d40f59133821e44c64248935106907de0ed814703ed44be37186db03ba08340bf817d0fbd12060ed81f688ff1204205847ea25b074c33a843d03d144ae0ea869108b2080a358c08f039d1abe35886450d5d44a61e7845508fd449e3ac84330cd9) (ReplayFast.packedGroup 6 0x4ce60b484daa66f0bfc129533588420f02999c03d26631c1c263532f8e561d32996c44909014cae2328208a6530e3c88d5327868e048a819c2ab00c60252814d029207640ac13f9032a64b1a1c0fa53238bca4c863338568a63f1a8c105531d83ea1a1c26251518d3a082a2f0c5e122a14c6e03284e2a6331f7c2358208a5b714fc05752b5920e4bda949d19525ed48e691c92f6a4e34bdc37a8033120e469425652478e3a136291dc05705fe1c7c129511ba236488630492bca433152c91548c19182446a8fbc70d098d475e98d872705fe23028d7c69d2299462e404809aa06f1a040fa48c1918221cc1295029a05240dc13d902ea0530a0c14a9028a2ff1cd413551738e76139a8acd16f24e144d62369218926f076c8ac4935888644d2498c71f247524b610c91d6924b126c98c490380a64ad247ec49b252523ee02e92da91e31f8492348ef842647da475c58b244123a640291ae83d3074c0f441ff83aa07fa102c1d504092346343918a844f084c113422b842608aa0f5c1d303d507b60e981ec83cb074c0f241e783a6079a254c493095112be24984ae91930f148bf420783aa081a101c1d5040508060ea820084af085412b44db892a136a129c21504a5094610a8250915f11bc8b944dd892a1372417c8af105d225e457889690bb22bc42e4851915e2142422c8af108920ee457883a918f23f447d48a191fa234240bc8a1102d221e4508886902b23c440a48bf91e222fa406c9251019230e49288c8913f24944614875924a21d241bc925106d222e496888a907b24d441e482d926a20b244ec935118d226e49b889a822f24dc08b40a1926e0282446c9371119000e49880028d9f240c367465791de195a44dc8e90cad20f64758656883f227c20f4831913a107a416c89b083d045e41e8116814320b4050482f90620282406c82f0141000e4068002902b20540014817902e000a98dc72700ba15d426c52d583b64b5296ec05925b94a460e19290a57b017495e43bf893a0efa1c4c49d071109be10c826ea4e7085c939524184324902114c6fb0451490e2509242a237017488d521f83ba487a84cc49f2131485634b9214a44f0a3c91348138936204a8c7c463231d481e24d920690d301bc434520380d2480a89bc1db226d048e0ef812285a3086c168426b843209aa134c21904d1150e24f854283e7076c0f941f583b607d20fdc1db03f5092610b8248848f085c1234243842e090a122c2170489099e10c8266898b126c26244cb8936132a273c49d09cd0d4610e83508b7312842dc4241842e0902105c1dd041508460ee82108413077410444c78936131a261c49b0985474603691d0a5df1cdc977520580da481290dc46d243546ce03891b2a3d7126c8f553198abe131a98bc42f08560ee298ac405088a101a17dc17500410bd617a842505f54c4e28491e0a62301948db530f82ae005c065523b84fe48ea986c06525931ccc8f051d380ca474a8b1c70d25910c76234916284db0a9c031821924821cd418b831d04d94c2e1a9815ca613018c15392c090e7228443952cf85064b3a983c65b0c3509b613683a1874210d291dc215060248ea982d2390e81238e32b88e30bf54c0e00380eea3a308641da91d0a6034aa43a052798d0e49e2960c21925814a2e39b928aa5ff170c97ec8f511af24d446b52fba2f611da97cc7390756479a938d2290cda04842dc51b580e246d22efc5df24e112b624984ac84ab085412a52cf842a1c7c96752f78dea1d0292ec06d04320ed492e52a78e1646a2476c215254d238e471892d11d94bd603591b6a5e71bd4978c71b0e814b0639c92c0a5cf12c431e48b39166020230bc1bd25cd0ece30b83b28b9b173433652ef893a01bc30c84e6a5db1a0c2f349338e5a139624e806509c9249e3a7877e922324cc488491d924e2472975c2dd0df2153c96652e9837e4b9e01c8096a5cb1dfc43988a112454ade38392b6a5c72014970c69b0d8d4ade2ed92b6913324dc44c841ea4bf119c92f52b5842a09f495a52df90e62284491877ca5bb1c8c2be84d8a5b70e3c95e52d9837e00e404952d788ce44fa8d1c49d0e5a144c27245ed8432468a2f4c5e90cb617b2264c49b09914b5634281f4a5a7201c04d52d1884a0c82962c72f0556147c962484192622102967c38f04a94b2624d804325910db61b6836708694b363a7876282e704540b952cb85fa03ba304c609117d4b262b184c68767184433643af875e0ecc21a52c7843209b2962c7070e9907be05281ef08694b0e2388434a5830eac13652bf892600ac25651fb836647ea95bc49b256d48fe4248854916748fc45952b7808e4ada95ec2150e4e0952902c72f24094aee3ca92b988e61a8c3ff52b78a36132295ac2ff04a54ace17e80f4a56324143a052af88e64ab6351820c921b001400a87110bb21322415c82b114224343a052aba34a22ea304c8f110e1181630486050cd94aa645c8904a54f0c0412946238dc61f0a310c6210cc2188a952c07123a54a8e31592a18b5a187a949c7ad0e221bb291ac7110bb248d28a8c49b22a10e561ca9292905323c4414529f8372018404b43bf8e6e019427343bd877a10a41df529d806e498294dc7050e99489e1099226a5331f0c1a487c6a52708549495297801200140ca5295800a065a949c71f00b60952270c49d09c1)) (q (ReplayFast.packedGroup 6 0x82aa6bc58111cb207447254d58d4205fc10654d38f2a0c8aa68c67521b2233c35554cf8b221a3ca66c67521b2233c35654cb81be164410294c990a61abaa63c6af021e20ee41d88fea98b03140fd54c38cce198c30f54c1840a52fe42986aaa1db18aca5350d9888602d40f54e71a1b239c427890eca97b096419247538ea6150aa5dd3cd0cd952e60a28384a96f01ac31243298e260922192c32908560c92a5ac14725a952162269484a967169c44d54b184b20ef2a57c80529471e24a5154ad900a1b12a55c68125c552a601086e70a85522e3ee948aa94f051c2f2531784b24c5c19154a5830607328e9c3bd23a61882a19c3db28651fa639e87e8a94711c440054a18f121f34904549f8d024572a4ec125206d081e1a180df040d524623388092921526e2318322a9330fcc96954978e7209a2a4ac137024716d4091549387fa4b4aa28c6810892120423388090d3651442455491888a0fe4245548f80d2099aa46d2ef22e60ee2a45c1850775522634d86c4a90f1a7c9055485828a07caa41c70f0489221618888850b055206231918ca8ff0474a3ec7b10b714b8640492e0a8f351e4188547b8e1e090aa3cc85b110551de224925ea8eb167c33f92e2a80719f4a014361883a0d82a39c12503e551c63e687eca8df0964191546d90f60c42a35c41506c5154e29b8552a8d31f4c1cd546784c649aaa32c7d70fb6518e3b687670dd951861eb892aa8bf1cf43d1545d87e2121aa2dc467090d5166117837ea8af1c34264545584be0edaa29c681226e120401f80bd026e0082a28c1c10d89513e1258398840f117434a81710fa6081c1cd944d9122215aa25c711098d512639a8268a88f1a6ca0454458f1211c41918069064d510e238832091bb16c4091485190a22372a20c8ad125d50fe178870f048d50f6403943b888e1232a1cc145070550de1178380a86b16b430e54338f7a1faaa18c24d073150be34c862f0d8950b629b8582a85701a401054299102224aa13c44724bd4ffe15693fea3b347642c154258d3a454aa11c73709c150862239418a83f04a40f4541d870e506e21782f2a833119c404848ca82f054c240541588ce122aa09c463091950462e5866c8bff133c2ff540f8d024cb2a06c1690735502e1a18898a8071a64a015401a8021542a04c67d0d89501e1fe809aa80b50040f654038c4e1b12442c88511a55006461884ca7ff00ec04b53fd8e6e13929fdc71304854fe62a1866ca7ef11841f5913c8483011412053f584b20c829f9c709048520c6340919c904b090c12086d1000a09aa406c68103f10e4e03784e2872320dc42c402d8e0200b216bc03b04890b56143802c82db084c24a8827104a47a443588b9245e4af426c84db05ae0b541c9839102da20c4408853b1019453e033914ea7e31c9c12953ef82360d429afc06926bd4fb60268080a7d70c444408830a7d31bdc3a053e78d361ffa9f2c06b25911bf62e086fca7c71c5428a8924a2ff01a48bf53e180820912303c7150c0d4ede02293b6a6171c0498553df8d4245329eec71500924dfa9edc26b063a4b1a9ecc06d07524b1a9ebc0450e260df412353d5808613129e9c6f700594f4638a804909954f3e230918ca79b029c84c53cb914a11ea9e4c02b01014f1e38e8740a78b1bdc38d936f00594bc637b92f0a787183428291728c0f012426446018c0e18043364135826a08aa9e0c50312494ee637a93b8a77f176c40953438e3615cc9a153bd8e0e145c49253bb80924e022f0c0470bc124960218924a77312b425586770b4e195e2a988c30cad4e06152938091db1c9447653b7855e1c249dac371048d4ece03791e2a7631c04255450d8e5a14329d7c53d0eb120fe1a283ba826b20fc09a53ad8e0e146c3a653ab8e5e1c243a6450d8a1a0e229d4c73b04d50bae1b582eaa74f018c04b53a589e61d02916c1b924594db69b684aaa747017c0519362805b00b416c922ea74300cc1ac822aa53f149c01d82b1253d4e7e02d838f04a94e76306931aa7371c4c1235399868a11a41dd53978cb2187a9cac6d123c14e4e3688244a723112c8c3538f82f2048a9c6c2b10076018c9c0538b8e1209129c4c73b26254e1e45b881904554db68d2936c85d70bac12053858e3e4d9a9c1d36f11dd4e06397870926ff4b1c1358247063a09129bec715048d4dee21582f6a6f300f428c8094a6ef1c54122537580c206dc0485373807609029b8c6f726df47a49b6c9070e81219603291a2907f20fc432536b828a4da6226868709014d9e01a86f70e82241c8d291e9095648bc2a282d325394c2e01a84ad045616ec98552398e3e48e29b2c71f050a094a2b8c88f073515ae2b5865d0ae14cf64359363257a005c99e48c18e4e0174180857311814d8e393805d10d64b2c12953618ede1e929afc31f26bb1cd48e7517f863e45fa949d293243116de2db87b30245175e38e8907120a469445c922b0b1a13622e6c5d70b991d56174875501494d6e2308488a6b31aac41e88f4a6af0d141bf5355859a1bb2955d2ab25b9029605282d0a6a709ec47d535188ca12329a7c54924554d362368434a697212489652cf80b64b3a9a4c44f03f54d1e39991b6a68b19f42f251d780ae475a91cd23924754d0e98084d8a68311cc99fc6a322994cf61c5819aa67705040915219805e486237ec6fd0959) (q (ReplayFast.packedGroup 6 0x3ac6b94959807a07840ee8dbb0a9e302c18180eb1ad9255e01e827112ae36ec2a78c0b060225646da495784e200f4145827312ba153c6f889571b8d25761998c0a8a8f151c6d349578e5e09aa2a3c65f0cd607840ef91f50ade141c01d842708660bdc2a3950903c2077416e89570a9e302c4ac80f512e92566332842d23aa09aa2a3c045007607840ef91f5004608d4a84854712af040c69b454785ba076c2a786f925d6302c56a8c19122a0c0445a84ab095e04c46c28d2f054a13f46c6451781fa350a283c42708660bdc33581df085a197c0f085070a2e085c10f91f512ae2594010856f093a151c4ac82dd2a22357c6a98d551a9a543c19183011ab60ac43a58d2d09e227224acc65f0cd615bc21981db085a357470289590646373c18089cb017625724acc2a31a81151e6d2842708660bdc32f866b03c2077c28b91f50ade085c0108965043e141c2169511064625da28bc507084e10cc17b81df085a078428b8547132a26cc4db83230432008424d89591a5626e496e8d5b0f4235924dcc49b0a9e36524acc99503b6256405b8d5c936f26540f081dd2a1a25dc702830301d635f24bbd50d03c2077407a81df03c225d410c8021093625da4dac30301ea350a4cac9952a1635722a3c5170a0e109c21982f70cd6077c216865f03c215bc24d802104320c8c2a389752a1a26544dc8d5c932b0b6416e8dc292eb25d418182ff1ba125d633586650cbe19a46b783011afd151e0f081dd01e9145e283842708660bdc33581df085a197c0f081dd1bc6353c6f28db70a2e0b7c2b7849b004208641918dc52a1a0c2407a8d708a0f109c21982f70cd6077c32f81e103ba151c6f18d4f12ca36dc16f85170ada15bc24d802104321b844ba8dc5132a09c428382291bb6217c393805d10d6094c17e80f5136e03946b84995843237144ca82790f2e378228bcdb705be077c0f089b30a9a153c6ee8dd90936008410c86d91b8a131c28c85171a660ae413b899492cb353c6f1842708660bdc33581df03b6197c0f0821723ea00842b78dd90a9e26d405a8964937335346a18d4b05fe0b6ca86495783be07844dc45478a8e109c21982f71bd2077c0f0895705b60b746a5821700420b748c98d4d086610b41908d4305fe27624dcc245042e1b5c0104957884e10cc17b8de90a8e255c32f866b0ade464c4dc4df38f2e0ae26c0c45908f526ce0ef81e1136626d40104d2b9a5615342a48d529a57355c2a78dec937310cc0ef842d03c20774190950d12ee00844db89751a5626ca4bbc1dd137226d44bb8d2b81ca35cc2a78d4292af109c21982f71bd219ac0ef81db0cbe078424d91f5004226dc4ab8d2b1b0215b44d9858d016e355a6c0c5170a320ae44ca8d81051609fc6da4d819b8209cc6e64d2b884e10cc17b81e103be126c01086d90cd6197c263856d03c2077c24d802103ba25d44db842d232653d4a86879901ca36022a3c42708660bdc6f4866b03be197c0f08d5d1b9e151c01082170db21b846e182d904e626546fa8df30a0e37ec70184c70ada34ac43691e927a65452701c2171aba109c21982f70cd6197c70189b30ada145c28c82b89c07076c05b89568a0f47842848507057137d6213843305ee085c6e18d5d05b2076c4ab866b0cbe128c2b780b7136534ae0f081dd0e4e01746954547884e10cc17b8de91b9e35743ba81e103ba126c24e8df31bf600bc393805d0a8e370c16c870104e648bc6fa885e8a8f1b5c12285471c060ac46a0c1031a8137d64358d2ba66e37d22a3c2711b9e12746fd805d0e4e126c6f9802f1a5610cc0e881db085a13bc37a8e07116a22fc25684ab2432136426d86770a8e169c349883d119a160c06b82ff0642257405d89a69c0f017439381e103ba21c491d8df584a64acc6be4de98cd6077c32f81e10432008424d86d70ade37d46ae95131b86091415082a51bd2380c3f28e090fe6381aa89c1db05b2544aa8ac7971c0537d632f866b093615bc24e951105b61bec4da8df51aa6355401a95151ab61c74277951785164e0aa8ac65f0cd6126c2b782db136a37d46a985490f2e355a6fac49b0a9e15346f6849b0f3237d2a88c6d7093a126c0ed951105ba544e4da80b712b154460ef81db1aa635546a586f9048a09c415082a3054a35446968d5b005613f402a871d0e82241c48591a5105212b404085bb034206a40ac8d44a5bb109c21982f71aba353c0ef81e11abe543c10c92dd004209c414586d7048a352aa87cd5f1aba1bc4213843305ee353c0ef842d03c2353419183012a1a0b6c6a5821723ea00846a9849d1aaa01742778930aa1b077c0f089a7134a008296ec71b0de2077c0f082190042126c24e8d531aaa13bc3a0890511724b72a85c2db1a95542601d8d2d03c2077407e80ed1a854b7624e8d5509de4b748c98d42aa0f059c10053dd8e7601c49ee550584b609748db5503817607aaa80c25907ea0af2a7fc14d07f6072aa7ec7650ed61bb2a7dc455072e11eca7cc891114d53de3ab866ca9eb086c10c8320a9e71a14055866ca9e319d4a0f54ef8b3a12d429954ed8312063c01054eb8c4218942d68642a9d316b431485e486530df419454e785960c9aa72c49b093e159aa71c6730aa5538619c807b0225537e23586a103220832a6ec5330a561cb48db54db8cea4362a6cc46b02fa0822105c6a102fe) (ReplayFast.packedGroup 6 0x21a46bb46658cd6199432f86691a5d151e2a38921825a08aa2ebc5d7000a042407f91c08baf175c6a089211b4a076c0f08109019626548cd8d289243494c6a045d783a212746a080751b4a076c0f08023005600a40138d530996158c8b180d30a0a0bbc6df44cb9b76361c3878d6305de09241b882bc83a3350403a8da51a4e07442eb8023005600a401389210b12132c2b18d948997076c0f080d305de36ec6c1870d22c6132c2ed8530924336940ed81e11b72034c1778f951b7625dc6df45d79a8a36940ed81e1124204240668d610196356c16982ef116e175c7ca4d5b8a8a363c6dc49219b4a3514002803f1ace356c2a28921234a363c0848db89acf010401f80051a8a0b4c49091e911de3642490c92103be077441388bb010203f40d08d990e3a136c2f79193032e359c0d18d68924307840ee805500a6013c6e489211ae9356e0ed80d083a307446ed4d298a8a15842b18ddd245637624cacd451b4a0b4c17788ef1b6d074602a8da503b607846da8d451b4a076c0f081d1019a358406585450ac6377416982ef1bb248ac6db88b70baf206447741d18e3a34a40588d4503a2076c0218041132a37646db85d701a20b4c477885f10ce22e445a84d909b612ac29b86930b1a4ee22ebc0431bb21c746a28da50ac237742eb92f69a4f35046d28d271bb6379402a8d7f0046356a6bfc1db03c220ac0664d5b8e3a34a40588d451b4a07440ed8043008226546ec8db7268637742b080d105a623bc42f8867117222d426c84db0af615e49dc4d279b4a19ac332865f0cd203f40848d5b1a4e35fc6ff8da71ac1349e38e8d451b4a076c6938db924a60344011804300820b4c6dd86f72705349e38e8055016235140e881dd00564bcc37a8907120a469445c84ab09b2136c2a2857b0af2494c9dc800524a2349a6adcd451b4a076c6fe8df70ac235846ad80d1004601046f582d31b7a4bcc8f688ee9b830bbc7ca4db98ac2158c6f64db5804600ac0148dd91b6e158c17780d29b4f00148c94d8f8dea12aa481c7271205362e3c98da49b131f743124d7b9bc213f46ec4d71861235c26a2cda504e225746c48d8b1ac605cc6a280691af536363c98ddc9b17362c6f082911b6d362e14b82891b8136266ae8d309af725746c4829701fa35ea6c4c95d04e237841488db71ac63502149c29305320a5c6ea4293852637826b1c0411ac536163ee83c09afb06140e44d6d836202426b1c70f05de09126b0c56124a5357e33288029abb357401b8d409abb076c0f08d4124a620ae3b780ca8dff13ac41541358dfe0d7409a4d5b8086157c9294d598866109c0ed81e1019a034402082f29aaf13c426c4d55806e02526a9c1df03c2086403880209aa318e431784e09a9f1bc414287409a9b48546a5d14508f5352603893a89a8f21e44544d459a8a371414b8dcc9a8b09f41428de09a87153c6054d4182e6364c6a480f9020635ac02f8d30805b00d43808d41005934e66f78e0109de37e20b9c1731a721e7c6d849758e1a00f428c89749a83466c2554d3ba6e226da69ccd9d1b26041c6a44d3787f60ad2697d1931afd0a4e1498de69a5b1cac4014d2b920223b2194c0450651272627592c91a5613f427b89c89a5734e42778d369397272c27e84ff1bd9272e69d84f91a6d03d6219842d03c2077407a91dd071121a602780511af221a46b449c99bde1eac6f543a987520afa4dcc05d126126de14593d2936b011c93d49b380aa136a4d5c7512489265637a86f71bb201246db49778e1a14544bac55d098d259627c929292bb1994216879b0f1e20020b9c1731b25256656980b7186d05ce0b98da48f57142c964417382e6367a283d1931acd05ce213843305ee141c0b989591a621eac01e8d950cbe19ac01e856f00720b742a7895d12ca041c6c549658a9e197c335856f0a464b2461b8d8909de1e5c6c6495d92ca148c9648c3712ba36642778da292cb041c6ce495d807a00ec01c89650e52257494d496583b62b54213865f086219a41c385eb183204c461f495d83b62b5401c803b084e10c404482b314ba0dfc0948c188f57008c33584270cbe10c4696803d007600e42b78d53132a352c4ae8d5b0e521eac3cb8d2b1ab2149c94d8089056629746a8837f07c230623d5cd451a96354c213865f086219a46b083870bd61eaa4aec6f9051623bc43391e9116a241c9a78d571ab2148c9648d5509de4f1a4acc1031a91255e0f081dd12430c7c07a4841922a22d425547ab8b820d7460e4173886610b40b99193064d1c8645f89208a8f077c0ee81a10352068c6dc8d8f0752065228bc691298105ce0b980f903c2077407a8d6a82e7255c213843305ee141c2a38da7132a197c332866b0cd2449c0118d4b1a5a1bec144922f10be21ac4ac81731a9a014c47641738e9e352c37d8023051248bc43189130ec647a4483885f1082084c005800d02e6356c39782a9239e1c846a98d2b0926145c40787ab0e921bb228bc7231aaa143428b47219aa2352c109800b001a109c21880470e0e35141bf86ed06b21eac4d5880f0e421f5c6b141738e361d0427584fd09ee354c6aa8d59008e4f0c8b991b31a8a351c2f7838b00a2068c0b94959884e10cc17b81e103ba26d45d149579a92197c3358507007a15bc213843305ee151c6d3899503c207744ab89590452218c48992eb01f2)))) (q (q (ReplayFast.packedGroup 6 0x10bc212843326a954fe2178425070154f60738020a2e308348b8819aaa770e041c19539808a0912a9bc36903f554d6225916123120d243765479a42a117ca3c55338d0e07eaa98c0ab014615a29d8c7db276154be12d80e906493786343844d1bc2234424088af1bfe54b609e8020aa570cf419d8bb0903f207c45555298646546419352e78a5a4b9c2984611a41219b439b87b10c221f7aa93c4710fb61f5c9aa5525808614caa8ac4812a2a07e29aad18926aa10d2a91cccf01be2de2a90c45908aa2de2a8fc3352a3b0cec6084c6388ae318aa8dc0692581546603492c6aa2b00fc067551383f2120401f9260aa2345ec23f550f845e0ae2a86d2251d2e3edc07d8efe98c71154631550b820a3a5aa84c471237545960788471058a4594a229250aa0f0d2421a550382e207faa79c6d50da21f7aa71c0f1294e3c4aa70c91310c5535e21a918905921bb2a65c0f129954f1622593c4a9973bfca53d4a71902037c5ae54a9847a0bd2a53c0dd01c22e5aa45cd4b242d51a6106914d00ce03ba6afc44b08e21e241629191288a0bcc1b2839f1abe4582a29d14508ed50e600b819aa86f0cf419a8bc2a857017c98f541f9c4e506c7d053118a664c44294541b80c6099aa0bc0fb1d9d4596162844b009e459417853f5883a0c329f8c4b10acd4fb605482d0a7a7037c34b8204a78f12c431b85e8a78b0bcc1b28434a7871dd49e0c6a308e6200a9dcc15303f54ec63eb86eca75303842c681109b771a146dd53a584b2023c15e45538b1a154a9d0c0b9021d4e1e16493aea70718dca5353778d2a08129b8c45904094d96452884917754d0e22780c905ed4cde06e816503fd1e2e3c593aea66722b423e530b88d610d2982c22f1aba0dfa96ec16303594b261f3847aa567058ca34529381c20c42945c44d1bc149e60b88695040549ce225822f1aba0e1a91dc44b02a603240fd5239846e0afa915c7830f4548663ba830ca4170f8c23f51ed885e0be28eec31123ab21ec45151c1889a12028cdc08f230b08bc15f5173889608f48b4c2c505e5449e05c94e08f071e0c3c386ec9b9737246e54d6f88c635ba6a7c71f1a9d43b60ed94f2a17f1a3ca654e09893e52a2703c6710b8d381638e93a49c0713e491c4dff800e49e26fec68d22d1355e02a8d569bf711b4a454df98b5a43b26fbc58b29c537d634a95069be31134a1c4ded8882507a6f5c02527d937a6225943683b30a2c9e241d780ae4cda08bc1d7022d02860ec80a0905f07644174dc78886371a6f3c0352761379602e93f09bc7017c8c946fd80661bf26f0c685282d0bae02082ea9bbf09fc91d4ddd893a4a2a6edc465235d249e2be87230606249a6ecd0bf0fc21f9485e48d183b62342457c1dd115d375622481f693931c3c4e44d53893a354a6e8c04926ed373e28f93329b9b01249394dcb8d46035495c91530e621f7a6e4c46529a90d861b082e09b8f19eca814dc58cf64beca814dc38d3a18d43624dc18cf611ec8bd95029b7f19d422086ab119e53c26ded1eb22c60bc26ddc48103f2028c8df4db982a207ea6dbc25924d5067634d819c9b6b19fc2cf86c09b4f10ec19d84769b4b19e486c4bbb8cf62eea6c8c44f28a53636162844f05e20bcc06180bd0042096c15b82b50f1e017c1924d8b9b061bb41a491609b0f0b14238878922c20d1c6a24d8384ba1e1c8c84d7f8d2205c42fd912b0c8e52fa6bdc807241535e60b2912a9aef1a3433a86aa9aeb0f9c23f44918922080a1c8c205072204426b9c44d03ed35c634a8167040535be8c284889ad31a7440586c69acf11a49fa4d6182fa11ac1db4d5d885e108c6adc22f05e535161918327014650aa697c44b28360e02694c46719c1349e02385df28ad2eee05b81ea939711c43c487fc871b107422a838d08ed107e22a832d058611dc20f838d871a0c2a4e4c04105de09221cfc2a125810e761cf8415073926563a7877c84df09bc106495d8fde1fc440749578d26169ca6b85f890d3014c9b242ed8e1e0bb412247aba34a47a4985466b8a3e24ca332c0350e0212b22ebc061023206c40cd45479e2a3c5c13b8e1480e3077c0f080708a0f4c1412941d18e0200d40e844cb812602540e182b683a31bf41ae9386809f013c6988d5d1b4903d601a8701245d013e6d2895d009d034e38093a0809f01d46d28d41009e13ac8b18d7b1b4613dc27e89cb1bd6151c00289c901ea1eaa038c21700820082027cda31a8201d46d281db03c2074424e85d7009e008c0158029004e354c6dc84cb01a619ac6e0404f8bae350402786650a0e35040e885d7009e199424e80711aa6010c43440719a8207442eb804f0cca36940ef81e110d247d43358f951bfe37746e586f700e121a68c98dd90f5703f46b9466b8e1a4f02332cda51b720014929404f8bae07446a08da5009e00140358d611329013e2eb804f0a0f141c6c5919310d1141e6c68da4809f013c37a85d703a2350403a8d45086610b419185071b8a37746f2854700820ae46ef850b01ea35c45dd45479ac23692283d19301fa35bc332807180a624c2027c5d703a212746a080711aa600fc6c980fd0a0e1eac24e8d5300821cec03886f51a8a03f4332866b0e36241c485927123d220a42a380812326013a3d5c07112ae1eac4cacddd10d303f46bb47ab8f5635e407e8dde8cd74bcc332404f809e) (ReplayFast.packedGroup 6 0xf9c6468457066a11fc45188a72286210cae1892d07da3eca496c22f153e4cdc23986a3125a572403a807d05721d2c68555c98d4611cc0d695c582c60832ae1c317153e301c03d8c8d066a0f9c23f88a7108622a441b8d5d089606bc09295331a2e4ea468f490f9232243aae0c07d035d56fe0648610a7731a149dc55a5a92e46cc133806d0c41364e070858f022135766ae833d0896364c1628a29145a301c11782f30eb61db43b3804f08e2362aad0c455079e11ea6c9d5c31ab9357e2038fd89abb3574ad08d93058a11c43c48d5f22ca360c193876f0eda1d9c8ba9535001a4952ad0cd5d062e5684ab08fb2ab231a8c239892ca66f2a7c6468ba1266e3362ac2c3cf19b155beae28cd8aabf10bc1c34d5d862e557c7e294cb1b26112c3518473229a56141f6892d2ade08bc2178d5d22ea1dbc3cd9255006e0ae2ac2c4730d46364c7d99561068a55baaafd55f299555e63ee8802aac70d14abc555f83ba0c5cab188a30896557cac2957988d655de21a86a32ad9558e23f83e7153d557e45183452b09553e76780f71e554ebe20784768ecb1d949d75527829a0e129b2c0b10c2147b622591ed06fd456e07b8e5a8c2308bc17a452b845e1dbc17a43178a5618448ad834503b611342348435063a05141f7837f1be21c4c51695270772096418b9562a2b718448ad852aa327351c170515b87de0d14abb8c530876553a6c6c0df2b29184629591930c220cf419d8a29145a301c629847107f608bc8b08d8c8c23336422a83d108fe228c4549143106e456c629861108e24dac3518d17229a347c05c80d72af1456e5168a2922b618428c9c52b19b20f44646833508fe228c8a18c8d2b76464a949d55f177548fe91f8bbaa35708d41bf4d5b846a0e123c6c4710f1a0c8c5bcc73927812b6e9b2847e8aef02dc899452b8a560fbc6ad452b8aee56441fd91652a560f0c29595a32a422b6c451914325262de2295d52b07862ca423f843d19b2314c45188a508aa02d46e29143123e21248d581eb03ca3694324866f0c8a0494691861108e207743518d1f29aa08348a68d25036e035cabf852b1a1556462bb83fb286e0f0c23f88a32b0b450ca1b8c6319b23234adf91939742485468f506b8f024fb26adc577068a2ca46ad919320d545f612c8d60a0d710f46298789067602d48358ba108b242ac23e506b9bf605f46b08d1f28ce36dc98f8265236e301c06b83e508fe41d483588a90ae645f26adcb29087a0d146ad954faa3e32346298dfb08ae0b0c692847d1146450c43d9377174205f46b0931f0496035c1854d5b965210f42258345191a37ec19a84571a4a11f4451914326ee56145d0457799b257042bb8d5b2527115462995a307a2369c5d090ab9a3e228c8a193d29ab70b14ad187892b4a5114aa795088aef1154ae08b29087a0f4423d88a3114a22a48a18849106e2eec6ad91ab18a60cec05a8da521b20794691866f024a15dc308cba127a6347a2bbc78903ba1a8c68f857700ea14ac685807f0b1e5644603452b8f1212c431b859d237214ac33386108aef4f04089810b01ae15dc2ba90ab263d356e1628fb3067a112c68b8c070ede356a56dc4771b4e10f456d51d598a64a4c8ea8da6ab83570466c55c7887a2eea949cc8d18a6347c1619292ab8b301c1268c8cab835704ae1c335191957061e88fb2ab7f21ec6038c8d1a3e09340708313079a56f63ba87cd278156ee23986a32b0156e602f8067038d56de0dd820ca2cb1e246af95b72a121d6c8b255b788de0b143c4944527824b048c855b588b24f4aad9c18309be1882ad8c65b0cce15baad7c2cb01d956b6424833b2b3156ae0a683472b25564603a906d2b221e84952907109ee41aaad4c3e508fd569e2c78934ab4b0b142388789139654a439c9190ab471e2406a515b889611bca42915b017a030c32c88af22c20082ad0cd930639567e337915cab3b207c08842fb82f60beaacdc05f012954ce0649532ab33229423e559788e6035c99f5595a2fa2162ac9c17511b9564683687a1057955fe2c784cf0b010f36446887b049a0f34abf558f845e0ada946c62b0b5a4a3214fc07f0e7e0a7a20ec41d060e0e62ac6c45f040945860ef834722c154f6074953cab1708ec0a48384ab131f741dd54c5829e5312ac3cf1d291e4122ab1c34503b611340a28df106fe1c4ca93824524120104ab1537781ba117c9bb55479ac205f4aa3826aab0b11b40ee8d6102fa10d498f82c72b0701a40775581aaf65212abfd431083a0c2aabec23b24a955ee8a680a328d154de3ac82f90cba54daabcc58d021d55de225846d068a076c0a28df1086a0dfc117823d05ca07ec34287c30dba1f5c1dc83bb2aeb01b413555738d46454a90ec59d243955c608281acaadf10d4ab6d14d015251a2ab5c7c3070555a6077931eaacf04f40a78020aa47058c1ce4b7996f2333c34b9522aacb1f0c1c2552396f2548c10255638cb207ea8cdc74b233555861f383d114fd24264848740a15713a4855555fa2f611f2aaec68327e1556e8a2847caab311641f38d4b1ae14e963a593a4aaaf12c42b5555587ce3a628c9c3450f1211c416291612a1251148c95553a28a0812aa8d1ef0ef9553e9289174aa9b115c22c8b5caa9753b410655498a7e51a2aa3c069263d24b64968069267d551612683cd2091550e2599310aa83)) (q (ReplayFast.packedGroup 6 0x58121aac35505c159ae4518da6acd3359c2178db6accf0fc4969566587b611ea987c03f261d598e1a58db6a0d716c42d7835086330c64835566187e2026a6c9c07d1b25513e01f926e902f1f34a27412f824e04bc40b565f900e568ab2ec26306410c4e3848246861f0c4c20b830eacb71c2417a55578b3a555ab2cc4bd0e2d595e46494f908ed59562208679026207a2b29c45508f5594601c8156a4f3117493c564f8da21f12b26d4972892200ab25c84903d14df6024937ca89b05c434a839b289a080ab24c4630911586e38287c4a32f465c1b156118012004404855d5808200fc1bf53a181a23ab28bec9110ec144f607f8e269c8f42d43f090b29bc324b4aea80ce85c710ec1714d8787f645f215ac039056924be193832300d24942496c00f000a033a372c01b001a032a1b3d61124a10c5e1b38d871a3e24b46298a2d145244f41e1846f03ba1b9467d831706761a8c9a08789041a035c9e0847f09d222a441b93a11f7e3ed468b85731bc2391a372d13d1b0e0d9c496844507f20fdc497961b1c4e42ac3725647897e05548dc50ab88de42aa8b9c6830ade199c2f54e479c8e043a89ed13d19f60c5c54f892d18a60cec8b95645889a4752855d5e101d201841044d879b0e33ec18b8a9f174224b4629833b087611641f390ab08ed361e9fb8d86ac87091401d837e9b0f2e844968cd9227a0fe41fb8a9f180e24bc6c351d5828a4754a424d8782ca01ec7bd8d871c4d44f61b384712279590616580bf25b558fe22a8476ac7b1c243828384a28f0c8c19282cb228d58ee37186db0fbd58e631485ad2c6f12c48dc492f98a60ce46034897912e24bab1ac33917c558ce11f8384ac631ce43ef562f80da0c92b15c21b04320c8aa7ac0ed29e909161bf96230489588612e8324abff16b431486830962178aa65c18d030e00828bec34522f947ee22e93d298c700fc020838486cf24b463195ff06ce0fb41f7961b1c4e1b9422695e12856532a372d6212c5d0d9e4968c632c62076c226962b03e607e432c814f06ce1b94aff94ca8dcb11cc9a095e5041a462421a91fb01520b4437294ecac6324b4b158c632bfe58be7238e96ac5b1a0c8f9562b925a318caff94cb0d4658a6239957aac4f00140775625888a497ab0dd61b153d5886aee8037001e032aaffd5ff07ee547aac4d42b01255316343844d2989561623981912b1150363e9940caac716d433651ab889a053c8d5552d887611f290cc24b2431538e42b884303555056945844d03b61a1c9b588d11bfe5052a53c3832c4648a43e14c6398c624b4403951f11d20c5c8b98a9ea82b54b48e053e18f6e04948b551d5ac464f841bf4c63a82a588418b892d2a3e529ca7180d50eea558c6318a9f2b0a4752ab1c1db089a558ab11c37f0e260e0ab10d41519f5587e44e88d70aa2194c2e1545588d65152985c3452615547ea8f9619ac3231ba9d0c58d27415056a53844d282958768a18df4ac3701ec6035619866a0cbc6194d5b8292356ab0bc2c305c1585602f8090ac271a84108560f8d26247c46f85830ca617eab06c4672319529ea538b28aaab45ec6ba54a7ac025834b0780b5294e11cc3518a9f19f655ecaaa54a7ac02583449694a72c1e02d4b098a9f07ce33eab09ce991e02498e9319611800a49bab07c92d18a5529e06b9341294d583618b8cfa87770d141dd560b8fbe4f02b04c4652299581e3418566ac0b1a840c88210a31f117c8a1887b040a0c44345918eac071f4c2d381710bf54fb61a28dfaa09b0a3c8264e4ba7da10d2723cc53016a2ca271dce471c760a3c725560188ce44f23b2c7810ec95736ae68e291f460a147e755ffabfe0cbc1998bb0abff2f0c19c8c10abfb1a8c8b74d2d8e5234b2afdc58d2bf3038408755f7a2f611eaafac7d30b4e124634a8490a8cf19e4a335375a6ea577403183c0abe719e421e9467825607a20c0c18128cd50dea1b8be3066631baaf3ce5320a209dc81c55cb88960d94af3556f889608ecae54d3f889608ecab74d358d42063c1084d33816e079a149c2931a7e34cc14a8d349ccf13bc73355f19c9a394c13f8e7aabdf0d141db55ed87da5642af5c07d035957a642b807d108606b2a15c06128553916199824d1c89579e1738434abcb0834033914cabc7112c0a780c303e5578604895dd007207caaefcfa11dfe0c247df55dd806e0242aedc7c30701574601b8092a4771a1491d515b8e7201a41354ed9a2b63b627c7d5d1051a0a047c755d19c4a09d471155cdab9a0a0c1408e32ab9b3ea414c8e24ab0f0da421a541f889608ec0a7837ea31f1dd4400516580c2066a496c92d19f6463ca0f83f722c955be01b82f0a83f24b467d918f07f20fdc1f58c07153e01ec646956f0666507a8c7d18f125a4fdc67d518fab9a57445d0892d19f6463cac355d98e5e0c8a697c23d1a5d561e66c8c07191a55bc06e833307a6561aaebd449292e1ff2aeac0090335574649695d0aba7099419155d199f6112c2328486ab9f018c96355cd925a4b5c67d55619d8a393c07b8f24a6bb018c9ae5455831a51528b9c3e71f65361e94b93749abb1db48b9492d945a28a449682c51aba076cab091750186361aab0c317125a35740ed831d2ac2301c8b2833d1f65572e06182f0ab9311bc3c4878d2a510eee0c883baab8705941cd53378eea0c42496c317153e) (q (ReplayFast.packedGroup 6 0x4740ac575b842e5d6aabec44b05e655f417b4c6398c64952bb2c67317ed5d8e33a8b10aec310bc1a29528848b00241a3814104894ee622693b8a67716c499d47b59c4e3eec1428fa086930d243da575f89fa435a985c1dd261537062218dc0aebb559c2405757887a07aa879d75721ba13c4879575b84360bcabacc4ef1cd15d5e27b84fd219d3396339867119c95c06a688aaa96575c0419e8b2aaeab318c93057538eb6013a9c7c5b5271d2b46ba98ad1066a2b2aba9c33b065e2b82ba8c1852bdd3b8e16d82d91dc52f9e2cc8be68c471c2c3118772ae9f1c143848380ae9b19c467a574b825606aaba4c6750ce619c458a572388860cdc6e2550bae46542aba3d03b1b011ac61fd814d0d615d1622a9210ae8747ac1c25741816e2a8ab9fc45713b15cf6263800b0dd926b64d289c7065e26b24d2c33b066a2692b0ed61d11e54cee1a3933aae771c3c16b538f868e4e3aa5fc691297e0802a08d1eb28215ce6aea80ccae6f40ac07e81011c5d5cd63e08380ae6719d43398b1a8f6b1efc3da54118bca0df42f140eb800e001407545d58baa5042a6bc44b29ad5cc633a867116495cbe87590ff09ee39baa0ec44b28395cb6801871d1fd55cae38684c2ae5310a42108386adf300e41c34b31adf20f941e88b30ad3b11b43eb969cae4f03f407c8e0aa27b05cc336503b887a10ec56e502da05a40ec89e8e9ea69b05c462e513d81ee38ba81dc0fb01fe382a817c06500760252816cf071cfe0414709502b9dfe44f47db4e578d2252fc1014e49817202d45574e4188b2554a71ec03b2b3538ee1a2934c984753cc8d44af99846534457c4371838e0dc40e64a4f949e0f4452842818502390471e8279052238ea720c28105320a0c71d4e3d9c7a0a1481542818502390413a828d1c75390682982771cad0a0681d902f0502390271fd7271c7e09e41488e489c7f38fc142902cae4f410473a827720b55c96307820cae1b5c14b865723ae463a7c0818e2eae47041c0848e0aae4310bc2128386aa173edca858e2689cf139cb8fc6dd0b715c760bf86310c395c6e384932eae33019c03495ee96570cec595571784ea3e42604c67317212e8e5d18c08ae2b0dcc2f457138ce633aab88c5a718995c3e8a19216ab1f0fecac74fad86060bfc7d6570d968a0cbc5a94c0998120ccc1978ba89813302419c8bb8a0bf0c0c17f905ea12b0c2484a570b8dba1b443e155db842e0874aed570980fe044269bc22f1a6d5c1eb838335067a2cb2b83cb5306662ccaaedc6eb0db2576ab82c33b066a2d0281acec505be40d2b81c69108b2214e356885304095c06599833916895bfe22a8398adfb352c10256fb88be145ab7ccb3307a62dc2b7bc4572a5a2d3a5f3c59717cd50c622d9430ac4719cc3388d12a9831a4422c94c0aad70e0c3d696232ad52e8e19d8335067a2e8aaced59d08fd5bd619a833b14b55bce34685f69cab3cbc72a80f71da950e60079438ade31ba436f87deaddf0044002815e860b117c0ea8304a2f7371c8bd952cadd70cacb7556ed83ba5b6410856eb85860c32b74c3f30135465e3de9196872f059ca718d70860b450c446889903fe0c141cb56e78f8e5a7c851554faa9e394a77cc1651df159de2249676adcb48dc43e56e3828e07eaae1c45d2b855b8638987c4ad3f5a7c65d4df98d0a37e2b6fd203075d21860408861245d5b760338196adb71c3c12456d9876210d2b6bc0c3028607ca43fc3ad08050ec61d8887e9db33b64799565788aa595ab6ace971c4e03dc77f5627800e589ab69c1b704194fae003800501d948ce8b792328487090c918487f823e21f63d9835086b30d0c22081d30586116c18893eb10fa21fc325884910ee22440f682e106b20e6aa26c45d28994fd612683d327ea50c2b61c68702865b0ab31c1772cc5552e350954aaa67113ca9956d182c649aab67c28520a136e6342844f018636e2b66c0dd07212c8e0948b22ad971a8495053fba7f651ec9408dcd048245cab64ce9925023e4ab63c343232d5b16184905086c710e41b156c3818a07d2b60c92d2ba15afe0c883c0ad7b1f1c81256bb8b4e12942e155498cc65522b5cc12d22d5570e42b88912b8520b6161843f10595ade2249350a6871dbc9a155c386860f24ae156b59a964f4aa7cd65329f20e72b59c34308aa594ca7c8398a47f48fc9e954f58032004ca7a46b18c6e1ac2b58c25907ea3582898d1312bf55abe1ed847ead5b08cc17a56ab82623d7ab2bc3c52cad5aa611982b6a32f11048cb9654ad4f006400980eaad4b1f4c3f556a3802e004407756a187920e6ab4fc7bd1a45502e22d940aa5471f749515671ad3e59c464d569f87b60f2c660569d869a0ee2b4dc25908d24642b4cc50f01255a5e74c8fcb020e3ecaa7dc34329f55a5679f908f01fa39caa7dc3c529f55a4e78980fd1c715a461a78434ad1f005c00480cc86bf0f241af568d887a11f2a2ec46128b94a4e19a843d25252c8e0968b22ad1708c404482bead13085c10c82b6ad0f14dc2c68582a32f04c48cb56858462031c17a5683806e0332b40c167035520e641c847eacd7450cb35567f8f120c8ab3ec425125d59ee2ce874b0f51049e06f8df4822f049c08b557988da55e2b3cc4612cef0fc424456758f7a0d8ab39c74b096218dc299567187a23252b37c3db08ed59b606b960588d6) (ReplayFast.packedGroup 6 0x1d343ca82710f421e6c7fd8e2f1f6e3fe415982b105561be47e58f951f4a34ae01a805d1a563b72bd6c49b1fce1e847ee57ab89da3faa972c05d06024b9447657a9893a126c7f384ed1fe55e9ea7092cc9ccf13f4733578787de5d422dfc5bf11354e769ce8d9d294e4002a92c46f0419500605b9400a94f1aec35a916ea80b212c46c85c4a7bb11cc40393c9888a1232507c6ab0d1e1a3450753b58d3645ba9cec6bf1b624dbe35986b922dd12be2e084aea67b00dca9244ab89fa1bd425548618df6218299cc79d05e90e861d283a08c2f018c30b52bf80a24afa96cc86b11724ce412a52bf8052069c1468080a57b3e5c7dc82891c6148be2249412a4431a04928869d0d8946867dc8e3101fa3c222a5c4491b7500b62a5802c9bc71be46f150b3a0063fd42798feaa10f1794a2585e69ddf0a2c7774ef18df63b72361c67d0d853bbe776828f20d93bb68598287210d3b8601a84ac9dbb0b6c143922e9aa701246a993dc9db717bc99e4ebb8386025a6b6c0611ad93ace14280530a0d15d602c8575248d378e0178de28baf0e2c2f785d68957241c482890b234a22e441484aa91c7468435444ab8e3a00ac95f8eb31366355c25585a70d2614dc33b88e2804f015401381a901013ae602293b49d6701440d38d649d631bd427e92be9d17488492548b391664afa743c71f00a62414485886b117220a495e84db02d235926f1c54f0955359627e93c8872718341c94c378a224e72569c72704e6075c48080f4919b167c3cc879701a22334777495d80c60a9c04a48cd919a167c068879912ba38424d7c27f00ba141a4aec59f01a225743cb87930f3216849868c3715a63bc406889af1bc61bc47708ebb00ba09fc28382fd01e21a7477686b900be4b6438e805d0e82141c48282fd11724d8c078924b000e005c05585ef2b36024c265922d055a18d410684290842529c33682490daa16e24d7c05f135e35926a7c2db245d26be8f5803d098e13149bc89af01261c4433e82b7037a5e1c2f34ad3986e1684986859f01a225743c987991a9e2b4a6b2cee109de3b726a7d30d1dc213bc74d803d098e1314369867d1aca3bb435989af0b9219b4007854295a7167c06885a10b12353c14586f71d0e1c7c61c87411d16241c16d91e915a53a1e37b828b1d723ad416d871d26de2b4a6a7c59f0b42353c75c8e8b1d6230e48f586f51db5353e3788d4f1d6a3a1c61cc0571871353e74686f100b23aec61cc27f05fe141a61bc5a1261a167c068895d0f261e647678d4f1dc23acc38e80d10b120a2c37b8741120e47a456982db1de12b4e61b8ad31872089c91780f50a6e19ec2208031280a15426a7cee109de353c7764eaf85b63aba767c06300760a8c04a4d4f9a9e00f476e4d4f80c6024c31a84c51db926be01e80930c6a13124aec7991d9d23362cf80d10f323b3c4ae859f01a21e5c3c987990b4216243ba89af092a0154bd397a9052e1c7407e8ea51d2a1bc46a78507120a0cbc45c8c39119a492abd4c59f0f321e5c0688eeeaf4f13dc77757a58d721802740c711229526be2cf80d10b4203f474e93e51cfd25762cf80d10f3216849528ee10b3e1e640688ecf0b42167c3cc87930f2e0344bd28eef09ee1c7402a84950b121dd407e895d1d4a1bc43a089051172491c4d988cd06760cbc73f85a1063e462c633495d9d4a03f427b871d00aa12543ba86f10e82241445c92471366233474082a122fe39fa466c6930e8224144d78c3715a6257429b867b2d0e074c4668849113a20f469985510b4e49c2740c33b05b60cbc740935f063e45fc1f88c66af4b3bbc14b8e96a7df11240f9436986d24fbabd1c4ed0a921be426c800109555e86396874caf3f1d3c16f8762a6431a0c99085ea8a0f1c7c283430588b210e41a18477060a228abcec4590d22484abcdc0df0b225c0abccc3d12ca55e5e34e8465041908b6380822c90c30b6c1448860af2b5e5487b5105a20a43dabcace7909e2438a882d0e309da4412bc9c05f0125492e393924a9083153c017884125d55e46391880eaf1f3e4c7d182771c515e36333865d0bc55e2e33086c0af131a0c2f1422d845a12babc3c6610d89552e232954aaf0b059422e8e56a29719f4313914aaf0711bc3519341041a05d4a9e578188f6483c357577f878a11e2bbec4710ff95dee39684e0accb10e4b32577981ca4762bbbc68d0d555dce22081e8ac071a54b014d338cf634ca9c1c68527054e961fa93a49c0709fc7014dff83b637faa81c45d2a05598e1fa96629ab70fec6ad55938276564a3c5c2cd0f15370e33e8dc2a6a3111c9a854f1888253c2219c433009e1d6c21382f682db01740b6441f9106107a99ec06726793516b158d4486c310fc1b04d7f8fa635fa6e2c4431b895236037948cad2310f4bb9509583be5a42697c7051a5d417e73084f91ce9412e8258f191e8a0c04792504ba0be42548255775888607aabb9d5f703d54e3e09c938eadf70374b7d577188b235c2ac6c0dd2b195c9e007800501955b5634888471092450c47a820502021ab2ab0d6d52e4e384c0818e7e9c2f179c2f287c10086131a707d5611c1e385c0818e88ae6f474430d502ba0565cdc70981091e0d0b3e1678758aedf43ccbacce612eb239d2ba1d7430bd5383e07c80fd1c1d5db6333865d0bcd5dae19d8bb2aed31abc907847eaecf))))) (q (q (q (ReplayFast.packedGroup 6 0x89c2c98a0b130223fc456979913d623d4424912d024a1b7c36b8015001a1ba432f86830f86287c4b9965508f636044f2845713260d141f789d91ac20e14b58937e92e7285c4b8854707b62794113843d0b26282c4c088ff115a5e644f588f5109244b409289730cbe1a0c4be8a1f1b4a27024c0c675142e251e34786aa8b27151c4b8843d0cea089c4c085932f3222ac4638947142d26062a38971087a19d4bbb88f511fe2124456912d03d6371c09280b10a8e25c421e979912e6089c00a89c113d6285c0b9897d13ca0f6c6c09573132525f636f844b068a0fbc18e837f13b208bc90a9547132525ce4b8914311e6228c11385470cea10f4bbb97990b25251e347893f8b161ab22c9c49d094228944f5869f030a3622113c54712e2164c32f894f087a19d424f8227142e1a3c3558dbf11ea23fc4f28849115a44b40f589471dba02c490e45938a8e25c44a783e7087a19d450b868f0d5623fc4568d8113260774afe4227940219bc35282270c861a0c2c988f511fe212449f88ad12e2251e21e81eb129e282cbcc80bb07ce27ac4e0847b063a5cfa2c9c5930d561a3c502493f909225c4896894f02522792372ceef1dd9151e4a386df0dae0054006801b127e261407689f30dca262c4b989a704d625f419980e11e463c5c126898127ee091c78a854704f202542928f2692ab19d449a46e58036005407689a70dca273c4cf833301e51b9600a801b01da037c00a89a7100e119ca1d925f1dfe11244cc86e512a9269e40384670f12272c85d83252582266e212945a93330ce419989a692ab25544cc498593e611cc351801b100e568ca34495592aa267c4cd80b501c20cbc741493f928e27cc4039661100e501c00a86df138a1e248e7801b01de1dd492f84450dae112422386e5001a0924a8693410f2e261415c80930b3a5ccc49f51018ce6282a4e2c80708ce35ec3fe869f2de126163478691131524fe35488f32286247c4c2893f242e440422f89c4930b262c4c2897d24430384b4351d98d52233ca7851198d0617aa88ac46d0d46083495c910d875a026a172d3c505ca50724a3c591142d250e09481aa927f1a444a1893f128e485429b80e50b164762885c4670869441622f96cca20308149e980dd139d43ce3de916a90a3595442885c6a1c30b0c86bc0e528f142ee3c48326a14b0fac9ad508588e6535282dcfdb0bea3f9282bcfc91c5213dc7e7504189e238ca81fc34307961f4ca26501b88e651a2507c6a12e39164e3578593141e18a45004f8f845e0e12773c8cf0d5d3b7650f812b129d0e061c381c107013986b43891f108d353e7c7978e9a73165c35649f782c6068c10880d7021926c619892fa9307168493449638562091a35dc1db0d75245e40282270d92167c2d089f7122e3ab405b80b912c644dc4d849178d9216842cf800d0036494c4c180cc910f2024a4448198d3218723bfc69f0c391ade23293de8c131a7434086c489a31bec6a742278c12127424d910104e24884113901b055642142689057220a435c80d87950f36398486f85730e9e4b92268d221044e13b47fa422789a24404304822705624114910877f00ba1adc2689101044e4ed4138849b21c64454253885f10d623b43cb91188eff13443049101044e0aac83046b7a13613463d08226894f0b6c07a433f85b62b4a113d3b52442440413886090936089c19f90dd1e82442c37c936f0f32443484887230e9e15f4181892725ca1dfc48d905b094e47a415382a321763b74820433fa44213bc24d8fde844f005430493b524424404138849b00361adc2a280ef05fa1344277907b21be1bc469c90e11dce0a9c15190a5207e0b6c96689171032221c11383db067d3b9e870874f0e3a0bf4138905700ba4b7c1294d398f32438a268c01b002a03bc91084d10e461c9c886831f20b513469da801b002a1adc07780ed09a21e6488944d18936437488586f921220bf42378545001a13ac00a86090126488488082710dae44343bf84d11a723b3c82d919104a60924436936b122249bc9758ee69a73442c37c904121e65e9c07a477fa2161d3c13892e50efe416c48d82a3122243cc96646b789d6126c24e8d3926de1adc2d152e58e464b92a53c65909014ed63ce879f26df444c91084ef0936438a910c49d1fd5440624e91011fd5421684284ed20f5440627586df0dae1d3424d900309de3f7a879d04105b6442a875c2d91dd1406e80d90d709de43fa80dc4f309da4372730d10109da4382304c49b093a182473090f30f425e52304ce6120361e8430450b38d3e19b2116c0350459182624e849b2eb1137630484dca037127424d97949cd33f7c7f584f11c61398624e849b2036398473484ed1cdd406e24e849b203613d427d90cea037127424d90d709e243aa6cfc6df0dd205fcb054d2b8f12264c90a89d893f719fca7249838d6a27ec340936f002a127c25086b70cda488434e8f1301be260a35dc68127691ad624e901b0d6a367c6cc84ed27391ad6a53901b093e128435b8d2b0d6a1aec3364d2b893a5eac69590b28d6f127c25086b70d7b1af433654a7af524e74806501b89363f9c6ca94a71fbd34ae24e8d2b1fd21e847f94d2baf5a13ac27897af200238e436b86df1f8a1d343ce827105660ac4155879720363f647cf8fb120421be469557afaf5a13c427586df0dae) (ReplayFast.packedGroup 6 0x1b8400991f892bf04ac096895ead431a540b393deacd70cd4aef562bacd64f4a4c3c6770a6e195a4bcc98712f2037c4e6520fa41e11fab05d60b2c55261e06e80e1130d3906720847e85bf0b7c7cd82d91f790b7e16f82dd1f2159764f087bd143509de10c8fa1042e3e4410c923104ee389c9488fb8ac57086410b8f931f4609cc7d9560b8432085cb8b8fa0abfb0d0cb5055f7a18a1772aeac3c52d8d573e3c48802ab5b44949a0559984b247f244ac8c7112926ae19389ab0641565e088883b0d595656193962b2249559e00780050199455e0b883cb0fa611748ab4d4b9a96080aaadc2a32b9d552e1a283ef0705551e33d80b72d2145ee22b832d22f5550622c83352ab65632a9ec46f235d39867308bbaaa6b1a4c2c784cf0b0936369e985911b19545e2cc86aeaa2319cc2cb979ca9fb059c72b54ed8d46406aa72c46f2829538e196892aa9af1c148d4513f88c644faa65c83b0221518e2248681101a518c2405489a29a57946dd54798d1a4a52a35c5970d5d51963ec87d50dd9483e90786aaa2cb4594004922ca8c75e5c9ad8ddaa8b310f405a95ad2ee9171e2d386a925fa171aa26c69b1012119c3ff49b58bce26d42f1541d8d3e1feaa0ac69d235e003410653df88b24f16a718202a76b5de490a53b1abee519a9cec6812911214633c813110a14dbe045808500414d6e051803f00194d5619d951121b14d2e2048fb29dc304a41ec951103c9248601891a523d22484770405183460142989c06b09c54b7e2b58dcd1f294a5633886aa896b12d40628568a4a738ec3ef514f814e150a006c00d229d152e006854aa49f0034bc15245801a552a915c00d2e794876006975ca3870034a6b51bf801a559a8d8c00d29950bee00682faa2df0034a0a5125801a54f2891c00d2a6944060069354a1970034aa050c5801a4ec285dc00d28c936ee0068dba9a8b00346a24d8b801a362a4d5c00d135536460068d90a14b0034a314783801a1e0a850c00d2455422600694ec829700340a55071801a53f2829c00d237d4136006924ea08f003492246ed801a1bb2010c00d004140a624a9790855f0abcb8d4fada3c21b6c2a14fa980ca4c4a4b1c03b12c53c9e01e84c480a300a402880808f5704640d880390f553c5e3e383a70bc93c5603182ab25d13bbe39782ab2b9d3bb6049803903f53b761538eba9d07303406f8b409cbf1c749f44e5d8df200d416d95169be300e403081b1012536be22c843d0cea07ac42496d52b31367e1ec868a9b1316b431385e29aff07ec2f285e700861c442ac84c69a57003423482c5068a0c748b081e10866575401097192cb92936217842506fd28b67be8e2903463d5a0b9c17314a20f6c526417387c20f9c5e44071801a01c40b94a2580124a523dac7b5144a38cc13e8fa8944b0a5c13f8e24942f0f5c19b847e94170514a2c4a01824a44b24fdc3ef2731245e1f2882b867a11fa35dc5f51fd51ad619d952c893f133c782449b887a5e6200dc46b02fa0fbc41f40158f7a3c3a006c015145a1aec00a8a2d122e4e7400a8a2d0d6a1624006849f0936006c50b858d141646c441589fa8d6b280400a86b51459287e3e68dfc940b4d2c47a49f388de46ea4f5c43907b211ea4f2c69b0ff5276621c8d80939f11b440049c58d3e50d24c9c0d71325270679596c52141269e231919093273eb4aef4275a05209d4143828b04e6414a13ac99304ea41323fec4670ff9268e0e181b70c41267e16f82d92111210637c8840933313cc27f8e5c9327412413c90709317514cbb84985888a42924c0d039208e09fc818497d9dce53c24b9c97312fa448c3f190c492fb1f843f390ca92e7432489287e5224125c622b847c83cf049405881e6929f04ac69946e981be5a1a36bd5950409121e22484868d175dc48a28d808b7b19d421e979c8a8f13dc72f449d918623e200ac01503b6151c24e86872bfa264c50b859388b242fa250c789297912765059101002a253c24e8685142e162c0ed916f0d161ab44798593228634aa24ec01503b612748b7868b0dae1ba43e184a1142e14dc2c5849b1b663f9c6d790250d5a23cc50f85bd1135127636b86e90f86005424e8a16929f440425080d50eea285c347858b0a6e1ab4479891f2b2e160a250c4a1142d1fde162865f88e242ea250c01503b612848b787f70b27076c8b7869f2bfa162c34785470d5a23cc47f914311be22b44c98a2508b25c0c90a8d7f01ae27644f583252a1209644e089a3066e54b2250c0150dae1ba434287c30b26127634286590b161a3c2a386ad11e6450c32f849d0942253c4c984592ee235e41018a2513d6058c6c4465f8d1e162c35688ff115a23dc40d88f32286151c50f899308b2081490a80d713b211c43c49209217654243e6842f138250cc21d89e51b020f0c6f84593802a1a1432c85370b161a3c2a381db0d5a23cc47a88ff111a222445685930cbe253c50f89e507ce10e409687bd28d611ea32fc4730cbe253c4e086df87ce0cec23f465f8dae1ba43e1894f07ce11fc32f89eb08aa5e6420686df066a276236fc7892322205c904465f868a0c744ec833113460fb46f44593a682035c2398659041a1a3c8a98d9f0eea470c2c14227a41e11ea00ac5930a8e25c421e8675093e126c505898111ea21240f580b1002a15bc3b794db138100564b88547087a)) (q (ReplayFast.packedGroup 6 0x10a4bb04ee18872595a76cc43929f537ce1ea940c9b8b1a4cabf441d88b61072697c7031a5d370623096769b0b1a7ca3287fe94530f6cbb44a1b828e54ca509c4590d6927864f08b3f1436284c5f24a1b943630144f08b3f0ce2300433a8ac91baa29645fe859101be58743574a1b93c22cfc322864914362f9434f846717fa164406f86af217e23cc22e891f17ba160c3ee91789437278459f8a1388b242fc5fe49fdaaf652d24f0c675159219c460097650d4627844038be5142627f445588c70d5e16445fe49fd93fa11fc1f38a5894270cd419d8bc51766281e162934293fb07dc8a984372f322f724f3c4570c8a19242c1888511a6103c99949e18cea2b24322864901aa568c3ba8bfd178a1644070858311a622b4b5b8be508ae0cd423e840f1109089e11386aa937b1e6c2419688843b26f410e89de930326047a582ff20c90876223975b0eb6013c10d821d2215277e1b789ef066a27524edc1711f11264e4c995df1e1a0c0477e439580b623b480f8395201d0d6e10c835b13b6414413c909e93b709cc14590629283250416f45bd887a116434885bd08fa03ecaa949b1931a4854508436f8432086c1b749a58b2257e24bfc32f01c225524a5c44117750dd61ba84028aef15dcae349498b92490a49cc43d1dc11f263c983248dcf10f423e88a3114a450c42481eb0c8a19d44c6958d13a10ee60db81c30c3d0dee0098a2886df11c4b3f401d93c20074005815f12da597436c86eb0f925aac50d40138016007476c897f0026189c0ac836f1272189cb2e86d90dd61f0c7af436f92fe3b64009862706de0f0c4b6894b134a1b9a1b7c6d900160074375821702b25592009c36f12fe3b644b6821d042e252c4d283e706f6004c1bf8125087a086410e847b114622948a1884903d219145098949131e485c90a8d4b13ce5b444ea401392da3b644bf836f12960f9c1bd8219043a108422589bd0026279c3ee83b886f7252c36c800b003a1bac3e2815713c2452c094965d1ecd004e213897f12960f9c76c89a506de1a644b6843d0dc2004cb298dc11b0a229c5038a1b108619fc2d6866d06f647844fe94350c36058c3e689c3035a13dc85446e79b0a286a1b7c6e7078625fc76c896d0db2002c00e86eb129626946c2836f14361f140ab914a934b116422a898f13be279a1b7c3c306de0fb44d8436f8d320f0c4a58d85143616b430f867d0436004c00e819503ba2524239866d06da0dbcbb646e792fe3b6434c84750016007410e82170fba576c4028403080e26943738159070e108440086c90432002c00982170b42024c6f946e78dce1b8436c86eb0cfa36246e28968934b1a646da86e70dc21b6437587c306ea19f42d689691b8a17924bfced912da18bc4d283c313b60fbc1fd897f136137162d0922a9363576c4d8497f88a653544bf49b1887a2684b6294af089627544d88f9a93b70f0c36c86eb0f8a276c50d843d13c259548cb8849082a4f2a4edc62f0d3219f46c4914b036650d48fc86c2934b269476c821d100a37ec7ec83db07a2276a4d2ced90c5e25b410c93f10842112cba894d512fe26944f389bd07a23714aed8a06934b3b649f8842129aa112c4d24ed9a8ea3b628bdc5a710a13b664b6918912da288476c89e12882263c8bd842107b61a6c423884b111a210c959894b025257140d552b393c20f6ca1289e7255a11541a192b2a8830f6c21e9189109222946c05189ab8e281a8bdca0707b625244c78459207e279c236918922f626f4b638dc4a2f75d4cbad4ed9944225b476c844b1292263c22c869528ea3e6c42391432ee249e4101894b13ce058ca204f9b940e19ec21e821b042e07ac05882f09db3288434d896d087a1b8400580130dd600644de96c722f65b344a583e72ab211fc4c788a508e62124af98a1b100a52bc6da87ff0c6603bc3ef80cb01263e6c76c54f587da56628bdca0722f653d2b66c8050d361b8436c86eb043a085cb6686350f860e0421087ff0fbe51041f781b507095b3634d8db4ad8f0cb4a7ad4af13a92696a7a89a4ad8b26f44d09723140d4fc610e821727e1586e09295c0abeb201495c437b8016007425896372f1a0dec0ab55db8d364ec2a57c69b295d55a63488d4aa883086410e821707de57bc21093f186fe0534aed53b1900a36d295dc68f142548c631686c8929307744a44fab82e257d26c2c43d276126ee4dd832d13a1277e2358219043a06446c2497f88b211544bf49698d32189c360495f8fd6510423f494988e6462249cc95f127225224afc95f12d2277a7cdc01300324ae41d695689e3703747944d45a5764f024e1c47b28821fb24d4c6912b1926063ba89c106060c0478d42df88ce0b7a242c59d27e10b7e16f8807042e26f47e282db1f3d0b7e02782df23110d6e10c821713010b7e22282df0432086c10b923106b626a42428f9b1f221e3c1958323138512164d48217043248c4005821b003a121413982d906563eac74a89c30f1e3512242c217043248c47de879b1f890d6e10b82192462086c4de82211f363e443c7832b0646275216fc9a1089211141ad800b00320b7cb44435b88921114005801d090a49344f086d90dd61f1410b928485bf032c04d879b0dd6085c7528fd11f360b7cb0d89a906b6405a4a0c21b043a111cbad9753086924e64a08131127125a60948968a3f3) (q (ReplayFast.packedGroup 6 0x1448059235204600c47ce82ad1231014671b80311f3a04240818fff1d564f8c805403180a63c4418990131ec200c4145813500a24064386821f120e47a44db88ef1d560b4c021856324c1087e71b90130516087c17f8ff0843f00b47d790130516087c39d85090ac21cec034821922fe4d7c3a882bf074a46dc3c88d8480a338dc0168faf20260a2c018821f09a2219c8f48829120e0bfc7f8873b0a124fa4028871b1f0e407c8bf83a926bd1426275838885ff13dc72f4135805a3ebc809828b007a0bfc8f489070a123fc438e813527d23f5c27582a72b351426034938885ff0a2c4db88ef09a23aac16990190ac64a72029c31320260bfc7ce86f70516014c07e8e370a1214647f88fff0aea4aa47024561a5e2407a029c2ff1f3a0c4c8098f61006215840168faf01f23aac0298761a54a3fc2029c03d005a3ebc14591632032134442f88b90aea3ffc492895d0e22014a17fc71500920c4c8098dab01fa38dc17f82a300c6354c9bf8ff10e6a016480f857d1d9e13ac92380f9117a3aac48e8d63124e406217fc0fd1c6e1c5406b831320263ebc17f8ddf10e222fc47d8ff10aea3ffc28c89250ec123ee7d485090e660c9447d8903201614241c949039fae3ebc18990131ec23e1c1de81a5071e1f9c5319023246a072247dc2ad205d158607e8e3686273f0c1898f110ac23ffc9de876181f23aaa2b0c3131e2204047e14513921e1d82189c31300be38dc0ebc1d71f850c4e2898f9d1f860c4c1588e3703af075c0b643138a263e74024900b0a3647ac7e18dab277647c47f8938b0626240c47d8fff277a566c2b08eaa92071ca49d648fb9f863ebc80f88fb232211bc3b79251272123ee180857318e62efc27a827b1c6e21a675d8fd68a270b547d78fc30a263ffc9de8eab258a15860818e368a270b547d78fc3258a4cca16ac02d1f85014e0298fd6826b402c91a80538fce408a016c02d1fca014c71b81351fe219ac01e850900ca087c12582d4805b00b42b08ffe805b21a478880531c6e04d47f8827311f6407c9f284eb0a2600b480993851d5523ee4348f1100a638dc09a8ff104e61c94481802d1d5600dc9b390130a2623ea481c1351fe2014c71b806509d613e48f190128ac321a4788803500a638dc09a8ff104e6143483290130ac223bc42f886b072a23b67c38c372015158616982db05b240647558561253921a609a8ff100a638dc032821f049603e4755803702023ffc28791e505ab132c8054255a0ca407a114cfff0a1a0952029c0530452404a029c2d51fca1c04029871f09fa397449881092032407c2ebc7931ffd0b5602981351fe209cc11490130e3e0b544768ddf203e3c449f2850302d90b56014886d10d647a449989b709a213ac75591632031095607e8f10845304d47f880fd1e2214340b6c1091ffd04d60b68229026a38dc27a84f11ffe3f940ebd3bd130d04d611484eb02da1c9c02e8273026a3f9401a84ed1ffe402c9488fd703ae21b48f4890283af094c0eb939f05fa3c447c3805f260648b209ac16d0e0e08a4275803d099216ec139900b245a4a4491a92b71f0e3f5c8118f61006204540d28134845305b402e827310d238dc2eb8fff04aa3f944ba93bd20323aac114885f10d623b43cb901e84ab05b44348e370bae3ffc29284cd04e60b5412a8fd7056606dc04c486982123ffc434898782063aaa434c02902da09cc434885f12071344460c79d203121a6393805d10d6094c0eb82fd1e22028c078936300ce4aba0b6d013118221a471b810302d921a680988c10e4e175c7ff8d3b10d12306809872704e6087c12584eb09ee13cc2778e371ffe3f948058869007a132c4db805f10be3c4443581d690d3404c10f824b1d5605b427584f709de38dc7f2900b006e157c2659567125a4f54342844f0bb612020b6ceab0dee1c9c02e82731b5236b44608e37005224cc435890310d23c4417e80a301de019c7c392d902da0202499c6f72561230637b872704e64ac43d5c86b2746377c78845d78e4e09cc8eb8f110bae404c37b8e051a7624149d18eaa8baf09cc460901f0f2a409a12ac2551ec2034c42f8867201622e445a924b0cca17bc2dd81b90c7d0956393805d0f5621b445d82550bae492a47dc93305aa17ce916900a85ab3fc416a929120150b567c3870104e636a46d68fd711f64ca41c7886d1d1646948f485f10be619946f384a705aa16344c349198fce3f5a3bdc5490e9e1c6c37a85730ef65e8c8be88ba8ef715cc3a788b112321dea999c1091c6d4c36053855721314b3626384c90ab7156c2aa923c916700ac45952b3801200140cd52a380764e9a2a6c54d0df608a4a70979e9a770a2c69d522b888e504a90ed4f1119e35da8fcc2f526fa15aa8c4c43d242145c61ed82269d871a7c8b8499f933e3b0a7b3c4391ecd0f3622d83cc92ff16444bf44858d06121225ac68709693eae22e8faa9b3f10e46cf44af806612ba8bcc6f12599399e27c8e66a2e3061495149698cfa25a26b6c0391ad9442e23895ce9b1319f46c44f158a4e3c5230bc2a70c2d15d627985748e0b1c1493650cb8856432a4b1c70912c542a63b49386a0cb143c986416d84e605b2831c03726e9403eaf291709b1735746c5441f9156107a7cdc45b27e90e36206838c9ecf0f14b594de1a87237821e6c33107993d2e226921c9e1b) (ReplayFast.packedGroup 6 0xc4809802f1f5e1c7c7e181d1009200a47f286f50e8230e448389051e22469402f8de31d564e8c0518ff10a1e3ffc9a780012596141a017c0490062404c017871d043d00be01781d1009200a47f2803120261bd43a0936d120a151445c80351ffe15244b290191d56402c2888ff10aea3c449b3929d05de3e7201ac05b009100be018901300523f940178033006a3aac7b08f9d05464f5c6b190232032016448c41d1848e074471b42478062404c14b8fc283a300c4809825504d640640e88faf04e200c48098dab1ac61c3c01d973b1f863aac12382ed05ce0a547eb95cb074203e4a0d831b1e21074601881d1202509ae1388031202600a47f28fc3052e09fc14582951c6e3ebc7ce8fd700b23aac07c88411e2245fc80f4059809236ac175826d203e016410fcff10a22402a02cc04900b2027e7ff805b8a46402a02cc031202600a43bd8fe480933f0c02d8ff100523f94018901300b2469404f9023009238dc75885bb01fa3c44b858388813f027c0189013009238dc0148fe500b2469475885bb0fce1bf48058fd7204e3d8435f81c10c8503d601890130e3e014204fc0490505016e7e1803120261c740148fe5009238dc02c91a51d6216ec14b900b25ee1c7402a8905121622e441489b31aca17bc0d0863e80b33f0c48388bb104e00a47f280491c6e00c480986f5052e4bcc07e901f1e224f947f880550e3a381480584db1aca3ffc2f781a10c821afc813404980523f9401890130dea124c02d8faf00c6087c7f8871d0092402c07a899d25d23d8401982791176241c70292f31ffe407c6aa873522fe409c75592c704d63c4435f8059013e136c2f7863b0c8216eca5a81c3037212b45619399116e04bc5e5427980523f94805805b1f5e018c07a92e91ec200cc024803120261bd48d291e9095a1bf42dd902304f23f5c0e1848f14a624847ce427980c600c48098dab244e3e7401d87132e164dfa07ac05b1f5e087c7f880491f8600c4809871d00523f941518f9d1cba40641538fd70fce408c95a91a523d2379c33280f50a8a16ec1698622809300c4809804904ab3e741458fc28093016c7d780630062404c01d8fc30092402a114c28b009200ec7ce421f80a2016e018901300b6074613f8fc280b700a47f2803120261bd40e890191f86016c7f889b9203e175c0ebc03120261c7c0148fe50dea381448289650f563aaa02dcfc303ae016c78841d780523f9401890130dea380c02b8fff1262095202dcfc30062404c0148fe50dea4f9480f893100b623b20e8c2d51f3a00ec01890130e3e00a47f286f50e82241443581d11fe240bc1568fd7259e17cc7c341d180523f9401890130e3e1bd43a08907234a378c75589050f563f0a09ac71f00524bdc7f2405383724592018c0531f5e087c09a81d1006238dc0148fe50e1200ec4328ff12016149c1148f6103ae070c24780970e9a408c02f87290dfa3c44955901e83af00c471b900b253e3e1c293813503a2014c0eb8fae845300c471b900b253e3e1c293813503a2014c7d793b703af3f5c1de838f04f22f5209ac1d1026a402a0e8c0311c6e014c0eb8fae826b13ac09a8f9d0e120744bd08ff083a3014c7d781d11fae00c471b81351f3a00ec27580291fca13b47ff87972b36407c788857d045209e613d8fc28453014c0188e371f5e3f5c94f8f87071e0ef45ec41d180624a4471b4135826a014e0148fe503a20aac71b8fc300a613c427d82291fe1014e13c8f6103a20a947ce82ab1c6e0aa47eb8fc30432040c7558053104e47a4146828280a703f495f8052851b00a47f281d1054a3e747e182ab1c6e00ac1548fd71de2230213cc0291fca07441558e3705523f5c7e182a51f3a09c41468867105203f478880271fe21434141402789e2009a0e8cfc305fe3e7416d828f03a238dc0148fe504f23d8401980fd1e2214347f884f100aa218446042ff83a238dc6d58fc3020603f47558f11008201a49c0428d851a034a16dc1d105073ffc1418e36851f074471b82791ec206a40d18fd7240a3e1a0e8c1d11d560a3c78880f91f850a3e0e88eab00523f946d5938d1f3a1c0439782791ec245fc7e1901f020e3ffc292879d2032153c9758915116a4a6c257902283a3018c0e885251aa9074601b80631ffe0a3c0e891a31fe10746031900b0a4e3b7404b8dab271a3e7413c8f610e5e3f5c0e481d10a4e4a6c811428f80c60a3c0dc900a851f00dc04b8527201507460148fe509da07441438fc284f300c471b8f15201500c614787a1204d00a6018802920264adc80541d78562087a014c02903ae38dc28e900a83af09e40eb901284f309e4147cfff050704247e1427980521454805421f85aa3e72029cf8726b63c42014c0310bc2408c3f3803100523e7430385db201500a67eb80530062178481186f3008e087c13c82d51f5e0a9c7e18e370052402c2ed881328ae151480c84d105b6218c8f48913120e1d8c366874084f3087c09a82a7050638da10fc21f1c6e0b547d78279050713dc3b0427980a62fba10fc0310c2e04d616a8fae80a700c413880531fae04d47ce829104f238dc30b8fae826b1c5475c405384e200c40238299051e0a0c71b8f9d1f5e4a8c38a8607029a091a018c0311f8501469528fae809309c414a8868806300c47ce8051201614740298f1100be012404a83132026)))) (q (q (ReplayFast.packedGroup 6 0x12022bcc5a10af11b6625c94e88af315e493446cd83221f74b6546578b1a17ca2bcc6330c72195c2bc894c8d871ef442845798af22874360c493093219e409594052be519962068df28caf52ac4b74623868a0fbc6fd4617866a24aa2bcc5a113e215e4970868112dd15e6a2687cd10121a6c2bc8493093212544c8979725c21f2c36481630cde28743168639144625342fe812b11c2235c2e2460d8d3a1a0436345f38926125cae3867b280117b624a84970d2e476c10245e1a73a259a2ebc0bf018a019401045798af2260a2cdc67f239515f63ee86208af714fc0a545798c72253431686330af6288c34a857911ce2174bb884af143a19bc33b89f11412166c97044af8d2a15e4473885d03aa12bc20d8d708af718b42bd86970d2a28322bdc8e1144615e624c849502ce17e22bac6a12869159603d83dd035d158e1198749057d158607084570b221a3c4f39213128e103ca3688f28a9b581498c454b851a08422a4c32117451496162842306960bcc8c3804100411466342821d0bd5142606f94c90401141e467894a89b70ccc9d444d188b60934199830a895f125c24c883c895711a498b44a7896218dc3418147270608a499185b10b5e091c05f83150e8614ca247c3d107aa0f2c53844839f8e3f3c2778fc888a73b8c4cf43a98d3a0a9410643a5863e028cac143a18f7a325a1cac67b12690dee22781f886df0dbc1bd8a3502622a221bdc129025a2c3a1b7caef14e604ac6514217806e017c92a82172ba1002e0058d8486b7002c9ad431b801657da18ac00b26dd0c4e00594648603002ca7242ff8016505217dc00b2b590bbe005948885db002ca3142eb801634aa006c00b00190b9e005854a85bf002c92742db8016491216ac00b24650ab600591be854b002c8d842a380160bea147c00b22dd0a3600591248513002c8624283801642ea13fc00b1b7509e60058d8a84ef002c852426d80161e0a135c00b2141095600590888297002c0a54247801641c210ec00b20a5085e0058d90823f002c47e411b80161bb2010c00b0041006629b8dc48017002c00c811b023e582a08dc11b13dd00660058019042e087200cc01909062502114c4850cce58da10fc6590419087613b800a84370a24726421984fa390a00cc11b13be006210bc21d066e0cac1b789c6826b168436440198016086410b95e706b609c437086d90e9a149c84d400b8032002a009c5cd0c7d002e00589a10432086c10b801305a6113c10e82f306de27547e287912d4e577a009c01306de26b41b796a712f23bfa00ec8ad2591004e16f82d3043a111cbad8fc5137a2502005c11b12da27bc09a800b087a004c00e837b0cea4aec908401d887a0874169832d06de26ec49e867507ce089c34789cc8017002c009c01313dd002e4f78019026a268410c821700160adc4b6811f1f223f143ca87a10f360dbc7df8fb71f7a1534373400b92da0f0c005898d087a086410d847b1146450c4d88a1113a21a5c10280d72885002e21e83fb07861b6400586eb0cea11ec45288ab1092231c8969777024a1f1400e8a210b5a18ac4c785e925da55a42638163011e071a00cc01908e61a8c1b7946883af1f4c01441d18d3a370c31a87a10d8505b633e863e826b05b409a89ee82db114c4a0413588ae0dbc4ea411f8676087208dd42705bd03d60da9036813f485c8a29128812f19f42d086330d81016e2258e3a80a31a74a5794688093210c453847e806b20149ce40319ba201142f4402f9776536c621402d8bda5cda015c2bd00760ada014cfc3005a00c480980291fca00ac27e8e3709de3fc4032900b09d608a2016c031202600a47f2802b09fa38dc27c8fff09de3fc4832901f09d603d4032802d1f3a3f0c017886d10de244448e90270f3e40649758eab1aaa0a8c7d78301132900be018901300523f9401584fd1c6e13e47ff84ef1fe200b47ce8fc300764194032900b09d600bc3068f87072a3ebc39d82a30712556c6a4809713f61fdc9b9402f8062404c0148fe5005613f471b84ef1fe213ac98d402d805e3f5c01584eb00523f94018901309de3fc407a900b09fa38dc01681b9037e3e1c7b0922710be21ac9cf8050805b00ac27580291fca00c480984ef1fe213f471b80652ba23aac7e18031202600a47f2802b09de3fc4275802c805f00c480980291fca00ac27e8e3709de3fc4032900b09d6070cae88fc31d564ffc7ce802d805a3ebc39d80f907123c42015cfc3005e38dc0b680351f5e07440178e3700523f94015805b01fa3c4403480312026241c8d28d8f0a8a47a410c8dab0092378c2538eab1f3a028c928804101de11bc8929255019e0c542278435023e046c02cd4a7041901262c4802f1c6e00a47f2802b00b600c48098907234a363c7588905117201246d48dad20321e4c80f871b00b219dc6ab89b30af615e42d381030cad016e80581d10062404c0148fe5005e38dc02486f50e821c747f8850b02d900d60178e37009204247ff803500b33fc4285900a806b00bc71b803120261c7c0148fe503a201246d48dad099a14bc01a89051d0e12ac43588b91f0e3f5c6ef89b303763b6c78840358062404c0e88134805f012404f803520323f0c0178faf005a3e7401d82170062404c38f81d100523f944b281d71c063aac7f88f11014627241778065253a49bc2b28f4a806b) (q (ReplayFast.packedGroup 6 0x21a407c921090d302b42f086750ec61f2c4f848678d3e1084213800b29ee2002274d1b709d2161e035931e892b1a4c24c8495092e247c46f85f902c64c7c2fb80d70f9a4f0c2c3486388da1f5c40145fda78216b4351931f0bfa187a430c457252521760538020908b201c90d48418112598c04180208f570f6422c962a84231a8412a82108db310e4bcc46c1817e031401045018d0a063c12a821d0db1129e98f857500d602ac14680ee893b167425344938d0a16b43d540ad815a28ac24e896f0a02124a322c69f0b5a11cc12a93c104225b2c2fec6250c524f92280c6710ce619145048a1d142a1b0423a85fd0a011b0650a89f10a0a1b04842859313211b064f88a150d3e125424b894d0d8227a43ee957922161dd44eb84572516278c4f588a32286247c90a85872cda2642360c4550d8227ac23d89e3087648ec4df46c19156231c2e2c5910d5d124e249849c8a0b0f0c1e883db07ce27a44f193ed1299124e2e289f10926125442089910d221d8c3608da11b2e366c1e883db07ce14144f489e3129a4a942369786908317144f89085129a0f9c41386c08b8b12543e587630b8a2642413c68f14291f2e4038db28f5718a42f3449d893a288a2fec59101be17f440e88f90d5d0eee23987dd07751e0e3ee910a8ec7126424b81d50d224d6239dc3350ac11c262da8189027a4c9a2fec495092e17b634785808b8b4abc40392b90c1e186487b449d92de17f42f680ad092612645048a2b0b2e1a34339849d024a051c50e85c511ae1c2224ec0ad145619cc34685970926125c24e86a911ea22742a880b9137e113c0f9449d815a28ac339868d0b2e124c24b80b109391c2647a86a88bdb17f438481fd0bda37542f089f108b228542c887628e1317b44c896c30e1252d22f6c5e10d1a17b44c88a1d26d619c489c89e3137e10fc39d89e90f0627c419d97448f075b0c33886870926126424a8497265a467409280bf142a1714151859111aa4cac48f80d70b011cee3388495092e536450a80d70b2247122f6c5e1143a19c40ea868d0e76106c2f688f322864f4c50a45ed8bda1aa239dc6710d1a126424b93588e1302fc15192ae8bfb17f44a646c18932125c35586c111e6104c208889a8bfb17f40b384af13211b0624c8497044e106420d9358893b1aac24e8550871b0e341cd4501932227c435185008bfb178424a84990d1a17e48cf88f70d5e17b62c88a148bc302b4515457f843a4b522bcc7892d351406224846505dd12be0b192ae815b1cec05685bb0a0215e4257857f12d61c242fe457f8d821cec05685bb0a0215e4906944d0eea1f342bf85e10bda1c26a28863e8bdb1cec90687750d8251343e6857f095e259a2f0c4af0bda17822fec4af0bda14049ce896a895f12bc2808a22895f17f434a80ad0cf21cec2498499092a51343e685f711c2235c257894d0b8a524409889e28bfb1b0439d87090e76376c06b80ad092a1b0424b979702c6255c33c8493093251343e685fd11c2235c2e2812b02622514a4889dc8e134834a2687750f9a15fc4c446c18af227fc2c4873b25c219fc3e540ad815a27c450e867d0a021a6c906944d10121dd43e686c70b122854511857f8932125424b86930afe23942fb46778d661a04996883103b6483498685cc8bdb202439d45018f5628242f68627143a1cec24984990cee140446d85c5024a503c3c1896e8a031c24360873b0bda18bc2498497113e230c2808551016202dc418893a8d8315e43d588270d8227d2413c7ab0f9716542c78a028f5719fc39d86991016167c36347838cf217b4317849309321714095894c8e7702b44f845ed815a17b44f847098af227fa360c58d13f1195e29e811a8bdb202480640ada8ea02b45044049809257aa1b6c14b004212fc2f240bb89c2138c3688005098d02b632b88050d8217b439d89692bea1f6440280d50f021f5408d847329aa1a6ca51921b2b2218240ee85450af219f42d6866d2132001c00b80ad2b1202ec2f2811f229502ee33e87970f2615142bc815706da504489d923904ea23344a980bb132d17b640286c1273a17b237bc4c71b1117b634d8805294615e42f646578d362014a5185790f0617b436080348be7201427094230ded17b638486570be616544a885ed12cd1e0e34d880529461b042bc95f50c12508c32b84950be6256c19a90808caf27e432b89608ef72014a234763932217b450a47618c3a1d4639b83888603113c89b80bd0902030c180473b8d8215142bc8493092a438c87b84c5098600149ca45ed81be17b2394c7bd20111c2622b845912f51c063e685f68d831b044b7857913fe17ce2ca85f28def1e144f245018926125403e85008d831b042a286f7100a1a040ed869b0af21c043c284e10e12176c2e494bb25a91c26249849521a91c0634081db0d362794400842108da12040fc963b229e173237bc57913fe15e4360863f293e1a6c40294a3143a124c24c84970cee288c4eb89e3142a1ef407085c31b8a247c46a46c18c5e2534313862f0d82151437b8579092612541f389ff00fa165428088c5108a5274ae046f78c4e1a040ed88050af2124c24a93d50e024f3437b4701900a124c24a89e50c16435237ec6d30a851bde30090d48ddb11cc17746eb88e60bfa373c43d07b24bec6f646c192de2874360894c8dc31a04227913706b6) (ReplayFast.packedGroup 6 0x11cc06a8cd70f9a1cc40b180511dc202a41b48cb886232014a57869b03fe1a04a4f844f226e4e742408cb92c5207041ed80f106223c024aec44103d51ca6a138d2519f21ca44b08b9f0d221164162865f01ae08148a188a311e62574b468b2692bb2e7c3488a0712ba34524b0cd1d118a24842278961164e5ccc68a8947119f233cae347299a4a33e46458729173e1a444b38b2712d710f4aa049679a4a33e46458729173e259489c8d1492cb26a48a188f30d2225763398d388e531ca468a9139164e10f469286751916115c23e88ab118e2572394cc8b1a4a1ca459380b72b8e213441b89a51a391ca60ff844f03ee348435195bb255e58a465c81f30f8e06d4394496183ba44e45938675087a34743478947242623fc22a88ad19ae11fc18e83db197125764a38d1c92b7254c16f4957aace494207ac69b08e64abcabd80f492ab09dc497918690831d24420950092a7113cb6b494dad860b7a4a2c8072455250640394a292771f1c7e048bb8d2222ea44fd47d0cd9208640a86ce8dc31e2423882c5125e4e4233bc44728b50e3623986a313f90c4649d8b5b01c22e52176c691104226a20ffc2a9153a0bb418889510b3e0cd4197833319f23144602880b10da111c3b79679173e1ea466b845f01ba1d2c0b28d0903fe0f54af44311855252bc1888a9d07ce0e345cf831119160374370438d871a0aa434e8c8b0622115c1768a9d0b3e1834593843d08fa22944548849106e57cc69080971a12364c68e438d900a0aa2188ccf905520c446458b9f01ba20242824311855221b41764301860207fc3e688592286279444088a30eea0c42180c459079e05940ff885910ae450c440889111460e32176c2a905da33e433b82ed19f20c0454e82a9295e2e7c64580dd07ce1b8672086971a390c061768cf905520c0433bc33512a10c0654e82ed19f234541808941164d0c061548a9d1a2a0bb467c867719160c04a9e8c51113e347406b80b9197216341ec88388cef2184593845726824abc3708c51017254b4454883712990bb668a82ed173e0aa423388090cee2c9c4a294af055220245cf8a9d19160374197833318a23014223967901e2335c0cc8ef8928b25144a8d4af1915251605b8945129b57ec68e494581ba20cc41a918f1092103c5dd42ed9a2a0aa41768b27016e2024756942101a10da622588d485f3076c22780c92a6610d41b482f892835554ae343018d020c02097c00310bd02b6056812e800702b400146cf815a1b3a407c0ad101d20560568814902302b4408493d897217a2489c46f03ba1dbc22582c51aba4e44a8380c7122524ee06e80df18fd1cde0838e8c8a5314a439b931092674f54409903692633f9c35f8fde85530aa4692492b8ede0324aab49278ede555a490c2c508de0774351910b0f121e3421a91910f660ebc3ef491988b657f248ac2c5089e11bc0ee8d5d2a0e55bc489c26d22c25652373d1852bda543a244d57b0c210aa624482a90dce33e454e8d1d08e61a8c0ee85911226322c885882706760cf46288c05089e0b146c185792379244e2c88907866a209a188d3af0621240e19a8457058647746d348fd8676209a47dd161063a066a477c591104d1b9e24482a919f22c9c54e81dd0d4611cc957934101ae23bc62886e722161e24462919112fa474412c8cb92c7609e2373ca9d2682035c4778c51255e11cc351867503ba322c22b83350dce32e42259469015238eca1c48ef867623144aa448989123492476c3432861239e3e3900891cb1a3c549427f81d209fa470c5910b2e343a46dc4b10c825db246ad50724a512261548a9d0d4611944038d7b2572528c3b18d1d116a1dd43e68c8b164e1a3c2c884470cea12248ec86a9197223cc4c283f710f6223466b8c0506663e6a462c5911a3922de33a8b2685530aa445b8a9b19ee2e7418b8cb708b227ac451914327a6346a461c3cf291522ee3478b94916f0aa445d8b9f19f211643488a9d11823144162865f01ae08148a188a311e627ac45b8cb908f6112c1e183cf05d6335a460c459067654b44519143117b4f4c68e48bb973e33e4645869108b226a48a188a311e616f46289541116f10f421c8b27197244e49458d152c4634e22dec3352a5915766d785bd073f03e408397028553349445b84630f12509c4038d7b2efa497c917809b0cc21964212865f288a0c8c49780ed246e4b0498483ab25f20e7c003924d05525414a85963b29e61e8c3b9855d0b3a17ac32088b91f2e39a4801972d1a763a8245cc63d1f7122dea3b9427116b2c9c6458c5112fe3472133d48f04ce01b499540a5814a10d233bd40f10621a040ed869b241a513440492e1273a4c3433b947f0cd9227e226880d0d0247040a783a92a2637848a843a988d60ea405191ae913709dc292487188c20fc4243486fab86485a436c67f0b3e35a2413c3e72ed11f2e1f382268ec7201cb5b45e188e20b1421a82c508e21e244e59191125e1ecc39c8277230d14160788f1289d3202c9174499858a572224bc4bf22e5125639b84e8815b1d8c3e580ad0bc219d40e98499092e209c9ac86ab0836104c47989f1142a089c24a85051445209e41385e08c8b0c4c322486981ae471a3b1c76313211f2e2f08827015a178433a81d30932125c3e593588ec702b42f086750ec6104c34886ab11ea21240f5841b0a2e))) (q (ReplayFast.packedGroup 6 0x3f347808fa30c8613ac61c8fb2815f076c117861124e644ec05e81f10592150c15682d50cda1c5c3018813010e4682022c0af01860be402243a187ce0f6c53742f9a10a087e1f383db14f50116a6f8044831310bc1d282f6808b02bc06187c7210a100c10f93c125721e643ca80450ed2391c85b4045a5724f043cc869f2216421434380c92a6601144db8189263d087e8428473089e076c35287cd043e1da435788f311ee23fc446881b115a1fac3f6882b08fe1cf4379833505f21fcc4f882c5232210d412583412dfe0e8466a49f193ce11cc34f959113e25aa415e831328560b243ac854101de5bb24f8c33517890be6ad190c12b22190c305905509d626bc857421f8fb21f548428473019254cc50382f9136e0b1c98f82110c1e00e472a40c38186087c057908504ab0f9c1e88a80843f11cc34f844f2af21f74b02813d032245fc3b840c393ce245438484730d3e113c06193c10f021e14abd82f705ea0b1c11e823b0236095482682110b6652da061c9150186279c239869f0fe655ec10f47698b2212262cb8d10843f1f643ea844f03b652a418991c3059254da061c9e7122a1c2484284730d3e076c06a92b924361e0418991392952030c9e6821f0f6219b4a1586032182101c3a486e685f31da417c40afa10a122434f844f015e0f0c24780f72af21f74b02958503220ef421783a513ce0bda07bca7d07c2323a057c48913d21f1c05780c3255d02be4f3908513de11cc2279187015e54cc4bc86af11ee206c3f587cd27821e6485a82f705ea100c204842f05425afa057d085136e4c7cb0280af080600e476b8f3101ee39624f7d21b080643224f4d2771939122684284730d3e27a41e183bb122a279c4f78a7d07a6122452849ef922a0f541f4848917a527a68428a85227225e448a86af11ee210c239869f2af6113c957816328e606aa4f3c4730ece1db4189800b13c71e449e049df87aa2f4a394c8a50c9e235c39449dd8f620bda4e8c9d11bf1265e2278145271e265a4ecc65b272d275e2c59702892753a41d3849293ab0fb441f49d1a8964a323b8c34507811da63b88769023526ee4dd8020939b273408080f91dc92736a0b908e938f15a4693856c8a97532c35745479ce2399c2a390cc818702f4061415d88de152a022c44f03f605740228039130e26dc81649bf8d5e20ec08949b7917a5a8c4db49bd897a5e224ddd04d25b526e62cc85910b2e33f2057c18f0312413405740c381860952057c189089e09540ae80bd03f6197405749ad8d42039c4d6828c936f4c0c0ae49b1802e26b62da93f88463030c11882f4934b1b8c2a1922893435994658499f91fe2676456966482f3060c0bc499783f61ec605e87b093230194b4c498f98ca316c1e289d8931b165c54649898b463f2a4c3c2c505e125ee350846f229a08340c4828c92f316442cb8ce292df10e45b7496da01a40044b3c6310b4525862c88597171d25561e9943092a30b1434f84710f12442c3ea87d912a905e60bc8020826f05e409b81c8862b18c418a4945a09a10d218ac021062a529249ac0bd015e19741bd48e180d60082462c44f141523069fe92a08437086c81848bd802200140ae48b583463da210ec2cb0439203e06f8e408f67203c482457b816e44c4ae34229aaae121411497270af50d5643b843908ae0b0c1aa882c8f63030c010422584ca47f2111c223044a2082394c7bd025a381a090c7b1024216e2243c8ff115a5aba1cfc63d213504f60ee83ed045e0d1471d8a4d28aa507c163813d00410d8e93d8f5686b31edc092836283ff1ef40968362802b07fc00a839f06b2314419c8c0507fa1ca41978c8b08c60ce460283fd090e2c9ca6d88472286201cb2f87891a3a2e7c6b791fb04b2335a1acc1ff073e00544a28c8b06660d646024729a31634921acc44706b10e7e00a8cf9066a322ca578cf91a4a005419e8c05066a322c19d8c5103fe15e466b845507a21ca459386752a8e5a4468a839f0ede2e7cb4282de8e530b1432f80d7227247244ad88e12c465c0c5cf467987fa462a1d7c46928dd0e561e8954686d30d0c1e5919686b30ff4a2d4311875e1eccb1840f5828a3e3a02cc175026e016200ac1ff062231441b4801528a22c9c1ac8950802b03d45cf8369062231440ff94af1916037400a8b2712c23454aed86350c72348468486792b4e347200ac0f5173e0da4a578c8b01ba20140ff949f273a32e40788635002a348207ac36903fe0c446288805295e4d04a3a8d1d01ae34542c6839501ea2c9a1acd20d0eea02d4161872906b22e7c86b8d1c86b3524465c944d0f9a48343ba9797284a058c1ac8cd686d30c446928369117a2c9c33a8c511a3a22d42c8965f126a037c5cf48bda8ee0da200ac7c700291ca606b80dd26822e7a1b4cd2519f20c4462881ff06d21ca459394db108e450c4608b9f08b222f2460c729164e536c42488a50cea10ec462893501ae5e6498f817d19ad1ca621d8729118a1a8c8a98d1d05be335c34796c308aa3454339921286d30c4445a831118a20da4394c8c1173d0da6645831118a207fc3519153255e4d04add8cd702c6035c65c83d1120656f47704311a84e0c4207ac0f527390c463948cf906222c9c1b4896128ea34524b0cb9f19f210f4a578c8b08ae48fc68e43698e5233e440281ff03ba509495c92af2682) (q (ReplayFast.packedGroup 6 0x288e10f80f508061e843cc8fd11f663f3c7e986f1066a0cf43a7871b2aa21d02510d34101ae26ec06a8303141d234e46988ad143b1b6457f49dd808a1a842c289dd136928563ee83bc93bb5cc44a388f711fe206c4568b2507b659943de87eb08ae1f348858ae8936b011457b499d8eea5a1a2c2c04516410c0e3ba84cd0b090a6602289b5053216442cc8cdd1716259c586429993ba01144da8303133a1a442d68b090cea1ab414c88f311ea450c4248c71142a25f4bb9894b024a33ac54286830c56179c78b869f2215285664c91fb191e1e0e34f878293bb26744da8b88933b01144ee845912ce1abc85f88ff133a2bca4eec303008a26d455b86af11ea23fc42488ad225a2dbc094849b14963b0c5bd4303936a011418185910b3233746808b8b161a19c42ae49678cea1572181c6a5136a0b4c3e3830313d21abc7fe90250532168c3cf87990f42151480b901d2022243e3a7871b22f2243c3be4303808a26d4b9886a50d3e0c0c4ee85a30ede1abc4b382c508e21e24885878b2a1224bc8c895790fb20c4c17a82332a31277634f86af11ea259c42482c50f12442c55b95790fb2571c4ee8b9086071a44b8186ad01ae23cc8a187f70605284633a8b08941b19d43388b04941713bc7f94a0996765e6c5fc49f981ba31aa4dac9b50b22166468249b593f216b402286a5136a18ac3b09340940710aca3449b58b5a1a840ee89bb043e1e7c2d18799255e1a0c9e0866d0c1e1f542ab89b52dc20bd24ffc4bf018e15aa4fcd08513f106264f3817f0d421f74abc8dfb077a108c0c449f98d4a190ca6f848e8c0f181c17a49f59eca170483d476182fe1a843b0928e843f537c10f40ffa11e3cac07f8e5293e3183c95749ef8e921e924eed0a9221611c418995290e924d824ddd4df080603d47ec49b795ee126c64b4997818e5a148fc498f897214ba4c4c989131e13bc820498f9fda13f471649899fb63f8427b8e2a92df077cab1496da0ae00f4241485393760304010475787f6466a376c2c525851b8e22c966489bf1d2c3d487f30f49123e20180f51f990e86227848084ab1a44429421f81ea100c7e541f18eae03de0558542808b1a7c22780450d0a36e407b8a1b0c5637e40a3928d13a212dc0fd80bd02f24a84a1a926d09be265a07ac1f101e903de022868501ee0dec05e844f24ae4a2c89c81db0d3e16b43368543279a1b8c164957906a210d423884030d4a087c0f88fcd0c5226e44c4421f92f21abc4799143043d03de227869f0dda011207ac48f01ed02163cc921a808b113c022808501ea254489c83a104a9259e47f88ad16be115c19a896f08f90e86b1183b911e623fc8a188ad06062d7c22b833508fa10e41e88b6f0c462dea181c9a905cb5e6c641429991e6450c4d48b8884ab588c1dc88f322862e244d48c70843f2e240c9c9a918d647ec62e40f5810a01142278951032603d20f8c48f0741064e1e182550326087a07ad1392c461a7c35285ef12f20ee4479914301ea07c4abc87dd0f321e5401487e51fed064e23687dd089e076caf18e3b107e0b1c0c9818b004107c60f889a914820f545b841f194ca0f5462e40f5a01a400432185210a2a148c28584eb202a3f9c71c8ff30dea0a6438e9301136502164b38045089e03d40f88951010a1a7c89c9623077223fc18188ad2af21f7490d81851bf60b943c883bd085e0d2c12f89dc92cf011422780f503e22544042913912cd0c0e47f88ad08fe0cd41814967ac460ee447f88ad08fe0b9419a83f50607263c5af41f181ea0214022844f2272588c4b3895103e21a941dc80f111fe0c0c78088ad020211fa0f8c6a50d3e100cabc80f10ed207c24b3d21b0c4b100c7ec40f5810a1f1c4f480f522721a944bc900912ce3ff207ac08513d21f1c022869f089e1a944f791391faa100c4a8957901e225e40f840af845e44ea042c0452272588c22780af12a20ee447f88ad010a051489c9623089e0b9411783fb01ea29341bf92990e160bca1dcc6af0d56251c2cb8691171d0b96415847f066a5c1cbcd8bbe810b011422786a5227202bc4a880f1271e25e435788f710360b9404283b91f96168c3d0863120de3cbcad980f90f623b521dcd0c112ce42e2042d38f028a113c3e687d50fb255ac3f587ed04ee10bc3db873d2972562c11e93d106261e043ac85411c121e942d18631010a137c29742e58d4a44e4227895101e24e3c34f82e512a652148ae80bd0f62196c0bc86250772137c2d1902a85cb44e44bc86af11ee206c0a281db0f9a1f543ec87eb04ee1edc4b687f505ca52124b6c9790d4a25b2057c04503b602bc061c69f2af21f7490d846d063a03c43cc902b2a1a030c7e586039e020be60808fb281870d141f69062815f0be402286a522721a7c22787690d5e23dc47f8951103622b4078847f060602bc19a8407018608bc0f8880308560bcc3cf8f07074b320c06f8b5e85f301143529139089e25e435788f710362544078830305f21a7cabc81f124350be6181844f015e0be2181cfcd1f963c0432185231f6603f471442f98d3e101c11780c303e2200c21582f30f3e3fec7838fb7060631c20f8c7990f2a1e447fc8ff51e0e40ac7db8ff70de2190c92084eb18723e92061c22f0d3e4004a0e87ff0f2610ac89d40af8d3e1f343ea87d90fd61fb413b87b70e7a1bcc057840704d2) (ReplayFast.packedGroup 6 0xf9411340578312112c0828057018625440c4810500ae030c07880730d0616b434f81411b623c4c33685571d5a03e47e241418d3e1dbc34185ad08961e843cc81411006094c11e87c12cb10506215842d22da0bda039c0c303121a94078807320023c4c0808fc480e71dbc4ff81410c5218ac0c5860f0c161fcc3ee8253267627bc4298099292e01ca0c5c69f2056024c916806529d5050634f85ad043e094c0ca885303160504b1b42538fe60d6210fc7c1137906562d6861b00de4a820c5c6830b5a214c9c7814112de024c8dc85592059030e0c486830b5a077435089130cda14fc80d40578312112c2ae8951008a157428186a5020a5ccc07880570c5218ac1dc85a311e623fc7838d9d228622b4061821f03160cd406e80e12252291a061c0450312112c1a28e3b01860b1c1e197392a19062e10f888b087a234a02bc0450aba0624082818b01e2140cb99869f0b0a1f543ec87dd04ee015c10f83351f8a0cd43d08799032a50d492e95de843f094c4b3821e84a72d445aa8aa508aa0e520cac50f2366543c3da966b177e5e6c5964057a0023c1c26f8ff90fe609a47fd8fa50e9e1c9402b83090efa248c4398253067a3eda0c5c55d01e201140c481050b5a1a7c2c2861b0316143c0ca8e391e2603f47e2418b808a1574281818b2001140e2c88597171e259c58941958b5a1a7c30d92a100de1e7c3cc850f0a0655e44019561085644ec11d80cd002e06540a6971522a9062e08285ad0d3e186c950806f008a15740c4858501e2112c6ce85c32af238ec0c58795209a4cf4a8645c380de170c3ab8fb7066a0cf4b8389671575170e94b8195002e0334a8645858d4a168c4dc8ff48abb0624225804503ba28040c4804508f71a84225934108e6279cb51962724aa57941e6d04d05ed0c3ea7f808f27f9087ebcd8ae4820b0624225810512a2041410f86750aba10f40c4844b061e234c5ac9799122e2d44596834507da08bc6f4837f0f6e0494896884b1092236447a8e070c9e4a52187c105043e19d42ae88ab118e0a764a38b98820b087c33a81890896011435281dd020a251c47a88492eae02c414e82c508de541c4898d5d230e261c3b389ab0d1208ec4d6429d843e10f433a8105128e23fc45688f5109244b409297570162062446989e729be184414e833d2f322eda14ec8d308fa11fc22a83c323da245c1178bb6820b07740c4844b008a0414162846f12262772082c21f087a06249a094df01ae15842c2847b13ce19d445188a5115222ac42488d710ea231cbab80b10c220c3c35786ab0b120414327856b0946170c0838c8319a22ff41e8824d079a1f8414e430f90f631f46668bf9066a09341e695bd061d16162b0843d0b0a229423dc47d08f60cd41e88c608b0b2124ae38d108ac3115422b8c60843f062422580450b0a26d42b0876f10a20b14179822f043e245c55089e12f352146b9889472f3621445524561936a16140c480450d42244cb98894711fe22b457483350ac211fc3ba957912e126d62c280452e925e6c55b80450312112c0ee89b514030b1423789dd9aba541c13683271377279cabe49b58b0a0114ba4894711fe22b40c4934113ce589c92a8611122e2b224b8c3d115fd222e55489a915bd2146479914313522ada366c59716250d66854831285331a3c29b858b0b01062614c86cd06b2062444588510cea251c47a884912965dcc092963919d5222e0c48cf08d9b0d640c480450d9a214433a894711ea2124b2a8cf490a301140c48b088d9b33b458185bf8ce2595442488f50d561ef4327885086b3062464e43038cea074c3478bbb016e14dc69984130b7e23aa0c4c045031216445908675060615745cc4303808a0a640c4859116420c0c4b8862907b626d442588491116229436c9665082a1b34aff83592c711b362cb85910d9a331a4dac5970b2244b409296391a2125c62c883db12e221244529665082a465c68c4971acaa3462469c33512e10c0e0c485911961062614c804503120c0c33a855d11a626ec4da894711ea23fc42488ad2b8e44b4a7886d9024a58e45228ec316e526d633a855d07b625f45238ec316ea115424d9547114a26d45c749bb8cea15744dd894711ea23fc42488ad225a5954a7886d9024a29245bb83db0c6220ac6be83f5141126ee4dd8b9291a719d42ae843d16d2251c47a88ff109222b4ae3912d09362d9c0928b612c722daca338a3f0c6235f41e183f510562cba181caf7164210e41ed83031146450cada8ab686071b646c0847b10562aa422b8aa10af22a9210fc68f114622ac8a188c7252a56d4559418991a619d40c4894711fe22b447a88492b8e087c14c8629225a0494b1c83030db21b3466543038936537c648421f91a6062410f8675128e23fc45688f51092595436c83db2cca20ac66a8457180215e4643421f91a6062414c80452682035c33a894711fe22b4479891f0d1e1a84275821f0c6205fc4db87dd2af20c0c31049bb9dce59520c4d3411962234c14c84eb043e18c40c486cd07b6334422a849b2a8e229468889b590922804b1c41898d421f1c4da87dd243655e43c487950f32062484683f5066a0cf45df49b59a320da4668421f9376087ca6f879f1445234e022934101ae0a644ee86290d9a16b44da85850d1e13ac4698a2113ce288c50784cd0b0214d429b84851635)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49f2587cded1b8e3082586c01d12831a7c4a0499d88b60934b7547b382ca0f549e242db952a25fc530401d85b631ec00e899d0f660b6c6888b910407117c1014adf98ae37b4571499da8ee5cca16dc01d05b6162c339899d0f67119435087b2933b2e644228b0e8f67201c56f87fe8dd31ecc3a042db803a277416d8a6d0d3e201c6bd921b0eea304c33986af0dd223d442490d915d21d8c5af493f9d5a1ade05c974085b7007416d87630d6e1a3c49f88f3123e1a7c6bd80e113391ade33982ed17310b6e59d801d0d6e589c16d880720190b6e35b86a5161a1a2416d4b3b93ba034400e80f1100e3ab478980e115ad2c3635286290b462c32597c673161f3344bc28a94961b201c8004b038eda52a2577cb21152a25f465847358e6a55d20aac7c102aa58ca3abc7570c35250e1f08942959702dc05c8aca95af02dc05c8ad695bf5c948064a05834a281209ec44b027907fe1f381fe842f085c94e405188e6014249fc673127d171e34685c6951b199c54649bd900e26f244dc58b1135214e227885290e70fa44394ab386ee561a462c3fb1189050621c81409537277400a4a9388d253d21fbc3f70f8d0c161e28304883f10ec20f45c78ce2171a547c4591a952a3632e8d7e95130f54b524a6f88de5652175c44b05d528fe1f380e5065a3902101c0e50a2d0076101801d141f16446884a09887a1f2a4eac675087a089a101c597003b28fc00e820308b2268685f8c82840728fc10183351411080e51f801d08b21a4435688f32286080c0b188ff115a5c0c0728a0f148229bc3ee846d134227545fe4a6f8d221ab447991431af25c0c0728cd0941f28fc00e9703008b039454a401d803a2d7c51f801d1496115c0228a0f169d298e45685bc94a30f4423f4a498d225c4c35688f322862a1490b8cc2948f1a3c3488b808317117c0c545418ce619c4547401d803a31ec00e8a3f008a310c1968540941f10ec522401d808a28fc00e8a6d190619cc347893f11e623fc48f88ad141e304c632843b2b4100760228a3f148e0074624832d14010076339868f003a24fc21d88f311fe247c4568a0f066a44a46144a47952a19cc347893f11fe22b42de8a60803b115c339868f003a24fa522c3e72f012906198920a8b7b115c2de401d803a23fa51fccf119d65c4c0228c710d1e30d435488f9106e28d605c832f2bf528ae47a88491612371c61a4a0f8d4255e4b028775141d288e4bf8c30944310eca714a0f81ae226a505c4b90095282633985409403209c54a4541904e2a42167c541059d27fe0818e28847308e438b803d057127e6943822693e30adc15e803b012501c61628070877b1a7cabc87dd077926b60c887dd0bf910ce02789ad0865279e01d89e693df376488749e78072293469f49dda84e01124a2c87d12892736223945c938347ac6de82f284b7360c16282a104b6261c8b487b1212a09da4dec781001522d645a8f8c930326044e049bb8ede59ea44dc68f28591cde3a4811a8017119c00546e98d221aa417688f32286247c90b87370dd2318239bc6910e6d03feb4a80ff0212040470c47379352485c62f464f939a193c39b8f2a80e3098c44d807108690ef618f83bc936b013c6a089ad8eb6356244dc34d04ca226a4d5c7bd173525460708b38929f3e9c7dc827b1f9915f66a495a5030a15f2381c7032cb524d679680f91da5236634f9578911716442cc8be890e70f541f08bc690a7495c3d8483b8d5e20ec0864851845e29348ba47658b5a17943b280928bcb00f401c85e48ecb018403294348eaf497430e47259e1e3f0407e8e348a0704b47af421181ba140a00bc01700125a8c108464f939a3cfa2e1d3b30c3517060d38e1a80d301a402f82bc85b7119435081dd041a0b6c05586048b0b0b14223943f233115767ad90090b823f7a281c0df1905137e117953f22e911eeab395d0860719cc54842f181ba03845234253aa9e094c70c81031d19094eaa780fd01f2384211ec2f70e1e0bc20c4c2c7126905062208b0880af116419a94531351011602280570312094c3b7823d0dc2050211ec18904a6244c350876f008a112c10f934108e6002c11e95e524b1094e02280570aba10b40a04193941640520c5c0e504a90506078807389663c4a022c189008a01cc6ae869f2216094c162844b12a226ec32f40c18d4205fc0ae407380e6062402b8303028218c426f86310ede4d04060818b04a5050603981890c46015c02283590d5e23cc8a1819302822e221acc5910b323372181c04500e6062402b83030c62050426f430380ae25e435285a30a060624022814186b211ea039c189060616140a080728b0b062418180450d4a015c4bc847b0a06168c31484de8607015c181850f8b2233c2181c1890d4a015c181850f0c8616741ac85028a1f015c0c4835909bf03c42598f088607015c022818912f21abc47988f52286212444e8303135211ec26f430398d631b4570830318d1140e07884b31e0d137e5c18aab1482253c5bf44b3896627e45c044b381be03845a9442d8d3e528a1e6c9f125710ee60a6963886b31a7c3b7844b268211cc95796a300ce589cabd83cc85931efc13b40c182fe2764a61876f0b3a56cc2b680c1271e112c90f88530856459a10fc2c90ec9062e2ce844b047a12cc3a39259285614ca060c0c101dd041622593048187) (ReplayFast.packedGroup 6 0x235c4468457148227ac3e5840d167e2dbc0a98df316f5054e22783ed02a5094e1688127207619cc00e8253002a1a3435588f711fe210c40d88ad2b421aa437383e715d22bfc374c6a322161f3424a87eb0fda4d04957873d0de6039c0b183b5075a0a940d68fa312da3aca373c127003a0054339868d119e1aaa354d03b0ce62a0a129c2d1024e19cc00e82530d1a1aac47988f522862124bb88ab71b8e2d3a332c4550cca5e621cec45713d50b46339801d024e005434686ab11fe22b447a884905a20b1423887890646092c1ce8921278210dc22587cd255e058c1da8709136e252c57f439d8ce61a3435588f322865dc447a88492b8e2ada168c673003a049c00a868d0d5623d442482d12b8e2ba2168c45705a22c842c5890685a319cc3468a0884a72e7c5008b26824f1aa4093825305a2007400a8cf10b2e1abc47b881b108623e441b88f3111a1a8c3738c7122161f343748cc302d20f5454481ad2bd61fb41ce86f31d651ba6351910b0f9a1e242cb86af11f220dc23987d70fb61ba4226930b186a0b2c893835d17c91ba62cb86af11ee206c42188f9106e23d446b889d0ce632741f08bc7186a1fac3f68cf50172449c3db873d0d0a04fc6fb88eb17ca1d6c2518259297a17ac191952f01ce16c4865823900411b9e51a8c348d530074168801504a628aa168c1270ec6049c3518253127e11cc0ee801d0dce201cb2f8d7b0f0a1e0495c87750d52111446a831905a250e498f46e7824e094c49f86e70eea597c9fb86a98ce6165c34686a911ea2124479891f161e30dc9108ae88dcf049c3518d7a89b71a8c239956c8537016ca34425384a6049c00e8919089e24843398a9b0b2e1a3435488f7108623e441b88f3123e0a6c3748cf118e2330c26d922102d20f545f287750dce0352374c6730b2e1a3435488f3111a03d46388c9d19860d0c0b487d308b60e6a14dc919089e24843398a9b0b2e1a3435488f9106e0a6c09e8cf118e2136c5f2429b9232113c49086731536165c34686a911ee206c479891f13da33c46388c9d244203841f087750eee1de400c93c10f9a1fac3f687b90f760a6c37449198d4611cc0ee9341255e579448c805b11f603ba02dc2c700b650e248cc6731536165c3468bb70d510dfe0b487d31231094e22386731536165c34686a911ee210c479891f024e1a8c00e8763100e35eca2d877504a6035cb43837e84a70f0c95c931f02c60eb4a1c92b3035a033403a825286ff201c95c87cd088e516c1e187630ce62a6c2cb868d0d5223e441b88f5109223cc44686a308e62c8405b8bbb1a6627dc205840d15de0e6c9fb8cd0824f0dfc339893f0b2e1a3435488f322862e240938cf0961b12cc6fa493f803a005226dc07b09b50dfea13801d002a19cc2cb868d0d5223cc8a1880706fe112447b881b11ea227449f8789139659243e683c3161a2e645a780b91bee1d6ca2f87ec961b19cc2cb868d0d5223cc8a18df5024e035c89a8b2e927f007400a86730b2e1a3435488f9106e23cc8a18c7317322d7c51a8b4e86ff034449f8ead024e2b5a0a9c22f068a2c341bf8153173531ce9bb8127190531762058bba945719cc5154c5782c617c498f80d7053128ae3468a2b0d5530e60b4816716f504fe0928151027e06ac0b1815c986f19cc5878b208dcf112c49086a308e606b40d58075024a1b9c696879b0f2a49cc8f393c0980b58ec9e0418b8b16062a5fcc43306392fa61e18676978f1ef4b5c4bb791ea212464e94f116112e76403935097271cc446a4b5b85962d6a5c1c88d1be52c361a283ed045e0dfc9f08de895071a3422b87ca8acb0f8c4154525885e10941c1435d868a0fb48d582a51b6d0c2618492010eda09dc13695d286130b14235844f03b6461c17980bd00e210d419080e90a490a6e35388f7108623e443a807b066615941ee959706ba0c2414d44df82d21f4c2fd41e7845e137c0f38384940b117ca7e401d803a2a4400e89dd140a2976621833b141e209a524c5ad216528de03d83390a952816586801d19d5280621e86750d2211643558227140a395a4d9c4590876230a41dcc9129e22bea390caaf1bda2d9a2f6ca5d299a28da00ec59713ba17b400e8b9312822e0c3478a8314be0cec50045ed8b2e17b2384c3cf29f117b652486a1003a1e0c88587890f9a17b447e89dd0d4211bc1f388270d5e0cf447988f711fe223440d88ad0fd61edc39084552ca6103421b903b250e2ecc40b839b07321c24a9780e702c6092c0ae82ad064608d4aaf472193ba30a22f6c6a122161f343c189410bde2e743c482fd0d4a02e466183d50d5e23d447b889d1086206c3f587ed0de61cf46788df70eb61d743d285a309d62edc2f680d701fa4b7498f45ed8a6e1a3c35788f3123e17b4b43883b0e4626cc390877c976f1abc479888d298e26fc06b8eb32a464c7a5cec94113ba30d25cac3d5087e0d0c096967496b307c45ac85429727537c524ca491726292a40bd209102e0c925c9c01d0d2229244a0878313ba165c5c1c6730d5a2dde54288ff115a2dd6530843b2f322a025b8c33b16d710eca884b618f0e5882524c9dd14922c342cb8b4f11fa2e22524c6730d22165c35688f322862c343489217003a1e0c52495b519a12d6e2349248959f02e45674b59859a0c8a5a8c68f17312cee21d8aa282e710247ec817307ba)) (q (ReplayFast.packedGroup 6 0x2f1c154868d03c60cd422b928b15be2a545308a990b22297a56fc68d104e12442c8867115bd30162c88cd0978f00749458bc694bf10ec52f4bc79bfe53b252fc67124250a6e19a845703ba297c5e389dd05352f1e81d847d1156231c2e28b20976f251c5904b838d4a19048064a5f94be2e0c54d429b88e61a8c14d92ae97071a3421e8675066a115c9084a5f887a19d419a845708fa213c45288a71156212442188c72eae251c957816314be209c1f39570965f164460648cb928e232ca9a4b17a6d65d54a424b0f88762982580c67523112bbe3b795be95bf34649458b20931711644c54a89a28a5dc24cdc1dd08e6035495c934113364aba541c8070f1235ba2b8c34308b620b42b849af8fb61f5c1238656912f455c44b96a489073ecc7e78fa3090626bc7e44a5d88d21e24b4e8a2fa1960c8a1b6c68306d928ae4039114941f201c3c4977d08e2026c92f8a09884a5114960832293f31c14936870b0f4527dea3d93f30f45209681c93f326e6209484f96cf2be115be940856e8caf15ac8ff84bd0cad276e211933493a70024002819e936f114421a499b86325b624b6d05f1cdd24fe02384c691ab2d3446a8b6c92335a7c86448dd82c6092c76c43b7885610bc1fa83b6869705e4a61413b869604ec46e490788aa230a46ac221167915be6e6947b0add0d562b5856d097e14fc01041e590925dd40f2864b06a9233e34a86971a3520ee1ed883a82c3580c0b095029137071430781ce907f0d14b22473588da47f441f87351005216e09c814900411b0e2d386c290770f945e7482f90164834a2688cd0c1e1b22178c2f114d6037c51e423b84760082009d4af002511e619b83e508f11ba634994b2827b11844038789027a272a079c0f3284e1ba2410c80b26a11de634b87788dd303cc54f8a9128ee202c37440f3953e52bc07948158cfa179a079ca9101e62a122bdc46d033a200414187d70fb61e0439b87a881e72a7c53680f314960cd40098a3b0af62a52079ca6d03fa03c419a80f28ef31dd49da473385120672390c4250596545236fd3eb2f25182636f84e083eb5cac90387a88027201406a92b908e6077434d86810c1a18242d0957b255e4d040fa860f03e2004a2c2d25b125e4fac2c2441fa42a039442d841e8e130d141c346e98aca4e82373c0292306402236fd3130d9f1ccc95283248d53100c83c4565817202dc51744d78332276a177c44f05dd0f56a14899c824f049c03b801d0d4a0aa41ea8ccb19d634442c886af11e623fc44688ad0cc90f56a3b812700ee00742b283d509ae5cccbbb88ff115a23cc446866519d5135e03b812719950f566648b1719ce0f5422a84d713a915960a993dd2e6601dc0938ccb2f0a2e421f5c34308aa1b645c188a285a31064323978482a7049c00e815307d64abca1c93410d4611cc093801d0dce1a1480781f1180a150a0a9c153003a01dc68a8b910dbe51dc6754153824e01dc00e97331a2a5ddc47a88490e425e1441d41278d9e054c35486e92516588c00e80152eee23fc456868d089a4c2c03b82d118f6049c165835d0922159419d8bac85a31b3c0a986e92516588c00e82d100291bce2de8c428d9f1b3c03b8cea8dd31b3c354815300ee33ac3748ceb024e2972374c6e91156231c50786ae8dd332ac1ce8c7a8dcf0074352863d00ee1f1c8048d130f7a32aa18dc6d106351aa603b8b9100ee1aa400e86cf02a63454945962329fa116467543c188da200c90c83c08d5301dc00e86cf1a2a1aa460497130dbf367c65546cfa8ee054a284c5910a11135e3478d0e86371e1418d415380ee2c6c3679733003a01dc0a98d152eee23dc40d88430d1a33ac1f389d508ae1ba463d44d589aa135c41046cfae66007403b81531a2a1aa6bbb88f322862e44bb88cea89230f9c907415382a64f741f5d733003a01dc68a977711ea212458d8ded1955054e00e80771a2a054c1f584452e662e444039649140a31ea0a9d733003a01dc68a977711ea212447991430e4228146fa8adf01ae201c3c48152883311743e98490882716446864411816a3092206c3d9087211da1bdc843095e06aa188cc2b1b8e2c02184c0f508063df2129c32b2c2d054e32f9135133504f6a09809b084a0eac191412788d6113c0ee82c5061101e61f695ee80ef049c339801d00ee005434686ab11fe22b436f407780ee094c0938673003a01e4628868d0d5623cc47f888d115a04f43328c28827b04f4339868d0d5623fc45688f511ae1a8c23981db07ce312460985370f1215945d98259297a0c8c07382cd06ba150c61089f9178e106420d8c4d107a1a148af413d8ce61a34355845711ea0f9c3e589f91892104c208928b0a6e5c4441e40798ce6314434686ab11e6450cbb88b4e80ef054c339893f024e1a3435588ff115a23cc4468253089e007449082d100ee19946324077803a19cc0938253127e054c168844f12421a3435588ff115a23dc42188f5113a23cc48f83e708fe274c64185370aca2f1409e8c5b13d6105c20c841b107a16a42d58c57035a01e407e810300ee226c14c882f1bee23ac3a78723102a1be436742d18d1a1aac47f88ad07ce0cd423f4153927e049c3398253003a1a3435588f322865dc422781db02a62d7c16286ed0f1211c48c8831124121964497837a82a71a3435588f322865dc447f88ad11ea) (q (ReplayFast.packedGroup 6 0x5c4c2938ceb045e062c67842ed8b2e0bb2293c01b045e03944418b9113ba149ca35488380362e22072c0e500291b763388d20883f29845008adc81cb08bc36e8883116a188c4778a9b01ca0754325867516422bfc20f8adc81cb40eca60927f065a039462448efa6d622d654d88ef251622d4348867514762c8451f8adc91df22d4348867105a22a6451f8c4c916b1a44a6086ab01ca23fc5318c4891071b7411788832516284422f851701ca33c2441c69119e248548a188f310bb4a5467a46dd845e006c36e8b9e8ee319d455b46dd97122774b8296f70c8722ac46385c51731149e47f88ad077316f45a7438da4222c0459d43118ce22e6a172c31119b50b463388d18845f032462d422d845e385a064c0c92c1a08b2154c85b039d08be34f85ad07724e3c0ed868527724e0c4ee892d0cda12e442e422d80362d7c63880c905ca19bc33a915d15d1079e0b884188193316c00d80c914da2d7c0f38c650d221a944228c830552059c28441e788ba268207fc16705a103263b8801b01921dbc4ee81e7201a2e0c2ce87a90a4e03c407f41e78036032489c8a9b03ce1b74321822d12ce28c2116c68d1402059c2848ae483cf006c35280c92272079c3b785451536277416986af11e6450c1c6822d0c8240147fa87990f42401c4879002845b16ec2a282d30b3a12c47db8fdd045a29b47ca9771045e5c1a1c6cb53161a29920f3c0c915361a344ee86a50c7a5cc435588f301e2450c78484b316be5dc417840c981924a2c63881e7071a5c345008ad0871b03c477f838d0965032606486dd11060e32321c59116ad032606486a50d5e190c479970d22861a446388459040a0cec74140c98192049c51e8a5b14d25bd45b5488386762cba36ec59118d5190e7dc8fb70b3a190a064ca6500ee31a200dc01b01924f7462d40c98036032463841e79462296ca678a6a82a71b74b27401b8036509c4bf401b82a6006c0648a0d124e201ca03801b02a6283406489272ae64d046e480150d1a035c3518d7b0eea201c0f38acd15e623bc2c8888284cf02dc05a8c1883cf099c7d88465003655ec0f38ead049a02d460a4153916a006c0648153153627743518a2314e228cc33a868d1af6201c3ba8a7701c2251c479891f2442315ca9a8a750a6a29cc3b789bb090a31ca511c01b019222d40a98a9b12fe2bb422389dd100e516c95c87cd092a288a576cd7715ed288e1e181270ede1a9447b881b0fda1cf43d4859d0c8243dc65884cf194d25fe00d80c91939054e511913902a5249e60b8aed12fe326245aca0d0d46032400d8ba5124e35ec3ba8845116a3084a678cb0974b305c5768abda99e3262511c76314e1283600d80c90ec63272493c6a505521a3444248b5959a2bcc2688aea910b2bdca688c20834f22d40d481a71ea11076b13979285930adc01596da83cf2f3455e897f174904167108e5b034a387202dc495268e4f0200dc885284e032402d9085002a221422586a308e6560400d959103ce11cc3518105161219d434686ab11e633c42c880e117ca0ccc61594c700fe02c405b82c9197e249c65e42c98fa61072082c14d07f608bcac781052a4e34b416447e9899e54d46e287750ca6288a0f3c44b0036564435184732b02421400a8a0d161231fc199868d0d5623d447b88491036330c3e98be507f6079cac787b70fd131fe34686ab11e633c40708c2b00ea330c3e9841d1a6e2f92511c7012781221602d888508e6463200dc1dd068a0fbc0be801b1c76358498f80a922b6097c07748858192016c35184732b02221467848a1944633b2441c8a1110531f63a3954291b7199c46d4237846e5cd2411c82311e5016e9ee805a91b71a0c46d85ea98e71a941cf833314b1315e2c880e10b0530de23993c889a3116c2684b1d963a5344622405b81921a8c23981dd255e136ca348cf1186e277402d4c37a55e077461b94391c7611344424c3788e61a8caf2801d051e2216584897f1869134619782c30d1e03842c89275110a220c32488c7128d1076446887b06660f4c7cd841d09a1228646388a122821a9a615c59101c2532c4a34c258ce24a2c67a4bc78b220384a63499d8b325332322c4bf097a1912477caeb133a2af2472ccab00ee29ea3b8c12714d914ae34688e48777061c99d419188e6581446c83bb0fba06443b883ed22fd0a6e21d832d2c2d032614d8c5b053623bc23986a3178e5604536838d024e0cf4064852b17892f1e4778a9b08962ba421e8d7711ea23fc42488ad225a245cbcc8125178a319411783ed26ad23be23986a3109e5604609833b0719213e5748c13299e320a1c6ca6d11de320a14dc29b066a0e3447f88ad08fe2f1c1e89573192d0e3614d884f066a2f1c6128671071a32d2612cbc72eee421400a4bc794f623bc658484f88ea2f1c54d928911a622ac463884f181b19d457b484f928e2bcc4278c1a978f1a3419a845716022bda39dd3652ead1b362c886cc8aeb589c930430f8b5a18ac0bf8575061e4a3a14dc29b2b761cea56fc5f51fe51cee56f8a9b0d1a0cd422b8b011642164439d80e12ed21dd4a6383e507a24f040588ac9178e2bfa56fc33508ae40ec23e88a51156212446385c514bf3124a6d8b2085370a6c52f8a9b03c60cd456f8a950b221cec07097690eea531c1f283d1278202c452c8a81178f0a0c3084a5f8d4a) (ReplayFast.packedGroup 6 0x298452c833711dd0a2e00e8a9c849b091403c801d024e14ac2a08564848b01e400e81270515030e0938a4a80f30e7c34880c300f25894945824d0d5623fc4568353008a1e24122824d14c22a1451d844308b2530423c80d7297a2962122c69100f24a2c12686ab11ea2124479914306a601145409279048a049454e853d8f121a0c34f92090faa1f64123878b06261f0425e91ac848b29841228a3a873f01e40068a4a855b53cc99740c380f214f42b98353008a003429586ab14960a2c54294c101ae116447f88ad0f122dd4a5e80c326d2590415682630649030e29e903b01862962145c00d06a601142958a4b0d4a18f422292d727ee516c403839f0786272c3e694f30a7a1aac47b881b11e6450c54087ed24f20a2c52a457380f214f40068353008a25043c18a4b0d2215965bb86aa8a7b19c454c435d98520ce45ee407980f258941a980450a7a0f9c2b2928b26d20494b50857306ba1e0c36e45738d220f9c9ef81652d4211643e5843b18521e0c62845658a7a0f9c03c845914021a441a980452076556411388c315fe1e0c45b453d80f258941a980450a7a4a2c9b4974d024a1a44bc286ab11e623d447b88df11ae210c6618cf50f0633e40b3968122d61f8c6fe453dac4a01e4260c69107772c24a688c348357058c50f4079801a0eec9458311001a58941dd9369024a0d4c0228b89169e0f9c21d847117321a3c3558491044e23dc19b845510862cfc5bd81ab04b2058c03c43bb801a062a1aec6910ce25d3462689b319a90a5e6e8972085170a2c14b904505ae39e218ec68d1175069e23887f30faa069a17dd2372db90ad634197892f1a159c2d78246854b37442ed8384851f592c47a422ba3be4bd20d3d0cb2a51069601d96f8820b069c082419b885e109402ad74f2a7500ae0d285c0801b0d4c02295a30056049c11585ef03ba0d4c02286a5001a0c749a080e701d2097402a844d2516544c1ae82ad0c7a130432c90ab03e61e842d1910b092a14bc02180ce80ab049c12e868d0bde1a9406885ed0aca3a5c74f879f0f42168c7528ea309d61bc4750863d0a2a142c29185bb1d363a747058055052e22ca006c02b045617bc1a98045033624542269341255e039c959800d1bc207ca0cdc6a50a7a0d4c022802b024e08ac34685ef08de077417e825d0d461e24885849526824abc457963b29e6039c95988fb0a861dcc93085ed201e15943448e9f1d4e3a74752819b0f42168c391899504e23a8c275891d0de2242212ec591131905560318090805700ac1a9804504ba0eec351910b0fb64abc17d83b5075a055452e425d80561a0c1a98045122608ac2f7846f0d4a4a2c29e86a322164d0495788af201e4acc0cd80e7001a199c46d91e70e3234b412e828f2c6e024c4f8837305710a3e13885bb0bde1a9432085d909d61674152828f11ea21242c88a5e854b3fdc7ac92711fb9066eae48425033508de217823721950a3e6bb82358b222c82015c353008a4d04073846f0ae60a3c12c83ed00f20a9411a94d300550a3e2b993f70d4a08ac2f788b906a601149a080e9051e18f415a84c10d46442c3ed92af23a20eb44a78a5d18fa222a15ac5890b3a1e8435786090132400c47a8feb1c62212414b84f7056915ce352822b0bde22e41a98045268203a4147863d12261a342fc84c12e621aac35187892216016c95788f3200e1f347f5816311be15cc6fe8b1c8bf303a4147863d12260bf42ce879f0f421e6430490052e5a401c351910b255e2654a7992b3123649bc26489111d424bac7ef453d86a6597c0224245888619d40f4419b880e09140cd44c18d4a18f47fa42b594a62f7c5f595f3158508d611a82b51499107e3519608883316b40ee8683216614f432243b9863e2de4a8c430b84ba4522037c06f00b508ae00a8353008a00744bd86a108de4534073820d115e008c004854505fa0d4c3c4910b0fb21f543078619048e40148038feb0f160c2c3918313132a130411f891b1fbe3e5c8d291e91bce08ac2758e6904e20262185c6f90df63f7c8fa8f96813f16b4b234045808a4fdc04f424d8cea28ea04fc0e5013e0114233880725ae575c00d85ef033208bc5258a8124f205c48a18f8b11e609344f0977681ff49e40b8914311e65ddc3238418815f1abc2c88a94813f0394022822f00364fdc04f8a050cea02bc94580ff15fd02be502867101fe335204fd3f7284e17bc0cc8b7b169e0cbc0b48f7a808b006c117809f015e0c2c52580450cea4a2c51d430b94962a643388045808a5302057ca85013f0394117801b024e1a3448784570772059c5028d710c8e216442b91431102467c45188f30bf216f452089e10e764a2c20f876f015e184416080b1066a545c06e8bc7013e446c185473b940a22d457797308773243c093892725161dc4bbb88f511fe21244568a4107721dbc59f873b156d249e487812706225ddc47a88ff109222b41dc9139173657cc55b43b98772243e5c48a05184a2842477c68d0ce22c3c90848b588be35c48a188f311462814a3c974d0b7a3132441c32b21c11bce19792748a4f0d6c0e6418b83162d3a072d62501c9062e55b94cf17310396293822f003603945cf867303163472072c52701ca3452293c527045e2594293888301ca2a6c3794757a3661d5a379c22f0de6450c90a8d108de7228c379488381ca)))) (q (q (ReplayFast.packedGroup 6 0x164406f8254833700341fc83ef0786066c0f0c1e10d221aac479914303d2089667891fb198507a634886ab11fe22b4415419b801a0fe40188b510335069e00a868d0336069c0f0d74d0b260b420d3c68d03361aac47988ff228622b493c8cc306ba56a20cdcb2b06221aac47f88ad2b522e220c8c0432895027e04f9528829310ec5d941398c8611fa065c9e1002a0c7435588f311fe450c45680cb17a649e459940cb88fe2cac6c0927908762e9a04fd5af064901e62c8859717e101b61a2818100aa216a017c06d001a00bc0e781cd00621e2409c847100f2216c0cf82cb0d3e54a41918739221501e6033962e80db00bc00681cf068a060442d81e108e20b2c5598145257a01e202ac1e116b500be0068055036a0644b06878908e200c4017809f13a6052431b80cb072601b4b1e938b0e9a2934aec406d80da26244f08bd517be0f4418741498062015400681b5032200bc4e984710f12027c352863b02921d0c9c58a4d2a51064634f889b221505260368078813f1134a4291d5085e24ba036cf992b9a01b40cf92c700124e4a017c00d00aa06d42388031107e00bc31b80cb013e58f499782250e99027e1a28471001a188ca46831d2c1a058c4c497630d5623cc8a1809f1f325734149826523a2442c1a486610cb217ac1bc87132201032e2ec82a4813f2cd48958bde805f00c40068623063a015441f81b50f121a9431d97310d5623d447f8849115a01e4017963d0a42146c3a18a5d23a2442c2ee86590cc61e6c2b380d12a1500be006883f0c4600c47cc95cd052637448da852d0b3a034401783791c76480cab0402f801a20fcb068031013e10dc0174055801a07140a2814d02921e24238819100aa0df4b8595290596032c0cd929b03d1066eb8580791f32353c29095192a19015611f800d028a05240a6878908e21a940cd863b0d3e10b48858ddd0fb23c34a9481a7070201541658715019626245f795cd2a3255820cdc78908e20a140cd87432a510a160068145029a00c40a4960d03d25cc43c4847105fa54e46e894830dde1b443d295290b3a142c068956101ae480c0608b31090508fe00681450f1211c42128377064654a439781e99f3201e20c8c00d038a05140a69731024a58343c4847100620d1431189fb030249ac18e885b0d560784a7388f52dbe035c424843703d22c24a608ab68183145ca60845d1985027e3c484712a960e14292865f2a524fac9c94031a6820034018942b0d4611bcb6980e710b6027c0c880c1011200ec1cf409f806250ac00680e710b60c0c02586a308de5b4c04f8d87011253cc151828d050a16dc8d487df0a4a1e3204fc03128560034073885b06061a8c23796d3013e53cc16b8385149a1eb419b409faae6003203ccbfd1592533c5d9404b83724aba018c00d05160c2c018844d290a07dc842814506060b7c0e794f300820fec8d4835880634d0400682a907f60114181828b061611bc07380e92a36216c02595ab051a00c403c809f0b5a0344505876080f30f0c35194f3092a01e4696932f23ce24f203cce3f131e1a944f0888b061e5dbcb9784bf0b4500c61b98030809703a400680e710b60aa41fd830305160c2c03c80c10faa1f6411f804b29ae0d62025c2a9001a01e4060804506061f543ec823f2e6203a4073885b07f6546c1e1828b0616012c8f08e3f061e5dbc3ec95a32b92069c388972080970c0c3ec95a329de034402584bb034d08fe23781dd06d60d9411f910080f3568c074800d01ce216c15483fb06060a2c18594f3235201e499787a129ba0a5cae4407986060034145830b29e646a415480e901ce216c1fd807906b35c84ae44079808a0c0c006828b061653cc8d480150d1a0aa424a973101d2039c42d83fb2a360f0c6e8976f0a5e0c3c2088359067a164403c89f51a011046b9886ad11fe22b44158ce0861f2f7c5d5935515850aa6006828b2682039c07482a886170d140be83ef03024c7c0e780e710b50a2e351846f001a4d04adb828b089a07dc8429153162e308c181428b801a55cc14542e585ca2c44ae38cfe805f245c0178b0885170c0c351846f001a56dc145830f05be356c3d687df1a5a0c2a187c30f0182356c8d494d724710a2e006934101d2039c42d86a308de56dc145839f949a572219bc78d0fbd0a2e181800d268203a4073885b0d4611bcadb8337051634b48f3839e85170cdc00a868d001a4d041dc804506061f3407480e710b61a8c23795b72b92573429289e10f6e1aac47a88f711fe212440d88ad05150e7e29295c8866f00349a083b9060611bc06087d50fb208fc1368a2e86071a8c885428b849a1faca6d8abf07a22b02060d38f01810a16ad582a30042020ca7f427da14639f413e9066813f56ac315809f018109e633894790b4e4bfa12ec5970d9a1644a2c8c3c849b2ea45d3849b157101e68278e51050a4272022d4810019007605b8410801b0d4c022801d00f22fe403c801d13ba2a6c061844b06a60114162800d033211c43c494450dc2197c219825d23221d9c11582790bc24f6c39c879f005209167c085f51fd101e6006801d06a601e402240c3803a00341a98045024e01e63b786e0803b01e409380c30606007429586ab11ea21249458a9114c2371c51d40c380f2049c1a980450f12150400680c3048a093454294c101ae52f414584591532) (ReplayFast.packedGroup 6 0x8962cb841283cf0cec61440e581ca089411681e71b9231b44508b04845b089400d80e5045a2b646078675066a121c4a38c44845b006c592867507b64d52112c0e5189a03941128255002a37241168b0484ab0394112868d29a2597c582422581ca00b40f3817f044a19d412e8c1d188a251c47f88ad0db2245c6138255175d097633a94cf26aa0f6c656422581ca2c920f3c0e5002a2c94626868d29a103960f380e504ba16fc112425d81ca09742df801a84bb03940f385bf0ce200b43c18c21299e516422a8c9281cb079c6e480e5161109563ee81e881cb079c6e480e5003619c45688487176d0396072833b15b9039633881e7268205fc07283db08fe22944558849118e251c52f40e5805a2b3457980e5067610ec3478947242623fc22a88ad15d611fc1e183bc83cf00b40f380150d1a51e447a884904a9079e0f3801b2ae60054a3c88f71036032457f41e783ce597c58440c98f7a03220f3c02d002a1a34a3c88f51092079c12ad6551109079e00a947911fe22b411b81e715b908de0168af6845b533c6764225805a372455e8c1683d30fd4a5841e786765aba0f0c68d1a323354643858b0686116c1e587d30d4e22541cd41498b1614dc35388f3123e237c2c195bd1bf903962c88af281930f2cb52409f878a2882018d0cb0eb100b604f81e103ce0d4c016801b02921dc407280c92eee23fc456803083cf0d4c016801b02922d3a0f0cd7300190526006809f1ae6078433a81e706a600b40648a11029216f44519143242a2c820f3c353001a027c6ea802d01ca17bc0f08675279e072a04fc353005a0394346801b0192079c188809f0d55079e00681e12b3e5cc20f0c353005a5bec064419b8b7a351c14d409f91fe22b45a780318b7a2e24017d60d001900b60f0819b001a00bc018802d07f607a40f38015013e08941a28293152636dc19d86b1155a4bbc7da84cf1561089604f81e103ce005434681e9001a066c0178031044a08b46048b7b093a0cec1e88b8d0b325da2116c43b0d1a1aac47f88ad2f322dea112caa90ee20cec22a838c83cf079c016800d005e16b431583fb029a08920f3c03103cd0896342822d277107a601881e303cf066c0c5409f8336027a0f0c00d033600c411241cb95fe03fc59341ab99f203fc661419b801a00bc016819b0526072c00a81ab2eee19cc35780ff199612742cc8cc48357078422c819b001a00bc0a6802d089a0fec34888f32286081406b8b610356197a0f0c19b03960054006802f005a0a4c6ea81e103d2191c0f38cc283d35ddc00a41e18336072c00a800d005e00b41498dd503d1072e017819b2772003401683fb0c5637e40e58043019e498411b419b805a00bc0cd845904aa450c45181e1002a097435a814884bb23ccbbb41e1833600bc01682552286228cba3800d03c2097433a897084bb0034016802f033609548a188f308b21a440a686ad0a7a097212ac00d08b20fec348814d225608140b180d7267607140448083004208de165865e845b072c11641ab846e1efc292402f806206ac006802f028a113401683fb050a2dec01881ab04aa2d3c22a829706220a7214bc8ff115a1ad2149c3fb089a0d14b318055030246ac0104255835600c40068225a9022e220f4c8f322860a2a0d5c02f035600340a2844d005a44fc0f4866f03f602c4ba684590676363416841e9835607a421d833b24fd07a634886ab11e6450c006802f005a0fec0a2844d050a08920d5c02f0526005412a8691001a051435588f3228649e40d5845903d230a20d5c1ab05270954006802f028a113401683fb05261a7c88594c12ad6035c217865e852700b489f8c34851749e466141cba71e051422694c50d0e07ec05f86c102f2072a142c3452ad62a4a0d5c69104aa1aac47988df228600340168015044a0fec89f81ab18610896016913f0449072e04181ca84ab19c462641e188d207820f4c00d07de0d1472b851702c6035c9cc865f084a55aa0f0c2592f0d00be01792d7005900beb98802f0d221aac47f88ad03c2284c1dd41e18d220eec4b38adc83570d1454981ab1b6d052633a8adc813f00c45a74045928e2d22016c02d251600c4006809f290213045a28aab148e5342016c09f005a00340a481e904aa01146618be507a6078212ac145089a0d141f7964283d3027c0a4819b8d2201141dd4149813e00b403a8031029200340a28b3f169e2e2419c936b27de2e440588597137d052604f8031029200544a08b88829300c4188868d0d5623d44248b9b156e36945a7409f83d2066c00682552b3e027c93f83e50291095619e976a83d300340cd8145089a11d40168031165604e41e18b31068a590a0cdd03b005e11644b3819b08fa228c8a195b51641069e85f8b2083370cf419d8ab881971adc7248b46805f00c40c5402d801a00bc1fc83c3034e00b48ae928b0cde027c0cd8be4813f1a4435588ff115a07a4bb5847e805b032c006802f07de00c412a814d0c5616b40e3818308e21a7c3c4910b005a1f6404f4255834e1a44006802f07de0fe41e197310d5623fc456974703c22f920d3c00d005e0fe41e18031165604e45c440cb801a00bc1fc83ef078600c400a868d0196069c9458255050a284435588f3228649e457c42858d1a40ec22c8a8f13aa05c457f425596561dc435588ff115a56a4b808b44847f)) (q (ReplayFast.packedGroup 6 0x1274a8b85c519b902a600a94792e9a251c6764003808a008c4799143000602a45c441338d3e076c315928d1bf258b425f83a70a7e0d2a054c6912b1a33c48fd8c710f06330a001c01511e6450c054804500821a34ac688f910ea237c48f828b0006127410289ed19e2338406f81b30a12133c6e2816f02d6194c29c853b2de61f343e887cf044604bc63881e917c904be19c812e800701140208015005a23cc8a1868d01525634343828b03aa237c352974d13d21f1c67880a501be16449e98c9d13da31c467a82010b8e106c3c485a704f21ba40b581330a6a14e429d88110006246c45881770c76338488b84cf0efa1f44b7941778a8a13ac2ce93a51bce15bc7ca40a9808a02a209cd74d128e33c2097c3df053d0116020812f008a08b409c849d02ed04e622c802d11e623fc8a188ad027108b6097821380462d3a0bbd517187501160978023042605dc0228213805a23cc47f9143115a2d3c22c8139ab6a04e20bbc69102ee228c8a195b5252a31120bbc6910dc600b40bb4045969619c40224139acca306a097c0410272284c45188ab2286231c09795b50d5e166424e8d04825f04e43488a131156231c45191432b6a4a5468c40338066084c09780d282730104011802d067604e45cd849d045a16442cc8b8a845b008c016833b14522dba09cc671045a251c5b483db027108b647f88ad08fe0f6c5b7417592de1b020a4c4212cf901060208175029108a62df8cf4840b00b464e41b38d22058c284415f839a071431b815e82932c24020c149008105de94a8c1c827705dc09d40418082035c01680690d22116410291431146599457b40e58d22165c072404180822c240baccf1299e30d2020c0410293259c011818a81c700b45a194cf16d1010602085931641010681d802315621dc42c8868f15460cec0168aa7128e484c47f845708aa22b45528aa909420102054c02317110296071816f297d027e22c899e80f31f341258f6680d3008c55b40419546285c5504023805a008c6e495732682010400d9627100e4ae46e594f30f5a092440392af25a606cc9424041acbe008e23986a30046027c4fe809f008211cc351802303ba00b4034934102fe3b0c2d6861d002e17f4035887d01de02a44db4069aae600b403480a508a2027c9a096a31372162402084730d460774ac8822d25724f043c2879525ea4c442988dcd2da6023c13a8078814b00b4228809f00824d04b5196272ae611cc35181dd2b2208b495c93c10f321e5418c843506a21b5412490b12da60ae4200409fa10a01a404f86a322164d04074802301ce052c020802d014a26e204fd0850d46442c9a080e90046039c0a5802d0082027c052c0a501d2016c073814b039e0524a6e853109721d2c1518021027610020a4d5a30d46442c3d0898f05460084ac9813b069e10bc19b40a5aae60b7ca79803d24da17a204fc6a500d2168c7fa804180d2008c9a080410aea52d401180690c6e26e403480230c6e0104315801500964d0412a97330d1a1a9c47a88490d4a168c35181dd25724f043ca93e503e20b942e985468083008c31580150d1a1a8c23995b70c6e4d04025806903ba00b418180e701d21f3404f94b50d0a454c95782df225e0104a7981630086150c93682d50a3234b439c85a505760a042fd8be713c2238a04fc06901a21a9401186370b46012ca85406980d24abc0ba86a308e6579401181dd013e05242d788071b95027e03492af00461a0c23986a303ba06d404f95492af619b42ea85af0b924c846e5879f2b61027eb2f806980461a8c23980a500d2027c9a040a5a96a2534abd406988e61a8c011802d00d216242cc8591014a341425880a10ed60784294926d1a5a0ad20f0c9e32571029631b8d0480d34abc016802308a2078403480a508e607740be8175045a4d02052c4730d464ae49e087990f021e4405292ae80d30784016845108e61a8c01193412b6e1abcb51962711fe49bc45682290d0611cc0ee92b927821e643c287910f2a0c6432b835525be10d41a6806908a61b9412641e1805a005434680232682039c074830302961abc0f088f2814b1a0c0ee817d02f605d40a4835520d6029212ed5b1237109560168451045308a4957422dac7621f4725422988e607741d89576844b1a0c2f385e90b6212fc0ae41e191be4abc3e6868302c605f415185fb29e612fc2d2926d0bd50526341866d0a7e0db204fc09f0c5616b4350817f0c3a1a0c3b0806b01de12c42ce9530813f18ac2d686a102fe1874237921f0ec201ac073809e81cb141c35640a18c6e08a204fc14b2c6d008e0f080e5210a0054116809f2ae6008c95781630291008e0f080e5210a0054116809f255e058c9a080d72ae60b7c011868d2c4628646268d191a26335411280b90a6e0d0c3e983cb0d4e23cc47a891f111a237c44e8299073617ec6fb84170b5216ac3ae875f014213520f0c09f005a32d20a4d62303c2344a04fc0e5045a55cc8428255002a4abc0b1934101ae1d8c346801b0ce200b412e809f19e24a1c19a85612421027e34686710b22052404f425d99061a34338814918f5027e33886a711fe310c6758ccb115a027a12ad2af02c6421400a83030f9a37f48cf88f728f108b6957817508e61a8caf2908503ba1a1c4a695490d8201bc336932528fa06d40d892b927821e643ca8531138d) (q (ReplayFast.packedGroup 6 0x4948798cf4814b00bc4ee8b8903ae0054152977711ea21241a98141161207ac114894b016633ac0d58ce119e25ddc47a88492ee600bc47988df123e27b434680df014a133ca9a8dc5015a194c29c89230bee1f443be41d7805e0a944ee801506a65bec5c486a308e60ad48a9805903ae330a15ac02f2df62e24bbb88f5109223cc46f891f0d1a0d4c5848229129633ac0d58ce119e20aa607087e8854b5c4cba68a1b14210a860178003150a0f6c530833b08fe02be45588c7015d0a7e1628584842b2bfc4a58cca84072b244a58bf683b32b242df8c008293038c1d2402fa8ee00ba071c0e101ba2e6206dc5890d5d00be017880701c60524ad180d50eea036c0ec80151536486c5748b2115ba134457f41d9900e0524ad1801b01aa1dd451d80e503b21dbc12e8ae9164a08d459086af01c223cc48f82032a6a14d42428b1083b3201cad1801b029228ec07280d50f021dd495c825d15d22c9411a8b2115ba0384268832f15fe152ca63828900fa02c43b595571621036ead1801b01aa1dd40ec80151536486c10a801b1b7e25f43478c051892036c6414215842a006a0ecd21d14da076490e868d088219d42df977715322a5447980e11196247c7308a8b04062a4425885350ede1674b0341d9a43a0b6a0a4d3510005038e07188070f12509c001842d08ce497c09e809b1f8a2e0c810842502924c5427583231d5a1d2c150901503b23e7a071c29f045e201c07894271e26037407142a3880a026a14fc80701e20a7c789942705e2062c34880dd01be36fc572429fa84e000a127c2470b3a15b202cc1dd089e57944a980591289088e34296e2842b2a045368a3b01b629820cbd13312b9045e030819681b7116c1a1844103a6536c05a82c3065e211c426940b10f621e432a87ef0fe21bcc18682e101ae036406d8215049e4c7c1118163022d010e17982f50e2e0b1c021855f01990a3e1ea828e82d703841978f251e461674320401d803a05aa14eca8510de330a14dc439152a2e6464183d900ad0a5e21c83d7067a11da149ccf11986134461a428f878e23b2145c4392c7d0a160f8866c8503001c262427d82f2525401042798f0a1e9a12ec68d252a19c43de92fd2d71096e22b81b284ab05fc0e3424d8d2211641ed96fc84930b1406b865e846f0fbc175422d88720cc4a304213ae662c2458d8ab713ae2c82102c371227501b61f7806c84071a3c62b42018d2617fa054c4390151077e1dc948e83971a44467412f8db60c6a093c22f18b1030e0d080c280ef151403b40e58342049a04fc68509250116227825a8083077c4d840238d1a142200cc5152599000e02080190006008c6ea8045013e04bc0168add169e0394610412f80820114621409f8cea19cc56a4045808a19d400c8041005a027c09788f5109230840d5c63709625dcc4ae8125016206ac9e3870b04b904be33a812e813f027c0208c3a825f251c624409f808a19d400c80230082027c00a8b4f0d223b0c35588f3228631248fd8c28813f01146bb88f311be247c8a18019000637540118041169e1a34624937701be133c403884f1b8a272c3298700808b010400180191baa2b72020c041013e011434894cf09125332020c045013e110c33a802d003204bc0018dd501421dac0d58125008106ae31b93c72c6e16bc3e2412f825e06aca678d0483570114348899d025f000c00c8dd51622011400180191baa04bc1fe85990d5e23cc8a189a915d225045418259039504be01680030032375457b8ac90b321abc11088f910ea04ba04fc0032926000c00c8dd5005a06ac4038a0f15922ba4110809e8357000c00c8dd5046d01160018023005a201ca038a0f008905de31581ce803300646268003003200b43e39477000600b461087bd0b7e119c403809b2dd2501c88e8ab9141e070caeb827c81c7038c553416b959e2bea060c0c1206a0b7475740c1a08643ac84940698a4e073a00cc02d000600643e3869f004601a44a088071af6501c3ba8045204a1ef46008c8711063462022cb3f008a2d7c04fc32b104901a65b78cb50ce22504117820319610106348828f0d55006600194770006008c0168019008216fc6908b9b207e526466a4041964a2c9c016802300060064034949904022bfa00cccb916de03fca4c8c968007027c61a804100061a140ed82050ce602e42cb86af11ea227400c85ad1bf2128c2a885352165006610280c1000616ec04f81a1002a33c42cb86af11f220dc47a889d11e6247c05c867301be02942a988eb0032531c086875f067222ca00cc0df00310306011809f1711000e04f800319ca008c016820502d61f1c4f480b90b2e1abc5c48c9d19ea23d417688771112587c6388213094a2f94670808f274a18c484b8e7701fa03020b5c205013e000c6728023005a00540b586ab11ea21dc44488d713d22e2464e8cf501720bb40d5817718e233849d28be504270f7c110833906c1081604f800319d508063de83cb112d05de3de96ba82d71a343488b84813f05ac10086910ce605dc04f8d3882ef19cc1008177005a5e6c60d4201842605de0b58b7102ed06ce346917082ef05ac011802d16de0cec2cb8a2882df550463d416b8006008c5c8813988b242fc68840a988aa5dfa022cb6f04422cfa001c045186a0114020802d000602a409981388153010400180450152) (ReplayFast.packedGroup 6 0x8c4b3806b08b2308453d8a890d6901ae01188e5140e2bda02cc023005e08bc05280592512234c451914313522dba02cc023045e029402b807700d5015e01180a500b2015c5b74059814a01b400187892a12035c0118a07089e0164111962329822dba052c023005e327203bc02300ed01b6011822f00062a6c03684570d1a029419a805716022a9a052c023045e000c03bd13916de2594655406d8006008c01782a516c6117c11f8c9880ab112c1f7805500da0d149ab8181047501ae53d8b6f14022bda02bc96715ed012654282a52df62e22011c05701ca01241f0806b00ee008c21c89dd014a0c0c3c187cd015a30141a184550db2228c45288a7111a222440d839b0fd6058c3db81ff263e03a407380af0b223462057c5ad08321462056ca45104e11540f340a588720294056859119063464168845711a61ca43e540ad88722914357841508ae23d4643888903fd0296239801713ba1a7c21c81db01ca58b429f80a50b22166468296390c5214040a884a6814b291441384570676304a03bc06b0d3e008c02b83e101ca068403b8353005e277405282fd0f06100c247878922163f4c3ec87d50c16091c7e4878b1fa21c8c08d89950e9e1bbc28940a5834210e4052859105350296522882708b25c32035c02300ae01240728015014a09740358d190b22209c503833b189901ae035805701ca012405283030f9a0054351802307c202cc50380ad1892545c19d8d05015e11fa059c06b00ae012405283030f9a005435183e1015a1712057c1a101ca005434686a30d4a0c0c3e680ad0d56191c06d86af1146229c46f88431036137c09f87eb180a1edc3eb87db11b6091caae40ad8d1a039434381db03421a9447988f711be210c40d813f0fd61edc46d866d0b4a16c42fd8163044a0574320859d09690296035802300ae012400a825d0872029464380ad1a310296351843907c203940578c8308ae096c4698335148a192c32688a3114a16242cc887b111a34141bf892b180a029462440af87c2039405785910d5e209c47b833b1086304c49595332c3631d2057c439015b115c2c88a44814b0b0c4168341014a0f040f08187031a1b04aab40a5865a1f344d7895f01620d5c0cd406b8046012402b806b01ca00546cf9139169e164447e406b9732367c68e402380ae0f8402481db01ca00bc011869f00d62e2405283030f061f346618cf113ba164461a86af11ea23dc444884310362e543f58cf50f6e16b4b16813f0a7e106488c40a580ae00bc011806b171231c40528cf5025a0f84678868f10ba0dec47b40a581ca00bc4d689dd19e2164461a829301c20cbc3ba94c70a964f04058807d0fb21f5467082472aad01ae34f8057034200bc348806b18e21e0ca50829c80d7117c01790bf19e1008e02b83e101ca012434381db034200bc3528cf90d1a097467a80230d4633c4035859118e21abc18188f311ee1f3446f8843103604fc3f587b711b619b42d285b10b5e137c2fd85f71986058c26787db02ba3384062824e80d700bc0728cf90d1a06843528cf10b22038435788f311f2247c46f883705523384258859d125630d451b816b065e2f94088874b00ea14b4035805a804700bc02b8cf91712059c0178b89004633c2024c057014a0f640d0802f06a6012454d801508a21a7c0568473255e537c4cd8403091e183c9e083030f3255ecb4b40ad805e012454d8057014a05040c5845912ce08d4522404980ae02941ec80e50d1a487412e8d9f164a2adc23992af02c602b43b780af0c8e012418182350f9a208c3574049aa922ba4242833500922c42057d21d07b21a340178141044e096c248845515d20cf457f8579159102b656e833b046a209a052c057005e2c24287897c80b30b142388789125d015e150805700b229b41628471005e2a1421c8789288a464432f824b01ae093452586a306061e343e68f6715020ed413740598542015c0178a8508ae02bcb32405780ae029402c895b015a19d411a86af145223fc19e8789115a2784b4d8a1c815b015c02c89dd06061f344ad8015014a0f6c35184392eee06cc47a88f711fe1154424881b115a1fb439e80ad1056080c10a817d07ea5a2cb31815c815b015c02c80a507b6277400a977711fe22b418187cd11ee206c3f587b7286610e40d984551056256c16289dd12421dbc32f9445084602b466a857903b102b6073959302960a34063849680b3015c23986a306a602b48a9844f00b2136cabd81e105ed02b605280ad0cea2ba419a8235145102b64ee8015014a0f6c02b843906a65ddc0d9825b11ea23fc22a8ae9109222b463281eb0b7e252c415847f0162321c63d8bc501f206ac3b7821f05ea31d4641823311960a249e14057814a277400a8057015a19cc059913902723022059c4390ee2092412640ad93ba00541ed84392eee06cc47f845908aa22b45bd882b0af22cfa02bc3db08721a34056867300ae02cc50d816f181102ce3388c872a820c4202bc6750ee2015c57440ad887206cc12d845916bd029601789dd002a0d4c152977711e623d446f884903ae31c4052895b060633c458487cd0b2208a44a58ceb0356338426782012de6058c3298869263d029601789dd002a0a94bbb88f511ae23cc48f8b89014a02b46758cf103aa1a3406f823f004614dc14c841b0be220f2056d5331436))))) (q (q (q (ReplayFast.packedGroup 6 0x4a34a5a862b1bf204b40c840c3819e00b400a80c3251a52d46fc81330321030e00180e50f8e5a7c0619097014a0cec629412dad86071c99280bf02f1030e072802d002a033c0cd80032d3e1f1c34f80c32216182c71a901109ee3fba067c0e5005a00540ed869f025a4a34a5a8df9093a12e42e780a7019d04be31881b7037a023c20087830fba15f44ec89db090104b6001969f0f8e00b400a86312011030e0a08fc0813f00b400a815d013e030c06dc685028e16b4a5a862b0bca274409b81c903061b02061c003013e057406180e5005a00543e3969f02de4484b38812f025a061404480db223a06fc30590fd09e613bc88490e9031a4c7206dc00302de04bcb3881e90282036a04fc15d011e030c04f415d818600b400a815d0c5605d6001969f2d79057600180c3005a00540e681cf030a051cb38816e818700b400a869f0186022c0ae86850b5a18ac0bd415d800600b400a869f0186022c3e3969f02ba05d4b3890bc82eb06143ee91d282bb00b400a869f0186022c07281bf02ba00f426281430d0e4c942ac808302e9057600181b92d3e1f1c34f815d0286022404181772ce2066c86190a709de42b4265860b221646ca0bbcdfb11b228541a687910f021c5c823415d80065a7c3e3869f1d9e2854b38819b2186429c83b84ef028242b4305910a811700b400a81db0c62022c0478137062a050c94694b51bf2029c2e74143800604bc09ac7c72d3e3f52061c02d002a030c0a381768187000c0a1802d002a421407287c72d3e030cb388fd48187000cb4f87c70f0604d407880c3057d050e001802d002a03940ed81a109d618c40e68137039e060c0c28143028e0084b3887c72d3e3964861815d1bb23b5c3fa83b103dd066e0018d0a831b157c9ea418b800654aa0c3c96d030e43fc27d90dc830f13fcbaf41818006326c3de8cf282df000c0b7417b8bca04cc4e8409f800603940168015085a027c946969f026905be3e38918813f1a7c0ed87c70d0a051c2d68df9013e12dc24e85cf10ce50749e681fa82d71a7c0ed87c70e0a051c6fc85cf10061084546415d82ba09c41488241207905766f58829121637643f990c70e364fa497b903d1b9a429a0a5c4e50c410506001951e827f000c46a4139800658d46194135825e2e8c83b412f800620ec64d83df17c5030e0018dcd0f8e5a7c06190771ca241f4b38812d09f623643cc908a8187000cb86812f01865472097c0032c3104b60018cdf07b6329207fcc010f7a2f42074cffd1c6a04247e040e5a84e03260648035805a00543178034819303244ad844f005a00540ed86ed0d3e1e0c3c4910b2dca5422064c0a5005a005484280f10192038a02bc0031976336468f80570515038e0018ba081b7000cb7340c980060324b3880b3066a037472086971a3d03260018ec32d3e1f1c64680c3866a3c6a059c003191900b6001802d293e0c5a040c639026900b601694af010202be0018cba810351dc04040ad8f1211c412c83f509565a7419187db059621048654081800600b4040895b19f60c0c6299573255e1f3419d8cd902c63b82040c003174233ec22c843907b65ad468f402d805a0204024949f18b50126a3b808100da0204a4f802d16de1a549bb8859106e51d4a4f8c9d066a32ac0248c21146a32c2024d49f16de44dc0588048814b000c67d4081805a01de0018cbb00e3000c18b40598842544a016c02d00da000c6468059005a01b69579341006a01440da80a3206d01660168059000610e423a83532ae64abc66c967102c61f4c4648891114e185a02cc059005901ae275808080b3000cab992af268233ec66c816302f60b9c22d834307961f4c1cd8d23111a24a406440579146450cada404988be037434092e30b121b5a017c00301be0374640402d805a2d7c0178681207e3194402812f25c64e742d08d5101e2320c108849f18e900be0018c8d005b00b4017868108720d4c2f783db00aa51d440292e3273a2e442d08635173217cc5c68b9b12661f1c26787bd0091015619a845728a64dda024c4a521a500be001802d08ae10e45d0833526ee450c451966e805b00b4a3b800301e217bc67d8b890d02084497188050b4233842f984cf1e7500b6a3b8cf08047000c677401bad364644006892f04c609940038987047a4dfa006c2c508d248048c8826500e209dc17940038046000c016844b13ba0034490801a801b000c016802f001a2a6c34689dd08960124238878922c21b846ae82c5232201543b78767125e5114a848433236a448c4c3819f01ae178439c8ab30f3e442c32c81fb2e6600a435588f3228609144b0937112f101260248023045e0cd40018057005a44e422b8a9b0d1a2c0455b8003005a2a6c3468457066a2c040d34057800600b454d8023045e012422b833500ae01644b0976907a22dea02cc96501fe42fc66340578092000c016802f001a2a6c3468023045e115c19a8b01068a038c3b482132ed223141f289e129822cfa024c023045e000c016802f01860122001c003014a015c011801b14f632c42c886af104e23cc47f833d067622344568bd1184215e454d8665192d000e00189dd0046015c00d8921086e256c60680a51962251c47f88ad122e5e645e88579192d015e0118b6f014a016402b8023005e1a4422c806b002a2a6c3c1928901ea5bf406f8cb080d7) (ReplayFast.packedGroup 6 0x579c139821882770294050822500e202bc1ec846902760aec11182bd04b20b84071878908fe51bc18288a705820b34183881b02d20d2405c829d0ed60a2418142e180e20284052822502760aec11180af0f5606ca15ec07101420294112813b0576088c05783d903b2102403d82211c524dcc7c942bb815e029411283d90af24d2a09dc0a506760cf4111857903b1028603880af014a028407182eb02760cf405681d88277116421c8477018f228c8a195b503650286052878901420cec19e82232d360762050c0a500e200d405782eb0f12048c234847f114a22a442488372b8e595414e82650276028415d82232d360b1453781d9064e031c4cb80d72aae1624b84819a81430294175847f05d601c401a8123014a4d5432482d3015e2294424965504ca571c14e88a3123e06cc181878326821f6c3eb801501ae091c6e280a1033505a60528353006a08941ec833b08fe229443b843905c208840ec82e30eb602941ec847f114e206c3c483490b120c1441c829101ae0c9415e824b002a05a476c43498f4a1cf4a3893c0860f0294237919104460cec191842f0582048c05a8071015e24e4112843b060e0a44b5881d9142e08848c9430783a6115405483c506865a44451864b11310af6237961311ba0c9215ac799056a02cc18282910b1211c415e87cd0fa6442c34f8014860b162403880af07b25a6ca5e822301ae0cecace883900fa02e40cd859d05390af60d08071015e10e423a8291080656847b388a9049620dc8c882bd064a088c03a80d70676044215ac79900e202bc1ec81a1087211d417e833511a6228c15a8291060a038cac884032092375c6e9830720e90ad603880af0872234c45488371146247c22b83350f32162413883d903420ad423a835b11b2005434580e30d464f0443187cd10fe0eac3ed895f138615343dd87b901ae044403e819b0b3a0a740d984950a6e1a4cb4383490b021ddc3a0902912090d6e03880af066a0f647d9435985d602941ac803502450d6633d935486af02e405a81d486ab0b4c19880b516150d4637b8d89008e452a1a7cedf21ea153c867434d8e8a1cda1a5d3070d890d2638d871d0e3e41621a3c3cf07b20a62093c127066a08ba1a0c249066a064219bc12b04690cc605b80b915b90c0619783008437086c8284307860e502a196c1bd016e06d2195c51126350c761f389de8637112c3844317862e151c73389988633180427341a39eb638c40d18f82862f151c18b84fb09da39aa18bce6309ea434218ac44d101a04b49a0835b255d0a8e9e482a286235cac303430582ca02a418288a30ca25c3a187c63913050c36b08965086172b2c05a8ae2835328b470f81a91e9d05865eb8bf302c22cda180c33303d50bfe31e82db11cd0bce1a1812906bd0bb6172822485d701c405283db015d079619a843d03a602d40f280ae85cf11a412c817d2d6259a41db834d01ce51bc420826c85cb0f9c05242df8e0e1c343d440038006553216ec003164503ce00180f285b7000cb4f42d7800650da168c0032a410b0e00188e88577000c8d342b58006289a152c00318210a860018b5c853b000c68b429b80062bf214cc00319290a4e0018cc08523000c66c428b80062a5a13ec00319a509de0018cf284df000c64242658006348a131c003189d09760018d2484b7000c55a424f80062db2126c003170d09260018ce8848b000c66f42418006307a11fc003195108ee0018a78846b000c659422f8006326a114c00314fd089e0018a38844b000c54f42238006314a10fc003169908560018c468427000c620420b800630ca101c003189508060018a5683f7000c60141f780062f3a0f7c003178507ae0018bb083d3000c59e41e780062f6a0f0c00317c507660018c0683af000c58341d580062c620e7c00315e907160018bfe837b000c56341b580062fd20d9c0031a3d06ae0018b1e834f000c667419f80062fea0c8c00318f106160018ae68307000c644417b800631ba0bcc003172d05de0018cae82eb0f3c0b28459066a0374180416f961202dc675416d8eda5ab20b5c69b0d9205b4363415daace35520a5c8052435051e340915d0069051631686990b35050e34e91af21da0bfa09bc137157202e45624137816a02dc5d6413588e24f9a099cfb313fe3a62097c42126f503963b79684817b039401683fb118a051400a8347290a254c05e87b102f2020c0e2412d8d024702091c003165103a6402899a81b71aec0144059805a0054105805929a900d601a808a819f26ac5b740c38d2e203a04fc9ef0f6e23c46ec9110811700b400a809f0186022c0ba928d1bf21c1428f866b1346036a045c003013e030c01680150f2a2364b38808b019e036c09a40cf85661002045c02d002a030c34f812f0115030e01680150186033c0968174819f030c04f802d002a1e843ca80cf251a18ac0b540cf80061f1cb4f80e88187027c01680150c62030c0a381cf038e06143a584008187000cb4f87c7204a00b400a8631013e1e543a588d90802073c0a38142813f00b400a809f019e030c0db81c3037a04cc342928d0b5a07dca5a8df90bca108c38883a7098e048c2eb86208267027c06181c3036e033c072802d002a04cc200808901060a9c09b81410f1211c4191842f059609f209bc0032d3e24ea099c8d90fba1e140a5412d828e)) (q (ReplayFast.packedGroup 6 0xce419e8c2c8347071c0d14303aee2215c42183e70359061e0c3853302e9064e0ba81931fcd0b9e267817485c303440e98e9703b20ce411142d180ee04a417397731096210c16882e1035d0b9e33d829c85c30f8403b42d1939a01ec0ec41779146450cada8176843711bc8ef821b0c120e2469a42a9a95e005a11dc23b07d20f941e98a7c84770c745274107926a04040838e84845308a41e2823a851f0fd417342638a5a0c5c0ba4245aede05d2121c4a502e9066e05588e082eb066c0ba8ce08337066c121886d0336090c1478245162233fc6e388211875090e121828f048a2c441548ded0cf633fcb2a8d0707c204a45c6819b05a2117c13183971a110aa61548ca68487090c54542a985522e341478243048a2c445458d0728ce04ac20582e1198a1ecc34b8d0485530aa4170c9851012066a154c19b101233145c682432806135c00a428f8336202414782e105522d9423393c885c30c0c0cd8305295e0b8442391430d2e485c66292150552261462a43058552211c8a18ca11a0649e44c28cc48607066ca01828f05c20aa4425884308ce329c2228985091633141e1824516222e3468381652e950a3e423828f03350b66b8582d8851f5e5c122886d06062084147882e860751343e6920d1012090c0b58ddb0b121dd406b979702c6091400a960f104233f456b88cc85c3066c12180f310da090c521884722860b82154c2a91096210c0cd8243048a2c445458d091286058c0b3979717190aa60cd880906a60c0c121824502b6066c1548f628607500c0cd42e18336090ca578a87242a299a121c243100e1b2c61d4243848a2c4422182d30336462c1fe83f307f233141708bcb0486066c403824516221a643178dc91b6a2d9464f8ca108ba48fa170c19b23160fcc66283f907fa091458882d3100e0b841b482432806341a121c69b289a119ca57964d29e64cbc12142e187e633141fe819b100e091458882e106d22faa170cdc328062cd481f8bec848b51dc0ba824528ea066c0ba947719b60b846338cdd0b1a14dc34d8d29100a004c400877916f9098e34d826284cb21fc7d94175833651d40cd8303162205d40098b8c82eb11d40cd83031622051c07983e705c2099400a880518ea5dc442c888103361a6c22c833501ba05d402a8cc5081e4cdc4e7426581e60b840cd880504ca31d2181c2e119fe218463a42f3900a1a6c2bd42e1a95e066a16ed6272b350b6688e91130fc2447a168d4af18e9004e036801285530494a07836e8543196cbc5429b86622bc2148d07b209603046a1909283530cc458a80b5187d068e0d180f2805728b401581a88517198c3624227844e0f8c1ee822e844f07841ec81f682630a44113823b02620a2a148c2dd066e073a147c35512b1099690d817519890326a4f80c884c7189c9d84253898e3a042624251839e0a6c81f825a849755cc00b42218e5647f2103c38b05fa13ac138874b04b23a8c74a871f04a221ac48293e925ee3a4c6e68e9a833f04fc06f819f02ee088410a4081901602020f2c62f038d069eada81aa830706f4199818481cb0394117843d039d039621c844103ad02a60f495b5033d01e601782a101c205e202bc183065e098a00bc1a7044a081c129807705d60294148805701c602941a9803502460da4132824b0152229442495c7053a0aa40cd88a9106e228c446834308aa0bac35181b30b1e005c11180b503ca043c05980d70f12205a00bc0a506a600d4091836904ca092c05488a51092571c14e82a903661a8c239819b1146237c48f81dd01ca01e4059828f04ba05fc00b862b094e58b2154c59d011e59ca147c693055101e623982c506061e2403c424b814a0d0c22a82eb06760cd411180b308de0b1436c878911460c8c446824b07321f34181405785220d4c81f825d0d3e0a3c1118057066a02cc238910b0f120b1403cc0790645015e1a98056851f0cec02b4253840e069ca498224840f069c11282d12c1a069c11280af05220d0c16881d907a606cca138223087e0884147825d005a1f4c09180b504a602ccb2f820701c5094e4aa825310f2224a147c467100e1a7c21694870ffe02cc3ba87cd051d0b460ec829107a6029419e82d1044601c420082d900ae038a16cc1d909320a4405995912a890b4616981d905220f4c03880af006a10041108123016a5b220ffc12f0641062e117833b048105ee01180e102f504e60c5813883db034474b81d386620d5c10941a783a6069c14880a501c601c405783eb04ba01c414881a10806029403880af087256842578343014a229444481ff04ca229c42188a3111a0f3c22a95fd2bd61f340cd8d45060618a4059833520dd074e40381a701c60a449a88223186e02bc1e487630246110409481d32cbe035495c9341255e02cc3ba87cd01ae058c22d85712bfa192c44788931092222444081ed05e60b6493a41a7834e0b441488071015e119c0d9869710de1f343ff869f0fa60972168c2e105a1078e0d081e302520d8a168c1a705260684038829907b218920d3c1fd100e0b8414982d100e20a644f588a3228656d40d342e1814a01c4057843905c10b8e6a681b285c3241c34b81b2859b450c45186e28583389c1868f54857b04a405a8f55261e3a5a15dd65f02750a26038894b045d09ce36784e48437477c8f0421982b61734a0441698436) (q (ReplayFast.packedGroup 6 0x38cc697932e82c318bc00a806d07de06ec70f94af2e0e05c45ee41218202033406c862f002a051c31a803300da03f409083ef022a201409a94af02ee167c188816101e2090c78141358d36542c81586c70cfe255a090c0cd01b2020c40280fd0206051c7898ead28ea318a080c03301b218bc00a80cd067a01fc080833300da38a41f781bb1c3e52bc9a6970682030a5413d82871c6638949d58e22819b03640a3862f0c6a020c01980cd020201fc71a410182022f2419a94af176904060668015020252bc0bb4101a2f62b2206cc06d01b218ac00a8101067a0292080c07105ae07a40fb903f0276079a06cc2eb00e200d4041803301b238d47ea807f038207140fb96ab037903660c0833d038a1ef40fb40838106036416b87f702710366036803301060b5c09c807101b204043c4807105ae27e4bbe410180e20b143cf944527d649449cd82f481b31f1c0a9929b0c56176430482628107020c08a40d3a7d65582041c6350f8e051c31a803300da020cb85929b01a60fbc1a2844b28ea1a6c23689b50e6a03c421a956b2ac20b1cab3885a81a75c2c13488050f6a0c3428240838c6a5c2c3178635006601b494d823709c2020c35f950b2056098c48692508107308c09a4033837e070c01980830c6a18bc0a380d3020204544f380952b36003c06c8d412a1a1ae43598b030b3e26943e14115a95e2e8a080c3850a4a38f476781011a82543435f86b3022a10842258548822b14941c1842906fa4f9a080c3850076025406cd4752acd034e04181470c6a00cc03687c7019a034c8c08f0e81a7040407c8ffd1d52167c0ae40cd81fe0cf44f4409d9fc63fbc1a39010810700cc052833d03b100ce019809d05d6020a04ec62b05d601c40e187c70609020e0e181b91efa00cc00a8083077e3f2417381b2810700a42fa931b0066070c1758fc88067022404181c3037206fc31a862f028e005409081b70d721afc35981df049626d401982dd1d5a0334b4780a71fe6139c3364033936a0d1c18c80f900663a8c7c280cd2d1e17d4053889f005100ce07c827120660ac40198e911ef23ddc06882d315a500ce19b879d00663f447d1833f1f2500ce07c8f9f00663d7419f8f528067045401980d3013a036442f968310d6379474a4319868e09c477a8ef31e023c2c81982b11dfa3bec9a9890101a5092e2cf81b683bf020c09081b70d661ae43178015028e18d404481b903be1afc12582dd81f23c4a125c6bf1262157c75641df936a3c9c7818f7f01f23a6c066968f014e19b418c947d20b506de0dc812103be54343178015028e18d4044808304e2070c0df84e328ea3c9c066809d036e0cdc1258fcb1eb23f7408a834700663fdc1588f94849704041a18f0283bf3e040808ef4836f3fa40808f04824301b4a5780f080db048402581210496077c0368ddb010219e416e406d824201b40478089210a092c34e93b107724c6c0db836e87731a74402847310021e5c36443b7898a0dba036c1df00da0ed619a833d178901b609080db03be092ca12941b0d3a421400a93b100da0ed45708c69177202dc1db85a118d6057498d82e71da209ec75a43b7a4d2092a1dac33317c905de0bb8335067a2f021d8c3fb01b50486125869d03be0774402947508e6370c090957b2a161ae415dce3102063a820cdc67d0b5a50d40cd866c83bf52bc0ef428f858a0aecae441df83be0a3c00b41df88de55cc351965f2b464d0488587f303be464409c436586ca3f841a48fec86cb0d540ba8fda86c7155c2a140a3814649444bd80ee86c31b44272400186c60d94000858d06c10e9e38e86f5117e0e964858368873f00142644285a0023f9c1ab8343050a40521cdc67d0c6a0dea1ccc0f11c25080603f807d04010e5e340802d285e00521c6c1a1013201f47054285aef63fca0fdc1fb131607a208fd345102a1cc408f4121a55e035495c934102420a121c5c67d110d0e064ec942e86fb2e4c400436f8716400a0dbc77b0989036e1b780c7036e070c1be931b07021b2400a859f01b61a6c1bd867d1e4e0e2c801932f0f2e273ca79438b9fd60d1c7ef4381900a031a1bec36f018e06dc0e1837d06f50dfea17837d8cb627649fe881886f71a6ca564379a95e320a1bbc0df06e70b9c7824371816e037c2c6810d106620d48a1884918ba4f4a1b7c0c70386260a1b6c03d098a0dae33e9086859b0d2c1a390da85171974145417798da0ccc5f040c7836e4abc1e181b7002e0fbc1f982cd006a0394063822f049e0cf422c817708ed031e00b83f3018e029214bc0a10165031e0db801707de0fcc16680e308b2031c14b42cd83ee078495781e9059a02a20d3c1a704b50da6275874086cb13ac254436389d612b21b0c4eb09b105d627e817480ff01fc0ba435f8b2a05d21aec58f02e90d6e27d817486af13e40ba435589ee05d21a9c4f502e90d2e2798174869313c40ba434789de05d21a1c4ed02e90cde2698174864f13fc0ba42898e7e05d20a8d5c70511050e0a8814286470b14390405d8e4e0172188d3d50621012617e804882431854090425781562d6202ec05d09ba095a18ec80513c908a61a38228862f4a842d685c281b7036c7c1430d861a2544596430d81ba037c5df430b8d320d2a03ec07d02e90c1e185833118150c1616d8fd4853703cc93080bd24a9099e133829a838f) (ReplayFast.packedGroup 6 0x342d082eb004e01c401a9176804f1684012874b0b3a009c1fa80f3056a0292013c0250b420bac0068fb2804b019c438806707e200843a58271001a16842ce80d103a63b1c75e80250f321e7c7658ec90e361bc43f383691d8a3b3448585230a2a142c41482bf1c1a3afc7608329004e3a3a012d66100cd0086a1385a100e216841758025004200340228265255d011695c879927810096010859d0342023c02280bd01a6589cac8829b0e9609c40068fc51f76389c7d08e970f3e0094026871f1f7a01ac37886fe81a71d2c138800d05fa568c3c4879f1f763efc0818fbc817b011404780bd00424e941fa817d2d46589c0af4045a682008600685a100360b1432f85a100e2003400d859d008a00847e287992d3501169f5874b04e200342ce81a1011e0a6c7138e971f8a3eec012804d0f321e7c0358fbf1f7a20a438d86f107490086079917704520a4c1e4822e803703c403c8efe801b019c07e859d0b4202b4079801b001a01c40108469008a04e40348227058a46448dd892f27d605542048132808b16842ce80fd00ce006c006802100e25a6c06881d3040d0086056807101e6049c1a088d905ca00540108185066a075a010c0711296211c8a1802100f237d40714021a7824abc9a083ad2c4e078a006d66708c201c40068021026a0a7c0c14021815a03cca1381d9067201ec10f821506e2084a006c0ad136a003407982d105c1003609a8183088e496c073800c8037019c07e85a100360084038844908c21d8c403945b0ffa37041d589f70302451c0b481d8804301c42248763008a03c4059880728b61ff41d58980803716842ce806700e203f44da80ad01a6008400d8139075e52f421282cb06464fac07692610d0a22f40f9401b88d2113c162801a804301c4056814105ae03c403c844f1e260624059879f132608c412f802111b2495c17f40d38b4203f40338071015a01a406994df075e52f4212827f05fd01163b18463053e11243b18463134e0b14497804523321e7cb2441038e361bc44ca91ef06d103f62d080fd0f12040ca1381808207168407e87992cc2005a07ec5a10f12034e0528335016501b608a813880d301a4036828f027101b6a578069876a2f941998c7080cf168400b40639f960424714403380660c3c05640338066018c033806d23024892031c063006700cc03382ba80c701b48c08033015a02040a3806700c6034c5d1806904e606e2069c0ad0b3e01b48c080db006602040a3806700c6034c3c9879d01fa0704a0d818b04ea06dc74440fd8f3a46048178ecf0f92062c08140d380da460401982f51d9e03f40c58f0880c7034c8c0806281a704540dd859f05ea034c8fb41c1930e10848dd406392ea4de4031806905ea06ee2cf91ea80d32e8c59583250b3e01a409b88cc83733bbc1b741b797ca0cd45de80b7157503f63e482c503fd01a619e8339038e01fc617837115b9019e0568081028e01b407e895701fa01b49f580fd006606dc03480fd00da00cc05681b724a203c4040814724de0b1403384010ede08120dbc0372b3503f60568081028e00cc03680fd01b600dc04a95670b3e06dc03080631e7a3c647978ef706ba09ec1c78bd882073cd479c83471e8103f6081803301fa38c20dbd4af03170c3419e84b2820702b404081470066384c0848f3d0b3e559c0818f3502ea0d247a091e31e71040e9de89250da247847a083551e71027eb85809e810302b433c8081015a01b48c5880b01b60e5ca1080d8810302b4040918a81ff00a47e687e5200502060569421015a00cc1c580ff07fa036c231918d0f8e0204019806d1c6a1c9408195b924a23aa207fc3fd01b6062c231918d01fe06dc3e38e350e4a040ca278ea8836f02b4019838a81ff02b42318033071602061fe80db015a463407f880b010201fc71c418b89d202b6056801683030c040f78339054902b60c0832f031602b4059418b83020cbc19c80a1027a07ba0c0c0a1284e088a09acadd067206f2050c017014a0cd414b40578142005a019c06d006618e4318863702ee015c00a8071030204d40eb825106760cf456e8579037904d601986390c6e18c40bb8057002a01b40c08071026a08bc127818b046a0cf47d581f70af20a6209ac0330c7218dc318817700ae00540368181026a0cf436181c517364e9481f827c830301c40938135066a0614361826e826b075c361827680af00cc31881770c6e18e4a13818100ae01c4059832f026906060db80330c6205dc31c8071284e18dc0c08135840604d456e41b7806618c400a4181867200cc31c8017274a076209ac6c3048100ce09a8033284e06041fe830108ce02cc403925f13961e245044181a5a600ca09ac033231618bc0bb80330c6a01b41f981c307fa2024906944d28321a6c09a873129e658ec21386b9265e0b54986956127d64c4c264808282ef00b400a4171814e0d8a080cff702ea3f72041c365020100ce041803300da52bc0b886bf01e25a4a0b8c0f1205504863998781139d036606c859f01a203c4ab040d9aa16498c815408381b2020c01982eb02420fd400b41618f1203c2090c5631c5204cc08480fd1f963c044928fc7069205d47e4850d1f9d04067158e33068e38b206cc083028202b400b40cd80e200d2041c033010603640668101024238d40b08e29295e2e8c3f187e70052)))) (q (q (ReplayFast.packedGroup 6 0x8c0984041801633c4641858900810076005802f0b3e16240a5801d19e21164688804115ca0e54630404181ba0cd42bb8b20803b00bc0a5859f0d2e0104ada914311460074021833512d6294457d404395c6126c62f401d808200bc402869b01be1624ada8859103a1a5cb4387751002215442495c7106e11645748335146a1b5c56e80b1003901060058c71001600bc2cf8ceb242a216440e8855113a037c34b800b005e167c00685890a6e160429b8b0902de19ec1b883490aa1007634d8805084210ac097823d0ece1e4c18987fa801707f401780f10b3e002c8c594270cf2034406d9560801700bc2cf8067241a1e043c9879703fa03c4402800d014a052c005804101661f1c00e90651e4e02640268043119a03e47a3401d8b3e48343c98797003a010c0688e0e8087111c1198042803b00342cf80f300fa48342028677003902ce006859f01e601f490687970f0a4b5c04c801d06222c0c122956723c100762cf801d119901060a5859f01e648343c084670d36201435c80412316509c9e482a307ee233413380d9035259443de8502814b019c006863f005e167c079801502ce07f40528a251f050296017859f001a17cc033920d0f2e0eda033c02f241a1e042cf880503fa00344da839b01e602940338014814b19f4a26920d0d3616b400586270082292408f85430212001c3e0815680cf019c006858900fa059c1088df510b2215c41b8843021a02f45f4833080cf00bc2cf8d11005e2014a0180df005e07f4078800d0be60dcc00a402f805e019ca1380be80cf00bc024d139004d00be017800d0b12005c00d8223016609740e5832f08be0294112804900ce048a052c07d22090096841834720fd008e2b1800d23d6249499c82be802751d400940219456008c001802d00421e24a5e83af084a09fa011d341014a00b400182eb2ae601ac94580b3066a115c01288a9106e035c06480cd12061dd49e080fb05a602cc19a8457004a008c45440fb81ae00b40109573135a26bc02d96a301621b04085942b00fa1d2c97340cd805a000c351846b05de088a064c589001a01f4ace40c5aba23bb2061c24704c20b22037d0e3024e39e2016c02d00de509c052406f802e00b40378223014a4fdc16d87c7027a038c0d980df016603c41978f28805b005c061847500060054016807105fd030e0378017108a486c3c182c30166038c0d982eb066a030a037c01729be01c417f807100de00d601a80bf8006005a037c473100e4f243b182db0f8e01bc0568fc080b319f431985db0b921764ba14021804201c402c408b9d7a41b407d8f1c80d302641008e2880b31d8c010806900b20bac9a540598ec6022a010c0210ec601649b5803480b3008434380590902234440680bf0dd50166010869d0842083caf28059018a1b041d482a92d450166010859f089a008499284210d3a083408c813b041e109409b86870ec6183409c94df028a0ffc11d810080431d8c01080cd01921a0402c40cd80421d8c0664021804201c418a802180261d8c0798227004104ee88185d1028504e62b585690f3655241158262826f04dc0308d6d2bba40da09bc69d22a2083402f84212bc1039e0738122803b04dc183801d2892391209ac1770c8104ce86f904321ea3d0c569905c8263385478f83491e4104a603e8e30824f0d2487b405780ae420208ac2911d89043e49f85df0da2034c00791e0821316b434c83511b121b44069800f23c2187430d87dd2399040e71583571c6504067148fcb06b63f1a07ec35b1fc102a605480fd06860d4c73240fd9cda0d6c86a40a99ce602a47ee40e59c723f9c1a48ff281a71b4c25e8542815f0df43ff40a1820238ba042d1e305b2478200dc08511b1000e09d80032ae6000c050801a800704ec176812300e2000c05280b3044a02bc95781631286210c453839c80070294038800301ca034c05940e7825201da069c2e301c502f603e81ac816f029419d822280df1f1c098815b05b63d7a02dc06f0b0e016a054c34921e101ae07994750449019e05a86d680af393c1a4907a809b424483d83472101011621092d0804f00342d14023906e02cc0268222804301a49a5400d8b42167400680210046509c0f64023a8ee008601085a100e21674011803501e6089c006934a804b103405740238b42167414e85a1001a00842ce8025004e008c09180710786039456d402380e216240f08249004608bc0eb80570cf602dc0338197058a035c06f824d08de27cc190878727b20822013c5a10b3a009c0228249016e075a022c5a10b3a0a742d0859d0042009c196807101ca003405b81cf07ae011412d81a708b2514a022c5a10b3a00840138071001a005c19680b7039e0f5c0e980b1008a0a0c83982f50a9e4df4834405784160d6412440278b4201c4010800d0b3a1624013805700ce075c0d581d5039e0614afd881f0459019e0388067049208bc0bd867b032d019e0388067106e043c06b934100f1019e42688a902a208fc116819080af168402b8024804f01c40728589036a07dc0f081bd177619ec42381972286035c9a080a8804b16840388021001a167407982271f6600842d080710811008600685a10b3a00840f68025001a168401380cd05d601c435485a10b3a008401282eb014a04ec11180b3144222a441b804d853a28d40d94027804a) (q (ReplayFast.packedGroup 6 0x6433686d5022e047401785b8801301a4017808b031a002208cc05d012219b40c089490daa130a08bc047023a24dcbb3404d80aa0134ab3410f8176024c0878119000e00148f08fad0da2130c2e78116821f043c409418b805e022c05e84e30da20e7a0c4c4e309c20044b8f41858a3a3c9a0c1c18306960d5c7b541839ee60d0c7b740ff81fe25da0c0c079012248f20bec4c502c905be78283471e15002626184c50daa1b4c00485b902dd05ee02f816482f3024c03c91f282df024402e8007000a150c89e416b9c62400c0ba8fde82d339e4889817521c505960b290fb21aa05d473641678cd2059a0b2c165068e0d5473241678b9645620b2ce7b0692439a09bc06701bb022c04380dd0211046e2d8863e81ff001c3a940c1818203fc1ab834321f103fe869834b21c9027e04f8f748183441c16690ee80930124848409f9ee20d1c7b6408f81820bd46214089812601e43b2406187fa036a00ec093005e040404f8061011e022401784c7098a0d8400e409f81fe0184047811b27fa00bc04f83b1026e1f1c373409f805e04dc047809e826f023c01780930b5a04dc0d888c0823703fc030808f005e0dba07fc1550f4221947f94031823609b40184061805e018407f813a80c300bc049806100ca1dfc32d807500c503fe01780db02ca00e40e481670c32219407f4167805e3faa0b2c00d0129058e7a088651e710586003800f0129057e5b38b9b16fe2dccaea8aae82af16b409b4155805e04ee03a8066813f13949fe809e803b27142d681b10275000600e800082a30e6c000414f8d7a0002009c013000103a607480008297052c000414783ca000202cc059000105161cb800082870dfc0004141861e000209fc381000104860908000827b0dec000413b86d6000209cc36d000104de9a28000826b066c000413186f20002096c28b000104a61858000824f0c74000412385e6000208fc2a1000104661298000822f0d44000410d84320002085d231000104260b58000820f24c40004101a762000207dc217000103e64f2800081cf17cc000405180a2000204bc0970001038e0e8800081bf57d400040dd92d2000206cd44d0001035e6c4800081a7233400040cda81e0002064d7970001031ebd28000817f067400040bd9aa2000205bd2e3000102d64188000816751d400040ada8060002052c20f0001028e906800081271a6400040918d660002046c6270001022e31a8000810f18cc000407b8c5a000203cc67d000101de31c800080eb201400040738d3a0002038c809000101a62cf800080cf1b2400040638d8a000202fc6bf0001017635c800080ab1a04000404d8cfe0002024d07b02ea393a022c69b0001010e39692a507120c92020d4af000100de2978244806b4f9c000402d888a0e1a013ce311fd60d247ef402188ce0a8a00dc74504f1005e083808a800300840009427100e026c013801b07e2005a00dc00124be201c04d801b030204f498a401b803601ac073807100ee048c15e82c100f607aa013c001100e026c00d9427005a01c405683fd03da031c9fd8f91027e067c0018eff06ce542a00dd477000300d40388021003601040008403054e009c2348789228d009e00d803700be0194020808700020acc05f802100f23c2c77f8f0502820d2c89c80271e0d00de020801b00020a9c01a8071080602fc010802d006e214c928804300f2050477f40438d0a01146b3821d090100de01a801b005a008405f8037012600340208001054e1a140fc950d08421094b3f80f0806f001c00280370afd000600080410036010c043808d001a0bac0248f0101465a5a024c2eb0086003417c8fca8003006c000802d017e00d4010806b05d600540b38f7d022e495c21282fb1e02197c03c404385d6010c7e5801b006a008417586df0c05010e001800185d602fc010824d0002010c7e580272272087c19d8fb2808700841ae817880030104138801b05d600b42dd800d0e963f2c7e78fcd0a2214747e48fc70e3a0e9c37a8369232a0002020c021005a0bac01a806b017e1a1400d8071081201a407196110086010400a40438bde16b431485e5012258540aa806500c23c047d18fc91efa037406f816500b9006e01a802100e201ac175802d003610240348e29001a01ec03181f703c210e40fd86291f99006e01a807100d60bac021807d1c52100c024801b0c8204a2024c03500d6010c03e8e2f06be389c05f829d227202da021c043006a01c4006874b2a1601244e487a500420582024c2bf0572100c12c825f24c9010e021803500d601f4006902a8087389c05b902b009202fa01ac0710069008601080168083045c0b38f7c805f18bc315802c8047204c26380d30bbd0076886979680170cc461e80b51625000e00594af002e002ca578027001a52bc3c1813d000644e409a80b71f71002e0178805001607f4078947700e60034017859f100a002c1cb80f300fa00740a5801502ce0c0a00ec00b005e167c402839701e651dc0fe800d07ce00741cb81fd2516500c00a819902ce0c2200ec0f300fa03c449981491c263c0c78080990566100c785812d068e053c4c88f04801707f401780f1001a00742f9801506ee002c00e80150d2a00bc00685f303fa03c42cf858919e211640208b1318ee10f406e833500aa1b5c1c883c3016a01d403f8c3d17e2) (ReplayFast.packedGroup 6 0x22200dc02d016200840048069001a007404c803d098e05b400d402d81e2002403480f3001a01f473f847b1c250086078800d003a00840b78f0280430024006809900d211ec078879d0f420ac417a8e8d00d2006a00ec00d001201a4079807d0731006e00180ca802f017c71c40158f7a3462008c00d001200840008011002e100c20480150eb6013c091803b00821d5401a4015801a01d400a804101e2193a00bc0430e960054008800100420104006800901e2006c15b82c91392048c07a80168037010403a8045001a006c03d814b023e1d5a00dc0430e9601d4006801b0f4e00540088001008a025c0208009003a473c9ae88bd006d007600a804100861d2c03a80f1002200040108045012e0024090803b05061f5c061870b01e6007401483e713d23d32014c3e70965007607881491e65005601080130022000400a876d08a203a200ac075008a037c957800901aa1e040908313003900460108075008a025c006801100f6005406a80df08e6016c3c792a700520484386870f04c600b41c283ad255900b62398013001200e491192ac805300a403a8021002a037c06a8781002201eca79802c805301d40228015002201ec23981dd089602bc1638050802b02cc008807b008203c4021874b00421d6c03a800d0012012c091804f0f4e066402b950d08960054174804d008e4d1c3fc802880af003405b404b808203c4006803301a25432021c0410002008403a80450012010c3b681210476357a021cba31f8900b60598772800301d401080d928ee119c0518041001a042c059943b24ce0344a79800101e25432010c04300ea01143a381210042035406f8781062600b2010c075008a010c3a381210e96002401083c3047601acb008872804301d402280430e8e0484004805703321d2c0258021080e3df2010c075008a010c3a3812100121d2c010405780ea0034085404b80ea00340858015008601d402287470242002461c806a808701d400687a8806f00240cc80f101ea3ccc08282f0806b0fb41d184510067015405b402d80124abc00ed43900a10046006813a801305040048011002a00b401a8069003a4cc4003920701c6001407693bd1b9e383a00ecfb9006600dc030802d006a1e74008817700d201b4025815d01b6007438182f5025e1d341108962806701840198042806f004401a977b006e020402b406184e2004401680352ef61e5c3ce817700d2012c15882ab00de03440478331069e3b147748eeb00c23ada037c03500960aac1588271002200b4bbd87970f3a1e8439e806905a60bd407d909b026601bc08390f7208a2b4c830406f9e8a058c78c80618e9e0b9c972404b802200b401a977b0f4201ba021c02d006a1e8484d40358022039c01a403780c24b4a01ac36f005a00d403481511e4d00d60168069006e00d40288151050100d60088015006a010c008802d02ee01a402594930082000c5ab8b81156221845c7404b80062ce2021c07f051239d201dc075017d00d6173807521ed00be5c780e116a900b6004813a803b1cbc381874c8023024c01781010022050400e802f00ea3c9c409802d098a010407581491e8d00b60178254803b01d40564011803a01d40a08011005e05a200ec011005e050400e84cd06dd00460aa8011028200bc3d0802d10ca050c094817f0362535c001855d173500b6017814102aa1e84037802f028205543d081450f2e1e740348011254a14348f293b30086559c09f8147039a0abcb7783f907f60bd45d18114802300bc0ab814d00f216b42f18141012600443828316802300bc0a0801102ae27146f88036802300bc0ab814d00f216b42f181530282024c27291e1010e061c007819500d249b437e83b28013004403b808b005e002405e818b09c65dec0c4802d0db6003c06e809100ba01a49fc400980ea00d403b808b001202cc0fa4035802201dc050805f00ee0394008c02f02ee01dc04581c3037e4b4c04f805f012201a40c280110006012c07c8801139e2e6c2148421184655ac067815f04863f8a008c09f0f2601a403b8797014e00bc195808b030a0174048805f038606fc0bb800300961e0405482f5025e10cc01d8035002205b442891a9019e0272008c161012a150c008889e815301a406580d2814f00bc04f808b00d20174048805f038605dc068968f2d06029c219866d0b7251f43d780a90f2e25ca054c09f01220174034802f02ee03442199683014e19b4b47808b28fa017c3fd409f80ea02a2014c09f005102a60178077011602cc0c28284814301d4054402d80ee00bc0c5977b014200b408140dd9b4636541a381751b320cac69840598256016204fcadf1f11021e69e8e0102ea37ba02cc183013d002e005808b010e026406e8059010e023407340dd808a0234043807900ea02dc3cb8127139e0ab202cc17b04c500b6050832701f9002e03a80dd00d2022c046800b00d6176c0438099005a01642308465080a06640154059805a021c8f585db00160334045806b0bb20264a1e80d100fa0e349418266805b021c8f5808d0016176c2ec8445005a5ca4b908431008d002e2ed85d90116021c04c808d002a045c07991eb00b21024203928b0636034403e80bb1c5a382c173800a822f03740488db10ab5016604580f300b205ca023c045015d006602e8091277e011c2ed855f0aaa))) (q (ReplayFast.packedGroup 5 0x184c0c792ef23c21b6c007801781ee053c0bc8084801f001c0068003031e478436d861303ba01a408794df001600140078009267e10ac00b8079003a055c056817901ae01243cf817102a60dd417b9411057e01b200bc003267e10a400691e103ba01a408792a50016001400780092e1605ac04c899113e2069420140078006002c0028069001a005c00c84c5000e014200cc0790279005e006836e8017000c3cb87a101a900160019341000a1e4c001805f01a90016007805d000601cc00681dd002e19b4005801b00120064002805f0f460084a92826b051a0c7c302816704710086006805f001e005c00d87a327ca002402e800300e607743368069083a589c0be85c902c9002e004800d00320014001807300d203cc04c800a80370024006805d000601cc0ee866d0032001403480f30f2e1e74010801b0017002c31f924329be5494203962702b200aa00dc009003201cc3a2874900360d343ac82cf140500662d98018803701cc0ee80090035008603981dd0012026420e87450e92006ea9280310c0a00662d7863e802f000c9a080ab00a1003e001846500e2123421280732bca01a420f80c901360024006800f0f2e4ecc902949b01de1074b1380ab2662009c0018465019201cc0ee800d00120174302863f201e599c005400f80061194038848d084a4f240348b9d083e032404d81dd001a0024007805d0726005c0418099083a599c153805304ae181200bc00300e2107c06481dd00d2003408c80ff03e21e8a007c0d100e60774031812d0cb6043400782bb1c9d003e20e813904360dba002c5b50235000e02080170006003cb869707001a002403480f300fa006c00c83e70009006600780031711003e038800f001a002403480f300fa03c400c80991c31006600d844900e2123421580b5019a00fc04d800f001a002403480f300fa03c4034800d00123864b6082b3132227047a48f3b068e3cda007c00d001201a4079807d0036076c0078071016a033404d803f201a38e44c8801901320acc0c9400f801a002400b800300d203cc03e801b2e1a5c1c0148005801a113c02a81db00d2002402280751c723f6406282b3001e001403283a10046064a00bc01b0042002403480f3016a033401f80710136003403e81db2136005c00c809913220acc012909e8043000c5c4802d00060034004806901e601f400d8589004200bc070802908fe015445488a7106e210c08981af016202e4092934916810086034800d001203cc03e8589004100b60018b988043044441b88a91ae9006e0a480f1001201a4079800d003601f46b58e1313224c6c03280071e123eb4063401d811a) (q (ReplayFast.packedGroup 3 0x12003c35d1e0d0016008807502110006003800b000a01d400180090002028c06c84670c7e26f46ee921b05be0a8c96b8749001a1f1c00a80c0801b000c03a800b000a002400380010c7e028c4de82df01b23774a3b92d70e92056c6568a7700b22bca005c0b3000600cc5908cf102622184688400780ea000c09b400580ea019c001c00d001201a4079807d0006004c0028069001a002c0078007263602ec0b5400f800a000c03981dd00d2003400380190c26063c977800f23c2029436d80168033000c03981dd00d20034004931f2a4a007c3a8841d2c4e04d430f97670345003e003800d00060774034800500e6) (ReplayFast.packedGroup 0 0x28003027601ec001804100ea0f340a480f1000e0002002c0090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36149 : (runProg 6 (evenMask 217) (s36149,get4 s36149 0) p36149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h60 h62 h64 h72 h80 h88 h103 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36149 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R Z3261 u125 125) 127),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨(R Z746 u16 16),(R (R Z4584 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1461 u124 124),(R (R Z5401 u62 62) u126 126),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2217,(R Z6630 u44 44),Z2217,Z2217⟩⟩,⟨⟨Z165,Z3540,(R (R Z7653 u44 44) u88 88),Z165⟩,⟨Z997,(R (R Z5000 u62 62) u126 126),Z997,Z997⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5561 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2359 109),Z6887,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u8 Z363 8),Z3765,(R Z7799 u44 44),(R u8 Z363 8)⟩,⟨Z1155,Z5138,Z1155,Z1155⟩,⟨(R Z1840 u44 44),(R Z5761 u103 103),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2532 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z546,Z4208,Z546,Z546⟩,⟨Z1355,(R Z5260 u103 103),Z1355,Z1355⟩,⟨Z1999,(R Z6166 u64 64),Z1999,Z1999⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7299 u16 16) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3339,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z894,(R (R Z4686 u62 62) u126 126),Z894,Z894⟩,⟨(R u93 Z1484 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2239,(R Z6778 u64 64),Z2239,Z2239⟩⟩,⟨⟨Z218,Z3613,(R (R Z7684 u64 64) u88 88),Z218⟩,⟨Z1017,Z5057,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5609 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2421 109),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3824,(R Z7841 u64 64),(R u65 Z447 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z5170 u62 62) u103 103) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1861,(R (R Z5841 u62 62) u126 126),Z1861,Z1861⟩,⟨(R u49 Z2586 49),(R Z7109 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z565,(R (R Z4306 u62 62) u126 126),Z565,Z565⟩,⟨Z1388,(R (R Z5305 u62 62) u126 126),Z1388,Z1388⟩,⟨(R u120 Z2073 120),(R (R (R Z6323 u16 16) u44 44) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2883 120),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3422,(R Z7546 u44 44),(R u65 Z67 65)⟩,⟨Z930,Z4926,Z930,Z930⟩,⟨(R u29 Z1506 29),Z5476,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2293 u124 124),Z6800,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z283,Z3651,(R (R Z7717 u44 44) u64 64),Z283⟩,⟨Z1042,Z5077,Z1042,Z1042⟩,⟨Z1757,Z5658,Z1757,Z1757⟩,⟨Z2482,(R Z6973 u88 88),Z2482,Z2482⟩⟩,⟨⟨Z495,Z4070,Z495,Z495⟩,⟨Z1254,Z5208,Z1254,Z1254⟩,⟨(R u109 Z1917 109),Z6010,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2651 u56 56),(R Z7152 u44 44),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z607,(R (R Z4364 u62 62) u126 126),Z607,Z607⟩,⟨Z1412,Z5333,Z1412,Z1412⟩,⟨Z2156,Z6378,Z2156,Z2156⟩,⟨Z2992,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R (R Z7617 u44 44) u64 64),(R u65 Z116 65)⟩,⟨Z971,(R (R Z4964 u62 62) u126 126),Z971,Z971⟩,⟨(R u93 Z1580 93),(R Z5524 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2318 109),(R Z6841 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u8 Z310 8),Z3718,(R Z7750 u44 44),(R u8 Z310 8)⟩,⟨Z1116,Z5104,Z1116,Z1116⟩,⟨(R Z1812 u103 103),(R (R Z5715 u62 62) u126 126),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2514 113),(R Z7008 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z511,Z4151,Z511,Z511⟩,⟨Z1329,Z5235,Z1329,Z1329⟩,⟨Z1966,Z6090,Z1966,Z1966⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z7200 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4462 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1429 60),Z5366,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2182,(R Z6470 u88 88),Z2182,Z2182⟩,⟨(R u60 Z3054 60),(R (R Z7447 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3300 127),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),(R (R Z4615 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1465 u124 124),Z5420,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2222,(R Z6686 u64 64),Z2222,Z2222⟩⟩,⟨⟨Z181,Z3564,(R Z7662 u88 88),Z181⟩,⟨Z1001,Z5014,Z1001,Z1001⟩,⟨(R Z1654 u88 88),Z5572,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2381 u126 126),(R Z6894 u44 44),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u8 Z372 8),Z3795,(R Z7816 u64 64),(R u8 Z372 8)⟩,⟨Z1167,(R (R Z5146 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1848,(R (R Z5777 u62 62) u126 126),Z1848,Z1848⟩,⟨(R u113 Z2552 113),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z551,(R Z4223 u103 103),Z551,Z551⟩,⟨Z1359,(R (R Z5266 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2030,Z6198,Z2030,Z2030⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3357,(R Z7489 u88 88),(R u1 Z38 1)⟩,⟨Z906,(R (R Z4702 u62 62) u126 126),Z906,Z906⟩,⟨(R u93 Z1489 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2270,(R (R Z6782 u16 16) u80 80),Z2270,Z2270⟩⟩,⟨⟨(R u65 Z232 65),Z3617,(R Z7698 u44 44),(R u65 Z232 65)⟩,⟨Z1024,Z5061,Z1024,Z1024⟩,⟨Z1733,Z5620,Z1733,Z1733⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6943 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z471,Z3858,Z471,Z471⟩,⟨(R Z1199 u88 88),(R (R Z5185 u62 62) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1865,(R Z5907 u88 88),Z1865,Z1865⟩,⟨(R u113 Z2602 113),(R Z7115 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z579,Z4318,Z579,Z579⟩,⟨Z1394,Z5316,Z1394,Z1394⟩,⟨(R u45 Z2095 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7417 u16 16) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,(R Z7567 u88 88),(R u65 Z71 65)⟩,⟨Z934,Z4930,Z934,Z934⟩,⟨(R u93 Z1529 93),(R (R (R Z5486 u62 62) u103 103) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2299 45),(R Z6811 u44 44),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z293,Z3675,(R Z7731 u64 64),Z293⟩,⟨(R u93 Z1077 93),(R (R Z5086 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1762,Z5674,Z1762,Z1762⟩,⟨(R Z2486 u80 80),(R Z6977 u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z499,Z4094,Z499,Z499⟩,⟨(R u93 Z1287 93),(R Z5214 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1936,(R (R Z6042 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u120 Z2667 120),(R Z7162 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z614 u80 80),Z4384,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1416,Z5341,Z1416,Z1416⟩,⟨Z2164,Z6414,Z2164,Z2164⟩,⟨(R Z2997 u126 126),(R (R Z7435 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R Z7633 u88 88),(R u65 Z126 65)⟩,⟨Z984,Z4970,Z984,Z984⟩,⟨(R u93 Z1590 93),Z5533,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2324 109),(R Z6849 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z343,Z3733,(R Z7767 u64 64),Z343⟩,⟨Z1131,(R (R Z5113 u62 62) u126 126),Z1131,Z1131⟩,⟨(R Z1817 u103 103),Z5720,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2518 113),(R Z7017 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z522,Z4162,Z522,Z522⟩,⟨Z1341,(R Z5239 u103 103),Z1341,Z1341⟩,⟨Z1972,Z6106,Z1972,Z1972⟩,⟨Z2770,(R Z7247 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4507 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u60 Z1433 60),(R Z5374 u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2186,Z6514,Z2186,Z2186⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7453 u16 16) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R (R Z7476 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z776,(R Z4630 u103 103),Z776,Z776⟩,⟨(R u29 Z1471 29),Z5426,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2229,(R Z6730 u64 64),Z2229,Z2229⟩⟩,⟨⟨(R Z188 u72 72),Z3575,(R (R Z7667 u44 44) u88 88),(R Z188 u72 72)⟩,⟨Z1005,(R (R Z5027 u62 62) u126 126),Z1005,Z1005⟩,⟨(R (R Z1658 u80 80) u88 88),Z5589,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u45 Z2386 45),(R (R Z6917 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3811,(R Z7821 u44 44),(R (R u8 Z378 8) u16 16)⟩,⟨Z1172,(R (R Z5155 u62 62) u126 126),Z1172,Z1172⟩,⟨Z1853,(R (R (R Z5794 u62 62) u103 103) u126 126),Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z557,(R (R Z4247 u62 62) u126 126),Z557,Z557⟩,⟨Z1374,(R (R Z5283 u62 62) u126 126),Z1374,Z1374⟩,⟨(R u8 Z2039 8),(R (R Z6294 u16 16) u80 80),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u120 Z2868 120),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3370,(R Z7500 u64 64),(R u1 Z43 1)⟩,⟨Z921,Z4907,Z921,Z921⟩,⟨(R u93 Z1494 93),Z5457,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2277,(R (R (R Z6786 u16 16) u44 44) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z247,Z3632,(R Z7705 u44 44),Z247⟩,⟨Z1031,(R Z5065 u103 103),Z1031,Z1031⟩,⟨Z1749,(R (R (R Z5630 u62 62) u103 103) u126 126),Z1749,Z1749⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6954,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z478,Z3866,Z478,Z478⟩,⟨Z1206,Z5196,Z1206,Z1206⟩,⟨Z1869,(R (R Z5970 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u113 Z2612 113),Z7125,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z593,Z4332,Z593,Z593⟩,⟨Z1402,Z5322,Z1402,Z1402⟩,⟨(R u109 Z2116 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3458,(R (R Z7577 u64 64) u88 88),(R u1 Z90 1)⟩,⟨Z958,Z4941,Z958,Z958⟩,⟨(R Z1552 u126 126),(R (R Z5497 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2304 45),(R Z6826 u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3686,Z7735,(R Z297 u72 72)⟩,⟨Z1091,Z5091,Z1091,Z1091⟩,⟨Z1772,(R (R (R Z5685 u62 62) u103 103) u126 126),Z1772,Z1772⟩,⟨(R u113 Z2506 113),Z6983,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z503,Z4123,Z503,Z503⟩,⟨Z1304,Z5223,Z1304,Z1304⟩,⟨Z1946,Z6058,Z1946,Z1946⟩,⟨(R u113 Z2708 113),(R Z7187 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z618,Z4402,Z618,Z618⟩,⟨(R u60 Z1420 60),(R (R Z5350 u62 62) u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2171,Z6434,Z2171,Z2171⟩,⟨(R u60 Z3007 60),(R (R Z7439 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,(R Z7637 u88 88),(R u65 Z130 65)⟩,⟨Z989,Z4980,Z989,Z989⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5540 u62 62) u126 126),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2330 45),Z6857,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3756,(R Z7775 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1142 u88 88),Z5118,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1822,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1822,Z1822⟩,⟨(R u49 Z2523 49),(R Z7030 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z531,(R (R Z4184 u62 62) u126 126),Z531,Z531⟩,⟨Z1347,Z5247,Z1347,Z1347⟩,⟨Z1976,(R Z6122 u88 88),Z1976,Z1976⟩,⟨Z2779,Z7257,Z2779,Z2779⟩⟩,⟨⟨Z715,(R (R Z4547 u62 62) u126 126),Z715,Z715⟩,⟨Z1444,(R Z5382 u103 103),Z1444,Z1444⟩,⟨Z2204,Z6546,Z2204,Z2204⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7459 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3328,(R (R Z7481 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4665 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1475 29),Z5434,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2235,(R Z6747 u64 64),Z2235,Z2235⟩⟩,⟨⟨(R Z192 u72 72),Z3589,(R (R Z7671 u44 44) u88 88),(R Z192 u72 72)⟩,⟨Z1009,(R (R Z5040 u62 62) u126 126),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5600 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2409 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3818,(R (R Z7829 u44 44) u64 64),(R u65 Z434 65)⟩,⟨Z1190,Z5160,Z1190,Z1190⟩,⟨Z1857,(R (R (R Z5821 u62 62) u103 103) u126 126),Z1857,Z1857⟩,⟨Z2575,(R Z7100 u44 44),Z2575,Z2575⟩⟩,⟨⟨Z561,Z4256,Z561,Z561⟩,⟨Z1382,(R (R (R Z5290 u62 62) u103 103) u126 126),Z1382,Z1382⟩,⟨(R u8 Z2048 8),(R (R Z6314 u16 16) u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 Z2874 120),(R (R Z7405 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3397,(R (R Z7511 u64 64) u88 88),(R u65 Z63 65)⟩,⟨Z925,Z4916,Z925,Z925⟩,⟨(R u29 Z1501 29),(R Z5465 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2286,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2286,Z2286⟩⟩,⟨⟨(R u8 Z263 8),Z3642,(R Z7711 u64 64),(R u8 Z263 8)⟩,⟨(R Z1038 u88 88),Z5073,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1753,(R (R Z5641 u62 62) u126 126),Z1753,Z1753⟩,⟨Z2472,Z6966,Z2472,Z2472⟩⟩,⟨⟨Z488,Z4050,Z488,Z488⟩,⟨(R u8 Z1213 8),(R Z5200 u103 103),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u45 Z1885 45),Z5994,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2616 113),(R Z7138 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z600,(R Z4340 u103 103),Z600,Z600⟩,⟨Z1408,Z5329,Z1408,Z1408⟩,⟨Z2133,Z6358,Z2133,Z2133⟩,⟨(R u60 Z2950 60),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3464,Z7601,(R u1 Z101 1)⟩,⟨Z967,(R (R Z4950 u62 62) u126 126),Z967,Z967⟩,⟨(R u29 Z1556 29),Z5516,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2313 109),Z6836,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u8 Z303 8),Z3710,Z7742,(R u8 Z303 8)⟩,⟨Z1107,Z5095,Z1107,Z1107⟩,⟨Z1788,(R (R Z5700 u62 62) u126 126),Z1788,Z1788⟩,⟨(R u113 Z2510 113),(R Z6991 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z507,Z4132,Z507,Z507⟩,⟨Z1321,Z5228,Z1321,Z1321⟩,⟨Z1957,(R Z6074 u44 44),Z1957,Z1957⟩,⟨(R Z2731 u125 125),(R (R Z7194 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4416 u62 62) u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1425,(R Z5355 u103 103),Z1425,Z1425⟩,⟨Z2176,(R Z6454 u88 88),Z2176,Z2176⟩,⟨(R u127 Z3042 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3531,(R (R Z7642 u64 64) u88 88),(R u8 Z152 8)⟩,⟨Z993,Z4986,Z993,Z993⟩,⟨(R Z1628 u64 64),Z5554,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2336 45),(R (R Z6868 u44 44) u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u8 Z356 8),Z3761,Z7784,(R u8 Z356 8)⟩,⟨Z1146,Z5127,Z1146,Z1146⟩,⟨Z1830,(R (R Z5741 u62 62) u126 126),Z1830,Z1830⟩,⟨(R u49 Z2528 49),(R Z7067 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z542,Z4198,Z542,Z542⟩,⟨Z1351,Z5253,Z1351,Z1351⟩,⟨Z1989,(R Z6142 u44 44),Z1989,Z1989⟩,⟨Z2806,(R (R Z7294 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R Z721 u80 80),(R Z4559 u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1451,(R Z5390 u103 103),Z1451,Z1451⟩,⟨(R Z2211 u44 44),(R Z6574 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3255 127),(R (R Z7463 u16 16) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R Z3263 u125 125) 127),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u1 Z18 1)⟩,⟨(R Z747 u16 16),(R Z4591 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1462 u124 124),Z5403,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2218,Z6654,Z2218,Z2218⟩⟩,⟨⟨Z175,Z3542,(R (R Z7659 u64 64) u88 88),Z175⟩,⟨Z998,(R Z5004 u103 103),Z998,Z998⟩,⟨Z1639,(R (R (R Z5564 u62 62) u103 103) u126 126),Z1639,Z1639⟩,⟨(R u109 Z2360 109),(R Z6889 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u8 Z365 8),Z3773,(R Z7801 u44 44),(R u8 Z365 8)⟩,⟨Z1158,(R Z5140 u103 103),Z1158,Z1158⟩,⟨Z1845,(R Z5762 u103 103),Z1845,Z1845⟩,⟨(R u113 Z2549 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z547,Z4216,Z547,Z547⟩,⟨Z1356,Z5261,Z1356,Z1356⟩,⟨Z2001,Z6178,Z2001,Z2001⟩,⟨(R u120 Z2817 120),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨Z35,Z3341,(R (R Z7486 u16 16) u80 80),Z35⟩,⟨Z900,(R (R Z4687 u62 62) u126 126),Z900,Z900⟩,⟨(R u93 Z1485 93),Z5443,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2240,(R (R Z6779 u16 16) u80 80),Z2240,Z2240⟩⟩,⟨⟨(R u65 Z221 65),Z3614,(R (R Z7686 u64 64) u88 88),(R u65 Z221 65)⟩,⟨Z1018,Z5058,Z1018,Z1018⟩,⟨Z1712,Z5610,Z1712,Z1712⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z6940 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z455,Z3825,(R Z7842 u64 64),Z455⟩,⟨(R Z1196 u88 88),Z5173,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1862,(R (R Z5845 u62 62) u126 126),Z1862,Z1862⟩,⟨(R u49 Z2587 49),(R Z7110 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z567,(R (R Z4308 u62 62) u126 126),Z567,Z567⟩,⟨Z1390,Z5313,Z1390,Z1390⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6326 u16 16) u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7412 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,(R Z7547 u44 44),(R u65 Z68 65)⟩,⟨Z931,Z4927,Z931,Z931⟩,⟨(R u29 Z1508 29),(R (R Z5479 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2294 u124 124),(R Z6805 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z290,Z3656,Z7720,Z290⟩,⟨(R u29 Z1044 29),Z5078,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1759,(R (R Z5661 u62 62) u126 126),Z1759,Z1759⟩,⟨(R Z2483 u80 80),(R Z6974 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z496,Z4088,Z496,Z496⟩,⟨(R u29 Z1255 29),Z5209,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1920 u103 103),Z6030,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2660 120),(R Z7153 u44 44),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z611,Z4370,Z611,Z611⟩,⟨Z1413,Z5335,Z1413,Z1413⟩,⟨(R Z2157 u44 44),Z6382,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,(R Z7622 u64 64),(R u65 Z117 65)⟩,⟨Z979,Z4967,Z979,Z979⟩,⟨(R u93 Z1581 93),Z5527,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2319 109),Z6842,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z318,Z3719,(R (R Z7753 u44 44) u64 64),Z318⟩,⟨Z1119,Z5106,Z1119,Z1119⟩,⟨(R Z1813 u103 103),(R Z5717 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2515 113),Z7011,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,⟨Z1330,Z5236,Z1330,Z1330⟩,⟨Z1969,Z6094,Z1969,Z1969⟩,⟨(R Z2757 u56 56),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z671,(R (R Z4463 u62 62) u126 126),Z671,Z671⟩,⟨Z1430,Z5368,Z1430,Z1430⟩,⟨Z2183,(R Z6474 u88 88),Z2183,Z2183⟩,⟨(R u60 Z3056 60),(R (R Z7450 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z3310 120),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u65 Z22 65)⟩,⟨(R Z772 u80 80),(R (R Z4616 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1468 29),Z5422,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2223,(R (R Z6716 u16 16) u80 80),Z2223,Z2223⟩⟩,⟨⟨Z182,Z3566,(R Z7664 u88 88),Z182⟩,⟨Z1002,(R (R Z5019 u62 62) u126 126),Z1002,Z1002⟩,⟨(R Z1655 u80 80),(R (R Z5575 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2382,Z6896,Z2382,Z2382⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3799,(R Z7818 u44 44),(R (R u8 Z374 8) u16 16)⟩,⟨Z1169,Z5148,Z1169,Z1169⟩,⟨Z1849,(R (R Z5781 u62 62) u126 126),Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z554,(R Z4224 u103 103),Z554,Z554⟩,⟨Z1360,(R Z5269 u103 103),Z1360,Z1360⟩,⟨Z2032,Z6202,Z2032,Z2032⟩,⟨(R u127 Z2828 127),(R Z7331 u64 64),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,Z7490,(R u1 Z39 1)⟩,⟨Z907,(R (R Z4703 u62 62) u126 126),Z907,Z907⟩,⟨(R u93 Z1490 93),Z5454,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2272,(R (R Z6783 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨(R u65 Z233 65),Z3618,Z7701,(R u65 Z233 65)⟩,⟨Z1025,Z5062,Z1025,Z1025⟩,⟨Z1735,(R (R Z5623 u62 62) u126 126),Z1735,Z1735⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6944 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z472,Z3860,Z472,Z472⟩,⟨Z1202,Z5193,Z1202,Z1202⟩,⟨Z1866,Z5935,Z1866,Z1866⟩,⟨(R u113 Z2603 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4319,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1395,Z5317,Z1395,Z1395⟩,⟨(R u45 Z2096 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2893,(R (R Z7418 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z87,Z3454,(R (R Z7571 u44 44) u88 88),Z87⟩,⟨Z936,(R (R Z4935 u62 62) u126 126),Z936,Z936⟩,⟨(R u93 Z1531 93),Z5489,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2300 45),Z6812,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3680,(R Z7732 u64 64),(R Z294 u72 72)⟩,⟨(R u93 Z1082 93),Z5088,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1763,(R (R Z5678 u62 62) u126 126),Z1763,Z1763⟩,⟨(R Z2487 u80 80),(R Z6978 u88 88),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z500,(R (R Z4114 u62 62) u126 126),Z500,Z500⟩,⟨(R u93 Z1292 93),Z5215,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1937,Z6046,Z1937,Z1937⟩,⟨(R u120 Z2673 120),(R Z7169 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z615,Z4388,Z615,Z615⟩,⟨(R u60 Z1417 60),Z5342,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2165,Z6418,Z2165,Z2165⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7436 u16 16) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,(R Z7634 u88 88),(R u65 Z127 65)⟩,⟨Z985,(R Z4971 u103 103),Z985,Z985⟩,⟨(R u93 Z1591 93),(R Z5534 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2326 109),Z6850,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3735,(R Z7769 u44 44),(R Z347 u72 72)⟩,⟨Z1138,Z5115,Z1138,Z1138⟩,⟨Z1818,(R (R Z5723 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2519 113),(R Z7018 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z525,Z4167,Z525,Z525⟩,⟨Z1344,Z5240,Z1344,Z1344⟩,⟨Z1973,(R (R Z6110 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u120 Z2772 120),Z7248,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4508 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1440,Z5375,Z1440,Z1440⟩,⟨Z2187,Z6534,Z2187,Z2187⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R (R Z7454 u16 16) u44 44) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3320,(R (R Z7477 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4642 u62 62) u103 103) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1472 29),(R (R Z5429 u62 62) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2230,(R (R Z6733 u16 16) u80 80),Z2230,Z2230⟩⟩,⟨⟨(R Z189 u72 72),Z3577,(R (R Z7668 u44 44) u88 88),(R Z189 u72 72)⟩,⟨Z1006,(R Z5030 u103 103),Z1006,Z1006⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5590 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2393 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3813,(R (R Z7822 u44 44) u64 64),(R (R u8 Z379 8) u16 16)⟩,⟨Z1173,(R Z5157 u103 103),Z1173,Z1173⟩,⟨Z1854,(R (R Z5800 u62 62) u126 126),Z1854,Z1854⟩,⟨(R u113 Z2557 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z558,(R (R Z4248 u62 62) u126 126),Z558,Z558⟩,⟨Z1377,(R Z5285 u103 103),Z1377,Z1377⟩,⟨Z2041,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2041,Z2041⟩,⟨(R u120 Z2869 120),(R (R Z7400 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3392,(R Z7501 u88 88),(R u1 Z44 1)⟩,⟨Z922,Z4908,Z922,Z922⟩,⟨(R u93 Z1496 93),Z5459,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2279,(R (R Z6787 u16 16) u80 80),Z2279,Z2279⟩⟩,⟨⟨(R u8 Z249 8),Z3633,Z7706,(R u8 Z249 8)⟩,⟨Z1035,Z5066,Z1035,Z1035⟩,⟨Z1750,Z5633,Z1750,Z1750⟩,⟨Z2466,(R Z6958 u64 64),Z2466,Z2466⟩⟩,⟨⟨Z479,Z3868,Z479,Z479⟩,⟨(R u8 Z1207 8),Z5197,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1870,(R Z5982 u88 88),Z1870,Z1870⟩,⟨(R u113 Z2613 113),(R Z7127 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z594,Z4334,Z594,Z594⟩,⟨Z1404,(R (R Z5325 u62 62) u126 126),Z1404,Z1404⟩,⟨(R u109 Z2121 109),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,Z7582,(R u1 Z91 1)⟩,⟨Z959,Z4942,Z959,Z959⟩,⟨Z1553,(R (R Z5501 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u45 Z2306 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z298,Z3688,Z7738,Z298⟩,⟨Z1095,Z5092,Z1095,Z1095⟩,⟨Z1774,Z5688,Z1774,Z1774⟩,⟨(R u113 Z2507 113),Z6984,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z504,Z4127,Z504,Z504⟩,⟨Z1307,Z5224,Z1307,Z1307⟩,⟨Z1948,Z6062,Z1948,Z1948⟩,⟨(R u113 Z2713 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4413 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1422 60),Z5352,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2173,(R Z6449 u88 88),Z2173,Z2173⟩,⟨(R u60 Z3009 60),(R (R Z7440 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z139,Z3506,(R Z7638 u88 88),Z139⟩,⟨Z990,Z4981,Z990,Z990⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5543 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2331 45),(R Z6862 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3758,(R Z7776 u44 44),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1143 u88 88),(R Z5119 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1824,Z5733,Z1824,Z1824⟩,⟨(R u49 Z2524 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z536,Z4192,Z536,Z536⟩,⟨Z1348,Z5249,Z1348,Z1348⟩,⟨Z1983,Z6130,Z1983,Z1983⟩,⟨(R Z2785 u126 126),Z7259,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4548 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1445,Z5383,Z1445,Z1445⟩,⟨Z2207,Z6550,Z2207,Z2207⟩,⟨(R u127 Z3242 127),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3333,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4666 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1476 29),(R Z5435 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2236,(R (R Z6749 u16 16) u80 80),Z2236,Z2236⟩⟩,⟨⟨(R Z193 u72 72),Z3591,(R (R (R Z7672 u44 44) u64 64) u88 88),(R Z193 u72 72)⟩,⟨Z1010,Z5042,Z1010,Z1010⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5603,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6936 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3820,(R Z7830 u44 44),(R u65 Z440 65)⟩,⟨Z1191,(R (R Z5163 u62 62) u126 126),Z1191,Z1191⟩,⟨Z1858,(R Z5823 u103 103),Z1858,Z1858⟩,⟨(R u49 Z2576 49),(R Z7106 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z562,Z4260,Z562,Z562⟩,⟨Z1383,(R (R Z5296 u62 62) u126 126),Z1383,Z1383⟩,⟨Z2067,(R (R Z6315 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u120 Z2877 120),(R (R Z7406 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3399,Z7516,(R u65 Z64 65)⟩,⟨Z926,(R (R Z4919 u62 62) u126 126),Z926,Z926⟩,⟨(R u29 Z1502 29),(R (R Z5471 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2289 u124 124),Z6793,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z267,Z3644,(R Z7712 u44 44),Z267⟩,⟨Z1039,Z5074,Z1039,Z1039⟩,⟨Z1754,(R (R Z5645 u62 62) u126 126),Z1754,Z1754⟩,⟨Z2473,(R Z6970 u64 64),Z2473,Z2473⟩⟩,⟨⟨Z489,Z4051,Z489,Z489⟩,⟨(R u8 Z1215 8),Z5201,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u45 Z1886 45),Z5998,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2617 113),(R Z7144 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z601,Z4350,Z601,Z601⟩,⟨Z1409,Z5330,Z1409,Z1409⟩,⟨Z2136,Z6362,Z2136,Z2136⟩,⟨(R u60 Z2961 60),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3465,(R Z7612 u44 44),(R u1 Z102 1)⟩,⟨Z968,Z4952,Z968,Z968⟩,⟨(R u29 Z1564 29),(R (R Z5519 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2314 109),(R Z6838 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u8 Z306 8),Z3712,Z7745,(R u8 Z306 8)⟩,⟨Z1108,Z5097,Z1108,Z1108⟩,⟨Z1789,Z5708,Z1789,Z1789⟩,⟨(R u113 Z2511 113),Z6996,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z508,Z4135,Z508,Z508⟩,⟨Z1322,Z5229,Z1322,Z1322⟩,⟨Z1961,Z6078,Z1961,Z1961⟩,⟨Z2734,(R (R (R Z7195 u16 16) u44 44) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4422,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1426 60),Z5358,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2177,(R Z6458 u88 88),Z2177,Z2177⟩,⟨(R u127 Z3043 127),(R (R Z7444 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3536,(R (R Z7645 u44 44) u88 88),(R u8 Z158 8)⟩,⟨Z994,(R (R Z4989 u62 62) u126 126),Z994,Z994⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5557 u62 62) u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2338 45),(R Z6873 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z357 8),Z3762,(R Z7786 u64 64),(R u8 Z357 8)⟩,⟨(R Z1147 u88 88),Z5129,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1831,(R (R Z5745 u62 62) u126 126),Z1831,Z1831⟩,⟨(R u49 Z2529 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z543,Z4199,Z543,Z543⟩,⟨Z1352,(R (R Z5256 u62 62) u126 126),Z1352,Z1352⟩,⟨Z1994,Z6146,Z1994,Z1994⟩,⟨(R (R Z2808 u56 56) u63 63),(R (R (R Z7295 u16 16) u80 80) u88 88),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z722,(R Z4560 u103 103),Z722,Z722⟩,⟨Z1453,(R Z5392 u103 103),Z1453,Z1453⟩,⟨(R Z2212 u44 44),Z6582,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7464 u16 16) u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u120 Z3298 120) 127),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u65 Z19 65)⟩,⟨(R Z748 u16 16),(R Z4592 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1463 u124 124),(R (R Z5406 u62 62) u126 126),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2219,Z6674,Z2219,Z2219⟩⟩,⟨⟨Z176,Z3543,(R (R Z7660 u44 44) u88 88),Z176⟩,⟨Z999,(R (R Z5010 u62 62) u126 126),Z999,Z999⟩,⟨Z1645,Z5567,Z1645,Z1645⟩,⟨(R u109 Z2362 109),Z6890,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u8 Z366 8),Z3793,(R (R Z7802 u44 44) u64 64),(R u8 Z366 8)⟩,⟨Z1160,Z5141,Z1160,Z1160⟩,⟨Z1846,(R (R (R Z5766 u62 62) u103 103) u126 126),Z1846,Z1846⟩,⟨(R u113 Z2550 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z548,Z4220,Z548,Z548⟩,⟨Z1357,Z5262,Z1357,Z1357⟩,⟨Z2002,Z6182,Z2002,Z2002⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7301 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3351,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z901,(R (R Z4688 u62 62) u126 126),Z901,Z901⟩,⟨(R u93 Z1486 93),Z5445,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2241,(R (R Z6780 u16 16) u80 80),Z2241,Z2241⟩⟩,⟨⟨(R u65 Z226 65),Z3615,(R Z7690 u44 44),(R u65 Z226 65)⟩,⟨Z1019,Z5059,Z1019,Z1019⟩,⟨Z1723,Z5612,Z1723,Z1723⟩,⟨Z2435,(R (R Z6941 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z459,Z3830,(R Z7852 u64 64),Z459⟩,⟨(R Z1197 u88 88),(R (R Z5176 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1863,(R (R Z5855 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u49 Z2588 49),(R (R Z7111 u44 44) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z568,Z4314,Z568,Z568⟩,⟨Z1391,Z5314,Z1391,Z1391⟩,⟨Z2083,(R (R Z6330 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7415 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3439,(R (R Z7551 u44 44) u64 64),(R u65 Z69 65)⟩,⟨Z932,Z4928,Z932,Z932⟩,⟨(R u93 Z1527 93),(R Z5481 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2297 45),(R Z6806 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z291,Z3660,(R Z7722 u64 64),Z291⟩,⟨(R u93 Z1070 93),Z5079,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1760,(R (R Z5670 u62 62) u126 126),Z1760,Z1760⟩,⟨(R Z2484 u80 80),(R (R Z6975 u44 44) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z497,(R Z4091 u103 103),Z497,Z497⟩,⟨(R u93 Z1281 93),Z5211,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1924,Z6034,Z1924,Z1924⟩,⟨(R u120 Z2661 120),(R Z7154 u44 44),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4376,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1414,(R (R Z5338 u62 62) u126 126),Z1414,Z1414⟩,⟨(R Z2158 u44 44),(R Z6402 u88 88),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3493,(R Z7629 u64 64),(R u65 Z118 65)⟩,⟨Z980,Z4968,Z980,Z980⟩,⟨(R u93 Z1582 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2321 109),(R Z6847 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z320,Z3721,Z7756,Z320⟩,⟨Z1127,(R Z5107 u103 103),Z1127,Z1127⟩,⟨(R Z1814 u103 103),Z5718,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2516 113),(R Z7015 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z518,Z4156,Z518,Z518⟩,⟨Z1335,Z5237,Z1335,Z1335⟩,⟨Z1970,(R Z6098 u64 64),Z1970,Z1970⟩,⟨(R u120 Z2763 120),(R (R Z7231 u44 44) u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4464 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u60 Z1431 60),(R (R Z5371 u62 62) u126 126),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2184,(R Z6478 u88 88),Z2184,Z2184⟩,⟨(R u60 Z3061 60),(R (R Z7451 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u65 Z23 65)⟩,⟨(R Z773 u80 80),(R Z4627 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5423 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2224,(R Z6719 u88 88),Z2224,Z2224⟩⟩,⟨⟨Z183,Z3572,(R Z7665 u88 88),Z183⟩,⟨Z1003,(R Z5021 u103 103),Z1003,Z1003⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5579 u62 62) u126 126),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u45 Z2383 45),(R Z6900 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3800,(R Z7819 u44 44),(R (R u8 Z375 8) u16 16)⟩,⟨Z1170,(R Z5149 u103 103),Z1170,Z1170⟩,⟨Z1850,(R Z5789 u103 103),Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z555,Z4234,Z555,Z555⟩,⟨Z1362,(R (R Z5275 u62 62) u126 126),Z1362,Z1362⟩,⟨(R u8 Z2034 8),Z6210,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u127 Z2831 127),(R Z7352 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3361,(R Z7494 u44 44),(R u1 Z41 1)⟩,⟨Z908,(R (R Z4704 u62 62) u126 126),Z908,Z908⟩,⟨(R u93 Z1491 93),Z5455,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2273,(R (R Z6784 u16 16) u80 80),Z2273,Z2273⟩⟩,⟨⟨(R u65 Z239 65),Z3619,Z7702,(R u65 Z239 65)⟩,⟨Z1029,Z5063,Z1029,Z1029⟩,⟨Z1736,(R Z5625 u103 103),Z1736,Z1736⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z475,Z3861,Z475,Z475⟩,⟨Z1203,Z5194,Z1203,Z1203⟩,⟨Z1867,Z5954,Z1867,Z1867⟩,⟨(R u113 Z2604 113),Z7120,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4326,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1396,Z5318,Z1396,Z1396⟩,⟨(R u109 Z2110 109),(R (R Z6343 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z88,Z3455,(R Z7572 u88 88),Z88⟩,⟨Z941,Z4939,Z941,Z941⟩,⟨(R u93 Z1532 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2301 45),(R Z6817 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3682,Z7733,(R Z295 u72 72)⟩,⟨(R u93 Z1083 93),Z5089,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,(R Z5680 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2495 49),(R Z6979 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z501,(R (R Z4115 u62 62) u126 126),Z501,Z501⟩,⟨(R u93 Z1293 93),Z5217,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1940,Z6050,Z1940,Z1940⟩,⟨(R Z2678 u124 124),(R Z7171 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4390 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1418,(R Z5344 u103 103),Z1418,Z1418⟩,⟨Z2166,Z6426,Z2166,Z2166⟩,⟨Z2999,(R (R (R Z7437 u16 16) u44 44) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,(R Z7635 u88 88),(R u65 Z128 65)⟩,⟨Z986,(R (R Z4977 u62 62) u126 126),Z986,Z986⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5535,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6855 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3737,Z7770,(R (R Z348 u72 72) u103 103)⟩,⟨Z1139,Z5116,Z1139,Z1139⟩,⟨Z1819,(R Z5725 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2521 113),(R (R Z7021 u44 44) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z528,(R (R Z4182 u62 62) u126 126),Z528,Z528⟩,⟨Z1345,Z5242,Z1345,Z1345⟩,⟨Z1974,Z6114,Z1974,Z1974⟩,⟨(R u120 Z2773 120),Z7249,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z696,(R (R Z4545 u62 62) u126 126),Z696,Z696⟩,⟨Z1441,Z5376,Z1441,Z1441⟩,⟨Z2188,Z6538,Z2188,Z2188⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3325,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4643 u62 62) u103 103) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1473 29),Z5431,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2231,(R Z6736 u88 88),Z2231,Z2231⟩⟩,⟨⟨(R Z190 u72 72),Z3578,(R (R Z7669 u44 44) u88 88),(R Z190 u72 72)⟩,⟨Z1007,(R (R (R Z5034 u62 62) u103 103) u126 126),Z1007,Z1007⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5593,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2395 45),(R (R Z6933 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3816,(R (R Z7826 u44 44) u64 64),(R u1 Z408 1)⟩,⟨Z1186,Z5158,Z1186,Z1186⟩,⟨Z1855,(R (R Z5805 u62 62) u126 126),Z1855,Z1855⟩,⟨(R u113 Z2558 113),(R Z7083 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z559,Z4254,Z559,Z559⟩,⟨Z1380,(R Z5286 u103 103),Z1380,Z1380⟩,⟨(R u8 Z2043 8),(R (R Z6310 u16 16) u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2871 120),(R (R Z7403 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3393,(R (R Z7505 u44 44) u88 88),(R u1 Z45 1)⟩,⟨Z923,Z4911,Z923,Z923⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5462 u62 62) u126 126),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2281,(R (R Z6790 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨(R u8 Z261 8),Z3639,Z7709,(R u8 Z261 8)⟩,⟨(R Z1036 u88 88),Z5068,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1751,(R (R Z5636 u62 62) u126 126),Z1751,Z1751⟩,⟨Z2467,Z6962,Z2467,Z2467⟩⟩,⟨⟨Z483,Z3875,Z483,Z483⟩,⟨(R u8 Z1209 8),Z5198,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1871,Z5986,Z1871,Z1871⟩,⟨(R u113 Z2614 113),(R Z7130 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z595,Z4336,Z595,Z595⟩,⟨Z1406,Z5327,Z1406,Z1406⟩,⟨(R u109 Z2122 109),Z6350,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2942 u125 125),(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3462,(R Z7587 u64 64),(R u1 Z92 1)⟩,⟨Z960,Z4946,Z960,Z960⟩,⟨(R u29 Z1554 29),Z5511,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2307 45),(R Z6832 u44 44),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3707,(R Z7740 u64 64),(R Z299 u72 72)⟩,⟨Z1096,Z5093,Z1096,Z1096⟩,⟨Z1782,(R (R Z5691 u62 62) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2508 113),(R Z6985 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z505,Z4128,Z505,Z505⟩,⟨Z1315,Z5226,Z1315,Z1315⟩,⟨Z1951,Z6066,Z1951,Z1951⟩,⟨(R u113 Z2714 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4414 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1423 60),Z5353,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2174,(R Z6450 u88 88),Z2174,Z2174⟩,⟨(R u127 Z3037 127),(R (R Z7441 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨Z141,Z3512,(R Z7639 u88 88),Z141⟩,⟨Z991,Z4982,Z991,Z991⟩,⟨Z1606,(R (R Z5549 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u45 Z2333 45),(R Z6863 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3759,(R Z7777 u44 44),(R Z352 u103 103)⟩,⟨(R Z1144 u88 88),Z5122,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1825,(R (R Z5736 u62 62) u126 126),Z1825,Z1825⟩,⟨(R u49 Z2525 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z539,Z4194,Z539,Z539⟩,⟨Z1349,(R Z5250 u103 103),Z1349,Z1349⟩,⟨Z1984,Z6134,Z1984,Z1984⟩,⟨Z2787,Z7266,Z2787,Z2787⟩⟩,⟨⟨(R Z719 u80 80),Z4555,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1447,Z5385,Z1447,Z1447⟩,⟨Z2209,(R Z6566 u64 64),Z2209,Z2209⟩,⟨(R u127 Z3244 127),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3335,(R (R Z7483 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4667 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1477 29),Z5436,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2237,(R Z6763 u64 64),Z2237,Z2237⟩⟩,⟨⟨Z194,Z3594,(R Z7675 u88 88),Z194⟩,⟨Z1014,(R (R Z5045 u62 62) u126 126),Z1014,Z1014⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5606 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2412 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3821,(R (R Z7831 u44 44) u64 64),(R u65 Z441 65)⟩,⟨Z1192,(R Z5165 u103 103),Z1192,Z1192⟩,⟨Z1859,(R (R (R Z5826 u62 62) u103 103) u126 126),Z1859,Z1859⟩,⟨(R u49 Z2578 49),(R Z7107 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z563,Z4273,Z563,Z563⟩,⟨Z1384,Z5298,Z1384,Z1384⟩,⟨(R u120 Z2068 120),(R (R Z6318 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2878 120),(R (R Z7409 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3401,Z7519,(R u65 Z65 65)⟩,⟨Z927,Z4923,Z927,Z927⟩,⟨(R u29 Z1503 29),(R Z5473 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2291 u124 124),Z6795,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z281,Z3645,(R Z7715 u44 44),Z281⟩,⟨(R Z1040 u88 88),Z5075,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1755,Z5653,Z1755,Z1755⟩,⟨Z2475,(R Z6971 u88 88),Z2475,Z2475⟩⟩,⟨⟨Z491,Z4066,Z491,Z491⟩,⟨(R u8 Z1218 8),Z5203,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u109 Z1905 109),(R Z6002 u44 44),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,(R Z7145 u44 44),Z2628,Z2628⟩⟩,⟨⟨Z605,(R (R Z4362 u62 62) u126 126),Z605,Z605⟩,⟨Z1410,Z5331,Z1410,Z1410⟩,⟨Z2144,Z6366,Z2144,Z2144⟩,⟨(R u60 Z2962 60),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3467,(R Z7613 u44 44),(R u1 Z104 1)⟩,⟨Z969,Z4957,Z969,Z969⟩,⟨(R u29 Z1565 29),Z5521,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2315 109),Z6839,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3715,(R Z7748 u44 44),(R u8 Z308 8)⟩,⟨Z1111,(R (R Z5100 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1791,(R Z5709 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2512 113),(R Z7000 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z509,Z4136,Z509,Z509⟩,⟨Z1327,Z5230,Z1327,Z1327⟩,⟨Z1962,Z6082,Z1962,Z1962⟩,⟨Z2744,(R (R Z7197 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4439 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1427,(R (R Z5361 u62 62) u126 126),Z1427,Z1427⟩,⟨Z2179,(R Z6462 u88 88),Z2179,Z2179⟩,⟨(R u127 Z3044 127),(R (R Z7445 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3538,(R Z7649 u88 88),(R u8 Z159 8)⟩,⟨Z995,Z4991,Z995,Z995⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5559 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),(R Z6882 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z359 8),Z3763,(R Z7795 u64 64),(R u8 Z359 8)⟩,⟨Z1148,Z5133,Z1148,Z1148⟩,⟨Z1834,(R Z5753 u103 103),Z1834,Z1834⟩,⟨(R u49 Z2530 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z544,Z4200,Z544,Z544⟩,⟨Z1353,Z5258,Z1353,Z1353⟩,⟨Z1996,Z6150,Z1996,Z1996⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7296 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z724,(R (R Z4582 u62 62) u126 126),Z724,Z724⟩,⟨Z1456,(R (R (R Z5395 u62 62) u103 103) u126 126),Z1456,Z1456⟩,⟨(R Z2213 u44 44),Z6586,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7465 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u120 Z3299 120) 127),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u65 Z20 65)⟩,⟨Z750,(R (R Z4614 u62 62) u126 126),Z750,Z750⟩,⟨(R Z1464 u124 124),(R (R Z5410 u62 62) u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2220,Z6682,Z2220,Z2220⟩⟩,⟨⟨Z177,Z3551,(R Z7661 u88 88),Z177⟩,⟨Z1000,(R Z5013 u103 103),Z1000,Z1000⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5570 u62 62) u126 126),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2364 109),Z6892,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z369 8),Z3794,Z7805,(R u8 Z369 8)⟩,⟨Z1161,Z5143,Z1161,Z1161⟩,⟨Z1847,(R (R Z5772 u62 62) u126 126),Z1847,Z1847⟩,⟨(R u113 Z2551 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z550,(R Z4222 u103 103),Z550,Z550⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨Z2003,Z6194,Z2003,Z2003⟩,⟨(R u120 Z2820 120),(R (R Z7305 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3352,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨Z905,(R (R Z4701 u62 62) u126 126),Z905,Z905⟩,⟨(R u93 Z1487 93),Z5447,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2269,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2269,Z2269⟩⟩,⟨⟨(R u65 Z227 65),Z3616,Z7694,(R u65 Z227 65)⟩,⟨Z1023,Z5060,Z1023,Z1023⟩,⟨Z1725,(R (R Z5615 u62 62) u126 126),Z1725,Z1725⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6942 u16 16) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z465,Z3854,Z465,Z465⟩,⟨(R Z1198 u88 88),(R (R Z5181 u62 62) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1864,Z5883,Z1864,Z1864⟩,⟨(R u49 Z2591 49),(R Z7112 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z573,Z4316,Z573,Z573⟩,⟨Z1393,Z5315,Z1393,Z1393⟩,⟨(R u45 Z2084 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,(R Z7556 u64 64),(R u65 Z70 65)⟩,⟨Z933,(R Z4929 u103 103),Z933,Z933⟩,⟨(R u93 Z1528 93),(R Z5483 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2298 45),Z6807,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z292,Z3672,Z7727,Z292⟩,⟨(R u93 Z1076 93),Z5083,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1761,(R Z5672 u103 103),Z1761,Z1761⟩,⟨(R Z2485 u80 80),(R Z6976 u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z498,(R Z4092 u103 103),Z498,Z498⟩,⟨(R u93 Z1286 93),Z5213,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1931,Z6038,Z1931,Z1931⟩,⟨(R u120 Z2666 120),(R (R Z7157 u44 44) u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z613 u80 80),Z4378,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1415,Z5340,Z1415,Z1415⟩,⟨(R Z2159 u44 44),Z6410,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7434 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,(R Z7631 u64 64),(R u65 Z125 65)⟩,⟨Z983,Z4969,Z983,Z983⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5532,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2322 109),Z6848,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z340,Z3724,(R Z7758 u64 64),Z340⟩,⟨Z1128,Z5110,Z1128,Z1128⟩,⟨Z1815,Z5719,Z1815,Z1815⟩,⟨(R u113 Z2517 113),(R Z7016 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z519,(R Z4159 u103 103),Z519,Z519⟩,⟨Z1336,Z5238,Z1336,Z1336⟩,⟨Z1971,Z6102,Z1971,Z1971⟩,⟨(R u120 Z2764 120),Z7245,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4506 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u60 Z1432 60),Z5373,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2185,Z6510,Z2185,Z2185⟩,⟨(R u60 Z3067 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,(R (R Z7475 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z774 u80 80),(R Z4628 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1470 29),Z5424,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2225,(R Z6724 u44 44),Z2225,Z2225⟩⟩,⟨⟨Z187,Z3574,(R (R Z7666 u64 64) u88 88),Z187⟩,⟨Z1004,Z5022,Z1004,Z1004⟩,⟨(R (R Z1657 u80 80) u88 88),Z5587,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u45 Z2384 45),(R Z6905 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3810,(R Z7820 u44 44),(R (R u8 Z377 8) u16 16)⟩,⟨Z1171,Z5150,Z1171,Z1171⟩,⟨Z1851,(R Z5790 u103 103),Z1851,Z1851⟩,⟨(R u113 Z2555 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z556,(R (R Z4246 u62 62) u126 126),Z556,Z556⟩,⟨Z1368,(R Z5277 u103 103),Z1368,Z1368⟩,⟨(R u8 Z2037 8),Z6238,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u120 Z2867 120),(R (R Z7398 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3366,Z7495,(R u1 Z42 1)⟩,⟨Z920,Z4906,Z920,Z920⟩,⟨(R u93 Z1493 93),(R Z5456 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2275,(R (R Z6785 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z244,Z3620,(R Z7704 u64 64),Z244⟩,⟨Z1030,Z5064,Z1030,Z1030⟩,⟨Z1737,(R Z5627 u103 103),Z1737,Z1737⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6952 u44 44),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z476,Z3864,Z476,Z476⟩,⟨(R u8 Z1204 8),Z5195,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1868,Z5962,Z1868,Z1868⟩,⟨(R u113 Z2605 113),(R Z7121 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4329,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1401,Z5320,Z1401,Z1401⟩,⟨(R u109 Z2115 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2927 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,(R Z7575 u88 88),(R u1 Z89 1)⟩,⟨Z954,Z4940,Z954,Z954⟩,⟨(R u93 Z1534 93),Z5494,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2302 45),(R (R Z6822 u44 44) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3684,(R Z7734 u44 44),(R Z296 u72 72)⟩,⟨(R u93 Z1088 93),Z5090,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1770,(R Z5682 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2505 49),(R (R Z6981 u64 64) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z502,(R (R Z4116 u62 62) u126 126),Z502,Z502⟩,⟨(R u93 Z1299 93),(R (R Z5220 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1943,(R Z6054 u88 88),Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4392 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1419,Z5347,Z1419,Z1419⟩,⟨Z2170,Z6430,Z2170,Z2170⟩,⟨(R u60 Z3002 60),(R (R Z7438 u16 16) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3501,(R (R Z7636 u44 44) u88 88),(R u65 Z129 65)⟩,⟨Z988,Z4979,Z988,Z988⟩,⟨(R u93 Z1593 93),Z5537,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2329,(R Z6856 u44 44),Z2329,Z2329⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3738,Z7773,(R (R Z349 u72 72) u103 103)⟩,⟨Z1140,Z5117,Z1140,Z1140⟩,⟨Z1821,(R Z5727 u103 103),Z1821,Z1821⟩,⟨Z2522,(R Z7026 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z530,(R (R Z4183 u62 62) u126 126),Z530,Z530⟩,⟨Z1346,(R (R Z5245 u62 62) u126 126),Z1346,Z1346⟩,⟨Z1975,Z6118,Z1975,Z1975⟩,⟨(R u120 Z2776 120),Z7251,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z714,(R (R Z4546 u62 62) u126 126),Z714,Z714⟩,⟨Z1442,(R (R Z5380 u62 62) u126 126),Z1442,Z1442⟩,⟨Z2189,(R Z6542 u44 44),Z2189,Z2189⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7458 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3327,(R (R Z7480 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4644 u62 62) u103 103) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1474 29),Z5432,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2232,(R Z6741 u44 44),Z2232,Z2232⟩⟩,⟨⟨Z191,Z3579,(R (R Z7670 u44 44) u88 88),Z191⟩,⟨Z1008,Z5037,Z1008,Z1008⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5596 u62 62) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2397 45),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z429,Z3817,(R Z7827 u44 44),Z429⟩,⟨Z1187,Z5159,Z1187,Z1187⟩,⟨Z1856,(R (R Z5809 u62 62) u126 126),Z1856,Z1856⟩,⟨Z2574,(R Z7095 u88 88),Z2574,Z2574⟩⟩,⟨⟨Z560,Z4255,Z560,Z560⟩,⟨Z1381,(R Z5287 u103 103),Z1381,Z1381⟩,⟨(R u8 Z2045 8),(R (R Z6311 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 Z2872 120),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3395,(R Z7506 u88 88),(R u65 Z62 65)⟩,⟨Z924,Z4912,Z924,Z924⟩,⟨Z1500,Z5464,Z1500,Z1500⟩,⟨Z2283,(R (R Z6791 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨(R u8 Z262 8),Z3641,Z7710,(R u8 Z262 8)⟩,⟨(R Z1037 u88 88),(R (R Z5071 u62 62) u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1752,Z5638,Z1752,Z1752⟩,⟨Z2469,(R Z6964 u44 44),Z2469,Z2469⟩⟩,⟨⟨Z486,Z3881,Z486,Z486⟩,⟨Z1212,Z5199,Z1212,Z1212⟩,⟨(R u45 Z1873 45),Z5990,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2615 113),(R Z7136 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z599,(R Z4338 u103 103),Z599,Z599⟩,⟨Z1407,Z5328,Z1407,Z1407⟩,⟨(R u109 Z2128 109),(R Z6354 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R Z7590 u44 44),(R u1 Z100 1)⟩,⟨Z962,Z4947,Z962,Z962⟩,⟨(R u29 Z1555 29),Z5512,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2312 45),Z6833,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z300,Z3708,(R Z7741 u44 44),Z300⟩,⟨Z1106,(R Z5094 u103 103),Z1106,Z1106⟩,⟨Z1783,(R (R Z5696 u62 62) u126 126),Z1783,Z1783⟩,⟨(R u113 Z2509 113),Z6989,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z506,Z4130,Z506,Z506⟩,⟨Z1316,(R Z5227 u103 103),Z1316,Z1316⟩,⟨Z1954,Z6070,Z1954,Z1954⟩,⟨(R u113 Z2719 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4415 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1424,Z5354,Z1424,Z1424⟩,⟨Z2175,(R Z6451 u88 88),Z2175,Z2175⟩,⟨(R u127 Z3038 127),(R (R Z7442 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3528,(R Z7640 u88 88),(R u8 Z146 8)⟩,⟨Z992,(R Z4983 u103 103),Z992,Z992⟩,⟨(R Z1627 u16 16),(R Z5551 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2334 45),(R Z6866 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z354 8),Z3760,(R (R Z7781 u44 44) u64 64),(R u8 Z354 8)⟩,⟨(R Z1145 u88 88),(R (R Z5125 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1828,Z5738,Z1828,Z1828⟩,⟨(R u49 Z2526 49),(R Z7061 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z541,Z4196,Z541,Z541⟩,⟨Z1350,Z5251,Z1350,Z1350⟩,⟨Z1987,Z6138,Z1987,Z1987⟩,⟨Z2803,(R (R Z7293 u16 16) u80 80),Z2803,Z2803⟩⟩,⟨⟨(R Z720 u80 80),Z4556,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1450,(R (R Z5388 u62 62) u126 126),Z1450,Z1450⟩,⟨(R Z2210 u44 44),Z6570,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3245 127),(R (R Z7462 u16 16) u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3337,(R (R Z7484 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z883,(R (R Z4668 u62 62) u126 126),Z883,Z883⟩,⟨(R u29 Z1483 29),Z5438,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2238,(R (R Z6764 u16 16) u80 80),Z2238,Z2238⟩⟩,⟨⟨(R u1 Z195 1),Z3595,(R (R Z7677 u64 64) u88 88),(R u1 Z195 1)⟩,⟨Z1015,(R (R Z5049 u62 62) u126 126),Z1015,Z1015⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5608,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z6938 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R (R Z7832 u44 44) u64 64),(R u65 Z446 65)⟩,⟨Z1193,(R Z5167 u103 103),Z1193,Z1193⟩,⟨Z1860,(R (R (R Z5830 u62 62) u103 103) u126 126),Z1860,Z1860⟩,⟨(R u49 Z2579 49),(R Z7108 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z564,(R Z4284 u103 103),Z564,Z564⟩,⟨Z1385,(R (R Z5301 u62 62) u126 126),Z1385,Z1385⟩,⟨(R u120 Z2070 120),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2880 120),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3417,(R Z7524 u44 44),(R u65 Z66 65)⟩,⟨Z929,Z4924,Z929,Z929⟩,⟨(R u29 Z1505 29),Z5474,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2292 u124 124),(R Z6799 u44 44),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z282,Z3649,(R Z7716 u44 44),Z282⟩,⟨(R Z1041 u88 88),Z5076,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1756,Z5654,Z1756,Z1756⟩,⟨Z2478,(R Z6972 u88 88),Z2478,Z2478⟩⟩,⟨⟨Z492,Z4068,Z492,Z492⟩,⟨(R Z1223 u56 56),(R (R Z5206 u62 62) u126 126),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u109 Z1906 109),Z6006,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z2648 60),(R Z7151 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z606,(R (R Z4363 u62 62) u126 126),Z606,Z606⟩,⟨Z1411,(R Z5332 u103 103),Z1411,Z1411⟩,⟨Z2145,(R Z6374 u44 44),Z2145,Z2145⟩,⟨Z2982,(R (R (R Z7430 u16 16) u80 80) u88 88),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,(R Z7614 u44 44),(R u65 Z115 65)⟩,⟨Z970,(R Z4958 u103 103),Z970,Z970⟩,⟨(R u29 Z1567 29),Z5523,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2317 109),Z6840,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u8 Z309 8),Z3716,(R Z7749 u44 44),(R u8 Z309 8)⟩,⟨Z1114,Z5103,Z1114,Z1114⟩,⟨Z1800,Z5712,Z1800,Z1800⟩,⟨(R u113 Z2513 113),(R Z7002 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z510,Z4138,Z510,Z510⟩,⟨Z1328,(R (R Z5233 u62 62) u126 126),Z1328,Z1328⟩,⟨Z1963,Z6086,Z1963,Z1963⟩,⟨Z2753,(R (R Z7199 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4442,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1428 60),Z5363,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2180,(R (R Z6466 u44 44) u88 88),Z2180,Z2180⟩,⟨(R Z3049 u124 124),(R (R (R Z7446 u16 16) u44 44) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3539,(R (R Z7651 u64 64) u88 88),(R u8 Z160 8)⟩,⟨Z996,Z4997,Z996,Z996⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5560 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z360 8),Z3764,(R Z7797 u44 44),(R u8 Z360 8)⟩,⟨Z1154,(R (R Z5136 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1837,(R (R Z5759 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2531 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z545,Z4206,Z545,Z545⟩,⟨Z1354,Z5259,Z1354,Z1354⟩,⟨Z1998,Z6154,Z1998,Z1998⟩,⟨(R Z2810 u56 56),(R (R Z7297 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4583 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1460,Z5398,Z1460,Z1460⟩,⟨(R Z2214 u44 44),Z6614,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7466 u16 16) u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36149 ok36149)
