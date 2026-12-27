import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s18937 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 108861583835156) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 860217) (lf 121510599237829) (lf 3457359)) (node (node (lf 1946263557) (lf 127557845188696) (lf 1946263557) (lf 1946263557)) (lf 1089971177462849682) (lf 15101305045) (lf 123155503644696)) (node (lf 117108525670547) (lf 864792845495992472) (lf 132506789388489) (lf 1409068)) (node (lf 119309428007061) (lf 12027736550504451858438) (lf 134706416484532) (lf 82472499068936))) (node (node (node (lf 13221601413) (lf 127553416003606) (lf 13221601413) (lf 13221601413)) (lf 95119232770189) (lf 47834326425623) (lf 3285391)) (node (node (lf 25840603766799) (lf 8560172045895129923620) (lf 25840603766799) (lf 25840603766799)) (lf 103916265447573) (lf 193520556818520) (lf 105563585773596)) (node (lf 7822230220957683957892) (lf 1548349) (lf 893029) (lf 100067638165556)) (node (lf 990895282651824268) (lf 48933166948361) (lf 8657969249) (lf 8560027915313891016712))) (node (node (node (lf 7305658333200028598407) (lf 101166210285606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218744414351) (lf 9076798001593970114710) (lf 6420178585559972954128)) (node (node (lf 1187857) (lf 129754720993336) (lf 1187857) (lf 1187857)) (lf 101717107957911) (lf 1990887) (lf 98966650126366)) (node (lf 100615985488019) (lf 4362592303) (lf 131957436235950) (lf 117659958689846)) (node (lf 125906229436549) (lf 8560262138234951729288) (lf 3408145) (lf 8560172030501967134728))) (node (node (node (lf 900803497552822404) (lf 118760409858116) (lf 900803497552822404) (lf 900803497552822404)) (lf 925743) (lf 119311441666201) (lf 123154966773776)) (node (node (lf 14161191059) (lf 130857453863016) (lf 14161191059) (lf 14161191059)) (lf 9076653868811560468630) (lf 7047274567) (lf 98967589650476)) (node (lf 48932092846103) (lf 1153027620231151800) (lf 7986913395) (lf 1572928)) (node (lf 3825524773) (lf 14295916691) (lf 3424565) (lf 134149814779916)))) (node (node (node (node (lf 1138823) (lf 134150351650836) (lf 1138823) (lf 1138823)) (lf 11745468587) (lf 119311307415701) (lf 3391835)) (node (node (lf 95118293049483) (lf 134155988795496) (lf 95118293049483) (lf 95118293049483)) (lf 64325255864357) (lf 1826911) (lf 6420178592157042720796)) (node (lf 117108525703317) (lf 105565532897432) (lf 131957033566408) (lf 105564793733166)) (node (lf 972878684850667668) (lf 117661167575174) (lf 13798700558169410289718) (lf 107761266884616))) (node (node (node (lf 1543626759) (lf 135249997512726) (lf 1543626759) (lf 1543626759)) (lf 130304812884133) (lf 122610110881991) (lf 3449251)) (node (node (lf 87420906365067) (lf 9003056033251550101540) (lf 87420906365067) (lf 87420906365067)) (lf 134702591025301) (lf 141302345490649) (lf 116558702215196)) (node (lf 47830836387863) (lf 4094074909) (lf 131957302051044) (lf 105565196386356)) (node (lf 1288081174635470870) (lf 128106595147973) (lf 17248944352) (lf 6789149491433807593480))) (node (node (node (lf 4899086345) (lf 130853024677926) (lf 4899086345) (lf 4899086345)) (lf 131403384938639) (lf 53332287348809) (lf 7084324422609508073488)) (node (node (lf 1140957193) (lf 8560181070686570725444) (lf 1140957193) (lf 1140957193)) (lf 101717107859607) (lf 7852564549) (lf 105563719991326)) (node (lf 118209782210711) (lf 4228243487) (lf 7584211049) (lf 1490998)) (node (lf 125356406513796) (lf 15705137290) (lf 3391773) (lf 118756383326216))) (node (node (node (lf 9597722763) (lf 1622086) (lf 9597722763) (lf 9597722763)) (lf 925741) (lf 123709622395033) (lf 7084252369413516525592)) (node (lf 945853788350218387) (lf 31339772813337) (lf 15638257831) (lf 100067101294636)) (node (lf 48932092846089) (lf 1613893) (lf 16443662515) (lf 1638472)) (node (lf 319497) (lf 1089988771796639890) (lf 3375425) (lf 101164599672846)))) (node (node (node (node (lf 1409392645) (lf 8707745989688981749780) (lf 1409392645) (lf 1409392645)) (lf 15772016811) (lf 9003002018649834406036) (lf 3375457)) (node (node (lf 95118293049477) (lf 140753863966836) (lf 95118293049477) (lf 95118293049477)) (lf 93091568025198314593337364) (lf 778327) (lf 94568469331996)) (node (lf 99516339626117) (lf 1414164371881738282) (lf 16040943819) (lf 8855401021365870575662)) (node (lf 156134677913620) (lf 1646665) (lf 135805928259766) (lf 127552476479496))) (node (node (node (lf 11208302727) (lf 91270471270436) (lf 11208302727) (lf 11208302727)) (lf 1062952877763674276) (lf 118211661586583) (lf 3416479)) (node (node (lf 96217938927759) (lf 8560262118987189125158) (lf 96217938927759) (lf 96217938927759)) (lf 9002857885867424759972) (lf 140752589668572) (lf 131951865233436)) (node (lf 100615582834835) (lf 499741) (lf 131957302001836) (lf 123157382692916)) (node (lf 122056462221454) (lf 128106595147913) (lf 3260675) (lf 8781397851398063046664))) (node (node (node (lf 110511187370119) (lf 1507384) (lf 110511187370119) (lf 110511187370119)) (lf 1071961176664260750) (lf 48933972287513) (lf 95667175669776)) (node (node (lf 79724123619464) (lf 8560262135479863541828) (lf 79724123619464) (lf 79724123619464)) (lf 135801968418967) (lf 15638241445) (lf 117658348077086)) (node (lf 7896026202252887867526) (lf 12819292335) (lf 132507192107241) (lf 116561118134336)) (node (lf 127005875364007) (lf 182526178525196) (lf 3522845) (lf 8560262102494514708488))) (node (node (node (lf 13624270987) (lf 135253218738246) (lf 13624270987) (lf 13624270987)) (lf 925713) (lf 1008925627771322520) (lf 95667712540696)) (node (lf 46731190542357) (lf 4362543157) (lf 16577781959) (lf 105564659515436)) (node (lf 84122774184073) (lf 117111478853765) (lf 1108019665060905138) (lf 131955757547606)) (node (lf 7046750217) (lf 48933972254741) (lf 3547567) (lf 134149948997646)))) (node (node (node (node (lf 11074084997) (lf 90170020102166) (lf 11074084997) (lf 11074084997)) (lf 3020201997) (lf 65426915254343) (lf 3514795)) (node (node (lf 774704907479523466) (lf 8781397866791225835556) (lf 774704907479523466) (lf 774704907479523466)) (lf 99517816152213) (lf 15101321375) (lf 100066027552796)) (node (lf 6641530511650192507012) (lf 1564851) (lf 1941613) (lf 131953073193006)) (node (lf 103364630315148) (lf 57730333745223) (lf 208915800162364) (lf 140746616209416))) (node (node (node (lf 13355835527) (lf 127554355527716) (lf 13355835527) (lf 13355835527)) (lf 1062952877763625100) (lf 8191327264458147414166) (lf 3539325)) (node (node (lf 783705509597364358) (lf 107764488110136) (lf 783705509597364358) (lf 783705509597364358)) (lf 9002857885867424645268) (lf 1892581) (lf 7084333437505344225310)) (node (lf 118208171548823) (lf 12685058221) (lf 132507192058031) (lf 8265006136212335362102)) (node (lf 1351717) (lf 128107668906121) (lf 3482023) (lf 8560117987306438590472))) (node (node (node (lf 110511187435657) (lf 134152767569976) (lf 110511187435657) (lf 110511187435657)) (lf 3154485265) (lf 119311441764553) (lf 100065222246416)) (node (node (lf 9731932296) (lf 130855172161606) (lf 9731932296) (lf 9731932296)) (lf 9076653869361651925158) (lf 16443547845) (lf 6641611587432091074604)) (node (lf 13745439023113) (lf 11806492703664705601592) (lf 132507124990184) (lf 8855446067257749012544)) (node (lf 126455515504774) (lf 183625824583694) (lf 3473695) (lf 90169349013516))) (node (node (node (lf 1946263563) (lf 1949806) (lf 1946263563) (lf 1946263563)) (lf 16308936883) (lf 1810635) (lf 7822284261949826400280)) (node (lf 86321931657363) (lf 106115288719541) (lf 1908841) (lf 8855446056262632734764)) (node (lf 119307280507017) (lf 1026937276696404100) (lf 134706483601589) (lf 1966192)) (node (lf 3825508361) (lf 119311307530437) (lf 3391821) (lf 90169885884436))))) (node (node (node (node (node (lf 1106053) (lf 1212436) (lf 1106053) (lf 1106053)) (lf 860169) (lf 134705007239381) (lf 3424597)) (node (node (lf 3020136461) (lf 130856380121176) (lf 3020136461) (lf 3020136461)) (lf 1482805) (lf 15101304989) (lf 131951596797976)) (node (lf 117110136283283) (lf 105565532897460) (lf 131957033582820) (lf 100067235512366)) (node (lf 119309428007049) (lf 127008023060679) (lf 1103514964915290292) (lf 90169080578056))) (node (node (node (lf 11074183301) (lf 129752439291926) (lf 11074183301) (lf 11074183301)) (lf 130303739125925) (lf 65426780905495) (lf 3482023)) (node (node (lf 2080514063) (lf 8707745998485074772004) (lf 2080514063) (lf 2080514063)) (lf 134702859493557) (lf 1585337444088922200) (lf 8265042150715703230492)) (node (lf 7822230220957885309060) (lf 4362575901) (lf 892973) (lf 7822284277342989189172)) (node (lf 1302559) (lf 57729259970569) (lf 8657969217) (lf 8781388844198808289288))) (node (node (node (lf 1122313) (lf 1359910) (lf 1122313) (lf 1122313)) (lf 131403384971431) (lf 1777753) (lf 7084261372214724771856)) (node (node (lf 9346855575561) (lf 130854232637496) (lf 9346855575561) (lf 9346855575561)) (lf 135802102669491) (lf 1990891) (lf 7379517371482252951582)) (node (lf 118208171532435) (lf 4362592287) (lf 131407344877742) (lf 117659958689846)) (node (lf 98967590576260) (lf 1044953874296258696) (lf 3277077) (lf 108860778528776))) (node (node (node (lf 900803498022609030) (lf 127556503011396) (lf 900803498022609030) (lf 900803498022609030)) (lf 4362461201) (lf 123709622493385) (lf 131951059927056)) (node (node (lf 12013723795) (lf 130857722298476) (lf 12013723795) (lf 12013723795)) (lf 1515577) (lf 16040927463) (lf 98967589650476)) (node (lf 31337759285257) (lf 140750441922748) (lf 7852679251) (lf 116561655005256)) (node (lf 2617548809) (lf 16309215443) (lf 3424567) (lf 101164465455116)))) (node (node (node (node (lf 1204359) (lf 140747421515796) (lf 1204359) (lf 1204359)) (lf 11611234443) (lf 134704738771093) (lf 3473755)) (node (node (lf 86321394720901) (lf 140753058660456) (lf 86321394720901) (lf 86321394720901)) (lf 64325255864341) (lf 6510338135) (lf 86871887822876)) (node (lf 99516071190661) (lf 105565532881048) (lf 16040960235) (lf 8855392014166615818286)) (node (lf 972878684850667656) (lf 126457260597382) (lf 135805995245751) (lf 108860778528776))) (node (node (node (lf 4764917767) (lf 140747555733526) (lf 4764917767) (lf 4764917767)) (lf 130303739076749) (lf 122610110881943) (lf 3219847)) (node (node (lf 96216999387275) (lf 8560118003799113007142) (lf 96216999387275) (lf 96216999387275)) (lf 134702859460757) (lf 141302345474265) (lf 117658213859356)) (node (lf 47832447000599) (lf 499765) (lf 1080994218402152620) (lf 109963242962996)) (node (lf 1288081174635470862) (lf 110514274869385) (lf 17248944320) (lf 91268592222216))) (node (node (node (lf 4899151881) (lf 134151559610406) (lf 4899151881) (lf 4899151881)) (lf 855780147877691534) (lf 53332287348761) (lf 94567664025616)) (node (node (lf 1224988445433233416) (lf 118760409858116) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 135802102669479) (lf 15906709733) (lf 7896107270340352737310)) (node (lf 6715326495144419672198) (lf 12953575607) (lf 7584194665) (lf 109964048269376)) (node (lf 1026919682631049348) (lf 7315431437) (lf 3440925) (lf 127552476479496))) (node (node (node (lf 11476770955) (lf 118760544075846) (lf 11476770955) (lf 11476770955)) (lf 4362444817) (lf 1008925627905638600) (lf 85772107743256)) (node (lf 1220629) (lf 4362543159) (lf 16577847527) (lf 8265006130714777223212)) (node (lf 10330573028832560988180) (lf 5704851525) (lf 16577880275) (lf 123159530176596)) (node (lf 860199) (lf 1744981) (lf 3408193) (lf 108861181181966)))) (node (node (node (node (lf 4630683653) (lf 129752305074196) (lf 4630683653) (lf 4630683653)) (lf 15771984011) (lf 9002984002601856041108) (lf 3408225)) (node (node (lf 6346382602072256233604) (lf 6789149506826970382372) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 101716973740197) (lf 6376054815) (lf 95667980976156)) (node (lf 117108525670533) (lf 1564861) (lf 16040943787) (lf 117659421818926)) (node (lf 156134677913612) (lf 48933166964805) (lf 135805928128694) (lf 129751499767816))) (node (node (node (lf 13355786375) (lf 101166076067876) (lf 13355786375) (lf 13355786375)) (lf 1062944631225090188) (lf 135804116164759) (lf 3441021)) (node (node (lf 96217938911371) (lf 9003056034351061729318) (lf 96217938911371) (lf 96217938911371)) (lf 9002857885867424759956) (lf 140752589668568) (lf 131951865233436)) (node (lf 118207768879251) (lf 12953559221) (lf 1957999) (lf 131953475846196)) (node (lf 122058542669974) (lf 128107668906181) (lf 3293443) (lf 9002758780282980319240))) (node (node (node (lf 84122371432581) (lf 118759604551736) (lf 84122371432581) (lf 84122371432581)) (lf 1071961176664227982) (lf 53332287234073) (lf 95667175669776)) (node (node (lf 79724123619464) (lf 9445705851019532632132) (lf 79724123619464) (lf 79724123619464)) (lf 105015642742935) (lf 16443613413) (lf 131951999451166)) (node (lf 7896026205551489900678) (lf 12819292319) (lf 141303419363565) (lf 116561118134336)) (node (lf 127005338427527) (lf 7449665551) (lf 3359007) (lf 9003056017858387312648))) (node (node (node (lf 13624500363) (lf 1769560) (lf 13624500363) (lf 13624500363)) (lf 3691421747) (lf 23220437074) (lf 7084360455804573614104)) (node (lf 46732801155093) (lf 35737953542169) (lf 16577781927) (lf 8265042159511796252716)) (node (lf 101715094462613) (lf 125358554284229) (lf 2007157) (lf 1753174)) (node (lf 466981) (lf 64327403610133) (lf 3195205) (lf 6125057700878335901710)))) (node (node (node (node (lf 13221568645) (lf 108861718052886) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 48934106488855) (lf 3539297)) (node (node (lf 774704907278172292) (lf 9002758795676143108132) (lf 774704907278172292) (lf 774704907278172292)) (lf 134702322573477) (lf 14967038111) (lf 100066027552796)) (node (lf 7822122132367603810436) (lf 1564843) (lf 893035) (lf 131953073193006)) (node (lf 120956816359564) (lf 48933166964745) (lf 208915800096828) (lf 6125057697579801018376))) (node (node (node (lf 11208417415) (lf 129753378816036) (lf 11208417415) (lf 11208417415)) (lf 3154436111) (lf 9076798002144061571222) (lf 3383707)) (node (node (lf 783713206245908618) (lf 108863999754296) (lf 783713206245908618) (lf 783713206245908618)) (lf 1499191) (lf 1925349) (lf 8855220868584682405918)) (node (lf 100615582834823) (lf 12685058205) (lf 131957436268774) (lf 105565330604086)) (node (lf 3557138469) (lf 1044953874296258756) (lf 3514795) (lf 7305793433487435923464))) (node (node (node (lf 684626317392527492) (lf 140749837434936) (lf 684626317392527492) (lf 684626317392527492)) (lf 7583686701) (lf 119311441764505) (lf 105562780467216)) (node (node (lf 1543675923) (lf 8560262136579375169606) (lf 1543675923) (lf 1543675923)) (lf 9076653869361651925142) (lf 16443547813) (lf 7084333445201925619756)) (node (lf 48929945346069) (lf 141300197744825) (lf 140753663541484) (lf 123158187999296)) (node (lf 126456052375686) (lf 5839167571) (lf 3522847) (lf 101164465455116))) (node (node (node (lf 24740957921293) (lf 1998964) (lf 24740957921293) (lf 24740957921293)) (lf 12282388627) (lf 1827027) (lf 105563317338136)) (node (lf 99516071190675) (lf 101717107974297) (lf 7584161865) (lf 123156845821996)) (node (lf 119309428007063) (lf 125358554259588) (lf 134705544077493) (lf 6051171642093026263048)) (node (lf 7046897701) (lf 134704738771155) (lf 3457357) (lf 91269397528596))))) (node (node (node (node (node (lf 1138821) (lf 118757188632596) (lf 1138821) (lf 1138821)) (lf 7046897673) (lf 121510599237781) (lf 3211609)) (node (node (lf 86321394720907) (lf 134154915053656) (lf 86321394720907) (lf 86321394720907)) (lf 29140480991253) (lf 14832803997) (lf 131951596797976)) (node (lf 86321931657349) (lf 864792845495992472) (lf 128108541542600) (lf 7896071250339426730030)) (node (lf 828746454143238280) (lf 118210990497927) (lf 134705476960436) (lf 91268592222216))) (node (node (node (lf 13221666949) (lf 130851950936086) (lf 13221666949) (lf 13221666949)) (lf 130303739125901) (lf 119311441748167) (lf 3309941)) (node (node (lf 3154255887) (lf 8560181053094384680996) (lf 3154255887) (lf 3154255887)) (lf 101716973625493) (lf 193522637217886) (lf 109961632350236)) (node (lf 1237015) (lf 532541) (lf 132507057873069) (lf 8265006135112823734324)) (node (lf 1288063580368977934) (lf 57730333745161) (lf 8657838145) (lf 9002749773083725561864))) (node (node (node (lf 1677795335) (lf 118758396592166) (lf 1677795335) (lf 1677795335)) (lf 131403384971407) (lf 53332287348821) (lf 86871082516496)) (node (node (lf 1140973581) (lf 134152767569976) (lf 1140973581) (lf 1140973581)) (lf 105015777091751) (lf 133056612319460) (lf 8855256897381701435422)) (node (lf 100615985488007) (lf 4228309039) (lf 1974385) (lf 123157516910646)) (node (lf 125356406571173) (lf 1044953874296242312) (lf 3424537) (lf 7969885227341442498568))) (node (node (node (lf 900803498022609028) (lf 134153572876356) (lf 900803498022609028) (lf 900803498022609028)) (lf 532525) (lf 123709622493337) (lf 1179664)) (node (node (lf 14161207443) (lf 134156257230956) (lf 14161207443) (lf 14161207443)) (lf 35737953558581) (lf 16577798375) (lf 7084369473998944649260)) (node (lf 48929945329673) (lf 140750441922744) (lf 16577896691) (lf 116561655005256)) (node (lf 7046750245) (lf 14430134419) (lf 3359035) (lf 129751768203276)))) (node (node (node (node (lf 1204363) (lf 9002758786880050085908) (lf 1204363) (lf 1204363)) (lf 15772000427) (lf 9003002018649834406084) (lf 3539291)) (node (node (lf 95117487743109) (lf 140753327095916) (lf 95117487743109) (lf 95117487743109)) (lf 64324987297813) (lf 794719) (lf 86871887822876)) (node (lf 117108257235077) (lf 516157) (lf 15906726091) (lf 116559910174766)) (node (lf 972878684850651272) (lf 1035945575462789254) (lf 135805189939383) (lf 1114120))) (node (node (node (lf 9597689991) (lf 7969732112650693017622) (lf 9597689991) (lf 9597689991)) (lf 130304812884109) (lf 135804250415303) (lf 3375485)) (node (node (lf 87420906365063) (lf 9002839861568947552294) (lf 87420906365063) (lf 87420906365063)) (lf 134702322458773) (lf 123709958095064) (lf 117658213859356)) (node (lf 47832447049751) (lf 4094009373) (lf 131957302050988) (lf 116560312827956)) (node (lf 105014031999119) (lf 128107668906183) (lf 17248813248) (lf 7969741112153366380552))) (node (node (node (lf 84122371432583) (lf 140748629475366) (lf 84122371432583) (lf 84122371432583)) (lf 1071961176664260774) (lf 53332287332425) (lf 94567664025616)) (node (node (lf 79724190736521) (lf 127556503011396) (lf 79724190736521) (lf 79724190736521)) (lf 135802102669463) (lf 16443580645) (lf 116558836432926)) (node (lf 7895918115861830975622) (lf 12953575599) (lf 8657969261) (lf 8265096213702441074752)) (node (lf 3691372583) (lf 22281027652) (lf 3473693) (lf 130851011411976))) (node (node (node (lf 13624254603) (lf 127556637229126) (lf 13624254603) (lf 13624254603)) (lf 532497) (lf 1008925627905638552) (lf 6420241640352802766872)) (node (lf 15944596496403) (lf 35737953558553) (lf 16040911047) (lf 8855301941074556616748)) (node (lf 10330573028832560988168) (lf 11953940565910847266820) (lf 16577880243) (lf 131955623329876)) (node (lf 3825524745) (lf 64327135158293) (lf 3506497) (lf 1163278)))) (node (node (node (node (lf 9463472261) (lf 134150351650836) (lf 9463472261) (lf 9463472261)) (lf 1053937981860438154) (lf 9003002018649834291348) (lf 3440993)) (node (node (lf 702640716170477700) (lf 7969741127546529169444) (lf 702640716170477700) (lf 702640716170477700)) (lf 101716973740181) (lf 778271) (lf 7084360458003596869660)) (node (lf 117110136348821) (lf 1548467) (lf 15772246187) (lf 8855446057362144362542)) (node (lf 1279055281468375052) (lf 57729259987013) (lf 135805122822326) (lf 130851011411976))) (node (node (node (lf 10134610055) (lf 108862657576996) (lf 10134610055) (lf 10134610055)) (lf 1062952877763674252) (lf 135804116066455) (lf 3473789)) (node (node (lf 96217938911367) (lf 9445777892120896274470) (lf 96217938911367) (lf 96217938911367)) (lf 9002839869819446395028) (lf 140752589652184) (lf 1277980)) (node (lf 87421443301511) (lf 12953559213) (lf 7584210991) (lf 131953475846196)) (node (lf 122058542669966) (lf 119310502109321) (lf 3318163) (lf 9445480638052814864392))) (node (node (node (lf 110510650499205) (lf 127555697705016) (lf 110510650499205) (lf 110510650499205)) (lf 385069) (lf 12691760790363645214744) (lf 98965710602256)) (node (node (lf 9731948684) (lf 118760544075846) (lf 9731948684) (lf 9731948684)) (lf 135801968320663) (lf 15906676933) (lf 131951999451166)) (node (lf 7896026205551422750854) (lf 12819226783) (lf 141303419363561) (lf 117660629778496)) (node (lf 100067236438150) (lf 183625824583750) (lf 3408159) (lf 9445777875628221857800))) (node (node (node (lf 909820592747806859) (lf 1900648) (lf 909820592747806859) (lf 909820592747806859)) (lf 12282405043) (lf 1827037) (lf 98966247473176)) (node (lf 46732801187861) (lf 3825639449) (lf 15503777959) (lf 116559775957036)) (node (lf 119307280507029) (lf 116561655931012) (lf 7852433461) (lf 131956428636256)) (node (lf 303113) (lf 64327135043605) (lf 3293509) (lf 101164599672846)))) (node (node (node (node (lf 10000375941) (lf 1228822) (lf 10000375941) (lf 10000375941)) (lf 7315234829) (lf 65426915254295) (lf 3309923)) (node (node (lf 774704907479523460) (lf 9445480653445977653284) (lf 774704907479523460) (lf 774704907479523460)) (lf 134702322573461) (lf 1843297) (lf 7822284264148849655836)) (node (lf 7822230220957885309074) (lf 1466539) (lf 925805) (lf 1425454)) (node (lf 120958896808084) (lf 57729259986953) (lf 208914994790460) (lf 6789140484234552836104))) (node (node (node (lf 13355901063) (lf 134151425392676) (lf 13355901063) (lf 13355901063)) (lf 7449468967) (lf 9076770979996205891734) (lf 83572547584016)) (node (node (lf 783713206245908614) (lf 118759604551736) (lf 783713206245908614) (lf 783713206245908614)) (lf 93694038668630720082395158) (lf 1990885) (lf 95668115193886)) (node (lf 118207768879239) (lf 12684992669) (lf 1080995317913796782) (lf 105565330604086)) (node (lf 99517413499013) (lf 972888033719779464) (lf 3547567) (lf 107761266884616))) (node (node (node (lf 7379382255801213173892) (lf 108864805060676) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 532527) (lf 123709622509769) (lf 116557896908816)) (node (node (lf 10134659219) (lf 127557845188696) (lf 10134659219) (lf 10134659219)) (lf 9076626847213796245654) (lf 15369543845) (lf 8264925065921484406828)) (node (lf 31337759301641) (lf 141300197728441) (lf 140753663541480) (lf 123158187999296)) (node (lf 1035927981531652230) (lf 14430150867) (lf 3457325) (lf 1146892))) (node (node (node (lf 1946296333) (lf 2015350) (lf 1946296333) (lf 1946296333)) (lf 16308953267) (lf 1827019) (lf 109961363914776)) (node (lf 117108257235091) (lf 106115288719513) (lf 13282160193960349040712) (lf 131952938975276)) (node (lf 101715094446217) (lf 1630279) (lf 134706416615636) (lf 6124958618387998687240)) (node (lf 7046733833) (lf 119311307530389) (lf 3490125) (lf 101165002326036))))) (node (node (node (node (node (lf 1204357) (lf 129752305074196) (lf 1204357) (lf 1204357)) (lf 3154485291) (lf 134704738771141) (lf 3359067)) (node (node (lf 95117487743115) (lf 140751984918616) (lf 95117487743115) (lf 95117487743115)) (lf 31339638464533) (lf 123160135106716) (lf 1245208)) (node (lf 99516339658901) (lf 101717040857240) (lf 131957033582792) (lf 8265006131814288850990)) (node (lf 972861642219094152) (lf 126458200129735) (lf 65427854778423) (lf 101164197019656))) (node (node (node (lf 13221798021) (lf 134150485868566) (lf 13221798021) (lf 13221798021)) (lf 103915460010125) (lf 119311441748119) (lf 3309943)) (node (node (lf 3154370575) (lf 8560262117887677497380) (lf 3154370575) (lf 3154370575)) (lf 134702591025317) (lf 193522637217880) (lf 8855392004271011168284)) (node (lf 30238650343447) (lf 4094074925) (lf 132507057823917) (lf 105565196386356)) (node (lf 1288081172555022350) (lf 119310502125765) (lf 141303419248833) (lf 9445471630853560107016))) (node (node (node (lf 1677860873) (lf 127554489745446) (lf 1677860873) (lf 1677860873)) (lf 131404458746023) (lf 48934106603545) (lf 6420241635954756255760)) (node (node (lf 1140973577) (lf 7969885260326791331908) (lf 1140973577) (lf 1140973577)) (lf 105015777091735) (lf 7047258181) (lf 100066161770526)) (node (lf 118208171532423) (lf 4228309023) (lf 7584211053) (lf 131953610063926)) (node (lf 125355869642884) (lf 15772246155) (lf 3375389) (lf 8560181037701221892104))) (node (node (node (lf 1006739467) (lf 140750642741316) (lf 1006739467) (lf 1006739467)) (lf 368657) (lf 119311307448473) (lf 6420169582758764707864)) (node (lf 14161436819) (lf 3825655861) (lf 15638257863) (lf 100067101294636)) (node (lf 48932092846101) (lf 140750441906360) (lf 16443662547) (lf 123158724870216)) (node (lf 466983) (lf 16309182611) (lf 3391803) (lf 134149814779916)))) (node (node (node (node (lf 80273610948740) (lf 101165002326036) (lf 80273610948740) (lf 80273610948740)) (lf 11745452171) (lf 8117540287063797563540) (lf 3318163)) (node (node (lf 95118293082253) (lf 140753461313646) (lf 95118293082253) (lf 95118293082253)) (lf 93089501971846011145191444) (lf 6510338079) (lf 94568469331996)) (node (lf 117110136316053) (lf 417835) (lf 15906726059) (lf 116559910174766)) (node (lf 1286173) (lf 126458200121478) (lf 135805928259798) (lf 118756383326216))) (node (node (node (lf 10134560903) (lf 91269531746326) (lf 10134560903) (lf 10134560903)) (lf 846771849111306380) (lf 119311441649815) (lf 3391869)) (node (node (lf 96216999387271) (lf 127554489745446) (lf 96216999387271) (lf 96216999387271)) (lf 6936804533563976614036) (lf 1153045214564942040) (lf 123155772080156)) (node (lf 87421443301523) (lf 499757) (lf 130307833233580) (lf 117659824472116)) (node (lf 104464276177038) (lf 119310502125705) (lf 141303352131776) (lf 8560036922513145774088))) (node (node (node (lf 110510650499207) (lf 108863999754296) (lf 110510650499207) (lf 110510650499207)) (lf 1071952929991475342) (lf 53332287332377) (lf 7084333429808762830864)) (node (node (lf 79724123619464) (lf 134153572876356) (lf 79724123619464) (lf 79724123619464)) (lf 100617327796375) (lf 15638241477) (lf 117658348077086)) (node (lf 7896026205551489900690) (lf 12953575583) (lf 8657969257) (lf 8855392024062220468288)) (node (lf 100617059360903) (lf 22281027596) (lf 3490077) (lf 140746616209416))) (node (node (node (lf 11476787339) (lf 134153707094086) (lf 11476787339) (lf 11476787339)) (lf 925761) (lf 977398781112287384) (lf 95667712540696)) (node (lf 29139004497941) (lf 3825655833) (lf 16040911015) (lf 105564659515436)) (node (lf 10330573028832560971784) (lf 125908377215173) (lf 16309182643) (lf 1736788)) (node (lf 7046897703) (lf 64327403610181) (lf 3522881) (lf 130851414065166)))) (node (node (node (node (lf 10000343173) (lf 9003056024455457079316) (lf 10000343173) (lf 10000343173)) (lf 3020251149) (lf 1761367) (lf 3490145)) (node (node (lf 774698310208405636) (lf 8560036937906308562980) (lf 774698310208405636) (lf 774698310208405636)) (lf 134702591025331) (lf 15101321431) (lf 98966515908636)) (node (lf 117110136283269) (lf 1548459) (lf 1071986469458493610) (lf 123156980039726)) (node (lf 121506572181645) (lf 40136939708425) (lf 8658002029) (lf 134149546344456))) (node (node (node (lf 11208351879) (lf 1343524) (lf 11208351879) (lf 11208351879)) (lf 8707709974640019669132) (lf 9076798002144061571270) (lf 3506557)) (node (node (lf 711647915559436422) (lf 9003083055948826001446) (lf 711647915559436422) (lf 711647915559436422)) (lf 9002857884217955877012) (lf 1594336947366314084) (lf 94568603549726)) (node (lf 100615985504407) (lf 12953559197) (lf 132507192090799) (lf 1474612)) (node (lf 999903581552427150) (lf 128106595131529) (lf 3416479) (lf 101164197019656))) (node (node (node (lf 110511187370117) (lf 130854232637496) (lf 110511187370117) (lf 110511187370117)) (lf 4362461229) (lf 123709622509781) (lf 98965710602256)) (node (node (lf 9731948680) (lf 127556637229126) (lf 9731948680) (lf 9731948680)) (lf 7010591510958326464662) (lf 15906676901) (lf 1294366)) (node (lf 1253401) (lf 1581121) (lf 141303419347177) (lf 117660629778496)) (node (lf 126456052433063) (lf 183624750645262) (lf 3440927) (lf 9003083039456151584776))) (node (node (node (lf 1155085) (lf 1933420) (lf 1155085) (lf 1155085)) (lf 12148170899) (lf 1810643) (lf 100065759117336)) (node (lf 83418980840614172431630340) (lf 4362543129) (lf 9076870068535266164902) (lf 117659287601196)) (node (lf 101715094462601) (lf 125357748953220) (lf 13724904574675183108148) (lf 1835104)) (node (lf 860197) (lf 12544308436063486623764) (lf 3293511) (lf 82473304375316)))) (node (node (node (node (lf 11074117765) (lf 118757322850326) (lf 11074117765) (lf 11074117765)) (lf 90673421238057828838834188) (lf 65426781003847) (lf 3211625)) (node (node (lf 1171471) (lf 8560118002699601379364) (lf 1171471) (lf 1171471)) (lf 103916265447589) (lf 1585337444088922200) (lf 105563585773596)) (node (lf 7822230218758660702340) (lf 104466222563498) (lf 7584194605) (lf 100067638165556)) (node (lf 120958896808076) (lf 57730333745221) (lf 2105473) (lf 7969732104954111623176))) (node (node (node (lf 13356032135) (lf 140748495257636) (lf 13356032135) (lf 13356032135)) (lf 7449468943) (lf 9076798002144061472918) (lf 85771570872336)) (node (node (lf 783713206178758790) (lf 127555697705016) (lf 783713206178758790) (lf 783713206178758790)) (lf 101717107957927) (lf 1925351) (lf 95668115193886)) (node (lf 118209782161559) (lf 1564735) (lf 131957436268718) (lf 7896107283534492270646)) (node (lf 125906229502117) (lf 1044945627757707400) (lf 3375377) (lf 7969876220142187741192))) (node (node (node (lf 900799099506311300) (lf 1605700) (lf 900799099506311300) (lf 900799099506311300)) (lf 385041) (lf 123709622509721) (lf 117657408552976)) (node (node (lf 12013707411) (lf 129757942218856) (lf 12013707411) (lf 12013707411)) (lf 9076653869361651826838) (lf 7986815079) (lf 95669054717996)) (node (lf 48929945346057) (lf 106115624304824) (lf 140753663525096) (lf 131954281152576)) (node (lf 319525) (lf 16309199059) (lf 3375413) (lf 129751768203276))) (node (node (node (lf 3020038157) (lf 2097280) (lf 3020038157) (lf 3020038157)) (lf 16308920467) (lf 122060556353738) (lf 116558433779736)) (node (lf 99516339626131) (lf 106115288703129) (lf 132506789404873) (lf 131952938975276)) (node (lf 119307280490633) (lf 5839069255) (lf 134706416615604) (lf 81372987424776)) (node (lf 466953) (lf 134704470319301) (lf 3359055) (lf 107762072190996))))))
set_option maxRecDepth 524288 in
private def p18937 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcdc0ce4a1d869e06ba50dc27701d1274e27289d2943309ec07446198c32227c0f58892942f11f42564a15893206c2509c0330711284600d89c3899e0dda4d8c4d506ed261e2aa85068c7702140074631924627f2314c5a700c9188e1a9899c8c3b120c0cd46198402079c44b45c389de0762000c5c30001185e27a838c8c1f139c1c6460d86ae26c2305c0df130d17c61cf89c28bb717c42ed45d18be21742304c6190c2d17f630c85fc8b67183c2d945fb8c4617ea2f0c6290bc116c631885b0862318c418845f98c6217e22f3c63b0bcd12de30e84b688e7183423946078c1611ca2f3c60708e516c630484728623179c18840018b6200022d9c5b30001283e261852a941b13b41c34a0b8906263a4d9c457136525a624a896894130d3448c4a078662166216ac03b05a927ae27889ea939300ec4e44931807e24c2502c3dd086d280e097800e847302a4007423384660c5c11c4a0180660e3a4edc22d063d270e00989c2921b13b41c545f789aa276a2fac5f50bed091e1a8890c848700c44bd84ef0486091c500455180621542500c1db13ff0afc18f49fd89d6163a4fdc01b076a0b7a4fcc0710171251e02d800501710b5616a894693ef0b2c4fac4f303ad270e26389c2926700fc499499780760b544cb49f389a624b24f8c2c910a527be01c838e8aa313cc2a849ed8a1614a24dcc03d13710ff61fe847e93d700f421a838c93d300cc1c5444d889a19fa2bbc4c907ea15da4f3c00d017d271e2678409138d179631d85e50621279619c82b693c715942c7441589ce0ec41c54413882611dc20a49e1890a066a4efc4e50a05277618e824a93a70edc4e949db80420dda150c2cd029d0a561508295063d276626783bc9373139c1d689b893af0b0418f46278a6a1de22fac60f0c4d16d62da85f493ab139c1d489d3899e14122a8c2cb03b514ee2a8853a93a301dc06c49cf887e14a24e6c5c90ba9272e108831e938f00944e349c989d225824e3c3b306f1162621185610b1110ae2618542884f10ac213847e887f130c2be443d887a11ec21f4949807e25224e2c3dd0875270e1f8836c93831364203897285bf05e4017806085bb0b7418c82de937f00540668096937b133428249bb8afa09e429849b9885e0e324dbc0070006052a4dac00302990ae601c838a856b0ae418a82b493671204495c4970959214e01f892a8ffb04e424d843a82d30424242841082a7054c3fe816510a5054e0b181691009053e0a9800b029d26c61788584935f26bc4d8883903f221524d8c1fd040a20ca4d7c7910f0e07ec3c149ad912220fc146880a93571dfc3cb828d0f0526a600f81c28b0b19d417b87268233037408c45818902118c25645318b0a12f42c0452d8a6212ec29649a78c6a177631185dc934b16ac259453d8a1614f2049c0690125268e2b2857e9343159426c857e933f0c4c4cec4990369266e1a9835503b926661a882d6932703740a645958a1614ba04bc069012d164e2c984c10b2904060808992932f13cc0ee4995869a24da25ac48106f512ce25a84750965178e31485e2932712140ce4991859a10e24c7c49909592636034809493170f7c2b8498980d202da4c3c29502312616105800e93070d341af498184ea0c7a4bfc4ef098925f6072842707d125ee2778979806207624bbc00b001a02da4bac2090495180e314860292e70ed44b8c01b06f118be27185028b6f18bc2db8613094525be4b7884703be20e24b7c1f703d620c24b6c02f00b9159e2b3847e818b1f7406287ec813b037408d40998132001404e453f86a614fa4b5c347024e06a24b4c349014e06aa4b3c32f0a46166a091c6170c3217b208ec11d000e048a1b3c01906cb136c15381c880cb0d9c189836480c70194001806292cb00941ba45c58c5217124b1c4cf06e5258616481da92bf1334281495d84fa0c7a4adc27505b12566006814c92af13541b9495589aa0dea312c209045d16d62da862492a71374013837692a3139c1c5494f81be0c7a4a6c071016d24f627684f5049916f62ed84a50b7a186a2e9c93d0ba5252e1eb85d98b72176229dc50b0a75252627a838a928f13cc0ed494581c6052a4a1c0dd0295250624185ce927f0cf447445ff8bfe24f631d86109277044c080800e927303f4086800e926f082412848e9890a23a249ac62b094924ce27a838e926313d40ee492f866e0d8a310c63b0bfd170e31085c2925b15942be492b89ea076a300c5c90c2516e62dc86008c5723ec3094605866e067a2f9c3351229115622a85f30c561812494c1390315187e2f9862b0c3d249e2f086290c652496104824c8a1312e42c845078a0e12e428449238982130c29d4921897212ec29d491f8b7618da48ec0770a32245248dc4eb0b21246619a835e922f0bfc4784915841208d2489c02d00be001405b4911806a02da483c90706b1243e2f585c98c621722486c2751217082419c831e921303ac0b5490791f617aa482c33b020e0672481c19f03360cec08f4541821e063229fc137036502f629f84bf0a8102ee05d8009017917be2de85ee92030d342d548ff81ba003a47ec3dd082123ee318862e91f317a447bc63b0ba523d603b823491e70c5416c48f186660d7a477c3390461173e19e819e8b7716ec2e748ed810601f432548eb891a1292474c1090339239e24783430351) (ReplayFast.packedGroup 6 0x2dce19c8b729703011c3404b7f836606d401a80b896fb00841bd4b7b801a05422b5c56b098928061e28a0107752de601881d496ef028c24a81aa96eb06f41194b7384622dc6149831e9277121449d43cf80fe0f3a5b7c5ef06b12db61a181aa96d70d4c18f4b69841a145a08ac33b02292d9e0968493035108de18e823696cb0cec0ce41bf867206fc5b1c20904612d8629b853909892b565a68ad48b9b0cb42e64b5f89b20dca4cdc03f13352bd61ee8af49633124c58c4aab86522aaa160c0e305812c5e1968b1686db0cc40c9401380260db253dc02f14f52a3619e8a8c822b121408a4b5d89a20722113c01f044d2d6e1a7899c94d30cdc474429d89ae29a206fc29d01bd13f601384fc8c2f00fc30b4b59869e2c225abc49908ca12ba5aac9530bee08ba49dc19d033e01a449d4b538226068255bc3310b9223ec0c88ab7140d2d460788b4f866206425a6c08f15c12d2e24584a280cf0c6c189823080230cec474400180ce00440004b49892604a40d44b478932169c2584ab1849a09440348ab0968b01f40c94a69803e08ac0e5499b89ea0e3c24d899b0365037e06f8a689687135c11481c68efb00bc06e817102a11dee3be81df0ef51b1e094812b0d8d273e26989ce968300d405f4b3f8086036259ec22b003e026a596c5a1126a166a51cc01f147116d62658b2c81a302fc06845778b6a15da59dc13f03112ce60b8805a9473135c11581c694230edc50849b782ee26dc51c4b37802a017a59ac03b05920752599c003017d2cc601b80be965f0cc42cd4a5391f20d62476c03f14a503de476863e8003000407b4b2d8aae140a595c4cb0a092ca62748502964f130c2974b25837a08ba591c4bf0a5d26de16489b69643123c57f4b1f89d2076258ec32316370d0c1ac4b198252069a58bc0830325173604181930b9a0f3a58ac4d509a610320a3c143028e003a22cc3dd08b2103a589c20f04a105261a9849b029206ca588c48b0ead160e26084b90b052c3e1e283bd09ce0e3a586c353026e06ba585c49b027206c2584c49b027206ca583c353028a06ba03dc07b0c02128a582c48d00f62c0e30084a4960313fc1c183ba95ff06ac57ec5d309452bd622d8af480f70cb403d819295f712e425f852f0ab126ee28683c884a726ec157424f84a60c6c12749e182122782570c33b15c12be62db896695ef0f6c2f34af58212103a579c13d03152bc626881ca95df120c4824aed892e117c25642918aea0a42575c59f00c92ba607c83e501d12b9e19b850e95cb005c02f4ae3806e07521fbc3f70c652b860838198956f03ac55b4adf869a245a56ec1cf060d2b6e1998aa695b300ec0ea4285850a065254dc48115352b462ba8ad08c07125c25843f78c060fda4ccc1cf1331149629385250989143e1a5850e95af0cac2ba859895ab0cf4047819901f20414026898515852b4e0468087001d2b4619589270b31178e2f185d6959f117c2594acd89b20dda565c4ef03ad2b26241819c958b0cf45624ac787c203a2562c48315192b0e0478199046a08bc0828abe958308bc55fc4d703912af619885190b352aee19a8aa695730f7421c4ab78ae60aca55ac08f03312ace24b845f095d2ac601b800e950f12f45434aaf805a02fa556c2a90a6117662ec83d88a7f126429f4a9f86aa2a7a555c0ef0321249e493829095530adc18e8230951f2a3c31a436986d203ac2074115822a0672553c34d06c50fee1fd847e954b120c50f4aa388f61032550c2730bc92a6e24b8a9a953f02c44ce4a9d890212ba54dc457095d2a6627481d68b9b17ec2e64a978032018254ac4f113d117f62fe86369527136c0e24a91879211fa547c5fb079d2a36047819e8a5308bc1068528951700944d84a8989a615fc543c4c30a5123c61a582f911e1102e2058530950b008c0e14a8389a20712540c4830c0929fe241819e94fb00f41c44a7b82e2264a53cc4d114ef00640e34197803a04840cb847e91ff00d447f4a7581be0a02124c0370491279e01a89e702a929ce01c890c8c0f007c06c436d87ea0db22dcc5b90c0d170e01b85c294e3007431d812094df0cdc1af4a5d89ba297252cc02314b129b624d81b494d7000c0e44a698ad20a024b0c03b12c1299e01184db055a0722532c02106e9298e26e802706f529861a5891694bf0374152811e94bb009c1bc44298852109423f4a5b8812259252cc4d114af0a940e44951807a254251ec03b14792956163830894a713d40ec4227853e089a4b6c17912d929461dc801905bd293e26d81c8949b11d421d4a4b89720e2a524c3391229291e09980e8948b00bc0bb8060948713440e34a418902103c51fc47b0959089e11381c2947b13a426881db03b2072412381c6947713740e444fd89ba071a263c4c709f928e6017817700b528de00c81c2882b00cc20a465f8cbe1984222865c8493092427781dc8b8709242e14a3587ce15b407443fd880a0ff2287c2fd06bd0896112850f0c3d0d861a583609467128c2d88612946309d41574a2f89e60762516c211098928ae25f85288c3f01ac10a44fd8be2187c27e4a29869e0d8a317c9210c5d14ee271853a944f132c2814a25862e067a160c2c102a11cfe276838e8d97120420744c9820603a21b6c4c906d91b0e36186cb024e1cfa361c12b02521b0a511c4e50a0928862718504943f)) (q (ReplayFast.packedGroup 6 0x9e45ed479f98f21eb40ef879e98f307d40f4889498ef0c9458d4c75932e10da0d3c48f0b7a069a264c27709912c8e26b8a76948f09dc523498b89722c8a2bcc57913152c5627e840f055a1032201cb150a5d0fee20183fa98e713542ac4c7186720aca5d7c2b505660ce40e34b9d8af21042460cbaf11812e563778b170d3d2df600e8b9496e3235446e839d0f912aa619c8aa895fb13545be42538672094a44fc31906260ada44bc277056d224e00b82b681871fb43ee80c30f191ee601987a18032017a2e9c5d303511e762478afd03511e6e1a18b9c840b0a7c5b841e183c208143ce81e503fa1e6a102c1e1040a07bc3cd479d8f3a07c444941e18f421ee40f081f90f351ee645581e30f711e8644f889703da1e8211bc3390042009411b4c6f8fba03243c64c6d863a0c5c15b4c6398c61d52634c27718d131ae22784530ec531a607d80e898cf298c15b48498272118421c46db98c21922327cb91063d08fe01980d6847708fc11d88488c13182425246498c921b6c133864e98c309b463046b9898212e42be46438a020dea320c64104da1ae2320c64104ba190a35cc25f0d7131961a48b2098c711143a84c0188ee03a257fc48f06862bfa2b2c2b30aca2e866008ba098c30974132864698bf112c3aa4b7b80122dea324c25f04aa192262ec4851519316e0058003024131661a48b4898af08d40118abe984303d460e8c2098ab26a4542819898a70c7c15f824a97a704a45e94c5182120682627c4db0afd2bd62428af4989b12140cf4c4b812204140cc42d185a2312a603c005180d02de0028003016d15ae2b5847e9897038c623c56d05012ff60ea8b79007606125f4c2fd00c92e6e24d8b9a8df31be45fe4b53890a0cf40488b528df31be455d8be88fb71f6c4d48832924f249c6234c49808605b2623c32b0b393116002800d023d310e19b8a288173003400580b88ad315a42bf4c418ade0f941404c3f8b3e2aea61ec351124930ee1f38570987309fc18f4c379842247c56b42db84f60b6a61ac34f18670cd41b14c31862a0b6a2e5c5650b0616420b5c16b0b950a2e198828a87bf0f841ef8280812700740494c2f89ae309a616c209122a30ae1188c29803e2d72613c019039130962668503098215fa611c4d104650a2e2e488fb03220a2c503429181ea0a42610c32901ea064260fc0f515a1166e19885c911f6166a5b3c34716cd247625c857e8b370db448e859a9477009c51d4c1d8b9617841474c1b800e002c02d47a986621ea41b64c19846a08c400f8a4e9823273458b46818006046a2f1c251049a00dc4c442af98220064157445188a21a0229bc5370bc5305e266857d0982140a4c1c333130530561c183c29827134426682b48bc7099c37d42bd8bc60af2608c2af1802071a4d3c9a7043d05160a28141001d303e605803b0495303600e801f05691be613382710df1302e128824b181313bc0ed47838f221e140f28782980f000c05c4c058aca14242be45d78bae05ae2e2816a980712ec2be4c01855e136c1594b6b84ea2daa5f9c01702352fc61a781b48f5f0d3c48b47a98ba22fc23cdc7a90f3607ec3d74bd797ae2fcc3c3490f921e0d625ffc87310f60fbc42f4bfd84da09c43ac4bfb89fe15625dfc02d0062092a4ccc13b13311d6e5df875a97df09b412f870685270ce41498bee97f30dec5318021045d2f1e19c81bd178d2f3e19c81bd179d2f562728bd50b212fa612f82710e2914de136853717d20d343ad4bf788fa022403a4bf586622d125f9c20303d222aa5e9cbf30bad14de29b8bd29703076c018890b8f1a031c3f6453797ea0bfc5fb8be904120304485833917d22fd41b182f904122e3429b85a89217074c2748bf917021e4448581f705261e0a5fcc33917c62fe23eac7b503d61f52524c33114912fe6592805a97ef2fd45f4892506720d8c2d482090aa62dca5faca0917d12fce2e2816c97e318e42ce4bef84460c7a5f6c78503be1e0a5f5c1b3006a06d25f4c25f0e2d2f9e19c8111012206625f2c05b17c6005c0cc4be3802a016a5f0c02f02952f7e2e4836c97bb0c741174bdb87d211fa5eccbd903f207b44184bd98f0a07843c14bd797ae07bc0f6879097af211c102878497ab12f42814947805a251a5e9c26d0eb52f460178150979f00541174a2f806228ba5e6c251049613bc5c7c03103b514de0df85370a722e3a5e5c3f30b312f26152822e837f149c0df4bc7812208ba228c76708a21daa5e2c9f51262075401d843c978709dc06e82ae97830c942cc4bbf85ee1a025dec10f05692eee17d8b3a977300842074bb7805a00d40c34bb582f606ca5d9c8f706862dda5d8c13d070a10f25d7c3cb11712eb648f836c949323ec2e4836d0b3601dc28c8a48940704d45014bab805a017a5d4c12f158d2e9e0c68189005e017a0b4c45b07ba05a25d2c34903552e5e13b890a8bfb11840c540b5816a2e5a1e7c9670bfa0f3a3f4c7e915c621024c6c1bd13192e8e0da806916fd2e862be82b2973f0ad427e8412973b23e40d543cf8a460f3a5cdc14703652e662858230972f02cc0074b9581f6003a2bbc2790ae1004e2bb80129727008c0e34b9184ee003a5c7c90b04f213125c6c24d170e09425c5c02107892e2600f8a42970f00dc0ed4b85833e067400e8096970709e418f41a5825a069211bc237056d) (q (ReplayFast.packedGroup 6 0x120c5764d459a8a20fa6afc273062135761ee845708752e4627e802308251f1642987c492571574285855e85a7117449541bd837a2e42167c2d3059e0c7a6adc03d071d232646481b29ab30a5c2b44d5789ba295a6aac01b00660eac02f4d5380060e226a8c2fd0b2534760d881af08ea34726a7c007000605426a6c45f02fe28d42c74cb9997220da561cb4d15851f061cd87c09673005c59c4a0588ae28124adc34b12b5297e0b98a5e934713344d14c2789a2309a629c35118a515c62688b2885230cc4148427d84fa15c2533ca670465048e09184a29a5334a43084b8b80fa2e2a5b7c2e316dd33ee19e8cfa9a9711a44c74d4988d212ca6a3c84d03be20fa6a2c1df03ee22d26a1c5c90c2623aa689c32916892a8e11d87ec8fbf12640d947d983be07dc459421d88ba12ca10dccbb09022a8a10cc2190fbe087410d87d899af125c21d4359891e0d6448785e900ee23dc0d5809f01a52e962478ba4998b150c2ad48399072335a406c80d03d6205a44ac89503d6229a423c8a903d6226a41dc335063d20e60fa81df0f6520c66898cc48f0720c43c1884703c620e210cc21d043220ea16bc31305ad350627389ee80ff01fc03e86908f771f043dd4b4f816a094204ac00900060252529c16b169d06a652981a89a6300240018d309a7f09d417d82b29a7b01f44874d3b86aa267269ccd290b8d34de094844b0f3934d61aa80b1035d34ce1aa8d2a9a63126450180ad036124b6266892c9a5b0cdc2418a7f1a5a0672697c1b517d624ea5a5c44b169534b64628d2116b516de2db8ad691cf23dc4734d2b8932267447f81b29a5323dc4b445d98bb225a2693c9c913e20eea692c2c916f108a61118229063d348e02b8051001d3486034801d11fd347e0da8d1d8626067a68dc0390711346628584ed098900065a7800106d9281624b8a048ba7123c2e984a09a2f143403683c89a2b0e2c25f83c88df316a437c4d139a261e2c1c987889a270e841cd885c87ef0f6c1fb4d1180360dd2687ca950871343629889a1081d342e00b802f01ba05444d9811e8a57132c2954d0989d22e3a295c5570a5526d600a80608e271c4c29a877080bb005c017817100b918ee045863a8f23001c4da47858f0a1e440f488468f0b080c0f587849a0f108c4354d0581622c32681c0b106aa24da680c49b198533de43c8cf710d133fe42881631005256e17c895a99fb0d344924cfb811e08ba67cc34d14dd22ae2d48c428c3318640f981f703be22aa67bc3d30fd930c61a58c310a1d33d62468af899e707cc3db4cf18b520d8a642cc85106d33be1ed80f307ed33b61a981b299d70bf45044ce988ea1102673c33306c132a66548aaa99cb07dc41b4cc38162330a121c3350485322642f8c8910ed090e4ba82431411338e5818b1699230cb410e819291f3324447c8b1a99c304a440e4bc18b4a2f022ffc5ff093d048e091835899bf016406b4cdd894218045554cdb87de20121b0c2f906c133661cb879099af226c0f487a499ab0bfc032484989362122669c0590319334613a82f906960b5a654c601094d219e443886707e2202a5eccbd91951333e29185cc999b125c21b4ccb8ffe207a458c1f703be22c2664c497087129b61a78a6c92eb0d344ba4cc786aa2c22464c4750339231e463839b074a0e8446447c187260e643e047c7873e1f1a662c86110d60e5c3c74cc386aa06d248fc91f169d324e6498b1699830ccc13a82f9156d32f61998362923f247c5974bad80ee2e2e5d68b2e89bf00545c544c789be0e7c26349ff858a27fa438c17717a120a619b8aa6903732f443947ff8ffe206c20e88708fff106c20c882887df33043ff83ef101133061f983f110c932fe2078acd082132f643a839910d132ee24084ac997307dc0f988be996f1dd427d8766920f0cc44838b2e996b12742d44cb388c6298a658c18300c12ce60178b38995f03345f14a578046295a52fc02314bd32b65d18c6e885f10bc53e4cab8972163a3d0c0310f4129d619b819885330a6453a48318f0607f40f88830918b12641a781b28baf049c4b582e90bad203e41b88c5051b0a344074ca9906621040f18786989b0cdc6264ca7892e2ae2340c00b0d012e6e1a78b9a994b049c1a3879c91fb120422b88fc99472d3c4e681a899430cd42874c9f89ce0e1a2ecc0a70bb10fde56b857507ed30ee194819094d700dc58f41d783ae075425c8a6a834b0d1c0d24ba981fa2ea25abc48116ad09fe13f8c3a95870cf4561490f8646243a64ec42f1919326e64d809a889b114c2264c9b801a046a64cc0090006026a487c90f0325291e07d8a46992f123c24586d0992b13641bd4c6581423192649c91f12cd32461a18b4891eb2adc1b6831d11e92e960508ba4991f2fd43484c8d807a0e32645c61309491f4634384530ed11f1616a84368a2f21d4101878c8427084c28b47bf918e1efc3e287d099130f2c3ee4c8781c2046a642c1df03ea1eaa4c6c3390462263411a4c8388ce0f0a264c3e1099115e613c857891b70e8c46548d18646064a463c8c711a20e5c46d47c5872a1f12463c39d0746231a523c3e5148d32064a9837312ca136415a443f89a610fc29742b1899a13441584c7f899e0de211bc027046d31f636684450d9d31ee3b984450edd31e619d8111004206623d6c2770f592c9e25e8b268f5b) (ReplayFast.packedGroup 6 0x1dca28dc02d195d12de5048209069a0cd465641a9868606a2091c1711a150206192812280f3281c2b0836d165e020403c851b0a4212da372c9670dc919b635a8c930e01199e3368b170ccd1c8e078872294372b4c06a43c78936286c1e3808b010a08e40a381b0878f126c50d8b991a3a051c11c83c697330cec08881989703123449a43c7836a0c6c6d88d1e84270f1c1094b5584d61b8a277c4bd098208242778b8c969f08144c1420d841a150a47ac8fb11e927de4fb864480b7016c3324abd866a36f24fbc0a70ca1263647689f7059210f2498c01b06f523d655e88f4916b24c463a451792a62d54118405b9afa016c55d85169077080c0f488b48a2f016c6be833506c60d3c05d80a50fd910ae5fa86b487c71cdc65486b487070f8c21e42bf8706140a146c985045d0a2648d84eb085508361068b98816b0a24146405b80b60afc6be8ceb01690afe6be805b016a2b7c5ac834d04120cd415f80b712ee17cc2f1883b050212f449184ef8392154c11842bf932a25d42778b80816b35f402d834d04120cd405a8a09029223c465a82bf016e17cc4ff85e3131215545df8784857f25d415f883a816b35f402d834d04120cd424e8a09016a16a46e18205170606fc6c68624816b016c6be820914da02d465a8dc3169e26345e785570a2d370e1838a0890770d34104883a995b0814117494784e2097c38c405b9afa016c05d849b069e2d644a38cac9847132c61143838706139421e405b9afa0cd4062890b002a016c42181e710a20d6c6e1405b80622de4287805a9b87077c0f5883710ea134468981c89b830c7407489849b7f1e340f488429b7b0d3c5ac81491b770c1c1af4509897a14222a4c54910f136e617f8c2899b7210c0f5887487c70f8c2c84c2b8036005c20741b787c606da020c385008109f64a48a9505b906de2c5827c818f1fc40638796814b028c05286be8173003400380b9036d2b066158234908b22040f588448be7082419a8ac10be532ee43a885103de210a0a9c1530efe1e1c0b3878e945712e451541ed90a21e340f6884287eb336c44283f510c1238e65d88df0a92238a65dc5470a962382294c5290465272e0f5884292ff0d3419a899512ea32ec4918921139625fa65dc34d0412302c4ca800b19751eae3d581eb0f95310611a84d7045d173e620831e80eb003c6cd80748417082c2e74d7d8b4a36923dec3a5073e1ef2229c4530ba53366580852495af34a447547fd8776006c1e144f189e213941e1462b95ae18ac47545ef8272126c6be87fc8517184c30d85ef05151e261b883c08ecb006c4d8472b9272104238fc71f0e560e5466c472b90da0e8c3c5471f90ba218c1ce87888d4b1cac35280f50ec914461e183bd099e0dea0d0c33d1b36261408281a085e7144403883c885db0bcc176873a85e70bb433b82f30e3d36de39385750ea12b365668af4949b11dc52646558cba15d432a4acd959a05a26dacb5d14760f02527ca3b149e10326d9cd1508fd36c623c80749b5f252453989249b5b00341f28a909b5702246d0c13d1b41366e0448d9a9b531a1c227876e9b4f0f2426184bf0b21369624e85ad10fd02d624d8355036a06cc0a180b4976311845d84da38d9a15d43604da18266003a6cfc089045d2e9609980f903112bce230800f1a462bca44ec48d0b6d173e044807508f2173a3dac7b5113916f624785bd174925764ff895d16c209326cec00b0006047a6cdc091001d3616318824c9977248c1404bf781761fc2145c32505162c6a464c35504120cf42d988c91b0a02d45018bf70369232609780f9119130661948192941f12f45074a8995123062625c465197516ce19e8c4a896f16cc25b48f58b9223d25efcbdf0ba93666082809114e91d063a08d97824e1b3a6b4c0e9001d34ce2418d3293af0d3419a820913ae28225e3c33b1ad12d3e104833d06aa06fc5c18bc716c22e5c5a74cf1869a33c26cac59b0c25364e57181d5007628726c8c3551a7606cc09780b49ad3120c53f819d003a26761a98d6900d226726c7c4950a6a17625c8c8fb1add24d649a89669527070c5498b909b1b2d842f14c918b8e18b46488b2e9b17169c4144d89847206d22bbc3e30aed06de24d8147036d361e474831316112ea647489e1062a0c4c04580851751358e0838a4715c218ec09e804d030d30066008b0b020a03e411c4ab5867a2ad2600c13916122c2c6b18319062602b40ce8c010c75286e1f2814301fe286a1ebc48d07ad04ee098813b0c752ea65d48239140606ba68ecd1d047302b411c4d8586aa02d40d74b07815a2c1a6c1c337069e34ba3f9c34f0fe6287a6c0c5a70965357624b8d5c9aff0e1c1c484b900060dda6bec43909e20ae2699c33d128202240ce80911a65292e1ba83730006292a6bdc4bb079135e600283769aa7354c1ba4d778b4e30ca6bac499090612c26b9c483095935c602c81869adf147459748b18eee16962d28760912b22c444a4d1384420812596c6011a2519d61988b2c85db19d417482ed0e4d19d633a82e50cf5289631d8a2500e935b607c863a9ad71cc42ba876a9ad312640a2c1450365359e09b8b0d030a02a40568938948b353c52242e785ce2b461398ad09acb08a40e34365804e0d926b1c19903360c4c3f9c47503651ed60fa87b48f4f07a43d3477b8ef607a40fa87f29ac3)))) (q (q (ReplayFast.packedGroup 6 0x122c22584a30c2a171430985c9002608ec0588d35032604946a78b7b0ac6026c4c180cf05c6312211dc44b0ef202f438e848b09461844310823a87c7122c22584a30c2617242de86b507ab122c22584a31722184a11dc53507b20f54519809f083e287443e89970475064e1a7820901d903de0228013192e161c22584a301ee184c3508b910ebd03de64b83e30dae112c25186130b9234dc33a866b01ee129c18686bf08a6064a2dec6b3155623c439a4587992e1d5c35686d1094a184430988f70b9225ac555874311e21cba0dfc1b10efa033a076c0b1181e34d2022c013008a06fc3b080ed0162330c69a8475143e181406e863b0b0b00bc06b40ed869a29bc171823d192e03b422584a30c22184c30a88f711f617143378129163205b404f85bc81db325c252861311f608f407641bf893a004c02281bf18be16b4443846d022a16120dfc04500261a140df87730916112c251861311f6175a0dfc34f011e2a3453a847517e206cc05488ff002f005c06c40ed92ce1bda022c6b5008a004c07685871622317c25186130b922aac0588355172a082449b8727037e0ce45c18b608b0f03b4022866d1a6a02c41aa8975126e275c01d853903b503b60228013192e03b462f84a30c2617242ec8b9481db004c64b80791696184c2e488fb01da19bc2b18cc101ed03b619a859a80f3004c3b940458d6a004c344866d0d0a164c3a487610ee604ac1a783351696112c1af887d0c26185417185870b9223ec2e28a5302da03b402280788d0b1a1436b468980261d843b983e3889623c41f146858e3a1dcc33ac3491a6d199e02382ef02d9004e33380130ce3099c33246678026016c3804321891a129430985c9126a323c33240138642126c661801286431a1c333832100b6099c380466786421992323c351130117e60e8830683a7074c12745db815602bc00745d98b921a84555859b06721ca22cec24707990c861908d7c8b0b0c2c42d83cd85ea1612190c32100260d341e68cb5125d0c8619086d6847b08242ce823c82030cdc62681010c750c861e68013069a24bc2cf848f094a184430988f711f625ac3a4834d14de24bc2cf83370642175e4b387008b7b010c06b459d811e12da190c08f064103de308861311ee17244b580f68ac72aac58b86e2894f184430988f70b9225ac555872088e7123c2cf84a119ba184439b88f719ce25ac3a443cd80260f342cf8abb0d6a333c380445380ee12da1e6c013079a19b2227c0d501ae005404d43cd891a0cd425286130b361ad2190c2091882257214ac5a91869004e38e801300b6199412c87008173049465140138172004c2d08778802735f405c801318d60a54103859f0dae1d241a78c43068a0d8c35a832106662c5c39b8aa10b8d0a560098d7d0172167c36b8c350e01004e12a8012824f123c3a486b5182225aa009c6871afa02e4227859f052a0ccc3808013024e24bc047831b00ca2f2453a4127891e1ad43a4896b0baa17245a8876e8027317435a83490e92049c229848f12d6175447d85f90bb60a0c2cf8331194611cc2ec85330ab614642ce83cd0ac6004a14ac44f0b3e1cdc38082951b52129c35a892f063608f2253c48f01de175c3a4429598ba0a52227c59f0696339c4978687052b1ad439b8d39155508f619b808f19f6315c53a411f860e019205cc23d00b602e408f83cf0dbd047e5c08646817308f46be85bd017221cc227849b1b0636a205cc4430b7a08f402d84a7093635f45f88c07069e02e419b8d2f17462dfc53a806f023e0a5453744a7894e184c47d861111ee25a433745bd847a123425286130cca10ae2e4842a889f1b5c2de8664847b35f422786670ce208f419b86bd093a16a4514444f8cce19c411e844f1afa08f4333849d0b5202f461a888f0a5a22342a38718889f1aec33a8688847b199c6be849d047a22ac33886d6847b1b6433886671afa1b543748a6d013e1a141a7849b0366110c227849d0b5202f43b7888f07ba08f445a884c8dd31b4c34586758a3a123433a46d58ce2199c6be849d0b521b545368a29013e0ccc1f186848db331ac338c66703461c0a333c71d1afa199c34d8671088631ac36b834f093629b405481b310fe051c02a8da901b20f7426f88b50aaa1ba2338cd7d0d3619c436c83c70dad1b6619b8dbd0dad19c66be869b18d61b641998b990ce11a6e56b871c8cfb08f442646678cce21fa338ca290dad19be4b386b68ccf1f4463a8d7d094e18542e2869b115e199c19986bd069e126c53681b306be0494171867d189219ba333c4a70c2a171435e834f09362fac0d98143024a199c537863b0ce20b8c4848a748ccf1a4c55e8666915f35f44578c750d362e6636b8a6d15c61ba42aa8cda8d37068c5cc86bf0ce119ae34d8ca50cd531d63e88bcf18d7052436b4bcf8e3a2e6669484a68db30f8c3434667894e184c2e48b170cce32a436c4b2f822a0c1a457ccb510fd1b56253861311f61a346b786d48a2b14541e441e7915e079c45f46e990f208f442140f78d362c5c374407f80fe03da381c48d094a184447b87030e3a363c36b45158a2a0c7a342c6850c2223aa342c621091a1a141ec85350ce11c0e36989690e311afe3818ca50d7d19f65718dbe889b31ac226867c80eb261403a4a4582ee2912503c4d71ac926364c68bc48ac3111c677452180b6) (ReplayFast.packedGroup 6 0xd0c141831100f20fac0ab80010102110c30040f7862201e40088adf0d3e0c4456f8c930ddd00061a1848f1922000447340818622043c2e485d10bd618e463b8bc105c61c62000c8f7000206aa03cc079036a020413286b681031ca403cc311032203dc157859900f2099437340798686123c03c812d05d606a203cc0790622358c35e844305c602022ccc311032203dc1578adf091e16c463187550946184430988f711f616622d8c48f0622064407b8d630886128c30988fb15be259c377459996ce1b92157c2fb055d0fb60da86d683231d643a987590d1e1d6437a82830622055c3ac873507da123c64583310b9223ec5e5819087db0d0c198848f09462bfc3ce86130b9223ec0c880010b320fb42d8477d99261a2a3accc9306222b7c355c2650d3d18b631686aa8e5f1d6437b40f781ee1cbc3afc48f126903de07b87358e6a1bba3acc4450de91d4e0da86b68e6b2b7c188472f81ee1ca60da831115be1b22390cbb30bd11c662b98b9e8353123c19281a881ef09b407b471590a6076c27483c28dd3214c37481da837f09d44cc81bf01f506d618881b50e2a05be69a8135025e3414058835500a605ba38ac1b503f302c406b41b58e2a0d54188832106762b844748107120a11d40da8097137e007c63c8b09093a16b43cc883f03f2221c4338c630e3219720fccbb503f2216a38cc26b0de91c561aa891706211c0e43e881d084621a2378c853171e1ba6279843c8db32f3406b41c184e2099c37e4117822e0704636442b8f7e10ac46387c10f8d1b5649e89ee840707fc10188548da3006444946bf90761f520b1c80b02c61e6229cc8f10b5905be0b78c0a83a714e40e946ad83ee21d2346c9330d1a093a1c1c38308711a361258923124213b4516466f84120ce459240298ee61ab4009871d0bca00a466a859f15ad00a6009802900260bfc199866f0d7a245c18c868d11d519be02d88eb0c2623ec33746bd948e041c5708085011618ec6d0804d0309173602985cc8d1b184c55b868c8d7734840c546ad893a22c434d86ac8c030cc42478b210f3a128c30080008d5b179436b461b86720c94309861b16de23d2350c54309c6157a344c0d5155e0362342c053001d02e6669805901d602e40c542af84ea0cec0838ae102760aba014c59f19a900060148001032119e6260891c8bcb179439b456f8ade0a02197c32f0dc1179618885e50f5e1d82316c4450d5101d655a8a8d0b6603e423c80748bcb097438e432784ba09b43284311808a1a1a10bc34716ce17542e48311042e0db2142c327010619e44b3862d0c6e17942dd82848cf3148c04189a712cd19de19b8c5485b7014c0be8d68857b04c416d41f184e607345b3812d057905161a9814483cb07943d288a903e2226a0fec6750f91079633b81e503fa1eca33bc8b303c61f4a33ac7bd074119ce01a8959168119b640287f702be1dfa335c7cb16e20e643e14669807a0532068c00500060342333c0051665191e02a804f001d18560468b7484c30984137825d0e29098638382610eb111ae0c4818500b211aa306c4b912422e32304c03b031506c6501847708ea06cc0d88319015a08e45be80e8855f0abc0c246059932026c49c8bb88bfb02ac58942d7862a0b5a07ec27b01fa2b1a170c9dd05c117be02c85fc8bdb17bc58545d99272061a0c9c209032501d604782391a3a04d403a45d7820a066a2e9ca030315033e56980ce857f0afc28345838b06257a0c9cd0503251736026800e81f703ec085800e8b8b12ec28245bd81b2326403480be8b0f124457b45638b4e30d228fc98b1655129e240841089430bac33b449f86fe21a21eac3d5070d067e19d8b6501fe18ec0cf4473932a178c05b85f282db0f1c0b6446d8a3e1732229c275056d0e8646688dd07421f2a11fc38b057208fa225c30b0c8e0c221eacd1b07a910ae3df88c70f75107e41b87cd03fa23821f1c6690cf203d433943d589da25241274361878a139c1de42438c1a19ea06dc2431329000606d8000824f04a40938aaa82df083c007416b803a326a093c0ef02d501161f180450026167c24e88b10ee6112c093848b18861274458834f0b3e32f40b741278ee6112c24e88b10e02325c36b8129024e0f543808773192e049c39b83270dae1dcc24e88b10b3e24bc414833f06961c745a48749040e357c2ea41278dae1274458859f083e0ccc1b08126883f112c0b7c6b519ba1cda0b6c33d011e05b40b743e387c601142cf849d186a22c21f1c013008a1b5c3b9812908961274458859f08e6174c35a833f125d0c361868b4487ab0454236881f11e2053a1abc4bf171906fe107864683270d54076416f97ce2a340cc847501fe08e40df416d811e0cf45f38199160e03fc4c28b6a81ef0994325407984ca1bda023c6090bd9011602283571b4901166d28045002603dc3b98665008e122c22584a30c2a171403c88f10e9101e60958666808f122c22584a30c2a1714023873705ea01e40b681290dad03de009866501ee01fc0b782670d2105be1b685c90c262d2c3b940f78cca1484225848b094210ac309407982de05b407581250fe50116009804500f203dc58887570896127c309819304772be4378419398ba1d4c1ed85b081ef03dc24e88aa81ef004c19b849d19e21a1203cc04501ee01e40c986a107aa1d7a0c9c6b507c6)) (q (ReplayFast.packedGroup 6 0xa433841938e3a097c014866482df121462840ed805e0532067c9a9150a066a014c59f019e169401480ed0e6d00a656d802881db03b457585a481db064c00985a503262d6436b848f0b3e2fa43a4834704e60b8c141816f0d6a0ca41a281cf0372254c12c80ed0ede03ac22d8a9308262aec26d8c4f06ce075c26085050f09073e2d2859f16b21b5c0b786b5035e1c0419a8abb18660c6c11780771832171c47b89690e3906be0dd883682df16942cf8285105205ba0c9c0cf0ee504de6d08ae9001d03b660e8c3a819f04dc2d2859f157601142d2859f0326033c2d28137069a167c35a86870e021d2466a832d154e1cdc18b827301da085c36b41378b4a05bc022813719421a1a09bc59f0b4a06bc39b85a502de073c2cf874900ca1c741718136839f167c61a86d6835f3354188419397d21a1a0b7c70104aa1c7209bc34903e104d61f1812d0e4504c61c48a7d007206ba097c4b913dd04b607780f30d39033e067859f093a22c4621892f008a019436b834b0d0e0bfc3a48a69050a1cdc33b812d0ede1c040dd8445025e05ec40c412f905a2b640bb879e81ef279c66f40cf8b3e20a42d240b180220c42040c0ad0b0a2872008c137091e0c840008011026a033c09b848f06420004008805901020a2c3b0816f0e6e0ce405881ab013e034c03b812f01ed02c62cd85d4810304dc19080010022033c02c824701621cdc098834305e20202097c2eb010103de24780f70e7502c61a8820900b203f4058812e826f000400881930dad04be069824b039e2b4a058c0af01560164233893901fa176c1b88b0f08260f1409f84591346293203ccc370ed9004634d8001002201e436b40118002033c058805919be0364046808706461b5c067805906422d6405682af00221dba058c00101620a0c38e807904ba1b22058c001025e1d8409b83210162033c00086d70682016466f80d9015201dc046890f14060b8c2f78772826f122c067805900020d6422184450dae337c06c81370152023417185d286b30c8406780590946184c2e489d1183102c6067805906421c2406c807701610d1602c8cdf01b2027c03b81ab139a306209bc0cf00020164190818f01b2035c03b808d010e04dc4878323015a0d04157870e8647280c5a0428b868e0d0c39d412f80f21b02067c76900020c84067848d025e04d619a8d95094904be00080cf0326123419084a50c2604bc09a87370ec20d0c30d413594921b02097c00103260c8436b828b0ec1033e067869b0dad033e0008da516b2033c04f848d0645033e19a834f06be287409a812f02ee033a191c77306fe11242ff83d68643000435a8ad5011e0362157c4670bb10a16497831b158506fe17d81be84b30ca46104257962a2a4a11dc5a10eed081e221867483f3113422841b5969a0aba08bc57b022d06a6046866e80530a0c01440b981ce15ba022c15700890206191835880f3064c2f2404796062fd2000c70100f20204023800114d21ad203cc0790dad000600086f5000218ac05c40018ede01e4000862b0ebe1b020c8c6bb031901fe02c85bd19bd00de01b8714808f011c377804700f21d7c364404780fe0994247804701720c941788b1a80ff099403f4131986e1d4207ec13101f905be14588ea826f1a2c058cd4311a102062478ce280ff01e435b407b80fe1f7203cc079026e1dcc0408d8700f602c424681910d2102c658280b0826f020409b8a691b4904de0b78137091601e40c8c0010c9a1b8c59684a482df1a3c09bc48b19c601e41e7863e81ef2c0c46840b1879e1a4203dc66500f30204058807901ee01ec0c8874281ef01e4040848b01ee01ec0d48b0d160e04dc0b780a901fa24e40078053030e110c11d407b80f6099412e86de80f701e4682807b0353324c373407b9a0a01e40408ba90d3101e603c85e50e3a03dc03d870083231d5c0b7cb0d160e04dc17e80a901fa1a146b340b1961602b405489390272116c6b880b081ef02045d486b481630f742f640818ede020405880f716b2331c32440f78ee6111424585b7000233d437140b1810202c43b98cc718c102c6040848b088a16dc0008b550cad02063b78081180231ec058889d0bc902c66618d35016211d423e8135025e18ec51285d7001d02e600086e081030c843b780790bca30dc35a407b840e0d14142407982de07e2008cc7b0ee603d41fb400180f200440408283000217943be8283010201ea008c01106210206000869a80f30a0c00085e50052122c03c89350d6d01e614180010052105c38e80b900f21cbc12b8c6280f3020405c828300021c741a480790052122c18884a30f3a184c09688fb01ee1aac34740f7855e1b9412b86e6817301e414180010052105c18882ff010202e4221862d089211140838cd30ec502e604082830622000438e834900f200a420b849d0f3a049409681a9020e298434c4079850600042f286d700f20a0c00080290916105c38e83110692064407b8443089211143b1825718c60bfc05c41a985fe11aa0c8c283000200a420b872f01ef00045e7407985060004014848b082e17940408c7d00f21ada040c28300021c740148081082e127407b82590cbd03de63286648103105c3978c650c9501ee00085e50d6d000600083ec80f301ec32240018002099407b400180020c4403c80110d1d000638080f70646) (q (ReplayFast.packedGroup 6 0x20e04183d8842f151414a8216888b016406c43618a060d8428343a581e2247a1cdc66b16e20e941cd88d688670ebc509442191061e540af882488272094441816110ad101e23b8a3e87ef0ce422943ed856e09d4184437993660b4c1bc43e590460f943c943eb880e32521f2c159100d0abe26a82ae85df0bdc177873a87c730ac030415b8cda056c0ac8165103d056e3c7815b0f010f6e4ea803d161d0f6628e8a8f1add0f5e4768a6b07850f4611c8a14879f029c6db43a188f2285a1b4ca4d15d90b3e1678ad886b304ec33186b1158a099437e43478e6603cc353429184de09a4148425b8042270a103cd310932120c6b681050472347a08fccbd023d069e2198da708fd050e5ad80a9015a23141a381a70286081c32380d915a6096a103c545034e2d6c0548b9b118a050c0568207066a2b4c1ac8369139e0e841968dbd0da203621d0c34f066a0d7c1498dbc86d30cd430a8dbc840f151428385450a5a2a7c2a280bd11c5069e5ad809f068e081c1a485450ee6189c3b78491034d096e12d8700840f0d3c0988773153e151405e83470a6a081c3b44359869212045ad80a9015a12640a483dd08fe0f2468a84c3097e16445024349893216021a3ca9f0e3906460668190868b2e3c30481da825704a409586c48687169c55342e985d209cc2ba8926868334b4014410784ea0114083833b022a1dcc5188565027e2cec16e818508c21e8219ec339063e193c0de808d06590abe012837a837309740dc42818d7226f20e6c281039a0aba196c31517b90b6e0bb82da865301340ec4327876e25c2190c39f08aa17c218dc881083621b2130cd2d04150006000826085e300045f742e780021d6a172c0010db90abe0008738853b00043a6429980021c92148c0010dd50a2600086a285030004383413b80021dd2084c0010de503f64f0810901fa1194042813b0b9a061a135c3c319660efa0b1c16310b509662d58aa50b51082e2418905026d081e1bf88d883fb000429b41cf80021aba0d3c3db0b720f620d0c48316c9065604189670a4618d431b85fb0b760f441b48194833300e439f40a78ee600043bb87370d6a029c24c853f0e920b941398c4b0ede161c2ef8290814f1b5c1a18493068a1da405381990e39066e3ff8d0710f9029e249896906fe029c4a5419987aa127a0b7cad301b104f602287731616073c584413782de0104023825900b503160fe820711b60e82044c0010ecd01060b48d99008a1dcc5ac833d008208241a68ae7157617cc0448da1018a066c09b84ef0aa6246c118819905320c7a09bc34d0b9e248c2d4891b19ad03160b4804115762b9c19e834d04123664022877316b2117c2d4831f09de09ac1404041808a1dcc6b081691b3204f41058041034e2b9c28481c9026e031451182890ab904de022877300be0b9c07c8133030d03160208169008a1dcc5ac81a715ce016c09e850904162f1419e800b188e04dc511835b063e02ec1448559044a031209bcd9915ce14240e4833d14de0c6c190861880830004105813d02d23664022877316b229a419e8ae70b962f14284837b039235ac0d381a118660c6418d822f0112368409b8051017601020d0c2af1b320cf41ad829d03420b9c07c8133146a370466c823085cf0cf44c28d9b045d0abe6cc833d174a29bc579831b1b3d0a7615780511071082e000813d02d23664022877314d2118457385311ad627d428481c9144618640c181e4827b05a46cc80450ee62d64105819901f20bc410580450ee604f421e803300720c42105c00102d229a46b585311b3201143b98b59067a11841738ae7064e02ec1058da1001e016c07c83e5018a067423a81d500be1104486829c864f05a4022877316b20cf405d805b064e242a14ec839053a30a42ac4327827a05fc019819d08ee33a2190c55715810c46485805a85e3003c05d820a85cf000465b850711110abe1c280511b6906662d9833d033a06646d58a4c83430cf423b83e50342173a145cb69098905a60b4816f89060114576877282d300040228773116216b40b781691ad622420b7c33d0a622d4c0b78af5159a02244d084d9176215a409b428380021d12022c04515de0952022c0450e6d099e01c8510814312646c84045814201142cf8829050600a4022859f0142352432d828b127e099c377428b882e0f543a5837f0a6236dc43742858ec2168c3bc4045805201145348aa501d60a143a482e70edd0a165738044850709b4332426b801625dc605425984d6085e00086fa8143085c57780a10e6d085e050821704ab000429b8660842f000439840a181421c720f8ca150366073e1898b84814302840148d2d014b1d84131866481430c9c0508a690ede02845348665050614c405d8575014a1fc2050c6c90c9224fc32d82830a6236dc38480a117ed06e60008716834f016c00086f8816300043b5405b80021982023c0010eb900a6000877680270c4c0d94001805202c400080130cc90116332801184da1d82000c0450d0e004402380290002232436b401180b6004401480a311d6069c30886210916179c21083d6802300a400080110a41011e38e80450d0e097c0dc4013805202c400987730916011c35a41b980520044332405b805202c433240138052004c02d8000833708242394193814a27da014c0290b4a30fc0c940298e02) (ReplayFast.packedGroup 6 0x284444a8593043204020aac943029e10dc2848c0514ee31b2095c52d01bf0eac64440db952e06ba05cc0db01720d3403c8209024e169c306833500622b7c234844500b2023406b8bf90bb6072401b83bd187208c468c824c8173082403c834d01b62b7c05c812b179902e609380db15be0d3403c82090b4e1834504833500622a7c06b80af1b5e0c7c05c80df0352061c07182d1199a05520d4c94f14ae29c411740df8156082425484ab08fe0bcc1ab83c881b70d3403c8209024e169c3068a09060e2e5c0d484b7156227b45b9403180f20d3401882091412036c2328307172e06a42ed86d881b7037c1c880311412082419a8481024e169c06d83dd0a2e103c20682a91511036e09380310412169c1a6811701b6049c06f83910062282410483350b4e01e41a683070a0e2e5c25b8ad3177e145c21540db824e169c06f83910062141c56f839b01b604ae02980cd0be503ce5948cfc81bf0d3409385a70062082406f833515be01e4306846509020c7c4bf83df0ad202ac057872a81bf00c45048ac504120cd41a6807901be26cc07940df8902118c203831f0256103c06f821a82570dbc1b8860b1ab2104208bc6d50d1903ce54f821e80632a7c03c89b30376053c018846301e6045c0f140f383760d34079831706be01e459741178062118c4d9812b1426049c2d3834d01e60c5c1af8031095201e40dd820f022e113a0e8c6c70d0d045e2318507048a09044d98593041e084427b81d10bb60c1c2bc81170989074624083e1152104ae0188463136601e454f81bb029e03cc108831d024e035c06c824507aa04ac38f840900422b1c2ed412b9366053c2d3852b0d0e207409588790a8e21da018c1bb136603cc18b820f024e169c54f80790062035c06c80af127607441ea821f0a0e0e6a10fc14f03c71a1c361881c83a326cc5878371013500c62038481136601e454f81bb024e0d34079831706be083c2d38c2b029e0c1c12b84c9001e191c018850712dd06ee1a680f3062e0d7c107831d0902119420381bb038b013416d41bb862e23a4107860501b104063ff86f681e7040424081270b4e0d3403c80f315be11942038411081e19e426c857f12462e32079c9b302020d3454f8079029e03cc2648ac7062a36ea095c12b0ee103ce09385a700f20d3430680f3169e0712079c1270b4e03cc0d7c7010a5a0862079c9b300f22a7c0a78687069a049c2d38101035e302c36a80cd0bb6056c01084630a0e1c7c0798686820304041a681270b4e14b403c860d1726086438040f38d8603ca080c34d00f200740d78101013602ac60541af869a02bc64c824b022a0cdc53788e915b9049e0328083024e0604259412780ca0d3404184b308d211940c180d914ca035c22f83d5197a14c455d844d125e01e46428b87131613a438f86a5068d03ce40c81f71041020e1a6811f00f30d344788083005206bc03c859f17d224bc55d806506c60b2c16682c3062e093412584eb024e11ec24b89fd047a03bc31881c5096603cc08e84630a0a25ba079c1c50156167c07481bb0d0e11bc32380f313561fec0f187f88377118c2828b270abd049e2cf824d04960bcc0938687096212040798802824f04741fe8a9c81df12f4655407980f203bc2a2834d0106049c1af82cb1b0a082410f41278a8a020c1a68317066a36140e8858f097a283c281863111c503be0dd8029024e03bc12c41278ef200a40938628837706ec35a407983761ad403c81af1ade18dc2dd8aab0d0e33ac10f4079805206ec0d7834d11e226cc298825905fa047403c8d770b4e11344d6407980f21ac212cc6290ef108f633c89e2837700a45408077154a03ac1a68a6f05c608f46c588f1037608f410f412785fa020c165802911e20d346bb85a7024e11344d9832f096613ac6a2858f077212f451141af91e21cda0cac469088a01640c880d68107020c0144127869a114a041c25911e206bc04181270a32118c259859f175a118c25985a70b0211ec24080d9185617cc2964083810606bc12c84810662063c093858108c611ec25982e10b3e169c1ae828f122a087c0ca86fc851f118c259835d0b02125c23d848111e20a3c58780d7147600840348b6301350a3e61580cd01b60a3c04d412781060bf40d782590d0e0b844d983d50902114409385a7080e141c1f1845587361da2170c0af0b0a0b82093c259136623c404182fd035e1a1c54f812688a32a7c478845088a70d0c2d3855b062e12cc2ae84cb049a118c2fc850488a312cc093c44305c61b5c39b81270ee50cbe35f8a83061f1ed40ef87a6851f083c6294259810606bc077c18f05fa23c408e82590e5a19fc077880284b3063c08e868701e2200a0d7c029035e169c2cf808305c623c435a823d1502096403b80eb0376087e134870083770cbc39986fd0a46259c0dd86330c6a17842ee828f061e087a197c32b065d06be41488f10d2e23c455d844d105206bc347444d838626a400c80d8889319e44de42e181060bf44788add015e0b82041c35114de1ad4041806507e300a42d3877881072824032859f01061c020ddc73303761bf2170c35105c10f66285898b0a8504d62738afa825b04d4096869481e703bc07986a8868f202c403859710110c8639980ef068d0a560b3884e84770bdc32d421787e20c820e7c26f008e0d040e7823b042e))))) (q (q (q (ReplayFast.packedGroup 6 0x8245048335176a145c18d436f86aa00a400881070c52169c48b80a316ae0c7e298804902561e5a0ddc021042102c60dd80b0852f06541b742739426346c06b415596f20552107c8ed15322de410841c597b22a644d7417788be029a051c029014602940838779014a016407ac2710cc902960518029014a141c0658133073a0bfc0be818302ee07142988aa50e6e1ad4095876f01ea205a0e2c48111fa0f746868d5c8267028c01480cb092e029428382ff02fa2a9417e817703060b8c39986b10e8e09cc0998a95157233243b68477183e167c5594133954a1ac417f8733092e0bf44e2843d0a6204043b6885301ea2032065c0a3014a05dc0c18d510ee6141c43e8779073a032a074c4b300510296051802903063602051c0a301d20e52051c0e9014a028c0148177030605f4520831514260c6c14083c481d3029405181c5005205dc0c1817d05c601646a4859f080e082c691813301d2083c36583cd0d9a0c3414b82a3063e1d8433286b5067e34f21e6c531078b0c343664133830600a42038057014a028c0bb817d07560f343b9819b01de164c25a82fb1a1a129c09940e980b2028c32080a5805205dc0c1817d093203a40d98355014a1c72131c2630ec10c361f783f48267368c4428133104d028e051830d072b00a40c1817d080e0f12051c39501460c34283439587be0c340c18a1306370e54436888106d2218a0d1c85f073221ca051c30d034600a40c180a30636244c06684b314220f862ab8c888637028c18683df142600a40c184b30aaa33da051c30d07be284c0bb818301460c6c0cd8395003603bc1bb40a387be028c3aa439587c20e541cc885c87c321ac1bc886081470c341ef8a13014607141f0859305f6029c33243e182ee060c0cd877287bf0c34014817703060c52051c30d005205dc0c1831501450f5623b8a4d152a3322051c0c10ee60c340d18a131226028c12c87ea861b071401482e3008601646a4859f061a19943908c76861b1a7c03e865a8197220420e882080fb01f405180cb0b7e170447b85c9061a2dda1e6c4970756101c21c43c580360dd41e1c481197d0e8e45388a506d2228218ac497080e343c193420b98d2286418141c58052082c0be8483033a0c5430e8183010a101c0e240e9893206cc18c8a1500a608e420380e886370c6c410439f889225ba1c8c7d9108d0e061c88380873b13ec3b4439b87461da21ccc39f0ed101260248768872f0e743b4439587321da21c9c3970ed10de61ca876886d30e4c3b4428f851e02da125c93d04950c9e22f8368836b0ecc1bc40ab836a02aa103c157079903e607c820684c303041304137818204da0e7c4cf064d050e0a181ce86ff05e46a642e58ae20842132ca13193e031212ec26504ba0b9208dc6670552046a0cdc19b19950de6343846512c50d861b0866286e3145423f436f92a632045de83ff0af60ddc615854086d712d41bc403f89ea00fc24b838e86c314d4329435784ba09bc3854347805e2f44311814c82a706340a98686866f00d44c24331830e056a197c81b0ed1002e003800b00c10c462ce824085eb152443a428d95a60a32179c07101a90bbe313871c85c30d8406242db877a0b464188768858713d427482108553003400580be851f02343128666818b03141e28768849309243aa412d864209bc09640f18eda03c435842898772141a125c93313de092a12cc37f0ed104b60ab812c848b09141c440af80b2337c2348445015e095c5878afd0042190c2ac40838b4e020a12bc5550e7e08f2124c4470ea1091639f8bfb071d090617784a10cf5012e0258768847b0f0c22a421f953e00a2108c3bf0e3e1da20f1c42b0ed106ee1b58768835314245114169980e2eaa0adc15b0d0d052e17b82f5053104ce20d886e82132b1457781688113272404481bb029603640d481330076035c034800f09be008406282c904922b4c31d896103c60a24084898b08da156409d40898352052c09981bb13920b2401d8211001e078c02d8c6f09be00840628088842306ec108805b18de01a40d7421183520b240f1c497080e1f120a5c2c90076076c0dd81a913920b2401d8c1509ea13cc1cd814b093610dc23b849b095a02220a5c14b01ca10dc24b8088837706a4164803b02ee34940dd87c508ea126c5f089b7128a250c1838309001a0d341998a1f172e0c7c120844e83770b2401d81a91a4a05dc072814b037606a41ee8961097227c44e487fd06f6349a0ddcd0100c506be06b8310835324cc4e481af078606a43b441af93920b2401d817710e22e3c692814f183630246818a9f039e2bec09d41a993920b241c88a45073503ce19a8c2d0a76132c079415581b2035c0438b3082571dbc2ba8736820f169c6a441018e6615d43b640df88be061a039c073063d036e03883fc81570bec0834031806202ac06c80db00c2049c06c80b90b4e14b406f40db80f20d345df83171b7500c6018834d024e02ac05c85a70a5a036403c8445060e0d7c18b860d12623222055c0d90172049c2d38adf01560354057852d01b6018406fc01b1911036e29683b5191102ae56f8333130602e41a681270b4e14b406c8031153e01e406a8407015602bc06d864700aa09dc09584970c9e053c12080e9054a037c2968100825709dc203852d0c9e0904095815501d210e415281019912) (ReplayFast.packedGroup 6 0x1174014427d890200a2133c499005109762d3802884ab12c40144243895a00a211dc4ab0051080e241802883e321cc0f880590052312c05881ff90d20da442f41f1882a00a402c8c4b016202aa0f1c1890146061a0eac54b10e9073621981998332035a0e2c9ef1266093a0ddc0290902293a0dccccd00510076014801d1a4203741a389b305a6120c04e41af840e090a0d0cac9005105b618282ed10a1052e019873e828b0f040f1413d9266084209dc333056d04de1a588f30a1d04d65158a26824729ac06b411394722e242af41118d42156a084cc7f0123006c04840ff8616214207cc4d5126100060008acf000203e4458887e81f32fa4000c00101b7117c0144097938e0612000c13f0002025c0c582fd02762bb42d64097805204fc18a4001827e0004051827c800304fc4a4800105ba0bf419385ac800316341c58001057206ba000c13f1ac22bb44d981870002316a048c02101b1022e480855700cd0216234868680eb066409a89ee80e7036404580d7030e099c6b6405b81b22bf40624047942231cc498402d8376036200bc07306e1004e1a08017005a042424c8483027a03e430e819d011602145018012805b005c1a08145026e011c02d4017802e00b412a8075008d023e59a8ced03a900b600b81a101fe044401683c704720f441a380d6805b005c0d080ff178e0cec53f8687068200b404780911a66366c06d8a1515c6025a06dc02d068200ec04bc011047621040f487868123005c0d08111067629fc1a08096811f005c5e3832c802f0d04008801701b6023c048805a812f1b6c04b8d3a812301dc1a081f503fe044c04882b0822707fc0fa899d0602080c5ae8832811f087c00b808f01b6010c0458047133a26a41a08112808f087c02340db802e036c047821f008e023c4d4808b043e0d04241899d0246044e18081c481b7016c016878c802f06e40b6861d1282005c0a580dd09061a1c1a0898f01b6102c089830b040e195442c41b9868200420b6c341002e004402d4017843e005c03a804784ba011a00bc499090629fc30e8d1f062602a400b8d2a8247146c4cf8a15024606720a5c483093207c206dca7f062612642418d1f0c3a34ac06d8902805b00b40178b3917c61872016c499142a06cc016831317c9011e1a08046828b01d402d834111920bc203acc5d156a2a34047807508ea1a1c0b68c450296005c0a2414b82da087c03a808f156a31741a08d9d03aa0c040a580eb050606e414e8299039a15d419582e9115a1464533432d86820c2217cc8cf07961f9a175c2cb10bd0b9e2a3887885971e341c98868857b15740cc821084a311a46a083bc822b0c5c1898bcd04a227f415e40fd822a119407e89e106060642158c30b0fb50a5625c8d7b00120e2a148c3ed0615067e241819e8517200414a886a850f125c42987c5199101ce039847e84e32dec6a7809a848f0e5c3c6423f91821f8a0fcc51d0a461bb20e1c1c30f19068e273823e8163299468880d88003000422f813f05f60f540c540ab834621d2000c255000204fc17d80ab129209f416e842d031502ae000813f015611d423b843908b6121a000c001016207e403c85ad047e13b4273855c83f302c447682470b5a07e2123ccd113d6256a0fccce7116202c4476800103f2222c0f5884c83f3139c28284bb0996331209dc47508ee09c2058c53902760004673855f125622c405881f90b1a162c16584c509ae35120fcc47508ee10dc238840104c104ee09d8ce7116202c40fc850509a2091c1658d46848f02c467388b108ea11dc22082c91a8d07e609d80b1000211e423a84770b1a138c21b84410ab611c41fd8405058e262c14983f6827716b409d858d09d2256a09dc2750b5a141419982f9056102c667382e70659000600088f10b5d0006673813b0002091c14840ab890a120c47880ab03f211c413a8287016216b445888d2850f0cec5af896518cd09c64c8843684c71e6c58e426190d2217c1bc887484970bac48341058a4a0a2a064c4c30c3e2e0a063c35104122efa059c287102902861208786808302cc014804104c5024e4bb812080830104014834d1aee0982020c0a300520d3448b81fd0082061c0498a93014219e44b08029122e0984083839e81431204253826108f6169c25740938082028c1a689170a6204140fe80a101821e5c06380c9176e26243f04041814601041a68917018205cc138824b0a621e5c06380c901261f82125c173005207f4125427180520d340fe8105049709841a685a706862a6c18b87730b26092c0cd4105922e04aa020c029069a245c0608a69154a2a046c5810514de010429880a306de09c4080436f8182025c063432d8b5a22c442d41fd83fa0c7e234802883fb00a400881fd04c718a4130c2710ef107f6008846503060bfc18f4045808a1dca0e1c8750736217a09bc1fd026d05a6432886f06f2222208bc01500320cb2050c1c3022e00a405080c100222d6c08381688387045c01480a10386169c09841c38052045c29f80a101822d5c09887af0ac62d6c6c98531180e070c095883884bf117c494413184c61c7208bc0a1128d02ce12f871c814300a40088355122e02840038d3b01662c2429f826106de030409884691a46045c04c8c6e822f082419a80f3022e18341df878917f104c61aa8b0909320dbc09885070382)) (q (ReplayFast.packedGroup 6 0x67430c898b019a18ec08a8328837b014c02682b516462d0c2928ba11a7e13dc18c81bd0bfa2ff213fc04d01d62c9c13f832b0b9a286c05380710f5a31c210bc29d056e08ec269857d051e159a0f7c1ef046e05c411d85570536085c130828f0851085e11b8557053607bc139826083df0a6c11b85530aae05c415b823b0b3e098410b81ef0c2e2a8c1278a13121619420f7c261056210a40ab851912920aac551824f03dd085e0b8823b056e08dc2ab829b042e098401c82ad129a10a2156c2370aae0a6c68d8260842f085c13042ab8a1a26ec68b8dad000a240a14dc5f70eca07c46378664846f08dc0b8881d05361d941d1429b90d20b2c3c6885f072e296c43a880302b206d20bec3f9000a05f2147cd1705e626ea146c28f051908de11b8d7f1426099664f81c2846f05c41588957046e00cc125c507038508de515838a842f0c540d980391a360d544fc842883f70404190881482e307ec0b88557015505c60fd8a2b037e05c44f4826082e306fc0b841fb92a613542fb876503f6085c11b835d0a5214b211bc7650666085e2ab817083f72a2c3b2815282e308f4062817112ad07c604889b083df1a4c1d2870c837f155c283417185da35fc13240b58a821ae203ec10700a2015c017837d01b60ae41e68439027e017e15c8243079a0eec1748509086d0146017837d01b60ae41e68439086e04fc5ea402f8572036c0f880a3053600bc02884f9037e01f402f8019046e07ec41b407d8146214406d84f907760ae41f182ed03e2010c20b815710e6085c4018171064e07bc421899b00fa2ffc29882ab016906fe14d885e816b036c05181890de206fc517405180a221d41d8886880a3036c14d800100a2105405540b3816a02ca028c3cd057210dc0d4831a805f0a6c06d802f00660144000824b06350aae155853085370bb453182b901b607c46aa883505360ae406d81f11aaa028c427429b839e0ae406d81f11aaa0a5e0fd886c80fb1b3432e807d0d51092e21e84e505720e0a11bc8bf073222f2085c0db0666036c11b810b07620ea41c28a4701d6061c07d800f1776214c6448213803e32120f9c1930ef5061e06d80e90aaa08dc280810b07620ea427380eb07c6064410984c5049605cc0c384350aee0a9c0f9424b8216139c11b850101d6036c0748555042613141d8819107520f8c0c6818b086a15dc15681f383e6322211bc10b09ce141408580db057208dc0518033182607c457242378216000442984d11909042e17680eb01b60ae41e68437125a042c0e78a6304a602440108237043331bc10c410b8572036c1e684370496142417682b901b60f3421b892d09ca042c12585910ada14141de80a3056a0acc19c8a768217036c15c810b079a10e40b882db04a7133c1b5424b81b604fc1e683f4845300146d9417d937611fa075c0db01d205f41768229055e03ac06d8519018a05c419389f301b603a42cf82ed07c6092c5ff8b8b0d51092e15c80db018a07c4074859f07c6247c31f422986d2134c1a2829701460bb41148253087d08a61b480db01d20bb41a2829701462cec15c81f107c60a6c2cf8519087e273c114825d067e004431f865b049619621b4c29701b60bb407c82b903e214641f180e90b3e0bb418686a9171619721a2c0db01d205f417682970146036c59d80f9079a02ac02b8287157e186214bc0db030e06340448785052e0bb426a895701b603a41e682b90752155c4ef8436852f036c07480c502fb155c51585b482e70bec0c083cd02e60ae421c838501f60a94085817d064e13c41f1850906d603142da819103e631bc119c2330433086432541f3813201ac4774191888a01a406b40fd809a01640f882b90712028c1bc83c30a660f840c882ef0ab217dc51c81f301fa0da20c8c0a307c232e41e1853301460de40c8824f052e014c0e48a37097224dc1a88344852f016402681f105720e241f0847504c2028c14b43e19422016402681f105720e240ffc1ff10e50da645c836911750f0e07483e100b2261c43c437980b207c4029837907c211ec4e183c30436043c22443e180b201340f882b907120cba1bcc1f106f20164058804d05720e241d1c50704c10de602c80b1009a07c415c838904c203a402c80b107c107ce46588d506f2237207ec1f304020e8a014c0fd00510a1e1438028833f067c01440df81be00a2128c25100510216042802882ef05dc01443fb994e00a2083c10700510fd6664802887870f0c01443ef8d9600a212fc25f00510a5e14b8028807f00fc01440af815e00a20dac1b50051020e0418028868f0d1c01443ed894e00a205cc0b900510f8e6b08028806300c40144195832a00a2093c12700510c9e193802887bf180c01443d59ae600a21e8c3d100510dae1b58028843b087401443cd880e00a21d0c3a100510d261a48028878f1f7c01443c5989600a21e0cd4b005109ae1358028877f35dc014439f9aea00a2169c2d300510dfe1bf80288437086c014439b9a6200a21caca0500510e4e552802886e32314014436f96b600a21a1cb4700510d06577802886772a6c0144333934a00a2196c53f00510cae5628028862b285401443058c5200a2180c61d00510bc6505802885db26cc01442e9896a00a216ec98f00510ae624b8028856f12a401442b188ae00a214ec46500510a6623180288507) (q (ReplayFast.packedGroup 6 0x327c08a404d84ba1572017c02f053a017c04a812b030605fc02682810356309c41b813581661cda04ac005008a025459b812b805e017c0ab81b505d6017c0028c9e80bf017c0178115800a05ec09a405f84c200bc14e8a64805f00bc197805f005e28440ff405f805e017a085caa30ca1017e168825b047900be00280ab008a02ac08a4005805e036c0558665005e017c085837309720dd4001800514ca344400080db01560ae41c5838302722444061410b805e017c00080db057209f40de83fb072a14246bc81a680bf00bc06d805f02160b444a8802f000206a4193410b805e017c06d817080bf036c06281b304c100be18f82b905da0f340b9802f031604fc02f80c514c6024e3e281e080bf0c7c0178173031a062c06e83cd03de0e8417683e30572041c0858531032e024a02bc23d077a0094129402f863e0f3417682b900ae00bc1be83f5086e04fc16a8da1180a142402f8187039204ac41e81df109507be12f884903670df40174173863e0bb405181b301be2ab4074817303a304ac43d409381b2074406180b70125074632a887a83670bb4051831f027e06cc0628a6301121e0a0d9c10702160c0a0d5c2b5040629e413b8ad282830c7c06d817b04c904ee1f18044826b10cc0e1411d90d2091c43a40b38166203a05ac54d03dd01be1a981410365019e1a7814e80b330944af82ff0169002600483350172035c06a8015010e019c2688a391852088402c80e907720a2428284bf02210166478841504ba277c317850700b20ee40278687079a06e4327814f06b606ac20940678012035c06a8a11002a02e419583350412019c051813504ba141c0378289009e08c458f831d027600740e88c25043604720e8c0d7082a23c45ea887903570f341fa829482770a241e68a1107de06ac60b813a83570a2450883cd07de30941868aa30e1d04d605180e901d60d8c1dc8cb105021a041a5889f060d01be265825d04b1019e19a830506be04d40334009801201a403780bb019a0cac598866700ee0cd4106822f03561464265822b144e14140ce825d06c6041c025811b113e15cc3d486b4835708bc03780bb0012199c0348b411662033405f8039041a23c419582a900ee027c19a8279033a0c1412e836300960bfc088833f00ce046c34384bb054e0f9428282830356074436741ab8d6a12545ef81aa83a307444138597105509e631785070a0609e425e84bb099e0f2413f83bc845f01bc05d80090cce01a45a08b31019a02fc01c820d0552130425c84bf09ca138c1e4822f046a141c13c827f06620b8415f837b021e1a1c210829583361c4a13fc04b056e08ec1418bda84f308d4074821d010a21e436b8ce10e2508d612e855a845f0cac19a822b14560674182825d06c613fc02582ff06320a04340813a841b2d74642420989c60832037c009066a02e41a682090bc601bc29d8c2c80df08241a689830a762dca004c335001202e410480b7045e12dc5ae4009866a02ec333868918460364004806f046a09640ce8305077232c212cca2b0a0501c6025846e80c7018c4fd804b14ca0362031c42f04c1012e038829d0532012c14e829900e2018c13c81c3053a0a64038806305621dcc64f82588097012c024863c84f30a7414c807100c60ac43b98687009635fc12cc2590f150956133825480e30ac4038427381ae035401989b484df033467b4237842e1654510855e842f157428f855a84070acc15a833914f107ee0308015191107e614e831f0162035c06d8507042200e41c68a2b0397072c3bc41f1840609520f7c54f11bd072e43b80cf03aa151428340cf90ee147406083b905060a6404287790abe167c39b87730ac21dba060c31f05321e34060811d04060cac067818f83ea20da060c31f03de21dc14c81cb0182063c34341cb83de21dc173862f03a9063e29881fa825f035c08e832b15e2072c097826a818303040c7839306560d640fc41ef863e035c06c81bf04ba156c2af85c3185232120dfc30b035e21420decd7f0572292c13e83dd08fe0a541bb8005000634520bdc29d01b6354a0bbc2b701d502ae0bb817b14260cbc0bb8a110155067612e80e882fb1c44137870482f705dc05582ed1a2105de055809101b205ec0bb89c3047905ee13e8a64815702ac0d181fe82ef090c15c827282e310540ff40eb81d20cec038c29904e61dcc12c886880a701c4029817101d607c451581bf193a0982075c05302e210bc0b8805300e203ac031816990d21e341cb850710e903ae14e817912ae070c42f89b9059501c602981710476155c07580710562109c4ab8211051e25b400289ba81db0d1c11c80ec82830d4c0a08d8880e3155c075826102e201c423782b7047605f44d840eb80a610bc0b840718aae014c0b880eb053a05e40bd89570422185c5eb405382e208dc2ab829b03de1a1c029807101d6060c13086170f721862038c23703de1a1c14d8070822b02541c4407181d6155c10886170f09014e0f7868701d609cc0b881ef0d0e0a7411b80eb0536154c2ab825d0422060c0bf8053042e05a40388db7056a2d0c69f82b30b2609e40de4071809a05fc0c180eb056e08ec08a859301de05dc2c7837f09862c9c2e68a1b00e215aa0bbc98b09e60cac16b8d3f014d0456026817f03060a7407585530aae0adc11d827f037a05dc617832b0602) (ReplayFast.packedGroup 6 0xa403180d5013e03a41418443000a21fc038804300c31b5c03d8772805300a4002830910fe01c4428402980c2020c002868701d20a0c09388f1197a0354571834f000a053c01481eb105d018643f800500e203fc0748061000a0ee40328127060e024c1a5855d077e0f62049c00506160c1c1a58363066a14b2030c08301d20ed414c83b9009e21fc05a855f019e067c0028071047e024c04a80610b2e233c1b38ce480c3001404b82a500c2204204bc1f7114502561e58ce5000a0a94030881281271f940fb8597106e0d9c3f3408381d20ee443a407d886a0a82033c00500cd01ee5e98b1880e30b8c2cf806500a21a1a033c0eb00fd018e133806e80c303c43414059850a0c3a02bc9011249014e07683d080a30bdc3b0404986ae1d3a022c8e30ef1010614a8412806f0b1c0338308803300cc00c80248007000c038401b8756006c012c00500c1008e03a823c8043026404d812700420b0c0ec4001800214ec10b8c35001100060008083046a044427185c4800b008c001c005063e141c18f802502f2000a011c0010185000e00280db063e284c1d180db063e060c14e8973103a284c0e7877314ba20dc00180ef10f9000e2118297109d0006001831f053a000400280371aa6008c0bc816880470004001829d063e00dc6a98773004625cc077870280470004001829d063e008c01b8d53012e047201bc003063e0004002824b0866000c002831f074500960a0811c8047000c002831f0a0e029417e82ff004600940eb8acb05de107a012c003000a0c7c28380a5004a199402487aa804b000c18f8005004a0bfc05281f8804b0094001831f000a141c03180370ef20e740f34037830a008c5fe8a2f186100960118003063e00140bf817501b2035c1b880690a0e2cc45eb40238006008c1c9818119f1008e001831f000a008c0938adf00a6072a011c02319d60252011c09900f5000e00180fd0cca00140e08003014600145048946800700940118003006e28ec3c140378002000c499823c804b0bfc0594023818a000e00080050046000c17e80af008a143c09b83350ae202642968218800703a400285070006009448b8b2905c228ec642402586b6029a001c00500062764283402389ca000400280ef0a05000e00183a900460004022825101ad008e27380010046356c0c54023800600041ed80030752001402c821b09ce0bfc00081e318b60e3a001c0050a0d000600080050a0e0bb4000800500a2036c5ac800301d2065422280d70b3e0b8c17f82fd1b7200dc2c1800910721e7c080873704d21bd437383f315a1000e09d8001000a014401182ff05fa00940018b5d0b0620e40208654804b13a44e481db18b6037a001c0050002008c17f82fd00a2036c5ac8003004a2a0c05b805713921ba202bc1f30c5e093a012c0050002008c17f858300a2036c079898d0c5e024c32a8361116e07a43eb4023800a036c0008051031604fc0c683cd00ae139c281828709a22f62000c023004a01f400040258046010406d80fd0cc9008e065802305fe009451d82fd01b60ae41e283cd0a620a1c05f865503c902fe06d823d07c600945ac80ab0322111406b8091070a026c05c80be8197008c049c2fd0081009606d80c48047032c06880db031604fc0c680af0276037415c8121004a008c0a284310125034606d818b027e063408683dd05721f140dd8bd881970bfc06d80b393060bfc05780cb0166001405e836f03261fba065c00505dd030e002833281671ebc05d40af832a02aa053c195012b0104332407f88de02aa01ec03d00e72bf414c85f680bb026c64c8958807b008406b8069006a34840cf809b07d62aa201cc04b01b2055c237826b02ae053c13a8791007a19a40cf8993001a026c110833d058e2ebc35c838e805f0f4c3fa40298d8e1d02007c0f912aa2bf40684005800a00bc0838760800b0014136800e800b00143b9400f805e0c7c083866501d2337c0ca859f013e0b8c014805d06820bec00783c10486122401c85e90dae1d8458e86b4807323dc36b81a516da1cf2007c02f063e199407e8cdf032a00a402e834101d20f342228191020e0014057807300fe02342888039001e03ec105866500520174017831f032a0bec0748005015e03dc039c445063e03f40c8839b0362017e0488b0e80bb00bc083819506060cb418f8cdf01d20014057831f01fa064433380bf06460aa45db8073024100a6017831f01d20e841e6844501fa064466f8107000a09f4014860500ba140427f8555020a017c053876080bf09f40878b9c80bb00bc18f80fd19be11140028c83126600e41228a390f0500be02e805f005e151407480b302660b4411e855718de254c04a40b3800a284c002861700be02ac0178d1b07120e1c50681d30186042a04ac0ab04650176002805f01560f3402e8095016606241f78ba7003220dc0658c8d0d720ad409a40cb80be07fa059c0ab15ca00cc0ff409585a203140c5803d0c1d0176002805f0ee6025401289c300ba062c53e823c80bb02ac6aa805d0336274c19740958156063400d8ba680bf00bc002829d012a0364065817f060a0c0402f8a5d138220dc15a80b3014e1c9a02fc05f04c200bc04a829d000a0364065817f022a288c0bc805f0e061dca08ac301060a001426684cb18260f3c17c88e4812b07f4332405f800a)))) (q (q (ReplayFast.packedGroup 6 0xeb415e400d801a0014120830910a100360018b0700c6052402a805e800f0b74001834904ce0034067828f000e005c017802706e22a1c4be847e800f00340028255000e018c015825d02d900ae12a80370b550036006802b0026099c23f80e500590036015800d0066035c00182d3079212fc4f7800880670b7400183af001100b6003806304ee000c1a48267000a0f1c1b88313061211fc64383e7174100ae00182d3000a00ac02a8052805700cc00182d3005600bc10f80d701b202b411c801f048a00b458f8c848067000c169802b0b560952017c255002e009c2d5402b800a0dc4478808102a1009e16e825500060b4c0098553001602a4056864702dd005e16e825500060b4c009852d0aae154c4c5800b015227bc11c864700590026013881d002e0094004803910a1009e0138009005e00ac0128017006600f401d8850807b000c02a8005007a0d24178809c807b03740018055009e00145f0899305720f5408c88f10b5500ee4398167100500e60b08872805f001400087cf00e21eda004c009005e1ab441b402f8006005c004823d0ffa0eec6ab836709ba0ba41e6841112610026001803300520154015802f106e13440e385ab0056002401bc1430ef100be0ef88430056000c0198029009e342458f80790b5500ae013878d000601540278017033a00944348005079a00ac0cf8873005e214418480630dae00dc1fa881d02521dca01bc85110e60f3416681b910fa10643b9402f80060154002824102ce05840318803103a29ec176809c8057067400281be802f009c3c68017006e00ec001802f076a0ee402a82830b26214440e870319b600ac01c8d968077000c1da83b9000a0b8c120803b1306083c65d403b80060b8c1dc80cf185e32e201bc003077200dc1008874806f005c001885105760ee4015c86900062074356887519b600ac41b84e10aa20d9c381887d10f60e042fa8588802f005c0138003006e20dc65c83b919e500de00b803710ea08044284039843e018c107403780060a0c00283b903da00ec51e8b1f043e1e4200bc027002e000c1dc878c802f000c00b8283000a00cc014804f006e053c164896e806f0adc10f808f12dd00ce013878c802f000c1418005006e00cc06c8029009e015407682b704760b0450380e5019e0a7c00b4033800a000c14180370532297c11381a1000628e4067801f1a260814035809a804f000c021803f004a011401380d701b200cc0238211007201cc0d680c1007a344c27e40478086036400289c9008e007c5218c291a260d6c52a404780863212019c0331039009e019881d007e0224021823d05b6011c64284cf0006001401382e905ba0b4c0a7404780860b1c04484cf190a28ec0138a5906ca13f402380e500ce081419b80d2808f0fb41bd404581d200fc0198043008a0364026804301b2035c40e81ad008e084c0314047800a047c1844045808a00fc0198b3f009a019402380050612010c163800506163214033cd131711019600182830086207406b8127000a19ca026c045008601340938122809b00fc022804300060ecc002830b06120b140c782e51a26044a023c1e9105d0116012803f0066010c1088045000a099c1cf80d701b20244054806f013630d418440458086036440e803980060a6457e80c1050600f426e8038807f00143438033103a010c06b80d91a4233fa019c033004a05744284033808607d441b8607000600fc14c828303ea20dc021802f02b200ca01fc1f5106e04940218005047a29640ad40338006001440182a5025d00be0428002804b00143434019926600fc21d40158016005466d80d50ab208b400180d7009e286c112819d079a0014343803f02aa0b3c1dd89ff1432011c0178103040d005600580050d0e035403b800301ae00540128a2b140203e41a4833301720bd400c4025802a0014343800301ae00a42d588e301aa01dc05c836f00331acc36980190b8e0db200cc8f70ee2316438d40158006035c014859f0a5a238c3598c930dfd002e06a80d7000600a41dc800b010e005412e852d00890056001829901ae002c00680d5010e01b401482b704760ee423f83e90b562c9c2ac400b8006035c01482b704760ebc14c83b901aa0054323809b00161564026852714720a3c116847f000a039c1f380e10afa279414880328017035406b80150136000c1dc8019145628e400580b912f225ba00cc0d700060ee4022400b81ae000c2d580288007000c283800b004a00042aa826f003100ce0d7802e8033000c28380250002155c00c8c88804b002c00c82ea8017068c001c0ab00ce019411d80030032002c1308033084a08a4012406783860066055804b0161002e0558005057205dc03f400180ca0064005855b09c6000401480e9000a21fc03880eb021211bc15c81f10a0a12ec0888851191207ec18480c71931002e00c806500ce0f7c23b802910fe0ae40f8833b09960004074800500e2002c1408505144608dc5f984e708820b7c528811713ca03fa017c8bb005e230a033c02900cd0006032801900520002032c0eb000a00640148d110aba09845398272803300a4074804b0a0e01940938d1104c20064476896e80cb0a1443f402980ca00a40748083077221fc1428127017a339451c804480cb03a401483b90abe28e441b81f7010500a602a80050d0e) (ReplayFast.packedGroup 5 0x14f41768007001e0a0c15c83d5000a0bd44b78a3901aa21d408d804904020c341b38850803b000c14180190a5a02e419940138032001c00180050086035c06c8069003a004c00f84cb00420ae4141821d05da0f541988b3d0aae05ac08d89ed01162492010c01f0086035c6a08008803f010c3c280138086036400c80030026007c14180730279007e06c8003047a031426f893309aa0daa009c0130032132c59440138032000c2ab801301d100760218019000e000c002801b0506053c00e82c9126600fa00ec0430032036400d807300060a0c06b8069000e2d04690801d039a14ec108401d800e00140a783510f22093449283170342017200dc0d701b201a40038b411a4203a400d82ed02a62bf404480c50aae14ec02b852c803703a406b80d900d2001c5a080351a4200140a7807906a2054c04485ab04ae24942ab80228033006400bc0d901ae005c439878d004a057c0b2881d1a42200a00cc0170006001401080d5001221cc1d8801f10ea1a1c0158851003600642a889ca80330f3400c89ca8037000c00483b110ea013c00d885f000e001400e807d1006131c43e402b800600140b08167103a00744014027811215445264021819a000c64483ab0011005e00b800300120ebc3c6401f83aa21da00bc0030086005c1d38008802f005c0018283042224cc3c240178006004e1d68008801b0c9447c4007843e00341a78007017a000c0ce825d18660f6465e80ce800f00341b780a90102001c009801f004e036400b802b011a00b411d8021190900b6006821f033a0bba015c00d004e03641b780a9069e004c10f809b077e0bba013c00d043e000c014825d05dd007e00681430006007c1f88028803f02041b8821f002e00b459a8b1f135d005e06c836f015202041a783710026000c1a4801f14c628e40a3809b161e033c6898918801b001c006823b0002035c06c802b00c6023401380170a5900b601681e903ea2262016c7a303be1ec2013c007001a08ec00080d90056018c00f80d7004e000c067802d181a0b2402c8017802e0022016c00d0006033c01580070692087c11d800101b2035c0548027035a3484031801f011a00b45b580910506001434386b9054627bc1088c130afa130c088828502c500b618b821518da0324601402b800e003411d800101ae03640138d21035a02b4054800305060014009821f069209c40a880e3005a033c19c833d005e088405e8285112e1ae4015402f8ab6144c088402d844a276a013c005078e0d4c18480268057077438e867d111d009e003800d047600041e3835301ae027c10f8005048202840f487e8802f00040018283074e)) (q (ReplayFast.packedGroup 4 0x2c51c80d5013e0182005c003001e013c0cf83b90532006c00c8007000a25bc4bd8979097212fc35c852f07ee046c005400f8026006400380d701b201a451c8b3117d9003600680130032000c06b80d907ae28e45f6400d800e0ccc36b8003009e003412183cd01d20b8c00d8019000e00142ab85530616067c007801d097e100c19c801505520a341b382a507d900761e6801b000625e4500896f1aae0d941f6400f803203a42a985570006006c00780f91401003e24480e90b3e006c00c8007097212fc2978015013e1d8413186b4801b03a42cf82e3003600640038003000a09f4007868706661dcc2ab83bb12661b5c422800d0491006e00c8003000a0a0c10e82ed0036155c12e805b01f22c0400e8979003e0c244b78b2306ce06dc292401f8006006c10e825d000a1a1c0288850803b006400182ed0506087400d855700b6015412e80050d0e00745918b4304460c442258850803b0064001828305da087400d855700b60b4c4b780271971006e001828305720f541768019000e001400e801f01ae006c08d8330803f00640018a2b003a14f417682d3000e003c5438283079a0ae41ea800500aa25e401082f5003e273c011859111e2040461783908047293404e830d0ed9008614184cb0762277c0dc401f8006007400c8a2b12f2) (q (ReplayFast.packedGroup 3 0x6000801b1266093c04f81c50032001c0018005005203342cf803114561b5c03a8495065630f435a824104c61d82000c0190006005c014800d0aae132c4ef887d000a1a1c1dc83cd009e2c7c1d883b70016000400d8007001e29ec339814f029a0a2c1f780d5154609ec51c82d906260d2c5e181a102fa04b420c8804801f001400c8003002e00a400685570d0e0ec426589df0772002c000801b0081003600d80091266336a005c003001a00a2000c0190006002c000825d06b6005c02a8a2b0b6a25e44b78b2305262afa000c001001d00362a980bc80170b8c00d80130032001c0018005001a110c04283090616) (ReplayFast.packedGroup 2 0x2000c3bc4001800203d2001c005000609740038adb0011001e001825d009603a2001c011000500160028007068609741a7827d197a002629881d0800f04c40014005800202ec3f680010325000e33280018012006c009800300021e32001c14b0331))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18937 : (runProg 6 (evenMask 217) (s18937,get4 s18937 0) p18937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h39 h40 h60 h63 h80 h84 h88 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4725 u60 60) u63 63) u124 124) u127 127)
  have u81 := (R (R (R (R Z4726 u60 60) u63 63) u124 124) u127 127)
  have u33 := (R (R (R (R Z4727 u60 60) u63 63) u124 124) u127 127)
  have u97 := (R (R (R (R Z4728 u60 60) u63 63) u124 124) u127 127)
  have u20 := (R (R (R (R (R Z5416 u60 60) u63 63) u84 84) u124 124) u127 127)
  have u38 := (R (R (R (R (R Z5815 u60 60) u63 63) u102 102) u124 124) u127 127)
  have u62 := (R (R (R (R (R Z5872 u60 60) u63 63) u124 124) u126 126) u127 127)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u61 := (R (R (R (R Z6319 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have good : Claims4 f s18937 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z7193 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R u24 (R u20 Z1007 20) 24),Z2173,Z3684⟩,⟨⟨(R u38 Z265 38),(R (R Z7468 u16 16) u80 80),(R u38 Z265 38),(R u38 Z265 38)⟩,(R Z1304 u81 81),(R u109 Z2356 109),(R (R Z5048 u60 60) u124 124)⟩,⟨Z492,(R Z1460 u84 84),Z2666,(R (R (R (R Z5507 u60 60) u63 63) u124 124) u127 127)⟩,⟨Z607,(R Z1789 u33 33),(R (R Z2995 u124 124) u126 126),(R (R Z6764 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7301 u16 16) u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1127,Z2204,Z3823⟩,⟨⟨Z308,Z7525,Z308,Z308⟩,Z1345,(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R Z5147 u63 63) u127 127)⟩,⟨Z510,Z1500,(R u62 (R u38 Z2751 38) 62),(R (R Z5597 u63 63) u127 127)⟩,⟨(R Z722 u77 77),Z1833,(R u62 Z3278 62),Z6800⟩⟩,⟨⟨⟨Z139,(R (R Z7412 u16 16) u80 80),Z139,Z139⟩,Z1186,Z2241,Z4770⟩,⟨⟨Z353,(R (R Z7707 u40 40) u104 104),Z353,Z353⟩,Z1389,(R u113 Z2512 113),(R (R Z5244 u60 60) u124 124)⟩,⟨Z550,(R u29 Z1555 29),(R (R Z2838 u103 103) u127 127),(R (R Z5695 u60 60) u124 124)⟩,⟨Z929,Z1868,Z3393,Z6842⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z7446 u16 16) u80 80),(R Z191 u84 84),(R Z191 u84 84)⟩,(R u24 (R u20 Z1208 20) 24),Z2277,(R (R Z4895 u60 60) u124 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z7804 u40 40) u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1412,(R u49 Z2578 49),(R (R Z5440 u60 60) u124 124)⟩,⟨Z575,(R Z1654 u88 88),(R u49 Z2895 49),(R (R (R (R Z5751 u60 60) u63 63) u124 124) u127 127)⟩,⟨(R u20 Z991 20),(R u109 Z2116 109),Z3566,(R (R Z6943 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7199 u16 16) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u93 Z1070 93),Z2177,Z3735⟩,⟨⟨Z281,(R (R Z7476 u16 16) u80 80),Z281,Z281⟩,Z1322,Z2382,Z5059⟩,⟨Z498,(R (R Z1464 u84 84) u124 124),(R (R Z2680 u84 84) u124 124),(R (R Z5539 u60 60) u124 124)⟩,⟨(R Z614 u80 80),(R (R Z1813 u97 97) u103 103),(R Z3023 u60 60),(R (R Z6783 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7305 u16 16) u80 80),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1139,Z2220,Z3861⟩,⟨⟨Z328,Z7554,Z328,Z328⟩,Z1349,Z2467,(R (R Z5175 u60 60) u124 124)⟩,⟨Z519,(R u29 Z1506 29),(R (R Z2781 u102 102) u126 126),(R (R Z5607 u63 63) u127 127)⟩,⟨(R (R Z747 u13 13) u16 16),Z1847,(R (R (R Z3311 u124 124) u126 126) u127 127),Z6807⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z7419 u16 16) u80 80),(R u20 Z160 20),(R u20 Z160 20)⟩,Z1193,Z2247,Z4802⟩,⟨⟨(R u24 Z365 24),Z7735,(R u24 Z365 24),(R u24 Z365 24)⟩,Z1394,(R u49 Z2530 49),(R (R Z5265 u60 60) u124 124)⟩,⟨Z557,(R u29 Z1567 29),(R u24 Z2847 24),(R (R (R (R Z5706 u60 60) u63 63) u124 124) u127 127)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R (R Z1920 u97 97) u102 102) u103 103),Z3452,(R (R Z6856 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u24 (R u20 Z1214 20) 24),Z2286,Z4910⟩,⟨(R Z455 u77 77),Z1416,(R u113 Z2605 113),(R (R Z5453 u63 63) u127 127)⟩,⟨Z585,Z1712,(R u113 Z2928 113),(R (R (R (R Z5787 u60 60) u63 63) u124 124) u127 127)⟩,⟨(R u24 (R u20 Z995 20) 24),(R Z2133 u97 97),Z3614,(R (R Z7071 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7252,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u93 Z1083 93),Z2185,Z3758⟩,⟨⟨Z290,(R (R Z7487 u16 16) u80 80),Z290,Z290⟩,Z1330,(R u45 (R u39 Z2393 39) 45),(R (R Z5101 u63 63) u127 127)⟩,⟨Z502,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u113 Z2719 113),Z5573⟩,⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z1818,(R (R Z3047 u124 124) u127 127),(R (R Z6787 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7398 u16 16) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1143 u88 88),Z2230,Z3875⟩,⟨⟨Z334,Z7612,Z334,Z334⟩,Z1355,(R (R Z2485 u80 80) u104 104),(R (R Z5187 u60 60) u124 124)⟩,⟨Z541,(R u62 (R u29 Z1510 29) 62),(R (R Z2786 u102 102) u126 126),(R (R Z5644 u60 60) u124 124)⟩,⟨(R (R Z772 u77 77) u80 80),Z1854,Z3323,Z6814⟩⟩,⟨⟨⟨Z176,(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),Z176,Z176⟩,(R Z1198 u88 88),Z2257,(R (R Z4823 u60 60) u124 124)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z7748,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,Z1402,(R u113 Z2552 113),(R (R Z5302 u63 63) u127 127)⟩,⟨Z562,(R u93 Z1590 93),Z2867,(R (R Z5735 u60 60) u124 124)⟩,⟨Z980,(R (R u38 (R Z1949 u37 37) 38) u46 46),Z3458,Z6863⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7459 u16 16) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u24 (R u20 Z1220 20) 24),(R Z2294 u124 124),(R (R Z4978 u63 63) u127 127)⟩,⟨Z472,(R u20 Z1424 20),(R u113 Z2615 113),(R (R Z5463 u63 63) u127 127)⟩,⟨Z593,Z1753,(R Z2942 u125 125),(R (R Z5859 u63 63) u127 127)⟩,⟨(R u20 Z999 20),Z2151,Z3620,(R (R Z7079 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z7293 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u24 Z1107 24),Z2197,Z3763⟩,⟨⟨(R Z297 u102 102),Z7497,(R Z297 u102 102),(R Z297 u102 102)⟩,Z1341,(R u109 Z2412 109),(R (R Z5135 u60 60) u124 124)⟩,⟨Z506,(R u93 Z1489 93),Z2734,(R (R Z5581 u60 60) u124 124)⟩,⟨(R (R Z718 u77 77) u80 80),Z1826,(R u62 (R (R Z3181 u46 46) u61 61) 62),(R (R Z6792 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7405 u16 16) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1147 u88 88),Z2237,Z3879⟩,⟨⟨(R Z349 u103 103),(R (R Z7689 u40 40) u104 104),(R Z349 u103 103),(R Z349 u103 103)⟩,Z1359,(R u113 Z2506 113),Z5224⟩,⟨Z545,(R u93 Z1531 93),Z2820,Z5658⟩,⟨Z883,Z1864,Z3335,Z6833⟩⟩,⟨⟨⟨Z185,(R (R Z7441 u16 16) u80 80),Z185,Z185⟩,(R u24 Z1204 24),Z2270,(R (R Z4846 u60 60) u124 124)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z7772 u40 40) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,Z1408,(R u113 Z2556 113),Z5418⟩,⟨Z567,(R Z1629 u16 16),(R (R Z2889 u88 88) u104 104),Z5743⟩,⟨(R (R Z985 u81 81) u84 84),(R (R u39 (R Z2001 u37 37) 39) u40 40),Z3464,(R (R Z6932 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u38 Z256 38),(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),(R u38 Z256 38),(R u38 Z256 38)⟩,(R u93 Z1287 93),(R u109 Z2315 109),Z5005⟩,⟨Z486,Z1440,Z2628,Z5499⟩,⟨Z600,(R Z1762 u97 97),Z2982,(R (R (R (R Z5870 u60 60) u63 63) u124 124) u127 127)⟩,⟨(R u20 Z1003 20),Z2164,Z3672,(R (R Z7188 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u24 (R u20 Z1008 20) 24),Z2174,Z3710⟩,⟨⟨(R u38 Z267 38),(R (R Z7470 u16 16) u80 80),(R u38 Z267 38),(R u38 Z267 38)⟩,Z1307,(R u109 Z2359 109),(R (R Z5051 u60 60) u124 124)⟩,⟨Z495,(R (R Z1461 u84 84) u124 124),(R (R Z2676 u84 84) u124 124),(R (R Z5531 u63 63) u127 127)⟩,⟨Z611,Z1799,(R Z2996 u124 124),(R (R Z6779 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7302 u16 16) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1128,Z2209,Z3830⟩,⟨⟨(R u39 Z309 39),Z7526,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1346,(R (R Z2458 u16 16) u46 46),Z5152⟩,⟨Z511,(R u29 Z1503 29),(R u62 (R u38 Z2754 38) 62),Z5601⟩,⟨Z724,Z1834,(R u62 Z3279 62),Z6802⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),Z141,Z141⟩,Z1187,Z2242,Z4773⟩,⟨⟨Z354,(R (R Z7708 u40 40) u104 104),Z354,Z354⟩,Z1390,(R u113 Z2515 113),Z5248⟩,⟨Z551,(R u29 Z1556 29),(R (R Z2839 u103 103) u127 127),(R (R Z5697 u63 63) u127 127)⟩,⟨(R (R Z930 u81 81) u84 84),(R Z1869 u104 104),Z3417,(R (R Z6848 u40 40) u104 104)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z7447 u16 16) u80 80),(R Z192 u84 84),(R Z192 u84 84)⟩,(R u24 Z1209 24),Z2279,(R (R Z4898 u60 60) u124 124)⟩,⟨⟨(R u65 Z446 65),(R (R Z7808 u40 40) u104 104),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1413,(R u113 Z2602 113),(R (R Z5442 u63 63) u127 127)⟩,⟨Z579,(R (R Z1656 u80 80) u88 88),(R u49 Z2901 49),(R (R Z5771 u60 60) u124 124)⟩,⟨(R u20 Z992 20),(R u109 Z2121 109),Z3575,(R (R Z6984 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7201 u16 16) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1076 93),Z2178,Z3738⟩,⟨⟨Z284,(R (R Z7478 u16 16) u80 80),Z284,Z284⟩,Z1323,(R u45 Z2383 45),(R (R Z5070 u60 60) u124 124)⟩,⟨Z499,(R (R Z1465 u84 84) u124 124),(R u113 Z2708 113),Z5568⟩,⟨(R Z616 u80 80),(R (R Z1814 u97 97) u103 103),Z3041,(R (R Z6784 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7306 u16 16) u80 80),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1140,Z2222,Z3868⟩,⟨⟨Z329,Z7582,Z329,Z329⟩,Z1352,Z2473,(R (R Z5180 u60 60) u124 124)⟩,⟨Z522,(R u62 (R u29 Z1507 29) 62),(R Z2782 u126 126),(R (R Z5616 u63 63) u127 127)⟩,⟨(R (R Z748 u13 13) u16 16),Z1848,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z6810 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z7420 u16 16) u80 80),(R u20 Z161 20),(R u20 Z161 20)⟩,(R Z1195 u88 88),Z2249,(R (R Z4810 u60 60) u124 124)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z7741 u40 40) u104 104),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1395,(R u113 Z2549 113),Z5271⟩,⟨Z559,(R u93 Z1580 93),(R u24 Z2853 24),(R (R Z5714 u60 60) u124 124)⟩,⟨(R Z934 u81 81),(R u38 Z1943 38),Z3454,(R (R Z6857 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7454 u16 16) u80 80),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u24 Z1215 24),(R Z2289 u124 124),(R (R Z4920 u63 63) u127 127)⟩,⟨Z459,(R u20 Z1418 20),(R u113 Z2612 113),Z5459⟩,⟨(R Z588 u16 16),(R u38 Z1723 38),(R u113 Z2933 113),(R (R Z5844 u60 60) u124 124)⟩,⟨(R u24 (R u20 Z996 20) 24),Z2136,Z3615,(R (R Z7073 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z7267 u40 40) u104 104),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1088 93),Z2186,Z3759⟩,⟨⟨Z294,Z7490,Z294,Z294⟩,Z1335,(R u45 Z2395 45),(R (R Z5112 u60 60) u124 124)⟩,⟨Z503,(R u93 Z1484 93),(R u113 Z2720 113),(R (R Z5576 u63 63) u127 127)⟩,⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z1820,(R (R Z3048 u124 124) u127 127),(R (R Z6788 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7400 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1144 u88 88),Z2231,Z3876⟩,⟨⟨Z340,Z7620,Z340,Z340⟩,Z1356,(R (R Z2486 u80 80) u104 104),(R (R Z5189 u63 63) u127 127)⟩,⟨Z542,(R u93 Z1527 93),Z2787,(R (R Z5647 u60 60) u124 124)⟩,⟨(R (R Z773 u77 77) u80 80),Z1858,Z3325,Z6815⟩⟩,⟨⟨⟨Z178,(R (R Z7437 u16 16) u80 80),Z178,Z178⟩,(R Z1199 u88 88),Z2260,(R (R Z4825 u63 63) u127 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z7753,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,Z1403,(R u113 Z2553 113),(R (R Z5307 u60 60) u124 124)⟩,⟨Z563,(R u93 Z1591 93),Z2868,(R (R Z5737 u63 63) u127 127)⟩,⟨Z981,(R u39 Z1996 39),Z3460,Z6871⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u29 Z1255 29),(R (R (R u45 (R (R Z2312 u13 13) u37 37) 45) u46 46) u61 61),Z4980⟩,⟨Z475,Z1425,(R u113 Z2616 113),Z5468⟩,⟨Z594,(R (R Z1759 u97 97) u102 102),Z2946,(R (R (R (R Z5861 u60 60) u63 63) u124 124) u127 127)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z2152,Z3633,Z7082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z7298 u16 16) u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u24 Z1108 24),Z2198,Z3764⟩,⟨⟨(R Z298 u102 102),Z7498,(R Z298 u102 102),(R Z298 u102 102)⟩,Z1342,(R u109 Z2421 109),(R (R Z5137 u63 63) u127 127)⟩,⟨Z507,(R u93 Z1490 93),(R u62 (R u38 Z2742 38) 62),(R (R Z5583 u63 63) u127 127)⟩,⟨(R (R Z719 u77 77) u80 80),Z1827,(R u62 (R (R Z3182 u46 46) u61 61) 62),Z6793⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7406 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u24 Z1154 24),Z2238,Z3881⟩,⟨⟨(R Z350 u103 103),(R (R Z7697 u40 40) u104 104),(R Z350 u103 103),(R Z350 u103 103)⟩,Z1360,(R u113 Z2507 113),Z5231⟩,⟨Z546,(R u93 Z1532 93),(R (R Z2834 u103 103) u127 127),(R (R Z5660 u60 60) u124 124)⟩,⟨(R u20 Z894 20),(R Z1865 u104 104),Z3337,Z6839⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z7443 u16 16) u80 80),(R Z188 u84 84),(R Z188 u84 84)⟩,(R u24 Z1205 24),Z2272,(R (R Z4856 u60 60) u124 124)⟩,⟨⟨(R u1 Z408 1),Z7776,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1409,(R u113 Z2557 113),Z5420⟩,⟨Z569,Z1639,(R (R Z2890 u88 88) u104 104),(R (R Z5744 u60 60) u124 124)⟩,⟨(R (R Z986 u81 81) u84 84),(R u45 Z2084 45),Z3467,(R (R Z6935 u16 16) u80 80)⟩⟩,⟨⟨⟨Z261,(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),Z261,Z261⟩,(R u93 Z1292 93),(R u109 Z2318 109),(R (R Z5009 u60 60) u124 124)⟩,⟨Z488,Z1442,(R u20 Z2647 20),(R (R Z5500 u60 60) u124 124)⟩,⟨Z601,(R (R Z1763 u97 97) u102 102),Z2992,Z6734⟩,⟨(R u20 Z1004 20),Z2165,Z3675,(R (R Z7189 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7195 u16 16) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u20 Z1009 20),Z2175,Z3726⟩,⟨⟨Z275,(R (R Z7471 u16 16) u80 80),Z275,Z275⟩,Z1315,(R u109 Z2362 109),(R (R Z5053 u63 63) u127 127)⟩,⟨Z496,(R Z1462 u124 124),(R (R Z2678 u84 84) u124 124),Z5536⟩,⟨(R Z612 u80 80),Z1800,(R (R Z2998 u124 124) u126 126),(R (R Z6780 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7303 u16 16) u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1131,Z2217,Z3848⟩,⟨⟨(R u39 Z310 39),Z7533,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1347,(R (R (R Z2459 u16 16) u40 40) u46 46),(R (R Z5156 u63 63) u127 127)⟩,⟨Z512,(R u62 (R u29 Z1504 29) 62),Z2764,Z5603⟩,⟨(R (R Z745 u13 13) u16 16),Z1838,(R u62 Z3280 62),Z6803⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R Z7416 u16 16) u80 80),(R u20 Z149 20),(R u20 Z149 20)⟩,Z1190,Z2243,(R (R Z4781 u60 60) u124 124)⟩,⟨⟨(R u24 Z356 24),(R (R Z7709 u40 40) u104 104),(R u24 Z356 24),(R u24 Z356 24)⟩,Z1391,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z5254⟩,⟨Z555,(R u29 Z1564 29),Z2840,(R (R Z5699 u60 60) u124 124)⟩,⟨(R (R Z931 u81 81) u84 84),(R Z1870 u104 104),Z3434,Z6849⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z7450 u16 16) u80 80),(R Z193 u84 84),(R Z193 u84 84)⟩,(R u24 (R u20 Z1212 20) 24),Z2281,(R (R (R (R Z4902 u60 60) u63 63) u124 124) u127 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z7809 u40 40) u104 104),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1414,(R u113 Z2603 113),Z5443⟩,⟨Z580,(R (R Z1657 u80 80) u88 88),(R u113 Z2921 113),(R (R Z5773 u63 63) u127 127)⟩,⟨(R u20 Z993 20),(R u109 Z2122 109),Z3589,(R (R Z7011 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7224,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1077 93),Z2183,Z3741⟩,⟨⟨Z285,(R (R Z7482 u16 16) u80 80),Z285,Z285⟩,Z1327,(R u45 (R u39 Z2384 39) 45),(R (R Z5072 u63 63) u127 127)⟩,⟨Z500,(R u29 Z1468 29),(R u113 Z2713 113),(R (R Z5569 u60 60) u124 124)⟩,⟨(R Z617 u80 80),(R Z1815 u97 97),Z3045,(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7313,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1141,Z2223,Z3873⟩,⟨⟨Z331,Z7585,Z331,Z331⟩,Z1353,(R (R Z2483 u80 80) u104 104),(R (R Z5182 u63 63) u127 127)⟩,⟨Z531,(R u29 Z1508 29),(R (R Z2784 u102 102) u126 126),(R (R Z5635 u60 60) u124 124)⟩,⟨Z767,Z1852,(R (R (R Z3313 u124 124) u126 126) u127 127),Z6811⟩⟩,⟨⟨⟨Z172,(R (R Z7422 u16 16) u80 80),Z172,Z172⟩,(R Z1196 u88 88),Z2253,(R (R Z4812 u63 63) u127 127)⟩,⟨⟨Z380,(R (R Z7742 u40 40) u104 104),Z380,Z380⟩,Z1396,(R u113 Z2550 113),(R (R Z5295 u60 60) u124 124)⟩,⟨Z560,(R u93 Z1581 93),(R u24 Z2855 24),Z5733⟩,⟨(R u20 Z941 20),(R (R (R u38 (R Z1945 u37 37) 38) u40 40) u46 46),Z3455,(R (R Z6859 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7455 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u24 (R u20 Z1218 20) 24),(R Z2291 u124 124),Z4952⟩,⟨Z460,Z1419,(R u113 Z2613 113),Z5460⟩,⟨(R Z590 u16 16),(R Z1736 u33 33),(R u113 Z2934 113),(R (R Z5847 u60 60) u124 124)⟩,⟨(R u20 Z997 20),Z2146,Z3618,(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z7269 u40 40) u104 104),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1091 u81 81),Z2188,Z3760⟩,⟨⟨(R Z295 u102 102),Z7494,(R Z295 u102 102),(R Z295 u102 102)⟩,Z1336,(R u45 (R u39 Z2397 39) 45),Z5116⟩,⟨Z504,(R u93 Z1485 93),(R u113 Z2726 113),Z5577⟩,⟨(R (R Z696 u13 13) u46 46),Z1821,(R (R Z3050 u124 124) u127 127),(R (R Z6789 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7402 u16 16) u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1145 u88 88),Z2235,Z3877⟩,⟨⟨Z343,Z7622,Z343,Z343⟩,Z1357,(R (R Z2487 u80 80) u104 104),(R (R (R (R Z5191 u60 60) u63 63) u124 124) u127 127)⟩,⟨Z543,(R u93 Z1528 93),(R u39 Z2797 39),(R (R Z5649 u63 63) u127 127)⟩,⟨(R (R Z774 u77 77) u80 80),Z1859,Z3326,Z6817⟩⟩,⟨⟨⟨Z180,(R (R Z7438 u16 16) u80 80),Z180,Z180⟩,(R u24 (R u20 Z1202 20) 24),(R Z2266 u60 60),(R (R Z4835 u60 60) u124 124)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z7769 u40 40) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,Z1406,(R u113 Z2554 113),(R (R Z5309 u63 63) u127 127)⟩,⟨Z564,(R u93 Z1593 93),Z2871,(R (R Z5740 u60 60) u124 124)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R u39 (R Z1998 u37 37) 39) u40 40),Z3462,Z6873⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u93 Z1281 93),(R u109 Z2313 109),(R (R Z4988 u60 60) u124 124)⟩,⟨Z478,(R u20 Z1427 20),(R u113 Z2617 113),(R (R Z5491 u60 60) u124 124)⟩,⟨Z595,(R (R Z1760 u97 97) u102 102),(R u62 Z2965 62),(R (R Z5863 u60 60) u124 124)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z2156,Z3639,(R (R Z7120 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u24 Z1111 24),Z2199,Z3773⟩,⟨⟨(R Z299 u102 102),Z7500,(R Z299 u102 102),(R Z299 u102 102)⟩,Z1343,Z2435,Z5141⟩,⟨Z508,(R u93 Z1493 93),(R u62 (R u38 Z2748 38) 62),(R (R (R (R Z5585 u60 60) u63 63) u124 124) u127 127)⟩,⟨(R (R Z720 u77 77) u80 80),Z1828,(R u62 (R (R Z3183 u46 46) u61 61) 62),Z6795⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7408 u16 16) u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u24 Z1155 24),Z2239,(R (R Z4748 u60 60) u124 124)⟩,⟨⟨(R Z351 u103 103),(R (R Z7705 u40 40) u104 104),(R Z351 u103 103),(R Z351 u103 103)⟩,Z1381,(R u113 Z2508 113),(R (R Z5232 u60 60) u124 124)⟩,⟨Z547,(R u93 Z1534 93),(R Z2835 u127 127),(R (R Z5662 u63 63) u127 127)⟩,⟨Z926,(R Z1866 u104 104),Z3339,(R (R Z6840 u40 40) u104 104)⟩⟩,⟨⟨⟨Z189,(R (R Z7444 u16 16) u80 80),Z189,Z189⟩,(R u24 (R u20 Z1206 20) 24),Z2273,(R (R Z4886 u60 60) u124 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z7797 u40 40) u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1410,(R u113 Z2558 113),Z5426⟩,⟨Z573,Z1645,(R (R Z2891 u88 88) u104 104),(R (R Z5746 u63 63) u127 127)⟩,⟨(R Z988 u81 81),(R u109 Z2110 109),Z3531,(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R u38 Z262 38),(R u38 Z262 38)⟩,(R u93 Z1293 93),(R u109 Z2319 109),(R (R Z5018 u60 60) u124 124)⟩,⟨Z489,Z1445,(R Z2649 u60 60),(R (R Z5503 u60 60) u124 124)⟩,⟨Z605,Z1765,(R (R Z2993 u124 124) u126 126),Z6735⟩,⟨(R u20 Z1005 20),Z2166,Z3677,(R (R Z7191 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7197 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u29 Z1044 29),Z2176,Z3733⟩,⟨⟨Z276,(R (R Z7473 u16 16) u80 80),Z276,Z276⟩,Z1321,(R (R Z2381 u102 102) u126 126),(R (R (R (R Z5055 u60 60) u63 63) u124 124) u127 127)⟩,⟨Z497,(R (R Z1463 u84 84) u124 124),(R (R Z2679 u84 84) u124 124),Z5537⟩,⟨(R Z613 u80 80),(R (R Z1812 u97 97) u103 103),Z3019,(R (R Z6782 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7304 u16 16) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1138,Z2219,Z3856⟩,⟨⟨(R u39 Z320 39),Z7546,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1348,(R (R (R Z2461 u16 16) u40 40) u46 46),Z5174⟩,⟨Z518,(R u29 Z1505 29),Z2773,(R (R Z5605 u60 60) u124 124)⟩,⟨(R (R Z746 u13 13) u16 16),Z1846,Z3310,Z6805⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z7417 u16 16) u80 80),(R u20 Z158 20),(R u20 Z158 20)⟩,Z1192,Z2246,Z4799⟩,⟨⟨(R u24 Z359 24),Z7734,(R u24 Z359 24),(R u24 Z359 24)⟩,Z1392,(R u49 Z2525 49),(R (R Z5255 u60 60) u124 124)⟩,⟨Z556,(R u29 Z1565 29),(R u24 Z2844 24),(R (R Z5702 u60 60) u124 124)⟩,⟨(R (R Z932 u81 81) u84 84),(R u109 Z1917 109),Z3451,Z6850⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7452 u16 16) u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u24 (R u20 Z1213 20) 24),Z2283,Z4907⟩,⟨(R u65 Z452 65),(R u20 Z1415 20),(R u113 Z2604 113),(R (R Z5451 u60 60) u124 124)⟩,⟨Z581,(R (R Z1658 u80 80) u88 88),(R u113 Z2927 113),(R (R Z5780 u60 60) u124 124)⟩,⟨(R u24 (R u20 Z994 20) 24),(R u109 Z2128 109),Z3591,(R (R Z7013 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z7240 u40 40) u104 104),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u93 Z1082 93),Z2184,Z3756⟩,⟨⟨Z287,(R (R Z7485 u16 16) u80 80),Z287,Z287⟩,Z1328,(R u45 Z2386 45),(R (R Z5099 u60 60) u124 124)⟩,⟨Z501,(R u29 Z1477 29),(R u113 Z2714 113),(R (R Z5571 u63 63) u127 127)⟩,⟨Z671,(R (R Z1817 u97 97) u103 103),(R (R Z3046 u124 124) u127 127),(R (R Z6786 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7324 u40 40) u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1142 u88 88),Z2224,Z3874⟩,⟨⟨Z332,(R (R Z7606 u40 40) u104 104),Z332,Z332⟩,Z1354,(R Z2484 u80 80),(R (R Z5184 u60 60) u124 124)⟩,⟨Z539,(R u62 (R u29 Z1509 29) 62),(R (R Z2785 u102 102) u126 126),(R (R Z5642 u63 63) u127 127)⟩,⟨(R (R Z771 u77 77) u80 80),Z1853,(R (R Z3316 u124 124) u126 126),Z6812⟩⟩,⟨⟨⟨Z174,(R (R Z7435 u16 16) u80 80),Z174,Z174⟩,(R Z1197 u88 88),Z2255,Z4815⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z7745 u40 40) u104 104),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,Z1400,(R u113 Z2551 113),(R (R Z5300 u60 60) u124 124)⟩,⟨Z561,(R u93 Z1582 93),(R u24 Z2858 24),Z5734⟩,⟨Z979,(R (R (R u38 (R Z1948 u37 37) 38) u40 40) u46 46),Z3456,(R (R Z6862 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7458 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u24 (R u20 Z1219 20) 24),(R Z2292 u124 124),(R (R Z4976 u60 60) u124 124)⟩,⟨Z471,(R u20 Z1421 20),(R u113 Z2614 113),(R (R Z5461 u60 60) u124 124)⟩,⟨(R Z591 u16 16),Z1752,(R u113 Z2939 113),(R (R (R (R Z5851 u60 60) u63 63) u124 124) u127 127)⟩,⟨(R u20 Z998 20),Z2150,Z3619,(R (R Z7078 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z7280,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u24 Z1098 24),Z2189,Z3762⟩,⟨⟨(R Z296 u102 102),Z7495,(R Z296 u102 102),(R Z296 u102 102)⟩,Z1337,(R u109 Z2409 109),(R (R Z5124 u60 60) u124 124)⟩,⟨Z505,(R u93 Z1486 93),(R Z2731 u125 125),(R (R Z5578 u60 60) u124 124)⟩,⟨Z715,Z1822,(R u62 Z3169 62),(R (R Z6790 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1146,Z2236,Z3878⟩,⟨⟨(R Z348 u103 103),Z7627,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1358,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z5219 u60 60) u124 124)⟩,⟨Z544,(R u93 Z1529 93),Z2817,(R (R (R (R Z5651 u60 60) u63 63) u124 124) u127 127)⟩,⟨(R Z776 u77 77),Z1860,Z3331,(R (R Z6831 u40 40) u104 104)⟩⟩,⟨⟨⟨Z182,(R (R Z7440 u16 16) u80 80),Z182,Z182⟩,(R u24 Z1203 24),Z2269,(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z7770 u40 40) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,Z1407,(R u113 Z2555 113),(R (R (R (R Z5311 u60 60) u63 63) u124 124) u127 127)⟩,⟨Z565,Z1606,Z2877,(R (R Z5742 u63 63) u127 127)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R u39 (R Z1999 u37 37) 39) u40 40),Z3463,Z6878⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),Z247,Z247⟩,(R u93 Z1286 93),(R u109 Z2314 109),(R (R Z4999 u60 60) u124 124)⟩,⟨Z483,(R u20 Z1430 20),Z2626,(R (R Z5496 u60 60) u124 124)⟩,⟨Z599,(R (R Z1761 u97 97) u102 102),(R Z2970 u60 60),(R (R (R (R Z5867 u60 60) u63 63) u124 124) u127 127)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R Z2159 u46 46),Z3649,(R (R Z7173 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z7300 u16 16) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1120,Z2203,Z3794⟩,⟨⟨Z300,Z7516,Z300,Z300⟩,Z1344,(R (R Z2456 u40 40) u46 46),(R (R Z5145 u60 60) u124 124)⟩,⟨Z509,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u38 Z2750 38),(R (R Z5595 u60 60) u124 124)⟩,⟨(R (R Z721 u77 77) u80 80),Z1832,Z3264,Z6799⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7410 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u24 Z1158 24),Z2240,(R (R Z4765 u60 60) u124 124)⟩,⟨⟨(R Z352 u103 103),(R (R Z7706 u40 40) u104 104),(R Z352 u103 103),(R Z352 u103 103)⟩,Z1388,(R u113 Z2511 113),(R (R Z5234 u63 63) u127 127)⟩,⟨Z548,Z1553,(R (R Z2837 u103 103) u127 127),Z5666⟩,⟨Z927,(R Z1867 u104 104),Z3392,Z6841⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u24 (R u20 Z1207 20) 24),Z2275,(R (R Z4891 u60 60) u124 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z7803 u40 40) u104 104),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1411,(R u49 Z2577 49),(R (R Z5428 u60 60) u124 124)⟩,⟨Z574,(R (R Z1653 u80 80) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z5749 u63 63) u127 127)⟩,⟨(R u24 (R u20 Z990 20) 24),(R u109 Z2115 109),Z3563,(R (R Z6941 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u38 Z263 38),(R (R (R (R Z7467 u16 16) u40 40) u80 80) u104 104),(R u38 Z263 38),(R u38 Z263 38)⟩,(R u93 Z1299 93),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z5039 u60 60) u124 124)⟩,⟨Z491,Z1451,Z2660,(R (R Z5505 u63 63) u127 127)⟩,⟨Z606,(R u39 Z1770 39),(R (R Z2994 u124 124) u126 126),(R (R Z6749 u16 16) u80 80)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z2170,Z3680,(R (R Z7192 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18937 ok18937)
