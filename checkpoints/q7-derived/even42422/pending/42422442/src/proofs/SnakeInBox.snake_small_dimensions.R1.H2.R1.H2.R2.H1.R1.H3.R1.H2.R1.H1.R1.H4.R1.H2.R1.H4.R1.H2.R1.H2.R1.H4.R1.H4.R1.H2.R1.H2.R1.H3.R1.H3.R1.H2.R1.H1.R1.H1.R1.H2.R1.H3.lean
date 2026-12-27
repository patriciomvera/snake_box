import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s31597 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375385) (lf 6125057705276382412822) (lf 90119)) (node (lf 8707655931444491223180) (lf 918844286085726280) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 116561118134336) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 1130494775062216712) (lf 16040911047) (lf 16040911047))) (node (node (lf 109960357789828) (lf 3490125) (lf 107763951239216) (lf 109960357789828)) (node (lf 12148170899) (lf 1116979577059786768) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 963864884029276204) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298226494919463764140) (lf 1130538758212337712) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013723795) (lf 3408255) (lf 134156257230956) (lf 12013723795)) (node (lf 1515577) (lf 131948912164880) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 7822338320538517733428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727597867061) (lf 7674512142180183867400) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 319523) (lf 13690830883) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 918821190637289502) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 8855446067257749012544) (lf 14967038111) (lf 14967038111)) (node (lf 136905708339384) (lf 114358605185036) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 8560117995003019984918) (lf 7158066364012550996100)) (node (lf 97318524510351) (lf 954875276826345539) (lf 97318524510351) (lf 97318524510351)) (node (lf 15772262603) (lf 123158993305676) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 1130500272888872972) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887797105876965343236) (lf 3490135) (lf 7674737348549831868472) (lf 9887797105876965343236)) (node (lf 134702591025331) (lf 783720896249823248) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192721) (lf 7527082325669036064814) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 1130537660042870852) (lf 1974385) (lf 1974385))) (node (node (lf 5838725143) (lf 112155286855696) (lf 5838725143) (lf 5838725143)) (node (lf 136351858475188) (lf 109961766567966) (lf 136351858475188) (lf 136351858475188)) (node (lf 761931) (lf 9150449851752004452406) (lf 761931) (lf 761931)) (node (lf 136905641205973) (lf 8560081958509419560968) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1026919682631049378) (lf 1008900885470511148) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 8265105202209998159902) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 9150666034429723279432) (lf 1876163) (lf 1876163)) (node (lf 909375) (lf 8559964868217642598414) (lf 909375) (lf 909375)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 91270471270436) (lf 13221601413)) (node (lf 8781505959783715651726) (lf 138549404860494) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323595) (lf 138552827412566) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 16845488142) (lf 15906726059) (lf 15906726059))) (node (node (lf 43433863667727) (lf 3195235) (lf 9076843020541638803512) (lf 43433863667727)) (node (lf 9002857885867424645268) (lf 864790088797028368) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 900815588220796974) (lf 14430150867) (lf 14430150867)) (node (lf 62129722499121) (lf 1130538760359821392) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1543675913) (lf 13087522846) (lf 1543675913) (lf 1543675913)) (node (lf 2056371) (lf 7822203200455068467230) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 1080963973643878454) (lf 2056395) (lf 2056395)) (node (lf 113038991888536552793096246) (lf 9002947931467330224136) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1400875) (lf 918833290969448500) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 131952938975276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 9298239989218691383372) (lf 7047258149) (lf 7047258149)) (node (lf 8389533761) (lf 8707691943194918322190) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 96768163708966) (lf 11208302727)) (node (lf 11216124835161333678096) (lf 1135030262339436640) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8707854109071898132620) (lf 7379517379178834346028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639757) (lf 1130517866820010022) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361898505) (lf 3482023) (lf 9002947965552190685254) (lf 44531361898505)) (node (lf 135802505339063) (lf 954868679756480528) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112149942421) (lf 9150666020136072118318) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919587536) (lf 5534653800828964536328) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551816850382935736334) (lf 1116982328389730334) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548461) (lf 8264961087021922041886) (lf 1548461) (lf 1548461)) (node (lf 16980353229) (lf 8855355995265201438784) (lf 16980353229) (lf 16980353229)) (node (lf 66528440393785) (lf 6125057699778824273932) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 90671650296583557193433100) (lf 918839882200670272) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466154191170060422) (lf 123157382692916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 8855446079352376918102) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178761) (lf 6789077440436839301140) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 90170020102166) (lf 1204357)) (node (lf 1433647) (lf 109964249645128) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 136352327729216) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 1130512367248523272) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 3457359) (lf 108863462883376) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 12080021520) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523123217) (lf 8265096202707324796972) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856700463) (lf 1130531062167699512) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12147925139) (lf 3539327) (lf 12147925139) (lf 12147925139)) (node (lf 4362543159) (lf 1080980466318344208) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 963869282075787316) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434676557187077582258228) (lf 6789077433839769534472) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1466531) (lf 15033720928) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 8855355976573503766558) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 9298239982621621616704) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056427) (lf 129751768203276) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483101701) (lf 3375405) (lf 8707745990788493377558) (lf 2483101701)) (node (lf 131403519221927) (lf 1080976068271767619) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 14362001486) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 1130517865075179532) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552835723) (lf 3440987) (lf 114361557975096) (lf 112711552835723)) (node (lf 103916265447573) (lf 1080958476085461008) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553901350691461298454544) (lf 7084369475098456277038) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856946225) (lf 16845946950) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118208171532435) (lf 13086867472) (lf 118208171532435) (lf 118208171532435)) (node (lf 499755) (lf 117658348077086) (lf 499755) (lf 499755)) (node (lf 680011) (lf 7822320307239519846454) (lf 680011) (lf 680011)) (node (lf 139104664330421) (lf 101164197019656) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1368103) (lf 810743601377476654) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 9150593953745941037086) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 1008918473160114252) (lf 1892547) (lf 1892547)) (node (lf 1024097) (lf 90169483231246) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1105927) (lf 3424567) (lf 96768029491236) (lf 1105927)) (node (lf 35737416622125) (lf 1080980469741125716) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886871693) (lf 136355548954736) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 1130494775867523092) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81605370723245044590043142) (lf 3228009) (lf 114362363281476) (lf 81605370723245044590043142)) (node (lf 65424767508519) (lf 1008905279020367888) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 8265060175009817395246) (lf 14430134419) (lf 14430134419)) (node (lf 7583965233) (lf 16846323828) (lf 7583965233) (lf 7583965233))) (node (node (lf 1261038683465875464) (lf 864780749256523806) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362575917) (lf 9150368773764572102686) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 8265105215404137693238) (lf 6510321741) (lf 6510321741)) (node (lf 136905775440055) (lf 134149546344456) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15772000427) (lf 1008905283517022260) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172895966150788) (lf 105564793733166) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 1135023662652096590) (lf 7852564517) (lf 7852564517)) (node (lf 8120967233) (lf 8707745986390446866446) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 8707745999584586399782) (lf 13355835527)) (node (lf 132504104607919) (lf 1135039058432458864) (lf 132504104607919) (lf 132504104607919)) (node (lf 61028331806791) (lf 9297978762848117375020) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057823949) (lf 1130534359494672422) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44533509398541) (lf 3342711) (lf 134153707094086) (lf 44533509398541)) (node (lf 100617327796375) (lf 1135012667535654928) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 7527091336166825705524) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367650955440) (lf 7674476113383164837896) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 86441664369572064459407374) (lf 11544059948) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 7379562407478526738462) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 963875879145553984) (lf 6510338135) (lf 6510338135)) (node (lf 8121131113) (lf 7305658327697637818380) (lf 8121131113) (lf 8121131113))) (node (node (lf 130304007577771) (lf 954868685058244672) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259987013) (lf 105565330604086) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 9298239994716249522262) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 8559964871516177481748) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 6789194535126662774806) (lf 1204359)) (node (lf 61026184060967) (lf 1080973872671359048) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044949476249747652) (lf 116561655005256) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66528037642313) (lf 1130531058946473992) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624254603) (lf 3375445) (lf 127555160834096) (lf 13624254603)) (node (lf 64325255864357) (lf 13690830864) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395977) (lf 9150548925446248644652) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449731119) (lf 1130538758749208632) (lf 7449731119) (lf 7449731119))) (node (node (lf 14295408773) (lf 94568939094032) (lf 14295408773) (lf 14295408773)) (node (lf 8120639541) (lf 1117024657037197328) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568553951430) (lf 8265096207105371308084) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641320661) (lf 90169080578056) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10773348927599370608674) (lf 16644333688) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575601) (lf 1008893184392675358) (lf 12953575601) (lf 12953575601)) (node (lf 843877) (lf 963880277192065096) (lf 843877) (lf 843877)) (node (lf 14020088509751603462204) (lf 6789068429939049660430) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2483200005) (lf 3408175) (lf 127553416003606) (lf 2483200005)) (node (lf 131403384971431) (lf 1117004870861127756) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 16912449614) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992019110461640) (lf 1130534357749841932) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13758734477) (lf 3375457) (lf 9076734934150581715000) (lf 13758734477)) (node (lf 134702591025301) (lf 900815587817930768) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353737) (lf 7379562416274619760686) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211025) (lf 1130537660177088582) (lf 7584211025) (lf 7584211025))) (node (node (lf 118209782210711) (lf 131952334995472) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 138549069316126) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 9150485880549023481910) (lf 1810643) (lf 1810643)) (node (lf 9298262528114529304756) (lf 107761266884616) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100617059360903) (lf 900827139535339566) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 9298275992726942973982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 7896161338824648720460) (lf 1925283) (lf 1925283)) (node (lf 991297) (lf 91268994875406) (lf 991297) (lf 991297)))) (node (node (node (lf 4764803079) (lf 3440955) (lf 107763145932836) (lf 4764803079)) (node (lf 62126769446959) (lf 1080981565829988419) (lf 62126769446959) (lf 62126769446959)) (node (lf 130306960662733) (lf 783720898397323308) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129722466349) (lf 1130533258775068692) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 86871016292486) (lf 3457387) (lf 129755526299716) (lf 86871016292486)) (node (lf 93696104730989123407855638) (lf 918834384642424848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135158293) (lf 1116988373153202222) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192107185) (lf 1130537662458789992) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 153935386148872) (lf 918821190502998046) (lf 153935386148872) (lf 153935386148872)) (node (lf 8389107757) (lf 7896017198347805163550) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 9150666024534118629430) (lf 8389369933) (lf 8389369933)) (node (lf 1117028513516142774) (lf 6789041407241773760524) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1417261) (lf 1135006073083625524) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 123156980039726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 1117015860944044110) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 114358739402766) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3211591) (lf 130853024677926) (lf 1122313)) (node (lf 1080969475564880044) (lf 10603446288) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100949364644900102929465414) (lf 7896071249239915102252) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057627309) (lf 1130504673351368752) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10035389090457605750796) (lf 3219847) (lf 130855843250256) (lf 10035389090457605750796)) (node (lf 135802505322647) (lf 1080973869248479248) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098995421161226388) (lf 7527136372163099492404) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662547) (lf 6124958618387998687240) (lf 16443662547) (lf 16443662547))) (node (node (lf 14966579343) (lf 12080930868) (lf 14966579343) (lf 14966579343)) (node (lf 4228309039) (lf 7896071241543333707806) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 1135012667535769664) (lf 6376054863) (lf 6376054863)) (node (lf 136905775554793) (lf 96766418878476) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 130304007577765) (lf 1008913531800387648) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 117659958689846) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 9298276029010826690656) (lf 7986798663) (lf 7986798663)) (node (lf 3162383) (lf 7674674278363839266836) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335435) (lf 3260709) (lf 9076590800270807924758) (lf 1335435)) (node (lf 91277957943850287122169894) (lf 1135017070347386952) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044949476249747592) (lf 136352864600136) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282196222757368004680) (lf 1130538755527983112) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 909820592747806859) (lf 3490133) (lf 7674728341350577111096) (lf 909820592747806859)) (node (lf 93091568025198314593337364) (lf 15033171984) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418129) (lf 9150666019036560490540) (lf 62127843418129) (lf 62127843418129)) (node (lf 131957436268774) (lf 16845930564) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 2080563219) (lf 105557613084688) (lf 2080563219) (lf 2080563219)) (node (lf 136902151184567) (lf 95668115193886) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568553853078) (lf 9298167918430513791028) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 134706483601589) (lf 7231916385199915925512) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99517413499013) (lf 783720904101576748) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 7896161313535881281566) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 8265096218100487585864) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054572732) (lf 6789077437138304417806) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 135249997512726) (lf 10000343173)) (node (lf 131404458745999) (lf 117653516173379) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827885064449117683724) (lf 138552693194836) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 1130500273023090702) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603766799) (lf 3490145) (lf 134152767569976) (lf 25840603766799)) (node (lf 9002857885867424759972) (lf 1080959575597105168) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131956429430984) (lf 8265006131814288850990) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129722695761) (lf 1130531063778312272) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963870386419851410) (lf 136347495456784) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564851) (lf 9150359766565317345310) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 8265060179407863906358) (lf 1827019) (lf 1827019)) (node (lf 8121147447) (lf 9002902895471056437256) (lf 8121147447) (lf 8121147447))) (node (node (lf 1035927981531652258) (lf 1116988376039227438) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125908377215173) (lf 112161729380396) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 9150548943038434689100) (lf 1876069) (lf 1876069)) (node (lf 8389599345) (lf 9076590795872761413646) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 127554355527716) (lf 4764917767)) (node (lf 62125695672337) (lf 1080987066810892384) (lf 62125695672337) (lf 62125695672337)) (node (lf 130305886822541) (lf 7527082324569524437036) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824868412175078228012) (lf 1130500274633703462) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9346855575561) (lf 3342701) (lf 8707908145663846449220) (lf 9346855575561)) (node (lf 101717107957911) (lf 1116992771199516688) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308438262509879316) (lf 8855401021365870575662) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507057856721) (lf 1130537662861443182) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1548437) (lf 1008895937332641822) (lf 1548437) (lf 1548437)) (node (lf 16980123837) (lf 7084369466302363254814) (lf 16980123837) (lf 16980123837)) (node (lf 1843421) (lf 918839882334961728) (lf 1843421) (lf 1843421)) (node (lf 1112522164304265398) (lf 81373255860236) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 26941055082509) (lf 1008906383028650038) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023044231) (lf 100067638165556) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676901) (lf 1135043453861691470) (lf 15906676901) (lf 15906676901)) (node (lf 3449251) (lf 130851414065166) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899020805) (lf 3375433) (lf 8707691961886615994416) (lf 4899020805)) (node (lf 3691421747) (lf 918821190502694928) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644899552838074382) (lf 9298023798844391161900) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127393965) (lf 16845766704) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1543675923) (lf 3473789) (lf 130857453863016) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 1117004865827602448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003799) (lf 8855301945472603127860) (lf 65426781003799) (lf 65426781003799)) (node (lf 16309182643) (lf 7674485120582419595272) (lf 16309182643) (lf 16309182643))) (node (node (lf 15101075615) (lf 12886237248) (lf 15101075615) (lf 15101075615)) (node (lf 516143) (lf 7527172388865490616350) (lf 516143) (lf 516143)) (node (lf 6375989279) (lf 8265105220901695832128) (lf 6375989279) (lf 6375989279)) (node (lf 136905708437736) (lf 9076626823570268815372) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 130304812884133) (lf 1116998268757762112) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874249) (lf 138550679928886) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 1130480481410842632) (lf 16577798375) (lf 16577798375)) (node (lf 3408145) (lf 114359142055956) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 6493992586751244533782) (lf 77978150488493595035746308)) (node (lf 8707709976289488486540) (lf 918844280247222339) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035271) (lf 117660629778496) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 1130500272620437512) (lf 16040911015) (lf 16040911015))) (node (node (lf 109960357789828) (lf 3539277) (lf 8560172052492199690288) (lf 109960357789828)) (node (lf 16308936883) (lf 1134993975837704208) (lf 16308936883) (lf 16308936883)) (node (lf 44535523155985) (lf 1008900880974069804) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 1130511270958104632) (lf 1957999) (lf 1957999))) (node (node (lf 945853788350218387) (lf 3441023) (lf 135255768875116) (lf 945853788350218387)) (node (lf 35737953558581) (lf 136347495546896) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248573974) (lf 7896125296833490157620) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528305913909) (lf 81372987424776) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1351843) (lf 13691805772) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 7822338308443889827870) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 9150593972437638709312) (lf 1843297) (lf 1843297)) (node (lf 136905574121656) (lf 8781587004781436207116) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1089541) (lf 3227943) (lf 8781478923887937257494) (lf 1089541)) (node (lf 131403519221931) (lf 963882476215304259) (lf 131403519221931) (lf 131403519221931)) (node (lf 13758980235) (lf 131955086458956) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 1130504670935449612) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017446539126980612) (lf 3539287) (lf 108863999754296) (lf 81000834017446539126980612)) (node (lf 99517816152213) (lf 864785690750451728) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901350691461298487368) (lf 8264952088618760306734) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856946281) (lf 1130538759554515012) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838921751) (lf 112163272884240) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261814) (lf 112160789856286) (lf 136352328261814) (lf 136352328261814)) (node (lf 761883) (lf 9298023804341949300790) (lf 761883) (lf 761883)) (node (lf 136905641205941) (lf 7231952413996934955016) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1026915284114751620) (lf 1116987276527599660) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 8855401012569777553438) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 9298239987019668127816) (lf 1876131) (lf 1876131)) (node (lf 1720439936224313406) (lf 8781325797102559870990) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 11074183301) (lf 3506485) (lf 8560036937906308562980) (lf 11074183301)) (node (lf 8781505959783715618958) (lf 138546787237955) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082829) (lf 131956428636256) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 1130531059349127182) (lf 16040943819) (lf 16040943819))) (node (node (lf 81604190059559036492267526) (lf 3309923) (lf 8781713129760258621496) (lf 81604190059559036492267526)) (node (lf 1499191) (lf 918833285130780688) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 8855337970971087274030) (lf 16309199059) (lf 16309199059)) (node (lf 7584161873) (lf 16846225512) (lf 7584161873) (lf 7584161873))) (node (node (lf 3825393685) (lf 774706001822973982) (lf 3825393685) (lf 3825393685)) (node (lf 2056363) (lf 7895990176750040891422) (lf 2056363) (lf 2056363)) (node (lf 1126021967398977738) (lf 1116992771199713334) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 136905775538391) (lf 127552476479496) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3154485291) (lf 918833285130903604) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 136350985551916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 9298276018015710412876) (lf 7315693637) (lf 7315693637)) (node (lf 8389402689) (lf 8781478919489890746382) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 101166210285606) (lf 13355786375)) (node (lf 11216124835161333661712) (lf 1135030264486920288) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8707854107422429315212) (lf 7527091331768779194412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 16845684774) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44533509398543) (lf 3195253) (lf 127556637229126) (lf 44533509398543)) (node (lf 101717107859607) (lf 1008911876090232848) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319253) (lf 9298276001523035996206) (lf 134704470319253) (lf 134704470319253)) (node (lf 1085498367919587504) (lf 6124949611188743929864) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10551960965571011592206) (lf 1116979577060089886) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091053) (lf 8855256897381701435422) (lf 16980091053) (lf 16980091053)) (node (lf 1810637) (lf 9150503900445091135552) (lf 1810637) (lf 1810637)) (node (lf 8121147497) (lf 6493992581253686394892) (lf 8121147497) (lf 8121147497))) (node (node (lf 90673421238059478307651596) (lf 105558351282211) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035945575395639430) (lf 131953475846196) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 9150593984532266614870) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 7305586274501646270484) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 6789149499130388987926) (lf 1335429)) (node (lf 26941189349415) (lf 954873077803057219) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455598217) (lf 138551351017536) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 1130517864806744072) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 80396297311661228071944203) (lf 3539279) (lf 8560181059691454447664) (lf 80396297311661228071944203)) (node (lf 1482805) (lf 12214255632) (lf 1482805) (lf 1482805)) (node (lf 62128917192783) (lf 9298113870836938735660) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449960527) (lf 1130533261190987832) (lf 7449960527) (lf 7449960527))) (node (node (lf 14295408787) (lf 86865915133968) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023607) (lf 1135023662652096528) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164759) (lf 1008905279020580916) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434528969722038816768052) (lf 7305586267904576503816) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1351717) (lf 15033172035) (lf 1351717) (lf 1351717)) (node (lf 4362543153) (lf 9150503881753393463326) (lf 4362543153) (lf 4362543153)) (node (lf 15101321425) (lf 9298276011418640646208) (lf 15101321425) (lf 15101321425)) (node (lf 2072701) (lf 135249326424076) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3391789) (lf 108861718052886) (lf 4630585349)) (node (lf 105015240155279) (lf 1080976073842098252) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388921925) (lf 15033172046) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803273) (lf 16845471756) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11610988677) (lf 3473755) (lf 8560226100085774745656) (lf 11610988677)) (node (lf 134702859493557) (lf 1116987273641295888) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085556937) (lf 7379517380278345973806) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211049) (lf 1130531063107223622) (lf 7584211049) (lf 7584211049))) (node (node (lf 118209782145171) (lf 116559171977232) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 123155906297886) (lf 516147) (lf 516147)) (node (lf 679963) (lf 7896107283534492270646) (lf 679963) (lf 679963)) (node (lf 9298276040563618513108) (lf 8560117987306438590472) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10847144907794593103878) (lf 819750800632234030) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042086981) (lf 9298167906335885885470) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892515) (lf 1080976068271784012) (lf 1892515) (lf 1892515)) (node (lf 1024065) (lf 6494001589552452780046) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1006706695) (lf 3522871) (lf 101166076067876) (lf 1006706695)) (node (lf 26941189365777) (lf 1080980466318344259) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510062301381) (lf 138554572243056) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 1130511268542185492) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911371) (lf 3309929) (lf 8707800059272789360708) (lf 96217938911371)) (node (lf 65424633258023) (lf 1135006070465789968) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929188018558074372242) (lf 963865983540903982) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225344864161882050265136) (lf 16846340214) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 153933104447496) (lf 864777994370547742) (lf 153933104447496) (lf 153933104447496)) (node (lf 8389140541) (lf 9297942726354516951070) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 8855446061760190873654) (lf 8389402717) (lf 8389402717)) (node (lf 136905775308983) (lf 135249057988616) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11745452171) (lf 1080962877555081268) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 109962840309806) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 1008923970718318670) (lf 6778560549) (lf 6778560549)) (node (lf 7584096321) (lf 108861181181966) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 108862791794726) (lf 11208417415)) (node (lf 132504104607917) (lf 1135039060579942512) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535523106831) (lf 7527136367765052981292) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057823917) (lf 1130537658029604902) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44533509398537) (lf 3424633) (lf 135253218738246) (lf 44533509398537)) (node (lf 135801968418983) (lf 918844280247222288) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364932) (lf 8264961099116549947444) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1085497268139327664) (lf 76974940848136) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10671546511) (lf 13087637548) (lf 10671546511) (lf 10671546511)) (node (lf 4362592303) (lf 7527136360068471586846) (lf 4362592303) (lf 4362592303)) (node (lf 6510338127) (lf 1008911876090347584) (lf 6510338127) (lf 6510338127)) (node (lf 66528306077753) (lf 91268860657676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 130303739125925) (lf 954868679756505152) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 109963377180726) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 9298276023513268551766) (lf 7047274535) (lf 7047274535)) (node (lf 3391755) (lf 90169885884436) (lf 3391755) (lf 3391755))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 7674638250666331865110) (lf 1335431)) (node (lf 61026184060943) (lf 1080973869248479299) (lf 61026184060943) (lf 61026184060943)) (node (lf 936859236700815496) (lf 117661166649416) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 108807751488355205487820872) (lf 1130533257969762312) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476787339) (lf 3391829) (lf 129754184122416) (lf 11476787339)) (node (lf 64324987297813) (lf 638992) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535388905489) (lf 8855446056262632734764) (lf 44535388905489) (lf 44535388905489)) (node (lf 110620845065368920025317422) (lf 1130512371275055172) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295670933) (lf 98966985670672) (lf 14295670933) (lf 14295670933)) (node (lf 8120705081) (lf 1135039055815114768) (lf 8120705081) (lf 8120705081)) (node (lf 999917328870719638) (lf 8265105214304626065460) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641320629) (lf 7305658325498614562824) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10773348923200854310916) (lf 16644595832) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953526449) (lf 1080950779504345118) (lf 12953526449) (lf 12953526449)) (node (lf 942181) (lf 1080973869248528456) (lf 942181) (lf 942181)) (node (lf 139104664527037) (lf 81373390077966) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 129752439291926) (lf 4630683653)) (node (lf 131403384971407) (lf 1135019269370642508) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 123159530176596) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117020816129425608) (lf 1130537656284774412) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918828891447050372) (lf 3408225) (lf 127555697705016) (lf 918828891447050372)) (node (lf 103915996881045) (lf 95662746484752) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 7527136368864564609070) (lf 123159329734856) (lf 123159329734856)) (node (lf 7584210993) (lf 1130538759688732742) (lf 7584210993) (lf 7584210993))) (node (node (lf 118209782145159) (lf 131948912074768) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 7084324430306089467934) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 9298059833138968330294) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 8707745983091911983112) (lf 2023543) (lf 2023543))) (node (node (lf 127005875364007) (lf 95668451000366) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 95669054717996) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 8855392030659290234956) (lf 1990851) (lf 1990851)) (node (lf 925793) (lf 6789194530728616263694) (lf 925793) (lf 925793)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 8707745998485074772004) (lf 2617368583)) (node (lf 62125695688721) (lf 1117010366271782998) (lf 62125695688721) (lf 62125695688721)) (node (lf 130306155323533) (lf 8264925065921484406828) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 1130500273559961622) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95667109314694) (lf 3195245) (lf 130855037943876) (lf 95667109314694)) (node (lf 93696104703966975552176150) (lf 954863182198259728) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 1135002771931119662) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 1130538761970434152) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 253979) (lf 86866653634590) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 8264952079822667284510) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 9298239977124063477814) (lf 15101305045) (lf 15101305045)) (node (lf 1117028513516011702) (lf 7674485122781442850828) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 26941055131685) (lf 864791194952532022) (lf 26941055131685) (lf 26941055131685)) (node (lf 127008023060679) (lf 131953073193006) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 1135030259721961550) (lf 15638241445) (lf 15638241445)) (node (lf 3219847) (lf 8781587005880947834894) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1140924423) (lf 3227975) (lf 135251071254566) (lf 1140924423)) (node (lf 131954281685166) (lf 819741997224149008) (lf 131954281685166) (lf 131954281685166)) (node (lf 100948774286038799349235726) (lf 8265006130714777223212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590605) (lf 1130511270421233712) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10035389090457605750792) (lf 3375485) (lf 134154378182736) (lf 10035389090457605750792)) (node (lf 135801968320663) (lf 1135017065582231568) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 864790089736650804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 6493893499862860808200) (lf 16443662515) (lf 16443662515))) (node (node (lf 999903581552427150) (lf 13087703092) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228309023) (lf 8855301933377975222302) (lf 4228309023) (lf 4228309023)) (node (lf 778327) (lf 7896161332227578953792) (lf 778327) (lf 778327)) (node (lf 136905775554745) (lf 7674674273965792755724) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 103915728511117) (lf 1080969474624847936) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874309) (lf 123157516910646) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 9298276037806919712880) (lf 7986798631) (lf 7986798631)) (node (lf 3211535) (lf 101165002326036) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597579) (lf 3309861) (lf 7305739397988488773654) (lf 1597579)) (node (lf 91277957943850287122169870) (lf 112161125417036) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044949476249731208) (lf 138551887888456) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282196226605860044872) (lf 1130481581190922252) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1155085) (lf 3539285) (lf 107764488110136) (lf 1155085)) (node (lf 93091568025196665124454420) (lf 16107044880) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62128917192777) (lf 9298239971626505338924) (lf 62128917192777) (lf 62128917192777)) (node (lf 131957436268718) (lf 1130531062973005892) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 3691175955) (lf 109962102112272) (lf 3691175955) (lf 3691175955)) (node (lf 136902151184565) (lf 98966650126366) (lf 136902151184565) (lf 136902151184565)) (node (lf 9076798001593970114710) (lf 7379562420672666271798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028069) (lf 7305703361494888349704) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 125906229502117) (lf 810742501865848876) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 8265096195010743402526) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 8855392028460266979400) (lf 1892581) (lf 1892581)) (node (lf 1139548160517701820) (lf 7305586271203111387150) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 6494001601647080685604) (lf 11074084997)) (node (lf 7010555477762724118670) (lf 131952334995534) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947084) (lf 123159664394326) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13355938164705535279146) (lf 1130511268139532302) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 43432789811215) (lf 3514795) (lf 135252279214136) (lf 43432789811215)) (node (lf 9002857885867424759956) (lf 1116988373152940048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1080987069898653896) (lf 8855301942174068244526) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695729) (lf 1130533262801600592) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 963870385950048390) (lf 138549404860432) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564843) (lf 9297933719155262193694) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 8855355989767643299894) (lf 2056415) (lf 2056415)) (node (lf 66528440148023) (lf 114358336749576) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1035923583015338118) (lf 1135002774548742190) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111478853765) (lf 11543363628) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 9150593979034708475980) (lf 7315726437) (lf 7315726437)) (node (lf 8389599329) (lf 7305739393590442262542) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 129753378816036) (lf 4765048839)) (node (lf 62126769446929) (lf 1080987068958376032) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707854109071898132676) (lf 7896017206044386557996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091627) (lf 1130504672680280102) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 26939175854093) (lf 3285391) (lf 8781713136357328388164) (lf 26939175854093)) (node (lf 135802102669491) (lf 1135007169977434128) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726246480931749908) (lf 9150548926545760272430) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856689) (lf 1130538762373087342) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1548429) (lf 1008913529518686238) (lf 1548429) (lf 1548429)) (node (lf 12685058221) (lf 7379517371482252951582) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 7822338327135587500096) (lf 14832804045) (lf 14832804045)) (node (lf 2039929) (lf 6124994649384040972300) (lf 2039929) (lf 2039929))) (node (node (lf 59926672416805) (lf 1116992774085738550) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575462789314) (lf 105565196386356) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 8265105231896812109908) (lf 16443547845) (lf 16443547845)) (node (lf 3482023) (lf 134149948997646) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899086345) (lf 3375437) (lf 8781478938181588418608) (lf 4899086345)) (node (lf 3557187603) (lf 86866653331472) (lf 3557187603) (lf 3557187603)) (node (lf 1712209) (lf 8855337969871575646252) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167116) (lf 1130531061630828592) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10134659219) (lf 3506557) (lf 134155988795496) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1135019264605519888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65427317907527) (lf 9150449850652492824628) (lf 65427317907527) (lf 65427317907527)) (node (lf 9224480056519836713138) (lf 78074452492296) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1843393) (lf 13087801408) (lf 1843393) (lf 1843393)) (node (lf 516127) (lf 900806792127774750) (lf 516127) (lf 516127)) (node (lf 778271) (lf 8855401031261475225664) (lf 778271) (lf 778271)) (node (lf 1121531563521933496) (lf 107761535320076) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 130303739076749) (lf 1116999922857476160) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101424440460528091144) (lf 109964048269376) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638257863) (lf 1130481580922486792) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 127553281785876) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 1106053) (lf 3424537) (lf 6789140491931134230550) (lf 1106053)) (node (lf 8707709974640019669132) (lf 918844288233209928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 123158187999296) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 1130504670667014152) (lf 16577781959) (lf 16577781959))) (node (node (lf 13422895238) (lf 3359055) (lf 8707746005082144538672) (lf 13422895238)) (node (lf 12282388627) (lf 11543085072) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 1116987273641574444) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211023) (lf 1130512370469748792) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 3473791) (lf 135255903092846) (lf 1220629)) (node (lf 3825655861) (lf 138546787237904) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038389123694614) (lf 8265060178308352278580) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329169461) (lf 6124994647185017716744) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1368227) (lf 1597518) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 7896125284738862252062) (lf 12819292319) (lf 12819292319)) (node (lf 6510338129) (lf 9298167925027583557696) (lf 6510338129) (lf 6510338129)) (node (lf 2072827) (lf 9076734909961325903884) (lf 2072827) (lf 2072827)))) (node (node (node (lf 872488965) (lf 3309863) (lf 9076626829067826954262) (lf 872488965)) (node (lf 105015240155303) (lf 1008918479804039244) (lf 105015240155303) (lf 105015240155303)) (node (lf 15772246155) (lf 136353133035596) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803301) (lf 1130511268005314572) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11610988683) (lf 3359067) (lf 8781541992974418231352) (lf 11610988683)) (node (lf 134702322573461) (lf 900814488306286608) (lf 134702322573461) (lf 134702322573461)) (node (lf 101553310987325458780586000) (lf 8855247898978539700270) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584211053) (lf 1130517868967493702) (lf 7584211053) (lf 7584211053))) (node (node (lf 47832447049751) (lf 10939383824) (lf 47832447049751) (lf 47832447049751)) (node (lf 136352328261812) (lf 10603839518) (lf 136352328261812) (lf 136352328261812)) (node (lf 778323) (lf 7527172402059630149686) (lf 778323) (lf 778323)) (node (lf 136905641074869) (lf 7305739390291907379208) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1026919682161262724) (lf 1135001675037114412) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 9150548917749667250206) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 9298276015816687157320) (lf 1925351) (lf 1925351)) (node (lf 1024121) (lf 9076473702282449567758) (lf 1024121) (lf 1024121)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 8781397866791225835556) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 963886874261880899) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 136354475212896) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 1130534357884059662) (lf 16040943787) (lf 16040943787))) (node (node (lf 81605370651179753903570950) (lf 3178857) (lf 9076870042139403075640) (lf 81605370651179753903570950)) (node (lf 31339772796967) (lf 98961281417232) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916691) (lf 9298059828740921819182) (lf 14295916691) (lf 14295916691)) (node (lf 7584161841) (lf 16846258284) (lf 7584161841) (lf 7584161841))) (node (node (lf 3825393673) (lf 810737553727979550) (lf 3825393673) (lf 3825393673)) (node (lf 1126004373065187498) (lf 8264925058224903012382) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810525) (lf 8265096208204882935862) (lf 1810525) (lf 1810525)) (node (lf 136905775538359) (lf 129751499767816) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11745468587) (lf 98961281540148) (lf 11745468587) (lf 11745468587)) (node (lf 8412634141899923931268) (lf 138550008840236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 963886874261880910) (lf 7315693605) (lf 7315693605)) (node (lf 8121098337) (lf 9076626824669780443150) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 9076626837863919976486) (lf 10134610055)) (node (lf 106114751783085) (lf 1117024659922944112) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898083468) (lf 7896026213243641315372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 1130531060959739942) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175837705) (lf 3277173) (lf 129755660517446) (lf 26939175837705)) (node (lf 135802102669479) (lf 1080969471201902608) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 7084369478396991160372) (lf 134705007206597) (lf 134705007206597)) (node (lf 8892402629997261095088) (lf 6493884492663606050824) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10551960982613777399830) (lf 1134996726899245086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2072765) (lf 9150404802561591132190) (lf 2072765) (lf 2072765)) (node (lf 2072797) (lf 9298077853035035983936) (lf 2072797) (lf 2072797)) (node (lf 8121147449) (lf 6789140486433576091660) (lf 8121147449) (lf 8121147449))) (node (node (lf 90673421238057828838834188) (lf 105564055650368) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1646665) (lf 136351522422836) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 9298167937122211463254) (lf 7449944167) (lf 7449944167)) (node (lf 3227913) (lf 7674521155976508391444) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 7305658333195195957270) (lf 1597573)) (node (lf 26941189349391) (lf 963880277192015939) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595131529) (lf 112163608428616) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 9127026696) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3178833) (lf 114361021104176) (lf 9597722763)) (node (lf 29140480991253) (lf 12885426192) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412305) (lf 8265105209906579554348) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449960495) (lf 1130534360702631992) (lf 7449960495) (lf 7449960495))) (node (node (lf 117110136283283) (lf 1335312) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120639543) (lf 1117015860944044048) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068487) (lf 1080962874132250676) (lf 135804653068487) (lf 135804653068487)) (node (lf 112434676557187076642734132) (lf 7674521149379438624776) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 29140078338053) (lf 15033983072) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806208975238779568176) (lf 9298077834343338311710) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101305041) (lf 918844280381472840) (lf 15101305041) (lf 15101305041)) (node (lf 8389566573) (lf 5534689832924518449166) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 114359276273686) (lf 2483134469)) (node (lf 131404458762415) (lf 1117004868713644108) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928820162629) (lf 16107044942) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579048063176) (lf 1130531059214909452) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13758472325) (lf 3539291) (lf 8707800052675719594040) (lf 13758472325)) (node (lf 101716973625493) (lf 1135001672419213328) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579145) (lf 7822239238048180518958) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 1130533262130511942) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488007) (lf 116553870237712) (lf 100615985488007) (lf 100615985488007)) (node (lf 417835) (lf 131951999451166) (lf 417835) (lf 417835)) (node (lf 12765570287955020955674) (lf 8265042165009354391606) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9298276040563618513076) (lf 9076626821371245559816) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10847144912192639614982) (lf 864786796906020910) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734412128261) (lf 9150666011339979096094) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990891) (lf 1117004865827618892) (lf 1990891) (lf 1990891)) (node (lf 991345) (lf 7305658328797149446158) (lf 991345) (lf 991345)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 8707691955289546227748) (lf 1543577607)) (node (lf 62125695688749) (lf 1117009266760155220) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306155323589) (lf 138555109113976) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930667) (lf 1130512368053829652) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 96217938911367) (lf 3342697) (lf 9002947964452679057476) (lf 96217938911367)) (node (lf 65424633159703) (lf 864791188308672528) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 1008901980485697582) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 1130533264412213352) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 153935386165268) (lf 900806791725080606) (lf 153935386165268) (lf 153935386165268)) (node (lf 4094074925) (lf 7084360459103108497438) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 9150593966940080570422) (lf 6241820749) (lf 6241820749)) (node (lf 135805189939383) (lf 8707908112678497615880) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15772016811) (lf 1080962874132160564) (lf 15772016811) (lf 15772016811)) (node (lf 47834058006599) (lf 112161863598126) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709733) (lf 1080981565829988430) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 8560181040999756775438) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 8781541983078813581350) (lf 13355901063)) (node (lf 105564995961004) (lf 1135043456478969976) (lf 105564995961004) (lf 105564995961004)) (node (lf 61028331806735) (lf 864785691690139692) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091597) (lf 1130538757541249062) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10035244958226898321416) (lf 3449251) (lf 127557308317776) (lf 10035244958226898321416)) (node (lf 135801968418967) (lf 109956397858832) (lf 135801968418967) (lf 135801968418967)) (node (lf 990909030104334484) (lf 9150404814656219037748) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986913395) (lf 8781280757807751200776) (lf 7986913395) (lf 7986913395))) (node (node (lf 12819095703) (lf 11678277678) (lf 12819095703) (lf 12819095703)) (node (lf 4362592287) (lf 864777995108745246) (lf 4362592287) (lf 4362592287)) (node (lf 794719) (lf 1080969471202017344) (lf 794719) (lf 794719)) (node (lf 8121032761) (lf 6789194529629104635916) (lf 8121032761) (lf 8121032761))) (node (node (lf 130303739125901) (lf 963875879145463872) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874311) (lf 112162400469046) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 9150666047623862812768) (lf 7449927751) (lf 7449927751)) (node (lf 3195149) (lf 96766955749396) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 96767089967126) (lf 1597575)) (node (lf 61026049777679) (lf 1080973874818842696) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 123158724870216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282196226605860044900) (lf 1130534357481406472) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624270987) (lf 3424597) (lf 130853695766576) (lf 13624270987)) (node (lf 93089501971846011145191444) (lf 14227767312) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62128917192781) (lf 9150593961442522431532) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 1130517868833275972) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954862087049461892) (lf 100066497314832) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288719541) (lf 1135043453861691408) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951382) (lf 8855401024664405458996) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664576213) (lf 91268592222216) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10773348927598900822020) (lf 16912769148) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 869299194305118384) (lf 1116979577060179998) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942183) (lf 1117002666804363336) (lf 942183) (lf 942183)) (node (lf 1139548161054703836) (lf 6124994650483552600078) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630814725) (lf 3506479) (lf 130851950936086) (lf 4630814725)) (node (lf 105015105872015) (lf 116559171977294) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 131955623329876) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117024664621465800) (lf 1130538755796418572) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1171471) (lf 3440993) (lf 129754720993336) (lf 1171471)) (node (lf 134702322458773) (lf 954858784151683088) (lf 134702322458773) (lf 134702322458773)) (node (lf 131955422757064) (lf 864786791201767470) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856716849) (lf 13959299099) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 819742003734659206) (lf 131954482479120) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548459) (lf 7379472335485979164702) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 7822338321638029361206) (lf 2056413) (lf 2056413)) (node (lf 8121147507) (lf 9002893888271801679880) (lf 8121147507) (lf 8121147507))) (node (node (lf 127005338427527) (lf 1008901984982138926) (lf 127005338427527) (lf 127005338427527)) (node (lf 125907840344261) (lf 105564659515436) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 9298113888429124780108) (lf 1990819) (lf 1990819)) (node (lf 925761) (lf 7674638246268285353998) (lf 925761) (lf 925761)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 108862657576996) (lf 4764852231)) (node (lf 35737416605713) (lf 1135024764781297750) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960629957) (lf 8855220876281263800364) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630630956) (lf 1130512368188047382) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95668115988618) (lf 3244397) (lf 134153572876356) (lf 95668115988618)) (node (lf 93696104730989123407757334) (lf 1008906378532012048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262509879364) (lf 8265096203806836424750) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192074417) (lf 1130534364192292972) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 221195) (lf 954852741804097566) (lf 221195) (lf 221195)) (node (lf 12953559213) (lf 8855247890182446678046) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 8265042170506912530496) (lf 15101305037) (lf 15101305037)) (node (lf 9150697582724241866934) (lf 78074720927756) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 26941055131661) (lf 900819991971561526) (lf 26941055131661) (lf 26941055131661)) (node (lf 118210990497927) (lf 136351119769646) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 1117024657037197390) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 127552879132686) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4899020807) (lf 3293511) (lf 7674674293757002055728) (lf 4899020807)) (node (lf 131954281685164) (lf 864777994168942608) (lf 131954281685164) (lf 131954281685164)) (node (lf 100949364644900102929465358) (lf 8855301941074556616748) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 1130512369932877872) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10035389090457605734408) (lf 3391869) (lf 135253889826896) (lf 10035389090457605734408)) (node (lf 7010591510958326464662) (lf 112155421147152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 7896071253637961613364) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880275) (lf 6789041405042750504968) (lf 16577880275) (lf 16577880275))) (node (node (lf 1581215) (lf 12215148598) (lf 1581215) (lf 1581215)) (node (lf 516151) (lf 9150449838557864919070) (lf 516151) (lf 516151)) (node (lf 6376054815) (lf 8855392024062220468288) (lf 6376054815) (lf 6376054815)) (node (lf 136905775456441) (lf 101164465455116) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 130304812916909) (lf 1080969471201927232) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120437257) (lf 131953610063926) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 137997836312584) (lf 6912794663) (lf 6912794663)) (node (lf 3244303) (lf 107762072190996) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335443) (lf 3326245) (lf 7674674279463350894614) (lf 1335443)) (node (lf 91277957943850287122137102) (lf 112155421147203) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663051) (lf 13690847308) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860028488) (lf 1130484879725854732) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 42334217707533) (lf 3359063) (lf 8560172056890246201400) (lf 42334217707533)) (node (lf 101716973740197) (lf 16643981328) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750363153) (lf 9298276000423524368428) (lf 53331750363153) (lf 53331750363153)) (node (lf 131957436235950) (lf 1130533261996294212) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 2080563207) (lf 109964249595920) (lf 2080563207) (lf 2080563207)) (node (lf 105565532897460) (lf 100066161770526) (lf 105565532897460) (lf 105565532897460)) (node (lf 778333) (lf 864791189248278582) (lf 778333) (lf 778333)) (node (lf 139104933028053) (lf 7674638242969750470664) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 125905692565637) (lf 819749701120606252) (lf 125905692565637) (lf 125905692565637)) (node (lf 680003) (lf 8855392005370522796062) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 9150593976835685220424) (lf 1925349) (lf 1925349)) (node (lf 9335178535360133824700) (lf 7674521152677973508110) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221568645) (lf 3375413) (lf 7231871364596804927524) (lf 13221568645)) (node (lf 8781505959783715651750) (lf 131948912164931) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114897932) (lf 131955757547606) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 1130512367651176462) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863553039) (lf 3539297) (lf 8707908139066776682552) (lf 43433863553039)) (node (lf 9002839869819446395028) (lf 1135002771930857488) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 9150449847353957941294) (lf 1728595) (lf 1728595)) (node (lf 7584194641) (lf 1130534362313244752) (lf 7584194641) (lf 7584194641))) (node (node (lf 963870386419851398) (lf 138546787147792) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056383) (lf 7084333437505344225310) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 954863182198456374) (lf 1728715) (lf 1728715)) (node (lf 7986896951) (lf 8707800026287440527368) (lf 7986896951) (lf 7986896951))) (node (node (lf 1035927981061849222) (lf 819754099167117364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377247941) (lf 117659287601196) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 9298167931624653324364) (lf 7852597349) (lf 7852597349)) (node (lf 8389599297) (lf 7674674275065304383502) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 130852890460196) (lf 9597689991)) (node (lf 11216124835161333678124) (lf 1117015863829921888) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8117504253868195217548) (lf 8264952087519248678956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873101) (lf 1130511269750145062) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361898509) (lf 3309935) (lf 114362497499206) (lf 44531361898509)) (node (lf 105015777091751) (lf 918839882200645648) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509764628) (lf 9150593962542034059310) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507057660081) (lf 1130538762775740532) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120958896734348) (lf 1080953531370700830) (lf 120958896734348) (lf 120958896734348)) (node (lf 1548469) (lf 7527091324072197799966) (lf 1548469) (lf 1548469)) (node (lf 16980353237) (lf 7896125303430559924288) (lf 16980353237) (lf 16980353237)) (node (lf 8121147509) (lf 7674521151578461880332) (lf 8121147509) (lf 8121147509))) (node (node (lf 59926672416781) (lf 1135007172595253302) (lf 59926672416781) (lf 59926672416781)) (node (lf 963880284776317062) (lf 109963242962996) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 9150666041026793046100) (lf 16443547813) (lf 16443547813)) (node (lf 3514795) (lf 135249460641806) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205138888510980100) (lf 3391821) (lf 9076626843361478115376) (lf 9740205138888510980100)) (node (lf 7717953587) (lf 1008893184392282128) (lf 7717953587) (lf 7717953587)) (node (lf 44535523156041) (lf 7822338316140471222316) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368016167084) (lf 1130533260654116912) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013707411) (lf 3359103) (lf 135255500439656) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 116553870327824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 9298023803242437673012) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 8559928836122088685576) (lf 2007157) (lf 2007157))) (node (node (lf 15033958558) (lf 13423108168) (lf 15033958558) (lf 15033958558)) (node (lf 12953575607) (lf 8855337962174994251806) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 9150548936441364922432) (lf 15101321431) (lf 15101321431)) (node (lf 136905708437688) (lf 8707745985290935238668) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6936768500368374268044) (lf 1135012667535679552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614661) (lf 112163071557696) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 1130484879457419272) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 129752305074196) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 1138821) (lf 3359007) (lf 7305649325995941199894) (lf 1138821)) (node (lf 8707709976289488437388) (lf 109956397858883) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147913) (lf 131954281152576) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 1130511267736879112) (lf 16577781927) (lf 16577781927))) (node (node (lf 13422895236) (lf 3408207) (lf 9002893910262034235440) (lf 13422895236)) (node (lf 16308953267) (lf 11677319184) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434569) (lf 1135001672419491884) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584210991) (lf 16845832248) (lf 7584210991) (lf 7584210991))) (node (node (lf 5704687637) (lf 3506559) (lf 135256305746036) (lf 5704687637)) (node (lf 66524279136309) (lf 1008922871206674448) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116164807) (lf 8855355988668131672116) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187077582389300) (lf 6493929528659879837704) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1400995) (lf 14228676692) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 8265060166213724373022) (lf 12819226783) (lf 12819226783)) (node (lf 6510321745) (lf 9150666030031676768320) (lf 6510321745) (lf 6510321745)) (node (lf 2056435) (lf 127552744914956) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 107762206408726) (lf 1409359877)) (node (lf 97318524477583) (lf 1080976071694614604) (lf 97318524477583) (lf 97318524477583)) (node (lf 1053954476615417994) (lf 138552156323916) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789388489) (lf 1130512367516958732) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13758472331) (lf 3391835) (lf 9076689898154307928120) (lf 13758472331)) (node (lf 103916265447589) (lf 1008900880973791248) (lf 103916265447589) (lf 103916265447589)) (node (lf 101553901283135817486237712) (lf 9297969756748374245422) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856946257) (lf 13288128539) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985488019) (lf 5235040272) (lf 100615985488019) (lf 100615985488019)) (node (lf 499763) (lf 116558836432926) (lf 499763) (lf 499763)) (node (lf 778315) (lf 900819986267308086) (lf 778315) (lf 778315)) (node (lf 139104664461525) (lf 7674674271766769500168) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8412526040113556504708) (lf 1135001672419401772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 8855446048566051340318) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 963882476215320652) (lf 1990887) (lf 1990887)) (node (lf 1024113) (lf 6493992582353198022670) (lf 1024113) (lf 1024113)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 6789194542823244169252) (lf 13221798021)) (node (lf 1450033) (lf 1008922875703066708) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 138553498501216) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 1130537656418992142) (lf 15772246187) (lf 15772246187))) (node (node (lf 81605370723237347941498886) (lf 3211625) (lf 108864805060676) (lf 81605370723237347941498886)) (node (lf 31339772698647) (lf 954862082686615568) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 918829986730311726) (lf 16309215443) (lf 16309215443)) (node (lf 62129454063665) (lf 16846274670) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825377289) (lf 810734798842003486) (lf 3825377289) (lf 3825377289)) (node (lf 4362575925) (lf 8855220868584682405918) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 8855392018564662329398) (lf 6510321749) (lf 6510321749)) (node (lf 136905775440087) (lf 130851011411976) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11611234443) (lf 954862087988478004) (lf 11611234443) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 100067235512366) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 1080980466318344270) (lf 7852564549) (lf 7852564549)) (node (lf 8121098305) (lf 107761669537806) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 107763280150566) (lf 11208351879)) (node (lf 132503030849709) (lf 1117024657037197379) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535523139655) (lf 8264961094718503436332) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091621) (lf 1130533259983028262) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44531361882121) (lf 3252619) (lf 130855172161606) (lf 44531361882121)) (node (lf 135802102669463) (lf 1116998268757737488) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 7379517383576880857140) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919390896) (lf 6789032397843495747592) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10551960982613777399822) (lf 1134993975838007326) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 9297978755151535980574) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 954868679756595264) (lf 1826911) (lf 1826911)) (node (lf 66528440295481) (lf 90169349013516) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 97318390292621) (lf 105558351306816) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453701) (lf 138550545711156) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 9150666042126304673878) (lf 7986815079) (lf 7986815079)) (node (lf 3293449) (lf 82473304375316) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 9076545764274534137878) (lf 1138823)) (node (lf 26941189316623) (lf 963880284506996808) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035209) (lf 13422411848) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500738633) (lf 16845438984) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476770955) (lf 3244369) (lf 8781587024572645507120) (lf 11476770955)) (node (lf 31339638464533) (lf 13422362640) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434513) (lf 8855401020266358947884) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927759) (lf 1130537659237564472) (lf 7449927759) (lf 7449927759))) (node (node (lf 12147925125) (lf 1597456) (lf 12147925125) (lf 12147925125)) (node (lf 4362543157) (lf 1135030259721961488) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 1116991671688085556) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028083) (lf 82472499068936) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 55528894341157) (lf 16107724912) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575609) (lf 963857187447881758) (lf 12953575609) (lf 12953575609)) (node (lf 123709958095056) (lf 8855355999663247949896) (lf 123709958095056) (lf 123709958095056)) (node (lf 8389500989) (lf 6493920524759159963662) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 8560226081394077073430) (lf 4630618117)) (node (lf 96218744414351) (lf 1117004865827602499) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 16643981390) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621465828) (lf 1130533258238197772) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 112711552835717) (lf 3318163) (lf 8781587028970692018232) (lf 112711552835717)) (node (lf 134702591025317) (lf 864786790262095888) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353741) (lf 8264961095818015064110) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913457) (lf 1130534361642156102) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118208171532423) (lf 117653516083216) (lf 118208171532423) (lf 118208171532423)) (node (lf 11584834534455200006170) (lf 136350046027806) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827037) (lf 8855337975369133785142) (lf 1827037) (lf 1827037)) (node (lf 9150688575524852891828) (lf 7674728314962298044424) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88859811120685952352403462) (lf 900815593925050414) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 9298239963929923944478) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1135019264605536332) (lf 1925315) (lf 1925315)) (node (lf 991329) (lf 7674593210272011567118) (lf 991329) (lf 991329)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 9076626836764408348708) (lf 2617319431)) (node (lf 35737416622097) (lf 1135023665269669972) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724033677) (lf 7084333445201925619756) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930637) (lf 16845537300) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 783713206178758790) (lf 3391851) (lf 127556503011396) (lf 783713206178758790)) (node (lf 93694038668630720082395158) (lf 900819985864507408) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135158341) (lf 1080959575597367342) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107217) (lf 1130534363923857512) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 153935386165256) (lf 900827138461597726) (lf 153935386165256) (lf 153935386165256)) (node (lf 8389107765) (lf 7527082316872943042590) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 9298167919530025418806) (lf 8389369941) (lf 8389369941)) (node (lf 1117028513516142806) (lf 6493893502061884063756) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 8633859947400709554314) (lf 1116991674574110772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217785703672605851654) (lf 11677581358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 1117010363385823310) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 8781541969884674048014) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 129753513033766) (lf 13356032135)) (node (lf 131953275027628) (lf 1135043458626453624) (lf 131953275027628) (lf 131953275027628)) (node (lf 61028197523471) (lf 7822284272944942678060) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091565) (lf 828759092217905179) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10035389073414974177288) (lf 3187075) (lf 129756331606096) (lf 10035389073414974177288)) (node (lf 135802505322663) (lf 1008916274136809488) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364884) (lf 7379562419573154644020) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577896691) (lf 5534662808028219293704) (lf 16577896691) (lf 16577896691))) (node (node (lf 12819095695) (lf 13087653934) (lf 12819095695) (lf 12819095695)) (node (lf 532543) (lf 7822284265248361283614) (lf 532543) (lf 532543)) (node (lf 6510338079) (lf 1116998268757852224) (lf 6510338079) (lf 6510338079)) (node (lf 13872496543863466164280) (lf 7674638245168773726220) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 97318390243469) (lf 1008911880586788928) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 116560447045686) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 9298240000213807661152) (lf 7449927719) (lf 7449927719)) (node (lf 3244301) (lf 7305739396888977145876) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 8560081966206000955414) (lf 1204363)) (node (lf 91276186993368266130636814) (lf 1117002666804314179) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044945627757707400) (lf 131954818023496) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282160193960349040712) (lf 1130537656016338952) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624500363) (lf 3473749) (lf 135251742343216) (lf 13624500363)) (node (lf 93091568025198314593337380) (lf 14362001424) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395921) (lf 9298167914032467279916) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192058031) (lf 13153894427) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 105564055535632) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 94568603549726) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108003719927611542) (lf 9150593965840568942644) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664576181) (lf 6789194527430081380360) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88255274414894044026257412) (lf 16913031292) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 1134993975838097438) (lf 565315) (lf 565315)) (node (lf 942187) (lf 1135017065582280776) (lf 942187) (lf 942187)) (node (lf 1139548161054703804) (lf 6493929531958414721038) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 9463472261) (lf 3522863) (lf 134150485868566) (lf 9463472261)) (node (lf 131403384938639) (lf 116553870327875) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 136353669906516) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117024664621449416) (lf 1130494775464869902) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 25839664226315) (lf 3473761) (lf 130854232637496) (lf 25839664226315)) (node (lf 6936804533563976614036) (lf 1008901980485435408) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 131956429430988) (lf 7822284274044454305838) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584194665) (lf 16846028880) (lf 7584194665) (lf 7584194665))) (node (node (lf 963857191810515078) (lf 136350381572112) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056381) (lf 7895981169550786134046) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 7896125297933001785398) (lf 1827027) (lf 1827027)) (node (lf 8121147479) (lf 108860778528776) (lf 8121147479) (lf 8121147479))) (node (node (lf 819750800901554310) (lf 1080959579020197934) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713432342661) (lf 109962706092076) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 8265105227498765598796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 794689) (lf 96766553096206) (lf 794689) (lf 794689)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 114360215797796) (lf 2617434119)) (node (lf 62126769446957) (lf 1135024762163740739) (lf 62126769446957) (lf 62126769446957)) (node (lf 121509793800333) (lf 7084360466799689891884) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016382146554406048989228) (lf 16845553686) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95668115988614) (lf 3309933) (lf 135253084520516) (lf 95668115988614)) (node (lf 101717107957927) (lf 1080963973643681808) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544200348022960848916) (lf 8855392014166615818286) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507191877809) (lf 1130537662727225452) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220749) (lf 954849988058832926) (lf 1220749) (lf 1220749)) (node (lf 1581245) (lf 9297969747952281223198) (lf 1581245) (lf 1581245)) (node (lf 16980386013) (lf 9298059838636526469184) (lf 16980386013) (lf 16980386013)) (node (lf 1117028512710705334) (lf 8559928838321111941132) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 24741897609229) (lf 100066497511478) (lf 24741897609229) (lf 24741897609229)) (node (lf 127007083520135) (lf 138550143057966) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676933) (lf 1135039055815114830) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 129751902421006) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1140924421) (lf 3342663) (lf 101166881374256) (lf 1140924421)) (node (lf 1466419) (lf 900806791724777488) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 9150449846254446313516) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 1130517867491098672) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1204243) (lf 3416479) (lf 129757942218856) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1080976068271767568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 8265006135112823734324) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 7231763262812585050120) (lf 16577880243) (lf 16577880243))) (node (node (lf 1843359) (lf 13087719478) (lf 1843359) (lf 1843359)) (node (lf 4228243487) (lf 9298023791147809767454) (lf 4228243487) (lf 4228243487)) (node (lf 778319) (lf 9298113881832055013440) (lf 778319) (lf 778319)) (node (lf 136905641238713) (lf 8707691942095406694412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 130304007577741) (lf 1080971125838446656) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259970569) (lf 136351656640566) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 2056219) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 8707745989688981749780) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597587) (lf 3162407) (lf 101165136543766) (lf 1597587)) (node (lf 97318524510375) (lf 112163272900684) (lf 97318524510375) (lf 97318524510375)) (node (lf 5302231115) (lf 116561923440716) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 1130494775330652172) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887652990688889487364) (lf 3424599) (lf 8707746009480191049784) (lf 9887652990688889487364)) (node (lf 101716973740181) (lf 16912449552) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843385361) (lf 7084360467899201519662) (lf 62127843385361) (lf 62127843385361)) (node (lf 131407344877742) (lf 1130534361507938372) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3691241495) (lf 112161125400592) (lf 3691241495) (lf 3691241495)) (node (lf 1116998273120780468) (lf 105563719991326) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 761939) (lf 7896071254737473241142) (lf 761939) (lf 761939)) (node (lf 139104933028021) (lf 96766150443016) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 810742502000967812) (lf 900827139401121836) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 9298113863140357341214) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 9298167929425630068808) (lf 1990885) (lf 1990885)) (node (lf 974959) (lf 82472901722126) (lf 974959) (lf 974959)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 7305658340891777351716) (lf 11074117765)) (node (lf 8781442908838841073806) (lf 136347495546947) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082885) (lf 136353804124246) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 1130517865209397262) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603750411) (lf 3162467) (lf 8781695115361749106744) (lf 25840603750411)) (node (lf 9002857884217955877012) (lf 819754091852234768) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 9298023799943902789678) (lf 5839167571) (lf 5839167571)) (node (lf 7584194609) (lf 1130537660848177232) (lf 7584194609) (lf 7584194609))) (node (node (lf 7896026205551422750854) (lf 10940039198) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466539) (lf 7379481342685233922078) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 1008906378532208694) (lf 2056403) (lf 2056403)) (node (lf 7986667575) (lf 8781587002582412951560) (lf 7986667575) (lf 7986667575))) (node (node (lf 8486322024707295297670) (lf 864790095440904244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377182341) (lf 123156845821996) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258181) (lf 9150666036628746534988) (lf 7047258181) (lf 7047258181)) (node (lf 8389533793) (lf 101164599672846) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 6789194543922755797030) (lf 10134560903)) (node (lf 11216124826914795126800) (lf 1117015865977405536) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8707800064226900869260) (lf 9297969755648862617644) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873069) (lf 1130512369261789222) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175854089) (lf 3457393) (lf 8707800060372300988486) (lf 26939175854089)) (node (lf 105015777091735) (lf 105558351282192) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470319301) (lf 9298167915131978907694) (lf 134704470319301) (lf 134704470319301)) (node (lf 132506789224625) (lf 5239505895649074839560) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302559) (lf 1080950779504255006) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 819741998834958366) (lf 16980091061) (lf 16980091061)) (node (lf 1810645) (lf 8265060184905422045248) (lf 1810645) (lf 1810645)) (node (lf 66528440393833) (lf 82472767504396) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 59926403915789) (lf 900825483422752832) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035937878814244998) (lf 116560312827956) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 9298239993616737894484) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 6493929535256949604372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9195012228) (lf 3457357) (lf 7305793455477668479024) (lf 9195012228)) (node (lf 12282405043) (lf 1080950779503951888) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 9150503889449974857772) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855504637150434525356) (lf 1130534360165761072) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161191059) (lf 3383707) (lf 130857722298476) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 123151745400848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12617996332616565440534) (lf 8265042163909842763828) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727597867093) (lf 8781289765007005958152) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 303139) (lf 13423370312) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 9298059819944828796958) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 9298122889031309770816) (lf 15101321375) (lf 15101321375)) (node (lf 1121531563521933496) (lf 108861046964236) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8707709976289488486564) (lf 1135014321366990912) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147973) (lf 12885540928) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 1130485978969063432) (lf 16577847527) (lf 16577847527)) (node (lf 3522833) (lf 135249863294996) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p31597 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb9c09c525f85620c9292ec2a9053e0d128f7c18123dd496e31c8656a4b305ac068525787320b343f39241246f48dc43a525582d647c2929c4590789115e22b84470a85492e2e8924aa4a3141c2a151c382e203420f4c22103d2024c0e742ef8de60d12175c2eb05de0d1216cc2d905be0d1246ec85711d1230647888c10b311e4e33d867f0f26470a349c8750d2622bc46e524f811a034a926c181009e47be2f991eea4970ffc31641bd85ca06f2924c39700560ec2923c4f7058604ea922c6ef0ea1219e0e683448fc71f8c4335243830217cc16681aca48306042fa81ac8fd717f4272408b8fd6022a91fc8f71166162291ec185037948ee10781aaa47321d491b81aa83e707cc0f38344a46f22bc41252358a72116a919c5ff0eb248c62d6869ea45f18641e7922da39223128e9c211035514661d0840123a5145e28b85370a31459e0379166a457130428a52298dde176c2db4813873e204a90dc2cd24351f9e2f884fd07a10bf645787e685f70bec19c82fca44f173c3bb8632a437060490d52258412035a911c181059206b48ed861aa443030c411c8230feb239c3fa521f8012001409a521d800a04da90dc5eb00ae06b23aac6ef0ee61d521edc3a107b50b0603483de857b0b0419982bca28f01bc8a3521986960d1c1a48c5ea42f1edc90ac7ab188d04f601b807f001e02ca09cc13d002204e2909c183007e067a908c0bb017a2c62907c8f9105b2384416520d8bd21862905c1c3043513862708542a4131bbc2ed872ca40f0e0c17a4fdb9fb63efa902c0fb026d3f6e7ea876b1fb542b685590af0d4642b2901c8571199480607d8114a3ff044c15d51fd811a033a3abc08d01651d4e3a985a70ead10f61bf843ca3f70e7c2a98555079147e64848855865e218c42a490385a2240c424c8ed109147de3a8874f05e6144a8fac2e70a2547ce26186fa91c723c447151f1811a03420e3c187038e00828ecc05123b147be16481aca3db17d41e7c399079d441e883876b217547ae1cc805b07a1239640c88db91b623928f4c27f0689479e3b090b2a3cb061430185b6a3c71a6c3f051cf87de473a8dfc05d237d1f8e47887e2a3c3232441dc8e71075477e30b91dd8356476e34d88c4a3af23bc41c51cfa39e475c03e488da39222328ecc399079e01f443791d791de1f828cbc011232d47560e2823a912b23b444a51d3807a0f1a8e8c5b70f0e1bd42a151cf8732060440f886f035a1cec1e851cd82fe00b42e08196a39717dc31748eb865e216447f884c8fb31f6447543af872e0eba8e4c8ef10dd064e0bf8192a38f017c04051c18f0e47028e2c3970b7e0fcc1d751c383d20d128e0c6f10a8546fe0e28093019d46f63948798a377125c07851b98ab60ecc22e51b782a60dcc08f8164a36b054c1bb80c102cd46ce31584ad0dd546c639387150b6d10f60e28265048110e621c8521087946be2ba81530242058c8d6c5012286202a8d5c7a70f4a37b28d4d1a91b021e9c6c251a98f6a1eac6f7479b8ac21e6a8d3c7850f321e6c37785d50b6d021e0c1803b0bba0abc0d24085810e001404247d3808a0f0a3e8c0030fa61f42321c643084d0f8e03683e2a34b22d4402c8ed10090f8e1d0850f0c0a0f8a8d1c5d1078146862e98630a33f1abc2f2861aa33b17040c944e5830a0b8c0de44df89be13942a1519b830a17f40dd51998e82164c30c5197802e03428cac55902f9464e1438344a3231c943bf518f84fe0bda8c6c0450229462e47788c4a31303ec09d51878982150a8c2c5090a85460e40a88c6a303177c02383c490d722bc435517f82d604d400b80ce902b23c440a517d880645ee2fd9172a2d703f41a2481d82d645aa3ebc7d71039087e112821f068945e604a80d0a2ef150c19b815c87bb0e841ee5175a2aa105a8b9c3a107bd45c630086090479459e1d0916699371ecc3d48c9aa2bf0dfc1ca4807a2be201a8b7c47322db1f6c406516b81a2446600b81349113446444451698c7a1a628b3c60907bd459630381bca2c7040409a516181f604d28afc8ff11614576088810b0041456e0e28240a2b3156c27651578c0a45561d083e2a2a70e8430483e2837f061430481bea2a31554255845c8fdf239c3f7488591fe221246ac8e711a9453e2aa845ca29b155c1af914b8f0a1e6a8a4c8f110cd451e30481bc913b23fc44e47db8fb622228a2c8b3105723dc41548a1917622828a1c7d9113d206e43588af103545061aa912ca27f186489ec86711e2231a89dc1c5047918de2cd87508c6b18d42cd8636a273169c2d68698a26f166c2ce8698a26b17fc3a848df8fb6237a899c2ff22630cfc122512f830e06241a2512d838a080a45fc8bf15e2095463d512b866a0912894c78506c619e43ce5127800e0342892c06501a1448e1b488608ffb1f6c3fd80f08fbb1f743fe51218532216c41fc8f7107d447e1d183a50a85447625f8500a23709fc552c1c506b60d1245fc25704b62a92430c27905a1204e2ed83c68d3b204c34dc8ef103d035e34d85a50d39035606a800f01ad1f7e3ef8860906f1f7c41b47cf8f9e22fc2cc511991c2241288bc21b120a20ce4708832905f23fc4175115898213ba47ac8f711e9444e42c911191fe201a887c907101f22ec40748fd91fe23f2886c35b03fd442e210845aa21344246df847f1ba9442624584951b59) (ReplayFast.packedGroup 6 0x2847b3803724ce4afc007900925de055c7f592e900661b6c1d785c320b54ba67f592e900660e4c1d782750b864bb2050c0dd01414bce042840d20a14bc604280c525d7101c82a461d8afe163a062cfa9018a0214975905681430224017842f0141081e029820702321872975c3e525d6415230ec39700a6060430e42078112081c80352eba0824b0c8e488c525d6416293ed1390eb144fe2ab8794818b0314820505d8c0245523f8c05724c503de23691550c024172001c3970112401c017800310c90316042840100c60f9482b926720b241447b385eb227d000e3f88003018a03dc93e52cda4761b1c966504588da45543009044a5df10a421680b325db07dc82d461d811200bc30e52e9a5d2412a946c5bd0ed61862803c02f2519171e2e383b0a003401c2359000a5d71b0c2c852e982863faa973c33105fd4b9601e92e38ba20f128f3c20f23cd495e2fc87750c65400e01e92b4a0034004029900724ae400a970c06101054b7e29b858ea5bb17e43b89272a5a70a14081461da5a64a3230dc88f10d1164630e85910c354b6e2748812a5b3018c1ee48ff8ece23fa96bc423013144ce1c19132a5ab1b343184f6381c603747b152d380062192103c20701894b467b0842f20794b3e89e92c4a59b476c96252cba58a16fc01988c722920ec2964c5e9079d48ee029923aa58f17ac0d552c58b7e185a254c5e90d8e0f3c44684a8a57b47b491bd23724814a3621791c4a4f71e0c3778780a4af17d410791dfa3be47b2914c5bd0ed61872911c5d7078947de89c874ea27f10bc01785bf227e47128f3c0c7104606aa8efc877104e06aa8eec6030375473e1618138a37b18241f0519d8bf60f823c9c5d50f2546662f991cea2ff181c8fb51238bfe227a47fc5eb244523de2f591de91e317ac8ee48ef8bd64a32476c5ed2331239e032917e903b019440e48e18f12150a468c39f2579233e02e807e91871aa493d48bb873e48a245cc05b24ad1f9e1cc87e6915f1d7c8f348ad82fe4672455c785237905860a9816082cf054c0b3419182fe06420cbc17f032d06560bf819490c70c0c891416982a605a20b2c15302c9058e0a98162835f06040d743d187320f420d5c1810355212e431884a9023218c40847ff90c61ffa44cc8bb1171220645d889890af22ec44047e990ae1fa23eac8af0fa921d645788748c77238431d487f91c221fa3fdc8e10ff521064768840915323dc454485191ee21423e6c8f70f99022e47b808a90fb23dc43e485391fe214a422c8ff1089223e473888e8fdb23c43f6400391de000a31dc8d10c7522a6467863a8b33230c2cc452d915a14b2453c8a90a592296455852c90a722942964851914e14b2197c853065d213e428832e8f9b213c19740038f9a000a3eac7d500054b0e2fa805b08d60f3a960c60107b549c602a9270a57f017c933524180b64902160c3a1058147ce3c391f2a3db016c8f646438746190a3cdc7850f3546d62bc91b48fa70e7c3e951a3873e468a272c06b09c946862fe91a08df71e1c37d41cf830e073a0ddc185037506e60c281b8884f0e8c21341a78306069a0d2c183034906860c181a08347060c0d141b7830a06da1e1c39f07850f261cf83c88c931e2432447998f0a1e623cbc7850f2d1e563c2879487c30e841f0428983120a22265c3a50995067e0c1819e8f3b1e143ce43c5873e0f121e0c39f078145960359164a507181494147eb80d61faa0f4c18703d106fe03781bea3030e7c8c051298ac244a295ec44f07894aee19f833b05ed4a6e2608510840f1fc443241ad8bd6060494d81ac8403080419a8206a573018c03f52b78c0a45ca95ac06301014ace3009172a56318f433d52af82be05f2956c07f007a1042955c2f102da04d28c5c0392551207e2f4881f23164832929c5d724a54aa602f807ea2370e0c88d52a780c201fa923c16b019d209e42b882690df0e1c0be481f83020e6440f886f035a491c1e852a585ae0d128eec181233e08448ee52a380ba0202950c05d00fe001c06951df8302084435791dea53f476c30b529d80be04ec004807e913f1bbc3ac45018a5a227c280529ba3b618628b2c18505e64592893d12700fd48b69168616837b06140de52998d561852449c8f711254a5e0fb827489cf03fc2a144e189ce1382466c5e711994a560c0821503550ec61cb83b0a52706040d65263830217ac93141e98c8207a291cc35f068946660c09271042a48e2474c0d900f9233646688e92331451e0c29146a3a706048e9489f913e23b4454514785c6451a91dc5eb24754a460349154a51f16fc2f286af0c2d4a36362861aa47f48fc44941bd8c0e06f2945c63f0a854a260f68344a50f01bc8a95285a27a4832901d2030fd149462dd86bb0c2d14362869250a5070e84036850f07c14a062ad84eea4ff0f9404248d391e2234a93ec15f026d1fc647787f0a4f707742e1843324b549e68eb825e84c30604130527782d604da426c8ff109a0cba93ac39304e9492e2fd924aa477060491d52738dde1d3a938c5ed08de0f3a46ec78d1b490f7e1d085fb080e0f7a3a0c185228d13d63a088dd104d13c6278853109e949be01c8080a4db1d2c28b43c7873e0f1a935c53d0a721442934c03900fd499e01b807e84c306ac13091d7a3ae207a932c3350475498e16381aca4a70e7c0209252a4c3)) (q (ReplayFast.packedGroup 6 0xd942b2939522961c3c9d453b7909221729dac187030a08ea9d9c129025e0082885c4ad0cda158426083b3274213ac88591b0a763130427653af839609029d6c39f0746116a9d5c54926e54ea6333865b0b6d4e9e2d3859b0e5d4e9620d84130bf645529d1c15d25b6117a9d0c62107a610429cfc5db25b60f1c9cec0ad02b94e6e29e85390a294e662af871d27294e5e31f8426a72b0d943cc5393897e136299dc55126764de29bbc56526ed4e461a48249272110ae034851a848714a421584d6847f090c19d823ea723070c0f152bba57608f29c7c5d3034d4e36348821aa71721fc40653898aae452a88bc691222e1e8a0dcc60703714e1e2648102a70b0d648a553838a6214529c0c067036d4dfe2ec81a2906f086c41b8474a65f070c997537d8dea132a887c6f7266505a63d1910f02d12206440821aa6f71f3442382ce9103203c41a48438bba17643ce452b84f20c1414c883d10862134440852b09b14de632985510f214dde1b2914aa6eb1f7c4415371905620fc9b841d3865a074c14b5373883e10ea9b8c1e3065a0a629b7c71f0f31149629284d8a6db06c4903536b8cd6197c2db535d86c64d729b4c53908c14d9e21584d4a6cb175c1e3536386c64d862ab8798a6bf2124405535d8aae4d2a9adc5db07894d6630181b8a6af080c9aac1fd26a717640d253518982144a9a7c41f08e94d360338020a69719bc8a5534980da45829a3d16d08e949f62ff927c85371cfc13c829a920b18141ed44f9818215e43488475110e222c3ed8851102224140b484f90f4522264448470a68b0cfc0ff5343898213aa8fcc33b03fd149e293843a911322243d1429ba3f21e8a0ebc1d705354d0689b88fb8bee18c241bc83711152286450890690af215c47d533f8bba068299ec4270a854cee47c887f08754ce627784eb23770114911500d8086067a789c06d07b93c2e04e80b90496059c8dd8f058ff62032026c04d1e16016c02c8f049e17013478980571e150136026804f00a2403299bc5d325d14cd62fa81aaa4731cbc395827f2471136e429889109b54cce07e8288a66301a495945c789a6171a800c06720014cbe426882903c54cb601f81a2a627177c989532b85fa01f2984c04326114ca63798288a64f06ec88d923ca64b01041e153238d8a4b12990c5df008e0f2298fc0910c854c76144859f03494c6e0e78344a63319140e740ff81fe132a474c5ad0b3a1cba025c025009623a298bc0fb055a045215ac043056a4b4298ac2af03494c4e02383c6a6230854963530f87fa2342916c5e50d5a11a4916525980ca4962986c5d10812234296dc04525b5234602088d0a61710ec43f88a4a5df174497751d38bde474a984c5d3260f0ab40d2530185224c02982c06d22f54c0e2e583aea5e717ec97953018b9206528ecc5ed004a039c23491d8a5ff108432452fd8bf618c297dc27f05f1491e0329246a5f305ac03291f0a5ef01a48bd51e380fa478c0d552f58dbe09d2979c40305814bc603591f6a5df0ffc1e252eb8c1206ea974c03b034548b691683ce914f225445352d18bba069282cd059118d4b3e0308464a59b09fc1c182f8a3c347842c852c38a5e145295fc35b22594ab62e981a2a50b231c30b44a988d612a293ac03b2551498e01b88cea45f00ec04051f78bfa174c8f3d23d0376069488d81a2a3bf177c0d251dd8676080a8e7c6df0c6147162ef81a2a2a707bc0d143df80c60f7a82cc8150329415e02e8464a08b005c08a5043880a0202820c5eb2599119601d807e88bf117c2998464a07f17d402d821108d2477a81ec6710dc940ee2df9285200d400611b91dc9fd74b3c8034f63870a0be27b0c5e9118e23148a491c9238a120c1e740c98e1e16da001cfa90006018482b926725e2032482b846b1525032606492eb010907b60f6888f8c820312439c37d072921c642888b28feb1d8c309461b839a16da253c5d50f05129608180208193000c030808501924ab2203c7250e460f22103c4e9079103e62f485bf245d03de2d2867a8193000c0309152818b023c0e7400380063ea205bc5ff23ed000e820808507ca031482b92c310ee209c43987f50bea015423583cb000603dc071820f019206bc05b811f200103de0019048816f02dc06440c5800602141f29057018a40ec81f80e3080e018c20090452086499c81e86c725a23d84253861b200d031682b808500064154029840700c6499c7b18f6720b2412407b80890bd6479a05bc15f239e06ba001c0031f5102868ca815c800741040428003081a101c06283e520ae415482883990bea4b0c43888770fda209c0508f67006e499c95f800f20124bbc10380b702ae3faa05bd14900a6060407c80330fa20ebc05b85c3035e416c16386db03ee49d48254207a58621cc235888f094a1f142534003818a000c820808520b20f9482b846b0eb6498c1c9820706454af60fb86e0a4c70f9495e92c310ee209c02a92e924c6412a974c76d20094af6235805f2552002409d820785864af2001d04120ae02140019059040e03de82a806301ed081e974900920aa018c9338f6701ba081a001d2bf00064bc606e8f66a5db10b48e24003a0824ba402f8053030241647b3905501ee000a974d05508024142062c0c51f5112968f6888d094903168208085018a0f9482b92f1258621c48a487ed25e6) (ReplayFast.packedGroup 6 0x544e0d9823caa23090411d86032a1f018491e550d9ee23c7c06c8fb6aa1721144004aa5870e2a92a2ac66b28a9542605581fcaa0f047c16854798abe51e2a82c57b236d540e0dc81bf036e01ac28b550180f63052169c1230e7e0b4aa7fc0bb0af250f2a7ec039056d53ee1848bf2a9f3239438554f786263112440c687110153d61af94e0a9e719bc9a654c98f621ed46f641e1a9920782a78c7b11be153be38f9394a9db026c04e815d0ac636f2a75c671040153a6247947d01761ff2293c4990a9a149aa73c66f26ed539619d8204a9c74444a3e54e18cda1e6aa6fc7a5188953761b6947ca9b7459c28b54af831252ba9b4c52f26d1536619c82b6a9af11ec07954d58f1207241a254d386b6066c39182b8a92315eca48421d90660872a68c0b12951533e36781fe8ffb1ff44065113a2260e32a66c37702cd532e1408aa4a96f0334a5b485790ae51da9cec10f273953260c582b6a8df02e41bb946ea98f12b433886e0a07b12b481e51fda3fa00143ab54c580d606eaa61c109021e0082a60c52f02b952fe2bc91b6a227444c0b051ff86ba47faa3bc5510ca651daa5ec4d32595178633b85e0a9770ed4a4054b9867e0cd430d54b781960082a5acd4902422d82a59c2830df5296e15c82bb0086068a52cca5914b616daa58d481294a0f22a57c281004152b61ad8aa5225e0a0c2db54aba36a0ddc440544180c25102a54c56302b9529ea0782bea94b5204002803d22aa1062a51c255177d528611e94990481527e2108423039d52760e58244a937010420d461ba25e186c1a24c53849e095462952ad807e4ab2a4cc0672479525e31586e8a92b0a0c1a25493873e0e8420854918172059aa47c12502c15176a2e82bea91b0d1489781c90b6d51ee1ad947aa9174aa417f5211a42230aaa44c419082200f49545487a2260e32a42c0410791520e1278bd08deb1bd42db5481883610440319154a8ff0ecc22d547d817615e40b3547b83fe0a7614e8344a8f3044c0ae5477813a4dce2419372a8eb130c27554578ca6515aa39c09d01e151c60e492fea8df15d40b3546d86c202c4101546b90b20e32a34c1c90c9150e64089438a2a700fc8a95467824a15d40b254658a7a116aa31c35b022602c40ae546182265182886c1c5221917861da85e0a8c30ecc278545f8b6e51640d982f6a8bb0cfc102545b840208140e28272a8b31d143a485b6a8af02740f14f6384fe3d8a3ffc7ff111551561ad82670336514e0e281fea89f1a5434b85b6a747158c9d14f0b86ee3c2a7b0c3e71ec151162b0944ea5c3103c970542f87da50ba254c0e309514fee2f593fa8487148412141d3869a074a916c3ed245940ee1f6903a9fd70fcc7f5504187e6410207cc3e901f14fa639293e8a73f176c9cf54318abe5112a02c5bd28614f1e0289404a75711fc9d553118aea4f1a93bc06524ed0556027931081170554045534d86be4d32981c03526054cd602d9334a78717749e145c78066171a9bcc35126f151462e981a48fcf01643f35107a20e1d7c3b390b8a86b0a94a1a42078bb6081a8e2c04723894e261ac9388a72b15949ca52e5881a4b928dec06f2379513e3c2843f0a855136088815ca7d309fc08993e8a8971d143a493c0a8931554257858ea88f0d2412a838ca73f0f042b1939e8a0f181428383e0a88b044ca21c72509dd510602e823ea87f38ac2a151ada35a0592a1ec1671e0a03caa1dc57502420592a1cc41f0a9a14b29a6c71f0f2d4d1611e8241011a4d323fcc35b268a0ae2293c0f10fee1fe4888887d0a4e059a22ac6790f3511162c1817c86571a0c37342c5858a085a16ac44508aa150a169c2d506560b4aa1bc57922de058aa1ac0fd26514b1e02792c6840f0114103518980be46225b2c12102462d92a19c63d27c550c62f3875f0c3150be02d922ca85b00148b9542b8766106aa14c6ab25894a7e94f81aaa84f113433d54258b9a17ec9e748ed80b623b2a11c0350b96064aa10c06723e1507e02788f6a83b10a4a0dc5bf075d4f661fe93d8a8330ff4a0bc44d2301505618b8138a81f00fca075413808e502aa08c7af1ba9503e2ec81fb0345503636d85cd0cfd502e0f8937ea62b177498a54098796105a8e7c5d3239d501e34e8192a80b0fac1e7540387162ffaa00c04f00f9451e8a3806f0c1206f428a9154a7ff4c540d282ad09dd4ff62bd8166a7f716ec30b53f9a42e30129fbc7b118894fd69f98ae30f622c329f9c7b727e31ebc57352eb80de4baa9f7c7ab19a54fb654f87ab151912a61f684a8a3b30fbc8ec5279842249e48e952d58b9a17dc96a53eb8b9a18c247dc6d311f52d0e5a180bd171d4f5e2eb803d08164f5a572cdbb0f62357a554c83b0716098a550c70f0f31095e12b8aa1154609345724aa184920944554425795422ae412b8aae99871acc66153e9862e0aea9f3c97f0b6d4f962fb8698a7c7180434c53e18b5a1a029efc6030d314f7602883d0a7b70e7c1d08416a7b3175c9ebc44d07894f5603f8414a7a71c743cc53d18b4a1a029e7c6d90c61235e36984b48147022406d80a290d7235c43583aea79b013c8e953cb8426036c12f53c9842217bc027825f23ae06aa9e3c12102c522ae2ae835f11554f16089831ca7870abc0d053c18cba19a42db53bf874a0e8428953bd8bae175427553bb8b021d2c0988514a773))) (q (q (ReplayFast.packedGroup 6 0x4dba7b7c55b230d314e0499318911f314c90741e9a6b205f488b81b706be1e140f4938b04fe0e1444783449e9f54b47a780d901c23dba447c56506be4ddc9ca888f2a3d4e2e0f49359222e53bc1915359a22e0d7c3c281e9036e0e3c2b29377272a0ac4150956f02b936f610d8dbca473158c1ae939ca41f53c46c25117a22e05d49fc51ffa4d2499c0ae511783d205f418d94b2a0f713242a1505f901620140a64a25a23e158c5124f578e4a47fa771c72511f3157c47c4cb9905e4cb415b4b45968a54146574ba7a7164dca417c2b70bba0aea0f4cba7272a1c7c65c94c906ba2e9ca708cb906de07a49ca871f26ee192c0db86891dc6557cab081c3288e216442d882f10564e349c8809d1b513b8e38f94f699734e5438f81e91b0654fc0f481b70d1232e463981c306ba53846af8c931ad537b61638ee2974f07a45d392171b09324e1bc80bd0d2215dc241841f106d314e3d5951883c30d7404d815703c12e9e0f48b878f5630124adc32f29211a26629956b19710c9e0e186888437120ca3941e984364e5438f817503d22e9c0db8bd103d2554410d93950e3e0d7419381c32aba02e41bc837d292220344198ded26b20e44a93432799261eb464a41e986ba05d45e8821b272a1c5c38f937711561e140db94e1177e256c59583950db62efc1bc85d50c9602e41939239111e07a46108c45013a3d5c3b68f50864f070c12594911012202c4158849184202740f18327188a2fcc39c811f061a0b424adc24b26ee0df488b895912b62ea45c38b610e724ea404e830d2aae47f41c8907d1f6644d483d907d042a181c82f511786fa0e4405c824b2a522fca440c0b9110123e608991148437086ca91488191025242197c80f065d086e10d88f8905b1a0c374421b86ba086caa9882d02a606dc6c0827717a2070c1bc9491188e20241a887cc9b030ae42ec8a5a905b20b447c4b9b8aee445a47cc175165520b65e883792aa6086c0db8d812922202440687fb105602e40e1815306ba06dc623835128ae1f34610827705720aec8e2815708be11ec256950101e505264058805029120a648387a28437086c3258bd102ea554c12581c310522eac1a8882d11e620bc9c68b90905b1bf43c8854f0f4a2e6c3928ba890530d7437e8bd10436192caa98829013651e41bc9491188e20241a888f50f22153c61948298172070c1258379188e0d440f18829105a444447c81670a3a1e42772c3a909aa14a421a47dda93e0d1210dc35d1dca026c5e8817506f255b4aa981c3013a086c5d58b8724222e442bb938d222e20d439987a50fba2ea490793a38c561e0210dcee52aa602745e881c32ada026ca59835d06f202e4a48880d0ff620cc10d86831842483c31584ad0dc1483ea8094d727453b96a598ee5048e2f440ba81b706f22efc0e18b2b0172524440687fb106603b4078821b2a0211ec341862b0dc13b965e8835d072a0ce4a5986fd036e1c8cab68bbf241e46cc1ae80852a023b940ab80ad2ab1483e0e18c21241e311aab7c88f068955b60db8d80aad7093c1258c728a4f02e4293556983520bdaab3c065026955962c08172aac718ac3c155618f623252aafc7b119b94e361bc80bd271937b66f683790d0e086a322c6450689052e038814aaabb09bc1ca520f86a24de49079456aab716040988172aab3068c15b46898d1252aaaabc3911ed955563038750aaa706dc5df555184a6092c64942c5901220343e688330589553e29f853509d9537e0738ef4a967537c6234d8197a2092c5df41b7836e4e540db8d810e3e553ca644d81a966553c6c081b70e3e1eb46c1554fa9ce06daaa6c6070ef5552e21d95498a521362aa3c4bf235b15d48d6554586e650f2aa1c8d51191550602e8061047554fe3d68d80a9ef53dc602553d81b23c5aa41d483180954ee3379539a3f20e52a98cc450f5a310aa59c1b729664a261c7878506b615949ca937705620a84944815caa3f0ac40ae54b386b652cca8ec37f04ca0e52a84c35b03325422a8ac5a90b5e1a62a7ec35b03325452152c35b08aa1e1415254b3836e52cc1358c43036e53bc3d68c44a9672f441ad839506fa0e045f99211272a4ddc38f866f2a5654a2152c565272a4ddc33181f70f260a940ae412f8b0204bc0b953599a961eb46a652158bfa18ba5d3cba70f5a2ea27e0c5f90ef93e962fc951f0ea106dea8e81b706fe21ba165d531101506de90a81b7180906e630f8780836f54741c7951d06fa0b2c9ac81b9270206dc035837d07022fcc9088b2b023e3e943cf8fa2859754741be82cb17e51e3e26387430e2652ca165d51d070254e4a9183670672311c5e89211165652440a9857b1012203c483811f01aa3ec47db821104161e8c16482cb1f323f0c3e694fd0f1e3bd47e080eb0d9e3ef2a9cc3912a3935266a687371a9154dea828b2aaa6b09fc17a5533823e3e5aa98c805029d547690a8c05188e5474a97c31b29bd547690a8c052a3a0d6c1ca4f4f9de63d3c0738fb4aa5b3bcc77280dd1e3954ae1298c42aa532cac6229527823e0c347d988e72021518e2af9462aa4b0d142a08098aa47546c6235521a43e4aa2a8fc59f0c5d0a8e1518344aa3b4fe4623826b2a371e9c62154fd86b6017ca7e807eaa331e946c154fd833253f2a8bc05f0275545601b81fc843b02e4a488687043a20323fcc19b0ff1) (ReplayFast.packedGroup 6 0x1bf438d864b0cc607dc0ba839307221e4c0ae958b04ee03f40828115286a003400282c328b248445e88b2b0d0e0de42bd9491043a2204404880d101e06a40278329107e237c48382fb05321e8c90291ef09ee3084413807b0932233436554f1817250f2908cbd118422cac908849906f253c2aafc379292145b68b6957083af55bca98810917c2310c0eb8c04aa6f49a401c80110229075e0eb9537177d55761ba857b023e0522a9bc357241e4e549e986fd069a2fcc6198279060a041c14c883d222205d4a9b520f8f4e311a0ebc1d7177d05260a4816483af1e9cada834d06ae0c640ba837f131a26246238b2b272a4ddc9e9815306f615ec37e871b0e1e30cc083920f013a3084aaf8661022e517c0b2827710121f3441f81d6a41f0dec907955cab6b483c0ba8bbf17a22cac0e18880aabf0d6418c955f019206cc17d55b386b255ce1be9572ab630d649e955af83ee0572ad6c347053156ae02181fcab530b340b255a7868e0d2462e55a58686150aacdc7432b35568e2638542ab431d0c2638510ab3f1d0c3a3936aab3b041c14c559b8e8e4f02accc20b059d474630291d0ab2f124c07a5595820e4e4aac9d5050e72564640588492a0d563e0e1834d0f9951b6338946caa0f09e41829506aaef1a44ab8553d869e1e42197c279065d2d16a9e9491168948c62d39230a08b041c182829896c3001c822432d865a09e45b09577195d5636055815caad3202440687cd106609dcab4821695430d8c550558ba25e0d8c530558986c60d12431c30310c5561e2ed872eab0b07f431e95838bb219eaac0c0190026033aabfc095084d0b4618282d08df31be42648288aafb19bc6de8796aaf70a1c17b429784f20a5aabcc3832275227e3c0889f0f0555de1298880a96715cca59557586c61152aa1d5430cad55ce18c8394a7a715749e95571883e120c23a556f8f6a310aab6c48f08e154d68889534aad71ec468b55578ac2555aab0c3352841557e3a480c8aabb53a4615555b8aba1e62aacc3590f31555e339871b0f2903262b0879b0f32198433980c891030ddc44055538bf616daaa8c30f07194fde37e93f6aa9b1c743ca40d3800a034aa9fc3852ab5213e37793a70ea12106420884eaa7b0de41ba8caeaa6b2164a23552f8d061b8aa96c373108a44441678161035202d411d552b81764c42a93c369288d314e1198c52aa4b0db41c6551b83fa4fe62ec93f8a9f70ba411d54ed838a44b4a5ac1ff293b00fca285467850e1c448f953fd8efa173c3c053f9807606929fbc18b052d4ed6087853d2371218e9da8862a76f173c39853b5a76e0e329cec37328cd4d7e2cd872ca3bf011c8ef5303824a15d4168935f02c9457e134915ea2b3173c3964de58012004403f47218e4216da6dec20303fe352601f92d08e1b54ac5e847099a921ce439f8de28b271c342c987089ad73dcc79380d91f7907a67b6953d1f65042608493950e3e4fdc0f48c049abf3f447c080d91e7532e60ab8cb883d304240f493949a9f003c00280b283d304240f4871f2a612e862bd837b02c92e1e8f89186944b0d7c394855d0f3927c61bd93fc83d307a41bf810906be09a41ca831502ea04241af94e1115615949bb93950c960ac40ae809b17e630cc61095370a9a202443e9373185527be1f2930290df53ec60244518b5217fca4e802085a70f4c20c428181660572084d3f9188e07a408482692a3507862ea86808213311c0848b86836f52d4091811f174105c6082815c82d73c140b04109988e54bc084410f87664562084c1e9036e4e740b8810f14c2298c0be82d30211043e3d58280821305ac13f81e107060d7415d810f0212055c22885a114b5114601094b703965492169c27f06ba0e0c433949f111d05ae1c18185276a05aca9a4281a73a30120f0c12d26d905c60b8939d235105c6437939d03d206dc0f08277067e114464b8d4f1b0a0da412a817d0612374ca23885910be21143fd8171047606a416982cf1bca045cab24171836e325c0f480b502e236f41408341031210a491c8a25296d11460f0939d13de114444781e90506549c0f482830312548ca27445193de4e740f0833f10de223c0f4823d08a252824f7d39d111e07a40f0939d05061c8c4f781e10dfa07a419f939d02fa21bc0db82410f560a040c48c7313e235aca5b92391abe215e42b937888a3187caa641e190de4e741ae81e9036e11445308a63192e353c6c28369069209540be83091ce2511c1a2885b10ba0704415880503c23db4a768105021e0424a5b8fb301b20542a94c06b047d11469ce8451111d549e2d089ee88a306dc228835d14b6548e312878288a34e740f487230e2611444f7c9ef2a46513a4f7c7ab13dd11469ce817d03d20d744378867036e1144a91c7ab13e11146a8f87130e460d742db861f0dc61ba4340845308a248e40ae8109296e4ebc11f81b5004121be9ce886f03d1547e0c381850479546611e81cb01a154060d8936d00ca08fa823d079208e077c7b654218482508411e482f856e20bc0d154f780ba47c2a78c57b2879535e2ec867ca9671cfc3d1549f84fe1c8c389945e90cf1e24433422f845e481aa4ac4c10ab60ecc2755473825a049c0105457a30e01ac11d539d83d24e2e1a9915ea6b30dcca3e53198f0e5252907cbbf04b2310a8c3c2410476180c91e511786be)) (q (ReplayFast.packedGroup 6 0x1a74a11562780b64a7ab12c1db0325588e029820f253d3d9e0ed8f66a45f018491756218bb64ef2b0fc31b22bd58762df83e92419586e2f58618a9f70ab4909529f8bd64a7a414c57b06f246d4348880f10514dbe19f94faa60319c4373432781820c9a97ac35f0aae4dba8f5c11f236e0c1482f4d49855e35228ebc6b524f140d602d821123a6475c12e48c388421182435c2c30d364902063c089042a031a3cac1ef23891afe0f792ac8d4b17d48f54659886600bc43588c28b2f082499a44cf8c520214148d61b0ba21734312859d0bf20a4486886a50d32434a148c5f90eea167431486250b9a586c3ca961f099e0a4435e8f3b07d643749418593828a40b2267cf4507d64394941814520650a462fc87750b3a18942e6961b0f2a587c26785d30b721dc43ad85970ca23d247888291006a1afc0ca85931e3d165e2fc87750b3a18a431285cd2c361e54b0f84cf0ba616e43b8875b07d600ac81a905521d2587435f8291260242242c9c8171032235446d85930e0e0ea42cb92f50cb140d694186990d4a051481a561fa16a1a9434c90b6a5eb074497a561da1ca1e348744197806a065a3cac4cf0c522fecb0e961b0b9a18a43b88c1b0f2a155c3e58c14ac3b1e9cb0dc6250b9a133c9bb961b0f56301ab0dc625189541461f59050ac3314f429984eaaa7315f49a850f38aa64b7c2754d8f9b1e2bc42488af69b1f127424b8d8e95d7156c275449b8936128457544cf8b9a18943148771099e021432887a711cb239460b4eb586aa54e2472c07b153519467a2878d1e91133e3b885cd2c2a174431285d30c521dd43ad8c4b1836133c6138a9f010a01ec7888f451e523d243288f3090e3154c9a146518ca20a441d4942311ca164a267c6290ee21734b0a86250ba205ec2678c390ab613c4275853d02ae118a267c5632c2a306c62385471896126c61884b90ad63ad422d90f32192162420e84cf10e1585e2aa92350b1d58561ac8796a47f151c2b4923f2725584e2ac815ca77b154c88a528ba77a19ec3c4928aac2319b4a98560f86b25382b06c5fb07b5547e0609346a107019c8cd45038e6e140a83fd08307ee0fc483f54c98f6e5322a30c72528c112a602a84a8970f0d8c5c3548f86e6523a9f4c35d27d1207e02d881ea68b547c9a25371869a4dc214dc375053513e61bd84f8a333016c8cc47f98b9e1fe2b05c74b0a215536af295c3212b3cc41f98f429f6341847d88fd904223eda830d54d212a4182b04c33105f1581e3028758ac0b176c1e4560386da50eab00c06b2409533605c94cc9dd33d3c06f80db01c63ba276fc0eb01d23b7aaffca9d0f4a2a7aafec6090b6d57ee02083c4abcf579c84655f99e523d0c3b38f4aaa1b5434afad5f51df603947aa548588b25212afbd1650a2156de2a48547183d422eadb95e701d63bea841d08307d6422aa2ed45d0785579eadb8fd09e43579478dcf312bce3d0a78ccf211e320fa478d55f581b6037c775533b813a4ceaaf9c04f11fd57c600b8009016557be2a58549184d51e61ae9478abdb01ec0a7471985061c62af5c3f7219157a64bd896f049e243a130c21104c15796af290cf07d6438aaf3c3e91e6d57961f883f7218d578e2a485471ab52c5e58f8b1714e157862ec8680abbf46041e087d30bb60af2aeec5cf0ba60ae2aedc0e91dd509862f78260abb317441e355d78a96151c6bb55d58e721cfc6be545d808e5172ae9cee71e2e03a479355d18f5e30929f0c59f27c1573e333866d079157361e2800b0b6d572e12a824f133157262d185b10d014ba62ec92e8a7a3166c9e855bb855a56ea38cc71923e5571e9de8680ab8b001c00280cea91b0d6ca4655c3a1ba43b41f88f3aab83175c1e054858bae5212adfc33906620afaadec063245d0a9e4038164853b0a9c14e545d86b60104022945cab53174c92b4b1784aa2c5a5d9cbb32b5156ee8c082af09e156e62a585491ac956de06f80e31e7556a65e495a917695536109820f20e12ece5d9954ca12b085484a55b594e22c7c1278b18a0933dc40ef9048ab5f125c60655a984962a326dac54b0a92151c6da559186122a2aac5d0771e3e051c7f65577a02a3c7c0a08fecaa9b55345434bb384aa093c5d9434b86920d2c556556f9f7e3ca406c8f74a677194c1a8933aaa9b092454247218e221c82a98c55d2a99541e2ae91b10f312406a8382792b1e211a10cc6870af6054c13c8375049a563c0e18901101220c43d195a9043154b613c958ea9a30ee427554b386e65642396c5dd0e59524600b8009050151361b085652b5e4dda981c3051f3148461638f9c90c7157c276410185da04021b4c36910c5449e02e912681a7001c069520f800e0014068511f834a00442cf82888deb447c37a8542a3df465c144504585120d125c3c6750e361e5a080c101168b1bdc14448df84f223361b99302910315dc05e95768f271754398470d86c25342365c11f2a59075e08481d717c111562af836101565132196c06b22c5075eab78c4303ae3012194c15d056a07f210ec3752965075ea9881d706aa042410e81752ae6483c3c28565272a0ca40e2837f068a50d4994815d00222e1a194c1d706aa55cc0ba832d0e1a4e5437e93d317e62f445958b4511022024194883f208a30ca10ec1d704ca091c1aa87a70f5a0424907878508aa15949ca937727a6) (q (ReplayFast.packedGroup 6 0x1a8435f8ec324ea16e429d83cb0e6614fc28885f1258a304c462873f0d3649045f582e31cc54c5e76291532c6549d630786a10be21afc1e585b91d323b0cb1585bf0c2623148e487e71cae49d4761962b0e661e0460c5275a4ea105a987cc05260f1ea4605520d97f6302c25887a9180923be01d8e990b7e17c42dc85350a7e021c2758ec90ebe184c46388c522924724b0d87e71c9e4c5c72b460f8d7e183c76147639cca1ccc19e83411d120bdc1648bf48c1f1e7c76387630be216e43c480d70d3208243019307118a183c72e85bf0c261adc3628e671c823962307c7630b7223bc90685bf0b76183a983c69b266a398a8d0c043260d1d8635f8ec28ebb1d8c3ae8ed08d7f468498785d3079616e43c487870a760cf429a83410a7e060c35f93bf0e661444af4898509d63a64764964f1c9e4c247438761187e264c39f85b717ee17f417b564f8be2014426985c710ca47241e88737186d57a62e987890f0e060c31586230b6e0034a288e792bd20c6c19b833d2cb14efe35f91a10ba61e243c38183277e18ac311964f0b6d59661ca95e8ac9f0cdc19e8ecb0eea0e5473c95e9921e263c12d897aa77f14fc2e986bf07961e241a18787066e14ec19e81831d9617e43a8874f22fe16dc31793bf0da60b9c11e83952bd239e235fc5d30dbe1afc8e5862f0bf23b1c3cf8eca930b1e1c3c282b52a9e1caa35fc6bf0dbe39048d085d30f121e1c3c281830c4616dc4c789852c9e59643d38a32acb31e143278996ac9f1e24b275633886650fa4c2c68513094686b1991a10dbe1afc25a51a18ba623ec2dc8343067a59648d0823d2cb7305c3438bcaacb3174c2dc87890f0e1e140c1963592fe306c2db87a50c3e3062b19c5d311f63b1a987ce0f081e021293fc6230b6d16e61f285b924fe4c3c8c096308d7f50642a085351c821afc231530f87ca49fc2dc930f262658c2a0cc5410a6a1174a07845aa61f49fc2dc96312c664c3c98482b524fe16e41f293e30bf258d422794190efa18d2b1ad6591d5158ce98785d307ca58cc31a86330bee5064a0792ad03de58d498686e6acb3383c1f78eb6ac6b49fc2dc9630a833150429a9419238a117436c8462ac6749fc2dc954323be58c2aa1c5350a7e510aa0cc3430a820cdc29a867108c21b7c101530fa61e49fc2dc96331d554c3e93f8e0f0b720fc475452998cae460275dc213199d16e61f285b92cb139861a18337033e06942ec82029c7f08445e948d3acaa060c2ef95fd1cca4c3c8e246578a8214d4a09879508c116e6b2b965b07ca0fe42dc86571d321d8c29d83a1030614d43c485410bbe4744765472d8eb61d9c3af8e83284e3a8232bc3cb03063a648e285df27c646040e895fd0bc61804214872d1d8e4f8c2f19299009e460421491c503a2231c46288d30d3638fc31c86a30cad38fe1e58e611d76504c71f4e61a8323b12396ce611cd218e435195432c69183e74e8e411ce516e6b2d83a107960f943c485410a7614d40c185b90b76183cafe91d11cc23a6419e834123be4c4c39682af0e4a0bdc7438ecb05922fdab2dd65707ee0f94b2cd5bd1c1d594e70a8e0106860cf411e96531c05595e76196558306174caa9565384222f1ab22c7890c025914b28c6d70d31495671992551c8d593e34c8ed4ac9b00ac97655fd8f121e1c1d095fcac8f1e243c294d70cf607ec2148df9005e506ab14c6c70d5a39fab0dc3e90b8d509e3c387852c8d48ee3c487850d421b1c35d8e0b284e384a90dd3e30bbe0e7c0c18e530b7a3b22752ceb10ebe3aca729ce5307f2185c36396289ca71e242a0853b0a6a39dc7528ebf23a218047608ebd0ebe1abc30a4e3f9cee48ec8e98ebd1d4a4cc471f472d8b7616f476b8ebf28323ac21d8c5bf0f0e1e1415785dd0e621cb4266875b076244f4b0d4e399c7223148e485df073e17ac027929305864b1c10487890a8214ec29a818311ce394c90d81231d024f748e88e74a407185c9019400ac971f8417e91c911961a942c884f70eb61d4ab24c5eb0f0e1e143f082fd2392232c35280d70d42164430b875b0e7616f476e9647855e1cb2b22c78906860cf4300933104761a7a987c1d127c6177c0278e7b0c023b3cb228e2d03f64c3c7668eb90d531aa40759278ac8b4f8c3008ecf03a2013c73d8343066e026c072820324f2506435a8eb8ac87465c93b40c7809e036423780c6a46f48dc35255538f121e1c1d09552ac8310a4b1bc03f03de1d5a720c6dd2c6d207e3c485410a7614d47518e9307424742025c3f12c36232c17e881f00960194720563f828e393ab1ec025004e3872b1cc3a72c721a8c762563b88660eba730ce611cba397ca0c8e66ac6f1e243c29636ac733aa474c8ec70c024f8ab1bc1f129ad58d62dd86a30c2958ce76183f11c1d58c67078ea907d63a62b17c76d0ec63a4241cc25f107220ec34d88c9266a18542de8e6aac5b1e24300869eac571d9c74356298d5a39d43008e7ea7c71e243c38183073e177c2db53d98b22467c3638ed527b23af2914c7892452396c74185eb251e4b1474686a127c548a61d087890a821e1c29d8535030648a48e885b70bc61804b148e9f1d461d9c8cf56298b7e4a3c30c87671db5494676a928f1d3948a62ec85dd24a217ac7338e6b0d7648a2928d251251a3b5aa11c5e90bd6397a9ebce63207e3b149eb8eb68d3b) (ReplayFast.packedGroup 6 0x1e7c736821117ae1eac12e419d87420d0c3c383370a760cf429f818325d618243a0806f2bfa4dac0ce915504064d14095851490cb1e243c295e08f9f1e243c286cd0cf5180e3c48343067a1a6406b860304751d863ad875d0eca509c744473d8eb639943b4876d1cd6509c72d464d940a28cc31587a5146114063c487852b0507c66d58d8d143e18842db40b78f121e142ec81f10d0100ce019864d1c9602dc0ab8e2480ab015423592c8816f00cc3268e4b056a3a8402180b71d2a50643c285011ce6502c74e84311309140604d85010066193472582b5008602dc74a85b9048e03a473082ad0e7a07440ee937f1d39140601980b7283216e43c487850306174c2808e9d182219ea39ece831d423a5474d85e90d8e4a3439acaa91191193605b80331d2a50642dc87890f0a060c3268e9d281e1764340867b1c4a07440f88e7318223a6c07486a10f0a2a7c35dc7ab0f4a4784131464d820a02dc0198e95283216e43c487870f0a060c32585011d3617a42dd86b90c2e231435d897f1836303460b865308622edc71281ef0dca1cd460991e51d46193472e47358b7214d43c2853f0bba066c27988751d411aee28080b707961042326d1c90d36490439f86a48a0300cc05b94190b721e243c387850306174c3268c110a023a8c2fc85b7132e260c327898e8c9b3a543c4878712fe16dc2fb8e9f08d2303a280c5d3016e00cc74a85b90f121e1c0c18c110a0203e43538e9f0bee54542db4501830616e401985d318221d6c90a87390e6e48dc72e40f981f2263c93f8c4881f318ac31089930b6d00ce05b9419073216e43c487870f0a060c07c80330a02170c35d85d30ec210b46068c27130626041d785b710ca178c31185f70bf218846128c230d4e193476d87350f9d1aee28080f90066041405b94190b7214d43c2853f0d761774279873d0bd2386c75f84d31872307c32792ca9c374bb489e8e1a8e7b3ae4768842d09a6307a35dc5010b8603e401980b728320e642dc87890f0e1e140c1903b0d763ae42168c27130626041d78c230c9a16dc43286a70bc61a6c76787cf23ca17fc7328ed30e7a490235dd03b0a0202dca0c86bb085a1ae461146bb8bd214042e180f9006602dca0c83990b721e243c3878503061aec8a98f611c521a8c21986191d7a309c4c1898110ca452432685b7118e1f3c2ff961d0e6a3b0235dd03b0a0202dc1e585b91cee1aec2088c16a2ff0e54477503b8d42140432580f9006602dca0c83cb0b721bac8a98f611d7210b42088c0c9ec3170c2f48617118e452497686191c51140605b85011d6d30463c487870f0a58d431586210b6e265c3d289928a0302dca0c85b9030630442ee85010eb63d843c487870f0a3b14761867b0c3e18ac9f34f618a8214ec29a853f207637de762940f287d304607c81052a9e02dc1e585b91bee18342088c1109a63b226fbc0f9020a553c05b94190b723d846fb84d31822261c76287890f0e1e140c1940f0bb238b42db86210cf53d8608283370a6a026c0ae4ed788fe303a07cc5350a7e393c15a84eb01f1386e2f486b9258937de76b940f1c6526163c68c2681f303e43b047f183de04f23b0c0b71d6d1866017963a81f3393c02180b728321e2419b833d0f0a1864216842f01f2174c9848ec5281e502c33d8e231c421b34718839508d2500a307d03f1da903e6217842d056a16e430780f918220eb404281571c4638cc7168df90ed60144b0e88cb1ec24caa07cc42d0c1e02dc1e58415085e0ad4021807f009201740ab8e231c6638b470d876b08d603e2307c2b5016e0f2c2dc878523420ab42ec8ed710ea183c20a46bf897e229c9c94619816e50643c28c27130616e460683cb0f121e1c0c184110ba616dc31187a5184917c631594928a0317744c241ad855e553c39840b78d7e16e42f880b70c321d8474c8e870ed63b2c6fb85bd0bd21bf41e587870a7614fc94688c7118a452434d91c92c3614047278e0f035a398c3c1917e835b016c3f881ad0d4a395c16184f7231147d662687a90f4e31142588c4891df485c98748dd8f0a3a2c3b488dc8c331d8430c85bf1d31186605b8619118e452447745018bd200ac924814527ba4f1c1d784bf0ae2107c2a685009827472434d87890f0e25fc2db86070bfe397474f91ed0d224cd2477c5b9066e0cf43c28e991d0e3b242ee82b51c9e00cc1d787f51cf20e54362838b241a301a3fac5410a7614d429f8e41262d18662f485b90c2e1eb430c47e78f0e181c1728750816f17c435f83cb0b721e1c29d853f1d863a6476585e918263b243f387f5016e393c8d0859b0e9e47d43a840b787961e1c29f853b22fe398c02d85c710ca1a6c8e491ed0d4a13dc05b87531d8e0b0c34881ae8feb1f9c6098ec90a7e14d42758e991d8616fc2dc875b0fea393c2e39149118e184c35b86c51d8a390473c47f59d8616e43c291a10bb23b1435b878d1b46183c20b47e798263b2474c8ec30b721f9c3fa88ef1c9d304e3b9942691df16e429a87850a7e0ad415684eb1d9221d660d8c110e0a2f723fac6a129791f9e3508e991d8616fc2dc85350a7e105c04384eb1d92183c72785c72292231c3b486128c1f00ec1568de5022917c635f83cb0c1e1a8493a85f11d8623bc20b45f18c1e1a842f886bf0b723b0c74c85bf1826395c3f3887511961fd2609ce990c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x16e43c486b90b76129472e93fb03de2314104869b055a10c471291532c6e166c71d81550d3e3a7a252c5b9005e00cc00086b92c9a452446393fb0046595439e8590816f17ac07586c7240500ce76282ad004659541d0802f000211eca0c85b90f0e060ca0785d9016e1404432936b2bfa1804019842f1c5a38c47108e1f0b7e507a019c18300461764afe800108f6506405b9655005e00cc2dc8e9b094a207c7398e5d0e5a013c47845c784222612156c02f00e2008cb2a800108f6106c000847b283216e4606402f800211eca0c80330b721e243c38183005e174cb2a8e931c120ab42e38ead085a185c75781f120ae180a30bc7890f0e17dc2db8a2b0f0a19322e3c0332caa3a4c2e9800108f650642dc87890f0e1e140c1940f0a021f3c7138eaf085e19342db85f90f3e3aca156c033005e59541568e75000211eca0c86a10d82140475642ad805e00ccb2a8e09266e074474985d3000211eca0c85b90f12060c05b91531d5a389c2e1842d0c3221a446a82ad0d421a9c51942ad8f121e1c92d8eaf0bee1b5451585b6805f00cc1568e091d5600ec2e38e2700fe00cc0178ead00c2508c32c45c78b8e185a32cc0010d7200cc7f58e928c2f00040198e931d5600ec73a92cf1cbe41043f1460388da38f2051c6eb0c0500be0198e93000211eca0c85b9281e02dc28088651c4e39d435081d1005e10bc803886922921fbc46380a31c7a185c800928f1d5d185ea118fea8b8f000423d94190fe112961d087890f0e060c74e8e9f0bb218042db43b18a8214ec29a853f1bed0ab670781ad80764ae2000c0232cae3adc00080230762383a0cec7a9187100060198ea9033a3adc00085bb035a3b1c3c486010d3e1a6410486a1094a16e473181ef809e4a7a0d6c19d1d6e06b476387890c0259420d6c19d1d6e1e2419b833d0f0a3b1c3008699130212c48bf419d833a39e475b819d035a0ab432c85e500021a8c70781ef2292171c00085bb006616e40c18e870c2e231434d86af1d421774afe881f249a3972357c5b90056506c76485dd0fe9171e75b8001033a06b474386fd0c1a1e143b5878d0f0631320f7c5e50d4616ec2dc9284835b0ab432c85e500021a8c2dd85b90d5e231c46291490d3639e40d684a50eba381c70b86190b8e37e40f78dfc8ebb06b48a480010b7616e43ae81551cba39ac30c85c71c3e39240f7c1ef29f51d76000868322921f9c0d685bb0b721da43f6875d258d1fb672e8e370c3201a49278e1e8fcf16ec2dc8343067a082412292c71cba18640158e1f2c82506a3b4c5bb1cd61da410492c6835b1e1c3c285dd056a06b23b4cea11c8e1864034924f1c651d763c2878d0d2230c2357c0010b7616e4309875b284e00042dc86af0ed23b749fd87e71cd51abe3ad94270c1a1d72156c5e500021a8c2dd80330b723a4c73a86af055a452446393fb0c26397c3ad87e7284e3a92156c5b90c32389c0f78d4924263ac415685c71c991abe2f286a30b7616e419b8341258a231c8a486191c4e07bc65c92128cb300cc1d88ea8810700ec34185b9068614ec19e922f2546020c72f8e3d048a017c10a8cc1156205cc05d8b3e833b3adc01183b1033a3a62252c53b0a7e451a0ceceb7004600043578e0f0b7216ec32c83a1048e1a8c3258785068214fc0c1802b251e231c46491491076506c3f6803f1a92067406f89351c8e01a4046815724aa129249ac5b90b8e055c72747ed8b720d0c19b8203278638cc2e38e1d055a4032357c7851d6e000435182470c1a192c19b833d0d5e312c3d58395180d1abe123952e833b2a7c3298a930d22097a011c0331d510006019819d1d263ab4a078e27005e24d47558e411cea008c75786af0002382497481d1007616e494788c910764f2c3f1c8cf1c79008e0008e0925d20744a078e27005e24d47558e411cea16e436785010852506c43491490fde231c0518e3d2002508c9914001a81e389c01789351d56390473a85b90f120394000928f1d5e1b3c28080230852397ca0d809f8fc65002011c6cf27bd0006a078e27005e16e446388cb22921fb417e802300fa0744000809e926b390473a940f1c4e17642dc87890f0e060c36c8a311c1203945548e5f0bfa16dca8a8929126a1a147574aa981ca1e2402794010fc21a6c8e98a33a7ca3aba518ce750b720d0c19e803b081e4b8447d8e5f1d5e08f41088cc2833b16e43c4878703060e84b2a819d1d363b34a0785d91c8238b4afe85b71cf600bc73285e30c023b3c1088985076238424c2c0e5009e478a0cec3a10f121e1c0c1819d0c0216dc2ec8ec49303459cb22419d833a390476243b1880a56f20cec3b1033a261473e8981227a008a4c2c5b90f121e144c28ed5281e535c97488651c62385425680e5151d26162dc928f118e452476280238b724dfc432802328390ec601985b906860cf40c18e9d1d3e39cc2ec95fd103e397411e872d042223c45e5804f080a381a0cec3a10b721e242a0853b0a6a060c0ce898124a24a3ca0785d91c6257f48e8802f1cd248a476d83b1280a3b624c0c5b91cfe1794a14419d87421e242a0853b0a6a060c0ce8e7f1cfa17648e888758f3e3a020cecec7118e45242df85b90d5e067460b84051d8a17642809647085200ac1d7419d87421e1c0c1819d0c0a4dac762419d8d5e232441d81d106860cf43c2819d047a) (ReplayFast.packedGroup 6 0x380417b8e190592594a023c155005e00048e281d127c6177c1cf85b90f121e1c21680470bfa18248f286071d5639d47428eaf2c523acc3b38735233d011e0aa842d005e00048e281d127c6011c4698eab1cea397c2fb804f23ae3aba023c155085a00bc011800127c6178c2dc81ad281e011c7138e751d0a397c01286c7130a013c47f82111d6617fc75740478c1a10b4011800127c6178c8e281d10bbe011c1cf85b90f12150429d833d0a6a0d040c191d10c020bdcb1482ad0146082c7388e8d0b8e396a105c20b1cb239b43b393d9119220ecac882628417013c47f8e8124f23b6a0d6c001238a07449f18ead1cfa399c3009639009e49e476a41558046000407cd4131d8900be011847b00024f8c1e5802f25321e54a098e131c5e03e48ec8ed481f317dc20c409f8cae027c990402f81f211ec3c48001073e1e1c2ef802f23ca4f8c30385fd0dd205540d68ecf0f3e3b4a0d6c42d000247140e885b90f0a58a435d8c4a82ab21d473f40f98f1200041cf87870bbe00bc8f281ad27c500be00093e30bbe00bc07c8e0324761ad470885f71c2903e601786a1004603e436386b51d8e00049f185e30b7217dc7668e65281e38b40129225130903e62168051005e1a84011800127c616e473e8e59281e388401280f91cf658a403e87e10d36165c06b40f98bee1ac473f402f804600049f185b9005e0c2c07c8e7d1cf6503c2fb8e2123b239fa07cc5b900024f8c017830b0796008c23d85e3238a03e42fb85ff1d9a3994a0780a31c5a261410480d70ce210648c040f982aa10b4011800127c6177c8e285b90f121e1c0c1903f1daa3b3ca0785f904163b6c012919901f246043388c1686170d0c19e8e031c0238442fb823d1c2a11a41088cc10c42333a017c5b9005e0c2c7018e01207e3852185c60d079600049f1860b004616e40288155061610b403e80250416503c3078e7c885b008c07580e71cfa503c710430b8fc221acb25420b9c4240fc71841558046399c734940f23b2387a017c02f1cc6000402893e30bfe008c0f88e790b7203ac0aa940083e3183400085df0b72009c051940f2206394447f91a11d15055600093e30bfe47140e885b90fc21f9417e869b239220ec4659241266a1a94131859104120c2c39d96491d21028e00085df0b720094b1e91a1055900be00093e30bfe1a0c1cc80230bc6477c14591c503a2177c2dc8e131bea380c7008e19281e060402d8df911fe03a470282af2342385c6fe86ed0ebe50142de8839118e231410588e311824724383870b0d4a47b42a784d109f6119c31d88a4804711ec00093e30bbe060c3258155004610b40178e110d7207c40518e0883e3380c1a1833d2bfa180470086e51c2a08f471f40a3800247143258343066e008c10185b9073e177c9f18155085a00bc70886b90b76028c04685e3079610c470081f12c4e17fc1048e191172491c6ff443182aa00bc00093e30bbe0e7c3c4878723ca06b63038e150f3e3862051ce031c2211ec3c483430f0e0cf46fd96231c0218248f28e090dca385412084311d7500be017864b004610b423d9057014500be3258023085a11ec01786e5035a415c2188c2c835b06b47578023085a11ec32586e5005e30b4041c00101061004023846d0fc5020eade8082885b0004011815527c6178c2dc860d2caa17dc2fe842d03e21034042443188d611a472241f19c12380c70a8e010c7211a4108869323d9008e0aa847b00024f8c2ef85b90f121e1c0c192990f2a195c011840d2caa17dc7048df91c2a10c4353846903e1008e23d853b0a6a163c00091df08f6195c990809f00461c943c14023800211ec32b84a50d7a008a252c47b0002192c9f184a50bfe1b82252c00108f6195c990809f0f2a477c2a0853b0a6a14fc8c8858f0a021294218943e8a0358bc3b08ed2894b36ec0f7caf9091a36b20aac64b08f600049f191df0bbe47141cf85b90f12150429d8535030601c40aa86a103de4a643ca865704d618849908419013e57f48e89191055a10c40738af90f622b72156ce2d1c3e38d4af98e2283df11ec00093e303de595430086e483df00049f185b90a7614fc0f785f70bf217f4310861f0a220ab46ca8aed1b221cdc0758e80855b0d0c19e823d151e2f2c07586911cfd07be23d86ea82ab01c423d8001238a07449f18155055a234c21684a5083207ba252c5f70bfa3b1c7318e79009e1aa2216c6c10d4e39ec2fb8e7e855b01c423d800127c64a6415686a7075e1064300802e875f17dc76342ad800211ec32b9321013e4a640aa93e30bbe0e7c29d853503060ab4311858f00450ab603887890a8214ec29a84192bfa47443b18ed282ab11ec29d85350b1e05520f7c5b9182d055635c8c43185a123454d409f8002177c02385350a7e4ffa019d1a109dd00be35c86a71d9d008e3c280231be61ebc6f74023a3561eec8844001804600ccb2a802f00e2000423d841b22cd00ce01980232caa00bc00085b902aa027c35c85bb055a39cc72e804f03de23dc104962d1d3d0ab600080330b7200bc011965502aa027c35c964d2292231c9fd8e62813f3a6c73d8e650056170c21680eb013e0eba0aac0330046595401780010b72055474d8e650056170c216804f075e21b43f4807d00465954017800108f6506407080e71c8658dc7164155806600bc000847b2832)) (q (ReplayFast.packedGroup 6 0x165e2bc8153097e50e4b0143a5873e0e94431453586ca057228cc31510e514062b09116855f157427641ad8c561baa0aac2af035a0552157c55902aa140401a800d07460e9400d82af0dbe162c36c84af123a28142a18785066e0d0c0008a1903fe267c0598653013a38ba157c035123a156400f80150036163c2be857f141e03444a78a09017604dc156c1211f3d055628c81550f0a0ab20ddc5010b521684318415583760abc28085a907420054006839f02aa4faa0ddc5af0b52146434c8557006a163c2bf81bb0b2e28545048a05123a253c34284810a6913e620f848309f116e613291408b2f0e8400a800d073e055229ac0bb1fa5146628c8a6b02f61eac4fb45198f6a1e9c0bd89fe8a030e7c1d084fb082e0054006807e89f700d44bf44d18afa1442252c7310f05119e20f933a816f02dc84444318afa144a164c7a913fd0aee1bf91d484bf155c12ec57d0b1d06ee00a801b2385068e27e8f5e806b00d41f2825e83270fa4840405b83b23e2201ac3e50b5216841d0839f2c620b2415d80352bca18c447d93cf0d421b7c21881a308ce00a44c681bb07d6434486985c503b6016c0c9881710761edc12e41bb8dbe16a41d0801521ca12940ed923d037625ac88d836129d9068e15d839f074200d4af283e50b4216a431886df08624f3c47d8633059258c400a800d034a068c8f3934d06b613ec1f5906b09a2439a27dc39f20ce434c268c211132e26344b787c32c3e25ea252c3a1073e431c83590e521ce013c0ed869d23a5119e01a83a1073e414482a4431806a0e841cf842da1020fac84443af8f661edc4fb42dd932e1ea44c64035806a0f942d485a1085900d6218878b05ba1a8415d85a1001a0e7c79883af0db21b7c369934d1e8a3c7c7a381a50b8618e4788803503b6195446c87d72c4910c616483b10862297c53182dd05760ebc36c86d30ca23d1c3b8879f1e9510c616483b10f4a298a216c633075d102e3d48a6e87631ea44cb43af87420e7c78d430b8b5e16a42d085b305fa29643d38a6285fb1ecc3d48a6a85bb0b241f284b905750b261cf83a12c620aec156c3a3074a0ab215dc3a1073e0aec7988f3707ce3cea15dc3a1073e0aec1f783f5218d0aee1d0839f21920fac86e42af8aaa4eb2156c58d04c7162c2a1425f802a0034040421384ce4afa105c3532c3d07c605d89f0835b0e8400a800d073e12c40aac07f082504364ca87ab12f103e601b949a816f425c27e901481471b7c31a409f85ba4a9203ec59b0b4a19fa02dc209042608447e3908320cd014683f8f18809713b49ad84ee8047155caac40018046000475b40479bbe1eac6ba403382122a62017c7a91899000600091df00660abc15a85b91d0e012c3928051008e12ac22684af1d8a00bc761876d0d6e3682028c0330002477c0258725055e3a1c9f185b900a2011e01982b50002477c1578e87008e4602028c785076601443b2876d1d9617e476140519b3a1ea46d2404b8002477c01982af1d0e0ad49898047881658fc70740338002471401985df234214d429f84ef0e1a4c82019c00100664c4c2048ec3000200cc98984091d0e016c3c1878523e900ce743800100660ff4204840b066e477c1a082bb021a4f8c02380510f2a3b0c02d804b1c1d016e3b58ec88097181c0a28ec91d52398c7158e570b7a012a028c0010066102476180010066102c9f180470c0e17fc1fe85e30b72016c028928d1d910146462869b00a2397c75793cd1ce9014646291c90d3600042dc80511cfe39649388e3880a32314028869b1d8e474c731405b9c2e38247018e151c021dac02d88f0808f0004019840923be1e148c88ec32c5e47d2019c0010b72505c0198ec3008e16e4764876b0f063062023cec31d1e1e0c46e403380020cdc8e294170686177c468820327c616e436f8e8706820cf42fc85fd05ee0ebc5f5965b061209945fd40278f52312a011c00127c600cc30385ff0c0a009c01185b901f23aa473c93d71d8d00ce03e800123be011c30680332322008c8e281d10b721e1476283b11d96504cb158e790d8e03a435d8c4c806701f401380010bbe14d429f80870065020e20092d880fb011c306802708f600048e285df073e1e243c393132642195c03e91e52c5240f46168ec708d2020a03ec47b00024c8432b9313008e18348e28343067a01f4b14823d207a30b45e986911d8d01f623d80012642195c2ef80270a32011c01193e323be47142dc853b0a7e17fc2888ea91d8a39e47318ecb0ce21b1c02d8c3d11fe1cdc39f8e8718920c5c5fa4047804e0004023840d1d85011e0428026805f550c31a4027804600042ef802f008e4684707807d004e595446994131d99009e00093e30bc616e47568eab1c9a503ca0985f70bfa009c7138e751d5e171c72f407d9c1e00042ef80472342477c157802f004611ec9f185e3238a07441cf85b90f121e1c0c1807d1d5a3ac4726940f282616f40138e27085a39d436380b71ca6397c46491e510763abc12f93cb0282082471e8e5505c64e0203ec04708f6000404f81830002177cafe8e6300024f8c300962923be383c0c185df2bfa10b429d839f0a6a1e242a091d1008e0abc017802308f6178c2dc804f03e201f417e88cb2435011e017800127c6177c1cf87890a8214ec19e85350682060c0aa80471c123814afe91d10c02) (ReplayFast.packedGroup 6 0x24942a68875883e15e4985485d820e002c009808110ba247c43a891a90bb0c3c083834706ce21741c6825b112a284242ec30f020e0d9c42d885d107e2014ad6827911ee27545088a010706096c29389ae9253255449589e91492096ca748a349247002c00c935d29c202ca48ec4ab0b1d243ea9a947c91ff0c1418489be8b77099c2dd48fb8f0a0d9489748f780f60542478c9a313361c044d248e386620bd2168c27905a1237e18188de91bb17ec94848d99e9e3ba476f8ef901ca3d4a46acb0d0e722b52469c8d31e1a40740a38fe491a7234c78081451fe1234e0a181411e4d2346250848d1725218653d847f14f11cee0848aee860f0494183873b06e621822b8c54f10a111de2b88489079a11da465c41f09061fec43f87db01de10dc2398071074e5022464c54d1dc922e62a781070e0a07e2452c8a502f6352a45bd371101122960ba8b630ade0d5c56b88b71a8e151c4529111116222e42c444f982a613e245bc7a90f5e22dc6a94129899204a428a48c18ade533245cc48d1a8122de9e98d50914b0dec56b947d1a8107e69c981f92875225603d8f02911b0db482f816490eb0ea47fa487386be1e62436d51f236921ae090954683f3225440540298052013ca03929283d707ac0fc834490d31e9c3da8c0a90cb301c3d58c4a89470fb4251888d259121062d2831704fe169c2cd873c90770d8c5508b872296198c2db45f18bfe452c31e85f0907301a41ee481f8c7a18042db48178c561de23fac3b7015a11723f8c0bb083e120ca1b47ef8afa4a6a153c56f054e16223f6c5cd279d1fa602094850792176c3ce47e78c7e0244213400d801a57323f2c00d29191f8e00694ae8fc30034a8347d7801a530a390c00d0e411f3e00694728f2b0034acd476b801a567a064c00d01911da6006949e8ecf0034a5b4765801a52b230dc00d0c351d8e00694b88ec300349a2475f801a512a3aec00d26d51cf6006945e8e6b0034a27472d801a5162383c00d27651b9600693b88d8300349d446bb801a442a354c00d278119f6006915c838f00340e34655801a4792301c00d236117c600691a68b6f00342db4021801a00822d9c1f70ead16be8b985a5084d16a636d92968b4345f400292ee89f713ec7ec846b21cd13ee234846d1f95111e18b918e881700f41e143b18f121e142e6867a875f17f4a8743a5842a014c94f43a3a3b606aa1cfc7870bf21d3a17ec59b0e9d0b260ae84ed09de01042ed844707890a4619f8335056d0a0631a85f9052218c20ddc1bb06220c3c60441bb97b60c4c5f24155a90a561c3ce40358012487200dc7af0f6e358a00ac6ef2af500360aa898d001a0b2435d83af06ca5384140400d82aa26340dd800d05fa05d436080150036034421e8034803f0df400f430b862a463a16ec37f04ca44ea0ddc00d02aa2634a7383b0803f0c5497d400d85ba15940aa865506160d5c0dd898d0b5e168400f800d229619fc229815d022a53bc2d9430b86160e7c0aa898d037612dc20581bb02aa005400684b300fe180a1d0c37b28750e7e18581bb02aa195425b430b8376055418584b9074656c418585a90b420e8400a800d073e01fc317841687470c2c2af85af0b420e8c1cf867d08c6055c1d2430b837612b427d41fb82a60dec4ad41bb82aa26341cf81fb07420c2c2f8845f074611742b081bb002a003435486db27a90c2e18581ba8d531b04a4b840a86170e8400a839f24ce104a0ddc30b037517c61d1839f08ba1aa422f430b82aa26340fd960f076107ee27d839f074210442f88155061607ec2f886e50b5e168433f86c12c2a1dc4878879f21e91b962d085a90c5d17c60aa85f1131a1ebc4c941fb82aa07ec4c642dd82aa0b7235ac3430d691b1e00081fc8d831b040aa898c8503007c006801b06ca1594a7794e727a6045414046c1aa2a19541d846bda90e580a28cc3530a311aee3db87af13f50b263db82c888171ebc20546a98b5e1684354867e8d6f15ac2c446b5800207fa357c00106860cdc13281fe8577099415d46a98ac219f2352c1471fcd1a8e1a982a48d3b09fc417449b9b1e125424d4699a756162443f88b68d270d8c8a54659820e47aa32bc8070b110a9618d839483f707ec50f848d124507ee24b847f125100d632a898d03f600d210cc37729e107ee00d85af2aea073c13781fb04320a94ad985b393261f144c74219a72a0d943c282a104310a961b28785003e16cc1448219871e0d120fdd57504de05d41b2839506fa195ca77896b12e625bc4a089770432263a01ac65526ee192c2b283650f0a16bc2d0801f0b6619fc0ba82a5006a057404d81ed03f6195cad8957305120d141b3898712de260c4a0890f131e094c293465793261eb44c741fba6ee0d942b2815d03f64a24a6c8394806b195400a8157006a49a41d0839f096e104a01ac65526ee16bc2d0867f054a005400d8175019e003425d8081006a24744d88a1504a63d3a152c3650b5216841d0801f002a00341cf944d072201fc152811527a618bc01a841712fd19569bb8015001a00d403f897f07420e7c20986d927b5193600091e68c7719b49bb4639a6e2216a30cc3630cde1e5a30bc3632695183e7f88fef08d63e42301c62b27b5174eb01812120bd171e12485c583860304a5545c3823e4c0a2dfc55d0b7b19bc9c2429590820a522ddc66f28a5))) (q (q (ReplayFast.packedGroup 6 0xa6e14386fa831312742508c16830f01442a483652b6e4f4cae8418386ca44a433c80b10e1a0ad4a2d416fa5d60bea067c1c528d901462a580510f5e3132028c54b00a21edc60540518b0e151c2a58c392bde148c28f851d06ae2a7c3d98c4b02ea2cc40288be72c3e51e4a318bd701362f14040c24b053501460408c41098201445fc9505023e0c148f5880b020a201408795ed183501461bd837d2ae60c643a5824704d609a45e28bd7069a0144aaf408186f60484a1d91ad0e661cfc5fc837d2ae60c64123826b04d22f145eb834d00a3070c05c9568803b1e14ac44019860609e4ad6401386c616ea005c8fb00160d8c028818301020ae41c7839106fe0df4a9d81870032075c0ab81890f6600740098135114a257415285c313950066009801902de033a152c8bf12b9002e3c2800b01020d641c8912e851b15bc785400b8016020602889890f6e25e2028c0130aae23ec1b2832b054a4d7449194e102ba4e549bb8177040e02041c195cb2b020a3493488d910ba12c436c8050851b0e241364081854a4d740bb832b11f602041b3828d0f62276c4b089a32a6a5412152c2a5065705ec4bc430789964cf2152c08105490b561c182fe858b1b3c36e823e81034bd40404187830e060c1ac81fd00150ae63c288cc854b1ec43da8a648537230405c87fc831306240c1835b056d0a36189830913b508469c1858e83f71a7c37041d38ade46da0c2c35d2c2505a624686b6801b159429a400b80160a941bf896d03a625a2005c2a507020df40058169066206240c1831b05720adc0c2871f001a0dfc1b38969127e25b44ca81c302a615ec1a8811f236e243480880b905890616009916082d316d4152837d0b561d44006837f07020d9c0c28013003a04d40fd893f0af625b44c88739023e403c107821102d107ee49f89910e72047c80c41d384962432006c2a506fa25d2005c00b12520204495800b854a0e0449f800d054a0dfc00581d31331002e00e82a506fa004c1c0813506fe0064067800b12d2243405c824b2a65002e14d82a506fe004c00c8381019e0df4005801d030626744ee89bd122a070c12595b1069a02e40fd8fa7022a0a347c7429b803a0a941be8013070204d41bf8019019e0d9c2d585b50ea20a6c4ce89db137a245412580b906220e3c7d9429b830a0b5405c830704960a6c4cd43079f563ee41668f9685ab054c49b891312221ce448041d386fa0dfc4d589a902a60e04009801d026a047c0e988091741074e1be837f13560c1413c834d06ce20fc3e681d3071e404214dd59313450036152837f06fa0e041b3813f001a26944e8896513ba26ec0e1834d02a609e43e688092abe24ea006c7a9001a0204152837f06fa0e041b389a112b227644da89c904f2054cac788092a0904fe37e9394801b1bf40068023027e268c3d789a0827f0034152837d06fe0e041b3813f139e25844ed89b902a609e4ac788092abe24da09fc6fd00460cc43d786fd13921c0caad8a46801b1bf4152837f06fa0e041b388f1122e0034ae4813f14da27444b289dd137609e40a9958f108e1ebc18388f70536295209fc00d06fa0dfc1c087a50656054c2d189170b6a16ac3a886fd06ce0614009801d139e26e413c958f10121ea447b829b027e294c092873f291e403c10790188537156c19e84c1268615f416a400d801a23fc3d387ad14d900361c0837d06fe0d9c006829b09e61ea447b45a393b61c044de44f38b6216ac257869f0dcd0cae4b0870112890a6e536832b095e1ebc47b400d923e13cc48b86fd0b6216ac2d185b5001a4d0c48489d112ca27744dd8a55069a054c2bd81c305361a4452049098b6a16ac3a889090ca6440c49289db0e7e294a48fc9170aa624c2279c9170dfa24d425683b3123e117c29e815709e524d649a84b1126323dc3d48930926b16d42d58751065624243299103124a276c39f8a530f52097447b49258e021ce44de4909924a2702195ca6d13a225944ee89bb069a054c2bd82790e72070c42a890906561e8a48fc4ad28fd0a960bd82a5123e1ea43d28a5c923f247c152817b0f0a29b43d78a6092631ebc53642a5923e0a940408785132a24ae3d48988854b247c3c289951252247c19b82a492531e944c849258e0228b248fc357225d245e48b8a6d13a21c0c5274917922e271c37f89ce9237413483c81d91eed245e380870514990146028897c91ff272c532870114d123de52e89c90e022982466c38106b244ba45fc931017226da44ac73f119902060bd808090eb12c4a4b485d8b56004c25891728a4f043c0ab91b8810302044bc42d18e7e0b42040c0810a4d183e2a9858e8a4f1eac4ca408191f60d9c9cc9377272a0d944b885570016004c00e811502ee05ec0ae809b290a248c49480811292245c4f981070a4e094c4d68383026a274c08f88ff1fc21ddc3628fe88a4f245c04d94e913c9020604087b512b9020604d864b0dfa155c3c280130032149c2c7857d01a202043da8a3a8103004c2d59155061e041c37e83670016183c3bb948101022174aa695751236284445f94e88a4f0c3c08383470136192c1b385b1003211ec2c58453084e150c25e889510ea56b42938a271436096ca744875907a20fc888885b28fa0e3412d8a3a8a4f15341b3827910ea275c51d838304b6149c4d9487582a621d244ac153123e) (ReplayFast.packedGroup 6 0x25344a9857708fa242c1fd807b10f2214c74b8ea7200638320efc54d072e0e741cd81530af6221c429887b1122135c2ac854d085210e41cc84370ae2228c8c083c307825704002859b22e643947bf81df20a9228e1cb8f7b0f56027449e4571820a15642a6843702ba0d843d589a6886f0e5c1cd809b086e11ec3d5858f0afa15c2443c153072e0e741cd93950dfa1354448857b10a50fee1cb839900f60fea2b8ca5712c2259a296cb61001911c645384d6887305dc21c436982460da221cc439096211c44af87b50a5910e62968471072e228c4a28557124e15c4485895106de254c24187b512be4d744a193770692095404e864b08721ec444188870fbe445c1c6830f128d15c623888a30ae225160bb8966924f155429684710b1e15fc3da836529c2257a451c7ab0a59221e0bb89628c9f15dc1cc839b0d0a55b22b8c57f0a8b155c2c7452d82f611c426dc1771295059e1cc839b0af245bc0b3447188e215ec1cc839b09b611ec2558a1d12d2248226dc52d0aae11c42c7857d09b6228c51144db89b614b42ab858f0afa228c51c863b0af60dec1cc839b017651f4406880b0fb6450c239848f129e294226dc52d08e224840bd89190f6a18ec49944718a5a155c238858f0afa193a238c5710f5a1a8429684db0af61e2c1cb839b08f6249c2a28939271211c44a2864b110e153443e84348c9f136c32745718a5a136c2b889558aae163c2be864f8af60dec1ce8399125e13fe090943b1016450c27f4571896224ca2a2c9190f6a24ca26dc52d0aae136c258858f0afa151405d88a3147115162bd89f1101a202c3ed91430a8a253c51c454587320e6c241847289b710a42bd8399073625742a2896509b5151605d84db947a15ec296855702a60e5c1ce839b0f6a1eb44f38a3f0046445cad886fd138a28dc083854d09b514b64ac852d08f612ac258857b0a8a1eac32745458f4e28a2296c96b12b2054c1ce839b0af614b40908545148a15c440489f1125e02ec51c454592d614b4090857b06f625640a9839d0aa6163c51c85370a7225b43fa895b125d14b62bd895906f614b42a885450b1e14dc29c895502f6149c3d589e092db149c511495592b215ec1bd852d0a9e05ec4aa496b8afa25b2296c153073a0e6c296881102c925664ac8a570afa25ac4b6c5590b1d25ae1cc839b08f6290c49e857912d302ec4b2c473111620444f84959824215d41ce839907360deca1d880d10161f6c8a185050f3e290c4ac847892c315d4b01880b2286253a4aec95d12c228a4247892092c3120c240893292bb287451e8499124d193e0a98397073a0e6c2a8885310f610d4327817b13e9256e408947c923b155448e4959817624f2238c399073611c423980bb0d0a24ca4aac7ab13d5228e2ba894f114620441d0494f873a0e6409084fe928b24f4ad8892c9283250405e80b91725250666780bb168d24fe0ab95ab0229223e44787b7111e1ea449f47298e5205dc4a087a9021125064a0872902ea05dc9f48ae30f762b9a4a0c7290f7a1ca40bb93e912821f0c58649418f860422394d479022609fc1ae81770e5225143db894092932bec23f8b04928b0424587494182ea0d7413f811328f21ca40bb8d8527d224fa394ca250e52529a49fc7af1b1524ee13f932d057d24de0e28333050a07fc3dc803f0041139e21f84e7231924d60e282671b7924c633085b6925718ac256841a92530c141848cfa924b01a48ce49238aae1e7248fc44d2b81245e0e1824b19251cee39d8cfe922b072c04c491380865142488c1c50489243619c913090d31ecc3d38d9e90cb21a44324909852653e40ca48a58baa18fc2db400b801622923fcc00b0ff1207e005881e8be3002c2f8483b801620ea420c00b1081240600595528deb002c37a47e180161f823ebc00b0fad1c8600587208f9f002c3e7479580161e523b5c00b0ed5032600580c888a3002c2284535801614d23b3c00b0ecd1d7e005875e8ebb002c3ae45ab801616aa39ac00b0e691cb6005872c8e0f002c38346e580161b92360c00b0d811aee00586ba8d53002c354467d801619f245dc00b1175180e00586028b6f002c2db40218016008202bc05724850bbe17787988b8b1a442e248ffa732045247dc57d22a923de36d9376821b15f4a24400b80162654086817b12550436005810c91e309e43e6400b80162432466d1c5008613c245fc7412bed22961ac80c88fc71ba431e86ea833306643f1485d87fe4b6a423c285270d177e2ef91a090471d1414382f88ff3157438e95310cce196c3cc87790666187c8f985b68feb154420f852c8fcf024422186428f73099c896479786ca1e5a09dc009000a04ea081c2e305ae040a063c215018e208c99a445fa3be117a3b4c7b9180d1d8e7f981411e51140e2b985028a6b0c5c29a41eb800207aa39ec5630fe90c9e19c936e849b093419346b780024bc235ac00123ed09762a9825c8253160409445c386aa5472185c37d061501561f68054832f172c0cb430386760c0a2ddc4490fcd16d619b86b48b631994a3844518c0e11422d5c3830e790ca61b083288b470d7465c453587061da2291d5c128b90da61a383688a3b0dccac944f386f22e6a195c5cd0ff10a76000829c86070d0c3b142b98f6630d2152c7b31891061e3d9818700a2057c222960f0a8e30d4ad887af1891)) (q (ReplayFast.packedGroup 6 0x192c9ae8a9706de220c4b08975061e136ca238da71b8a216c4c2c09d020e4dc24bacd031a1225be04e87fc92c30dbc4b789a518b5220e5c28b8f166e2d445cc809d083e120c187854d08764dd4a234475930a2a5c2cc87df12ea11d44418ba31b9a0db44b0911110b226446f38313288e55d46474991a5ea55d468a84db191d26163da84759af625d43ef8599152e26446bd9395273205dcaba86fd1ae62dc44c2857b06f635a424780bb29d251f4342809b1012203400688930fb6041423a85212a9125d64d0897513521ec46f34975934216643ef8a971352373497a8d15068e05dc5d1836d28fa444442c830f12ea0e324d4c7b51341269e89981b30c3526968888347061e51aa4d1c1b12265268654b8d7b1aba220c5b88d69133f02ec2bc81f10d0a45b24c8c7ad1af9220e0bb87df9322166431d899f1af226442cc8a971b6e372c4d081091a26539c646809d04aa0dbc1a3939926ee376c325854d26e6220c3ef955093431ec46f1493586c619bc49a8618933f26442cc863b13221edc6ae8a970b32159430b8c71013a125c9ca86fd26ee192c2b687af1afa4e64a778cf51ae615240838589116621f4449954a933b151c2a48db0831f02ac010418d831a063c0b3499babe200324ccc10709b1265e1b294ef27a604524cac4c5021d0536083814c932719d433185b69323263c6bc87b51bc1263e3db87b31af52636aea8d1e930f2ef412a8c02930b261c4c2498ba2720a224bac975180526265f88739187d261e12a82591af52616638825b191d260e13281c506aa16e40fe85d92342477c278497fa27241124bec59b0349059e3ea816692f7324439c8c64865f0d440e1832e92f3477c231495f92be2d0a4bbccdb19222e941468db88b33166462047fd890602ec3fe496f92de2cda4bac25b187925ce3c3919292e3010c0d249619b9a51f45d145998f5625820b3c1670b311f560b387d48fa3059c3e8496f83e23202492c9250dd124f6135893c92db17341aa85c3038a10f416e865f0bfa52642db8787013d21fe1aa887e92d3153c382953c92cf02740e1824b03c5259625881ac92c701ecacb4961926605ec601495f817202ec665495d93e203be78280ee8ffb1ff44f8495b8ce202c49b4495988221814a40492b876624aa4abc267019d255605894ea92a7026ca3c488b84ca222a4a8c48d092e369a4a7c6972901253698c874e929709ac351494797e225161b98943823e0a9a49ec671236524ce4998c3a92731ebc3d48dea92671ea4620492f8dba4dda496c01f2c020c2a493c75d126d24862b285bc9233202440587cd10925662487c56d121711fc466c41f236a03043489346914f52cc8db4897864a0bea445c31b2715067e0cf933f1199043e085810e90ff09acab94879876e4e92429c5db07811fa61ac87e08e0f189c3754485890a1622317c7210ef61894a3385b68ae354c43fc86670cb613fe3a387430b6d136e187836d121d13562c0870702e511c631587810f2a46ca21bc5f9086b0e5c317439d889e10e21cdc3650fd24e7c2b8800c814f029c0568020872f173c2e6879682cf059c3d483968733157c88a439782ce0e6421a817507360e5c4ab95b10f5e258a1cbc3890ada0e5c1ce8547272a1bf426a88931166162426d8497086d0e6e3d7839b09fe583c0a9856d0f66299c52594ef08e2041c4e644ffac1e56c43d787b314cd0e6e1cd81530ada13fc3d78a2e89ff56c4a778a211386041c238439b82a615b41cb839d0736152442987af112222c49ca85890dfa125c26a892d2b6224e221ac39902ce05d44b3837b09fd0e660b3839902ce1edc21a47e9808a4b6c9b28796886b059c1cb839d07361fa44f085490f5e4e549bb89f90dfa192c9cc89eb09aa225c43f8435092e24623f4c1670c761ecc4fa464f8b764dda27fc4ff1279059e0b3898a8ae352143cb44ff9486123443c4471872e0e741cd854708e1136e4a8894b2c1e242c250895e88730d942b287e9001a011410383c90bae1e5a21bc17512150e663db89fc82cf10dc0b3839d073205ec4f6857302ee252c1bd84fe886f059c21c817b13be136c4f084370926246221bc17b02ce24640bd816702ee252c21b89e689b7059c0bd857d09b651244fa44db82f6059c48c89e70c9e222c40881f109b510de1bd84368a0b15f491544798e1e1cd20b3c177124e059c23c8921121651242be8961125d11e60b38439073a0e641cd857114062534503944906da15eca3e80bb0afa20344058a0d0fb6450c09084790f3e14122b8c167087201ec49984890ae2254425788a69267059c50e8953289215f44b08a38914f0e5c1cc88a6924f1ed449984391426249c2448a3c924f24cc1b78a3d086e05dc4af48a79e76437480190c8910f0f6c1ee859b000a0f1230ec3c510e10fee036917283bf1f4c992961282cf0fec30e816703be10a421c87b11146285c4b18a3f12aa11f444348a38aa6163c29b871d2a6243cc8dd84ee8c3b077c2a9861c87f705dc23d816703be0fec44393990f6224e2443c36f086e4e643d88a3e87f74e643d8896282cf0fec0bb8439110e2534503836f0176120c0b3488789260dbc3d5887992ce10dc521457186da10da26bc6050581077e0bb836f03be255c21c8a0b125a124c51b84378176059a1fdc7ab1279077e2a68439072e0e741cc839b03be) (q (ReplayFast.packedGroup 6 0x264058870d026607ac1aa8393072205d406a80152a06158c2c189872a6e458451e8677091a128446885850e662fd44538d0c83d7160c25c8189146504ce1aa8a2a8133160c25b89d5142e0d540ba8a33013255cc0f981c506fe170c51386f90caa465c0f5855f0266145428b853b07aa0d148f89329130507ae1bf817506aa07ac89c9137051228943988867139a1de232ac37f06aa10f415d898b227244dc433865483e7285c04c89d50b0612dc0ba80d701aa28ea099c4c106aa0e3c3b994d11449026650b89d50b0612dc0ba8a3306aa09941c8839301aa0054a8181f30266017c04c41339bca160c25b89d5026a026651f90a8802b1d2c00a877d0f02115438889cd29aa0a14010813307aa49b2010c1c90042109404c41f381aa2754a818a3d243e07cc20c84130c52188c1e4855f14860044512877d26522902521d16122c64454520d4d50e4128f64698a3f02ae35aa0f9c3d50a1e458c3c08629120207cc6af4a3382ea0d542c18a372ae628f40e2837f010a28cc70583451316465c14485a7227252824c5c37f038a461c21e8011131528f62c18a3981ae035451e807b010a28e251fc7b312822fd49088fae94733c7477c8a391e7d28f606b88692cb625047e94a3ba11a3f448788a398d66250251bc58304ca03540428a331df21ecc4a04a3380f628ca51acff91e7605048164a3390d22392518c56d145a16244589111236e23045e34a2d8f662cb20cdc19b145928be27f8780945b13fc4e68780803f1d2c00f918f0f0204cc8cd4a2b838a09942e1885d83fa17648d046778cee4e6c3be87810a2e100c42e845c802b1d2c00a4823aa82499a2ecc2030bb207f200ac77d0f02173c39885a7002a53144114a29a3824eda513c37f06aa207421e82bb227244dc035865522c653520f5c37f04ca07141aa843d284220748cb81eb127e530237cc53f0df20d1204cc021031e0262512c4ff168a5352511c0ab2b8a2362510c0bd01722e5250fccbf0f7632f250bca1729ce286250ec7a91ac9286e3d48cfc94331edc9834a158f6e285250bc7b7142d28061e58a00942f1ecc6034a158f521ecc6c44a138f5e1ecc6c349ff942627fc5b64a13817602f459e4a11882200f420c4a0f8dd21b9c30f875c941b14c4a324a0b8e46548a504c90f1605281e30285f90831148e1e085db0a452816260851100da48aa501c25b049e2f4a2f0c7b31711066e0cd87230c521782500c56b083e11fc23949ff817232d24e2c747138927f69898200892b0d8c29884c70f321cbc8a541c78e621de2054c1c701520082245c495091611fc57b44959602125457a49f78832104c2e883c893eb30e43df8c3491d3198c4748796925327dc49489f51a4127de49489f693f704cc095802093f3334c05d8b4a93ef0c4c1878cec93eb0c4467249f3861a2fa24f6c5650e8e20ea4dfc9bf255127ae14485a7247927a61b0834529aa071434f49e788fe2c0a4f2c531258527861e4841692530c3449449c784fe0bfa33bd39b0efa4b6c22e89c708c5199633b86650b6d071e0e3802093bf152c2a38b0a92f34d4c4bc49dd8d3e1b8a211c4230cf9276ea2891df082d27662e0942e93af0afc3b982b693ab128424684971b55274e3b589d18ef20ac43c042a380020a8a4e7d18d0072105a4e6c6230c5216da4e5c4c70a2927268ef92d109d5271e33884b8938b130439084ff077a2baa0e3c1c725ad270e24e95ae83d707141b0893f225a07f40ae81eb0a6214543a58b449383459c998913a937326e42db49bf815626f601c800c9377045401080a5001926e626386fa936f005c264933c8307255c0c1418f814a063a397c6750e5d26d6142801c9367018c8214751884e16b42d287509363071413381fc935f123424b8d58935b151c2a48b8293572e34a738b8893531ea45bb49a58f521ecc5d749778f521ebc58a49758f521ebc5d8495f8f521ecc58949478f6e1ea457441cf839e11d40bd89768b7b027c4b987350479073e23a85991352583c0bd8a970b7a26a42cc81cf048e251c23a4951a72a1b943bb86970dd1073e0e7859908ea26a4b07817b152e16f64a88c3a839f166423a89a90aca16f4b078975039e055c6a795f1026e257c09e82692aed257e4ba84750b3226a4b0785650b7a073caf88d4f026e055c9c28a9723fa04f44d2895f1f1e3e5c0a08ef2934b0e4c36e88d2839f11d40bd81cf12ef30fc3d78c3a839f166423a89a9039e09a44a3d60f02f625d4ad895b3187626744d241cf8b32003423a89a90aca16f4b07817b12ea2a5c0e78c3b0f5e25da0e7c1cf0b3211d40bd89752b6630ec5948187128d261e00880050229073e23a85991352583c2b293850cb616f40bd8975152e0e4c36e940d039e30ec4bb90a90eda43b20e7c5990f0a11d41ac89a90aca4e1432d85bd0722261cb07940d07264e5433395b129de045400381cf068a50d4396878093532a5c23a817b03ae1ecc61e49a5928e2ca24d0c265038a0ca24c8c26f2b65261e00b80fd263525d60ba84748fbf1cd437344758b3211d431d87de91073e0c3cf8f848fbf16643ef847526ba2a5c601888302ee25d412a898692eb25d44c389910f6225bc6dc49918f62373a16ac1b305a9261e3d88c9092eb1ec45d2496184da1ba2441cc030b321f7c23a935d152e261c2cc939902ee4bd49ca86fd26ee) (ReplayFast.packedGroup 6 0x15b40e1824b069a078c8a2858889cb15242b58935155e139434c49358ad615242b287850b1222c4459888510fa224c9d5809b001a041408a8007084e150c25e84d911022b822e1c2bb0b8619563d78cbc8b8715ac2a485891162221444093f084af285c2c180d7096e24d4138825719762abc3428655211d095e1388691211e170c12b49358f6635b23b0c7b319f11be63e28cba8c73041c31c46af8f66358232ac5c31976096462745c384a6092c63a44e5989e027465944d59ab2027463643818d0e35b215dc7af1add0a7656e847f15bd069e3c787230b6d00fe00a92b4806f069c021803f0019005601b89bc8027285c1c0801304ca0d541bf8395038a2172009ca17070209941aa81c5002a170c009887f0a3255f44bb40138702170c50b826506aa0dfc1ca81c5002a0aec26a829d0025135650b838104ca0d541bf839505760c82009c01312ed0aee1c085c3142e082c15d881d02ea465c90785b123e201a426a876b0a2d13561bf8265038a0d5435781ff263a0d1215dc3810b86285c1058935002a0d54132837f072a071421e82bb230e1a5c0078011000a13942d884d50a5e14ec0ab83452652445452545c3942e0e041328355002a170cab98a428b87285c1c08015148609941aa837f072a071418d86550b86465c907897f0b621d8489b91390c7a0a2400e867a89cb0dfc18d86f909ca1d042894927838a249a51fd11f230d25fe1bf8265038a0d542dc86af12fe50822dfcee312ed0e061c08a17147e16fc5244a25950e1a445494381802a28941c08a4d8f5e2a721c0ca17147e09ac00a894b29e60cec1c0946d0f522af45418afb121e2c12512ca17147e0054512892112ee005451f8a17124209ac1aa9573149715b43d48a8315962c2c32c8ada94930054148c7a9153d00ee01d8290948f441c87d429180720a44a7e4a45957603045814a438f5e1ecc5884a41807a0f2251fc015100528ee1e986231475200e3d98a9a8a4b200c4028893116a14942c44a3d831e055c9c34a3b8e8e182a316c3970c59217638680b110b9288e3c293770aca288a51cc55b077a13b251bcfb701c23c7a519cf5101ca3bd2518cdd50d223382515c7b31759005650b8015054a24840174a278f52338a512c175142d00be3d7802e9443288466880bb1691288e177899293db15ac9a749e58b6a0d54a3d839493c3548428b49dd8c020e424edc7a91bb11efe8d295ec854b1ebc15247bb8f7e1f143dd8c4a8f7f31243df8c4c924f06c44938344911706cc4454927850e06cc49349c5817a2c92157c4c1055d26fe297923493571ea45fc49a18a92061c59146378b3e18da4c5cfbd20ea037c793488b8e9a0bea423c05f00c64d42095c18f02ae04ac42345c386aa0714445837f0df2160413285c3103a14542898747294244dca198a2503fe00240d249838f52365a067c0b9019d25e6a5a820291a3195c3c148698b0621a4468493d9e763e04072908c91a31ea46d148c18f52375a411d521243e278232bc4110cae1062087c781021e1e0a33bc747099e18c232bc03d2c09177e3d980268bbb4c1428845c384ca54fc32a45b184ca07141aa93550b7103de2cd80f68977169c318449ba5fa145a067c0bb19a5005650b80152b6255d49ca856508724ddc4f6870f1076198c06789cd07a6105c4df8516819f0054aba94e7010a126c2c184bb1e761ecc4724015942e00540ba826b10fe033c31585b10416170c40e85dd0ed61de428b89e513420f548f845dd86fe07141aa85b903fe02ac41191f100d2276a2e1c37f038a09ac1aa9187087a0014aa083d50832276ca6745b1942e00540ba80cf127a12940cd87a9184e16164878c30894b1ea459843938f52329a1c8c6e90fc61a7a0cdc7a917ad04ce2b68589116222140f98b2511022c8a067ca17002a09ac0ba8583019e082c18d894b01aa0ceca3684b3010a23640ab908b2b15033e50b801504d605d41aa8583019e457c1ca80d5067651b40cd8455010a04ca0cdc085142e00541358355019e0e5419d946d1b6a270c2c184b306ce05d48af80d510fe1a8451188d90786055c469819b022e0a9c1c840cf942e0054135887f02ea160c04280cf08aa0e4c259813301aa0dfc40e89c10a2e1dac250c7750dd50e4e22a855f01621c344aa8979056a177cb0c41338abe130425988d902ae13b49ad9114819f285c00a826b010a21fc0ba85830266033c25989c3003e01ec79d41338602285c13581330ce21c34a36895523420724984859b13b904ce4e18db502650e4603d87a913562e7c5ab8b6707520c14791419b872207cc0cd43918f522dfa0f9c56f0cae23020f5d27b0949066e3d48cc4826715b400f858900f622c445a9111100a053c0a881331182047c5e34133964e041c58d401f8f52306a00aca17002a222c3c7831b02ea007c06b85b10336222c2c184b9031228dc51c401f942e00540ba8ee3111636d44ea801f0a3228c200fca1711160c6c1c8801f146102667f690770286405200aca17013205d4058870d03d6005450b813301aa035c2d883552ae607cc46c9537231646e44e2939a821f177427f4015942e0264058870d026607ac0ba80d506aa0e441c98015021e07ce23d8a1702660144518410f942e0264058870d026607ac06b85b102ea03540f984c108aa46e408789c50a72281405441f3942e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ddc9ca86e51582192c37e8747020e10ec26c8131097a14a2292c6590f6e1492411c65914311ff63db87a918f119660ba8314829b0c140a645298b0205cc28d80b5140110ee2a4883f10fa224c32c809d275610ec2948cf31332359a32ccacd15c21964560452580262ed218ac58302fa0c5451680bf062a160c13487fd1196149425247fd8f5e2cba351c7af15010c562c1831502f917863db87b318e913763db87af18ed0c5648783150bc21ecc24b856f0a9213742c445e18bc21a8c18a890f002656cc12387e9013a1ecc3fe8c2c8fd31ecc5e046a3862a177a2f0c31505490eae3d787b319310c5605f858304d20c5446583ab0a4b56c41ac915f09234ddc37289510cce1b643a3882309650eae05f8269062a232c1bf86a3121e1ea41bd83ab013a15bc2a48bf9236e047c4068491003e30c431585e087571ea42b7801318be31a445391b70f3e203464387db07550c5648780bf005e25143d7837b062a125c2a4894317ed0c5604e93950dfa4ddc32d86670c960d648af83010f0a09a41bf84970ade152418a85bd067e072c3f48be5186e041c2c48525116222cc0a8911126e2037c4f847e984d20dfc3f449458f5e004c5e147e98c061fa434b874d05fe449411f49358f521ebc64e490f8b0605f440180bf04d2243c23d847f126a25141ac895122bd25163d48948926b1ebc581490f84d2152452688cb128a2a2a485c7a915b5232e1ab9572875702ec1d548c9870647a23f4c8ab0fd206cc19046478d2e191a45ec1b5047d19661828658916b000449348a98f6e1ecc5b946f98f6e26a2357c317259919de2c194c91425196613c834d2b3916162b7865889cb1ebc51544dd916244448db8bf482df07144d885d9000216f2099c899106902fe0998bcd09ca04cc05f858502de56c42a487b30ada335c0098ab918aa125c2c4809d11664ddc9ca94ef10fa224c32586fd194a10ec083954882df13942c280bf2b6205d49bb86e50cce187c3a386af272a1bf49bb864b017e05d409986f90ada56c42a48589116222cc888887d112619dc1bd81652a0a045c0b784dd119232aa37cc47f092e2aca2f0c0bb11951616099819a89cb04cc3d78bd485671ebc3d98ce0851b1ebc5134133826602fc0ba89a0826702fc3d487b30f5e04cc1468dc11b7e0acc0ba85e08567004c2b68585132234ea146c13306f202fc37c828d2b621a3445482b3116a070c0ba939517062d3c5ae86fd09c922d60098bb88567004c1bc856d116a070c15986e5117a092caaf80b903e620344198217241606a43418a3b138522f6561865915a122d66318c7d0cb23162454c6f9051a02fcad983190e964ddc42ac6db0f010a3600981330f5e02fc57c8c7f10aa1ebc146485582ea2e2a146c24b05191be609987a9184d0c2e0d4830a8b0b56c46d9865929de341a159c15318fa34d468095050f962022146c5c51b5904ce05f81750266004c05f85df06f21ecc14682b304de56cc5fa894316590a363d787b3148632641468bac8923124415341338df2161437287470c3e4ddc33380bf2b6205d409986af8d5e208e1e988230a2d04ce05f86f90b0a05d49bb86e5272a56c442a88a90dfa192c2b68589116222cc888887d112604cc45a8acf2a0a29da45ac85511922a52454c7470c3e0c643c0485589223b5a2c2c0bf02ea1ea42c284a48d1b1c7c3c7934d06362154346485d88fe125c54948558d821b6c3a3877a9083125c4a44831892211fc6cb46f9817e05d43d787a90df202fa3e5c3792a591be637c89210f9620c459c8917172920c6146890f19091f2e5048a808df315b46ec890b17611abe3a58319274505be3a5831902de49b224ac495084d1a361ac871f269a53cc351831b0672360233bcb3f11922d02323c6210dd113765a0950519591256323834489170d8442e43ad8982125214ec53d05390eae23f89ec86eb19dc31a42b393aa122a151c2b30545095e1ba8256865b28548d442e985d20cb2168c40120050b261c18840853b14cc164425782460b4205fc7b7017d059e23f85c2817f02fc0a5c9af0539047623f8d6c817f1edc05f825719662cf426a856f0a921ebc3d9837b197a32ec2b88cb7054e162408b811f116632a443e8893272a4ddc37286fd0c96232465883d324d902fe3db8257017e15b44d495b90b1222c488891b50b8502fe0a5856f075602fc35785712bc616244589111236a356205fc14b07561ecc2b28365272a4ddc88b93d30dfa192c487854906ee15bc0a98d6d13c633cc6b386e529ce041c2f18c6d054e16240e1834d023a046445888b3117a2154888889304fa27c426e84d9017e059c294868d11510eae3d7801b121e35ba0a5c25716d615242b687af0f662dd45b9857116de162445988b511262014a7783ab169a2da408384390dca18ac1e987470a2e105c08b814a875715c45b783a929de2d3408393950dfa13720b3c3ad0756059a34cc7c90f963382295c6f919791396083834d0a55095e3db825709ca170e3d48d7089cb095c50e8a1704ae251c3d48cbf122e31e226ac7a9197d095e2b28365142e095c6358cb31ab215b41bc86910386006c56e80bd04964e3441b939527a6445c41885210a521bf46ad8cf11126266212bca170aca1e142c0854904ae170c2b886e529de4ddc9ca85a50c961bf44db84e5196a2b7c6368cf309aa) (ReplayFast.packedGroup 6 0x1ea45f3456b8ec2006c31d8a1a8ac3189ca5d44f3895a1c1a248c24b038615ac05e848d241620dc41a8521113205a223bc9f318110e06348838082e312444c64133942a1584481412d87c61e02093c1750036049c1af856129c2240c47141278f6e006c4a381330b32170c3d483790b06223c50a8691017a049ca3187290ffa348c0e1824b09e5049e246856d0ac60d74aeb8d770b121e5c45888b31a4623f44428893062e1e8c23b87331aae3d8c315812d024e242c05381708267251c2c1888f00263b8c3fe95d70386092c2e1938d026605a2487c7370e7e2b62471c8e30035242e3cb93931a461bf418b877a921325643bc47dd8a821f72242c48515e513ce39f84f287570d7caba850129c20eaa483c7a91861240e88b8a148f871f0c67148f18c76006a471d4e10ced083e3a29466841b445c2b0801a82c3054c08f891902c2083c106937a8d7b0db435e429584f20dc414a48df86664b9a466d0951e75230602283c491535294b0248a180da04da3cbc4d91142087238fc5ff0b6d19d6ae0871e8ae719d4393879689b315cc26c489b86f61cdc43542d785ae45ca44ac33311c5053612b81230299220e2bd88cc90c32f8413c8bf2872f0e5c8e5412586f6049439f89030439210e1879121023900de1b28565108600da3cec83f0f9a07041b1879c90bb167431948518c4a1cd2425c55309dd1fe63fc939c9023189433586ea8feb20443fa47178e2e1b022b8c57107b52106ae091a30dd520c613c8894905b1cfc46f443d887a50844164619838a0dfc13583550cde18644f28dbc905b483c2d848238492171238fd32104091a8e19288c9064515c641c82d68a93465c4dd44bd838a0e0c4da42d78c0207be8b3823e82cf0d3c478414b8b922422013c12302422d7200dc01b004e0b5a00dc5490296059c00d939902ea1edcaf1401b804e006c0b3c5490296151c28f8027017e12f49cc899d135a04841bd91ad0e7e34d43db88232bc5052e3d78027017e15240a594ef039e006c0b3414b8a920d942b287990dfa1edc01380bf03de073c00d939902ea33c46ad8107029648fa00dc175003507be2a4856506ca1e6437e87b7004e20b40f793990ae2208c6788b6b1ab60dec38f45718ae22d3c5c18b5d2b2a095c425889a8ae304841d0837b0d4634042b88ce88d47202c42488091126565412b8d3483df20b43d7802702cf059c0f786a2905b02fc0e745498f52009c61344dda9e6137225ec0272ba1059e3d78b8a823b0c3c1a3838c804f1edc05f8167097a009c2b28365272a263c33b911727a61bf43d98cf91aea041c08e923e897b05d424b40278f66059c0134497817e059c2ef81cf272a1bf41b285650a921ecc24b88a90cee0e849e9882c892f1ecc05f85df039e4e5437e856d0a9212f424b88312b6229fc0a983a11012224c58484bf26ce2142418c7af221112f63d993950dfa1a8c27294ef2b6212f2416d117101235d467c88932b291c7e08381f8897b2d5425e8b9c8d4704841bd82a68ae31cfcaa345298f66230215dc7d702b90a26091812116b1059e15d828902ea059c2c194ef11dd1366091873f2239059e05f816705760a240ba856d0a92073c26c9377272a4e6432586fd0d46052c2c4852911662b0443e85708a531bf42a48589116621f444995950a522b82351caa318ae31bc24b84bc89b31364144c2bb088a02fc0e7856d0e3e53bc14486a28e3f1c7c05f95b11046073c9ca86fd0ada1524416849710c20dec1d088091016224c42488310e7e095c4358ac690632b4caca8abe905b15242c488b1222221141d08b1d04ae2c6a411c6e50c3e0c643a48780901f0bdc14281368e3f02fc0e7856d0f521a8c24b8a9e8d4715242c488b122220e8425244dd86be1c7c9a6831704fe36020a6d50b02990aee0b3802f0d4605d42b684dd26ee192c2a4858327ea125c04e8589116621f49d582ba8d4702fc0e787af0ada152435184970b1222c488883a1165d1a8e3d785490d4604841bd89e7054d059ea7381668df31c14aca447f84ce11fa0b3c16709b305d450c447f870a0d840e284d882cf539c05f85490b0611fc3d48933101e1be4090837b02ce0a9a407c87f04d62cc42a4812106f60e84153880f08f6125c4188907121618ac416821c8ff3203c483821c88ff15b44ba893908fe1ebc4ed447f8a9211fc2c488b1222254ac4bb479d83fe4fdc3ce46c784b231da33fc123024229ca32cc1cb119117861ad81c50d8e2a922b8c09d26e633ca294cc6f013a4dcc6b344d989b225cc335875d0e6a544a292d16b0229136613381c5070a0d843dc85b5014a249c1a2823b019a24da25ec107247d1246aea87371a4110ee3689376865b1cdc5b24315aa621fe4333865b0e5904c63878778817f1edc05f813117f902fe05f813105af1ecc61140bf82ea1ea405f82d704d204c42c183571196457c61395b109210b5e3d78c250263217409842898f522102098c583062a10ec32c832d0f0a004c2c080bf070e12dc25e85e1272a4ddc2b283650e361c7c387807d0cfe186c18188a50c7a41ec144953f02621d2c066827523fe08f416b88d302ae200c04e8882897b10ec32c8676887714944118659062a02fc3db856d08764ddc325809d0a921624459887d26e62ffa21dc56d0f6e0e1c2a493f315be15c45708589116222cc442889329de)) (q (ReplayFast.packedGroup 6 0x2cab5410980160422148c00b15c6042467b426fa3821b02132c00b17e5074e0058708833b093c1b5948728dd066e00581d683330d344b340ef870203ba0c4c1c506b617840cc81fc830702c40c186790b7104ce3cd8133284206c40d98007136217643264187838a0e0c4b987350267099c0e2838312e61e6c0d988b50eba07fa077ccbb0d0a32d2009ca8300262d2a05fc0cf0d3101464ff8654803f0714132843c803727e4009c0bd01722e5a005c7b70016007c00981330035007e00d863b003d004e009800b0cee1ca400fc0130e0e002e3d9801f00161edc603400b801603bc00d9575003e1fa2005c7b302ea007c51680ef017e006c005819b03a24e5437e95b1003e01440c381070b0a0dec5fa8547063256cc0e7826f0b0e222c0c482a68337007c40140ef803e177a05fc01f0549014615c801f91e2007c50c402f817603bc9ac401f805e066c134801f06ae05d4ab9819d094a16144d5401f9432066c134817506ae0c2c2cc80bf0ada0a4401795730566007c24e8051094a1624458911103a626aa185c01b033609a40ba8357005e55cc148837f072a0c0405384910616260c02887bf0ad10c2e02884d509490ace18587112929066e159856b03362862159c19b06f223c4159437983360de447887fc86f323c4317819b06f2147a053c62b095a24ac1d989950822018c05391b908464ed20cdc01b0f521d7cb07819a8f530d5c145826b0ce21c34a3689550b6a010c19f833b072a4c24371897d13d11d7e0ba960f0ebe1ea45e2475f8c5e583c12587a9094a171461845698ad212742c4462f803618ec14841b98cba1d7c0dc862e8d331a6455e47a380be04da3cdc26722751956557865514e9140651c92810e221402087c695021d0cce19996088923048409184908f2b0ee4a4047618d524da233bc7b317c5151e2a381f882671d8409986768ceb4c9433a477b87064aea37cc57910d91a961b08a228c93584445145c38a9e1be22dfc6cd12d916f61ac915e851b0a3465145ab867e28fa273c3830b79112e22584e68b47273c08a42ef8f0e0bba2c3c3590016555c3cd86610c4628ba02dc05b209207747b3405ba0b6016c849458386625582153c117054d15be30292908ac3166c2b0455b860619222a5c04126d114d6053815c8a5309545dd44518e8214a491e435380ca54a2164c45103962532106d3d10dc1004e009801a8417353c00641f38e6a09fc18b82c90b561aa418192fe802708340f9828b0026160c1a9820b02f90d4e1a9820c8a570e0c0d889c6841b177c10682a48a53181c28b45018e6a1f220f9c01b03e6160c280852182ea23ba28fc7b70b8513ce16487230e2614d418186a90e6a4bfa22dc55b15d6586422d84c30d510e4e990839289cb45c4948449787de438a246cf4b1e1e13f479b4485a11628dcaf34471838a122a231c25517811116aee8a5a8727011415f41f3803607cc1a9d4f5005d0c2e25686470d5213cc3ef424da05a13f486e42178d2e22f20f9c1750ced070e86b84fd204d05a620c8a11119d049e91081ae8103167c2cd875880271114009828d024e09340408519048e0d4c13f837d041a006c27b81f30fba05a44d2895f06ee50ec05c8c9b091a20340e1873310660c2c10b416983e648e42b193e90a320d4c13f831b0b4620bc496875f08c2118c25686df273e1e0a040c445049a049c1468013092e083400d8485010213dc0b481210ad20e4c2c3829109aa241a1c9c377054e11c43488392892f083425244918f522d9a242c20d09ee04e4242448d82420ddc43591ad13ea147ca3087a310d112164d2895f0172048429480d701aa1a447d1447186ee0a9c290886d07250eae3528f0e849b1114126802f0e52006caba826f0a3109360178127002613dc09c8445049a1ca40098121051a049c06a8f9f018202e424b87c51605093600d89752c1e13920f9c27f0636534c1be83530e1a5354396892c82d31c9418d835328f2044c7ab82bd06720a0c1ca9153255a166c3ac877a810309ac4a5833b28d9004e0e78491088a0a34126828d017e583c0f985bf017e583c00981690b0e3b8c49a8953010107ce05f960f002607cc4ef89770636583c4bb87a9002615bc5828aad236a17148888247116211c424241f3817e583c0b4854b0a8e0e4c1bc8c8a82d315bca6691111162203441980b92c1e0ddc3d1816903e611ec3d789db06361ea4b078c871b2e0eac31593a30d061e5437043ab8496482a126c01307561eec4af8ee3193614a4126848d0a5607ca1d5c0bf0a020eac52180b904960ddc2b794cd101a20cc90581870ade533488888b103e605a4358941089230a3409384910f851f2637386e90c3e1aa2248c7a9002602fc2808a8316762e5c1bcc3790d2212423e1c445024e139409380bf2c1e25d23d1c49d03e51a6606080b9160919560608ade8a57152c2a38dde892f25040608b008727152c2a38dc8851b0a341c98497051a1954b0787a2892f19541c4828d024e125c650428d8f520a3226ac6992a550a36146820d17ad1116093844485671edc26a428d8a560acc00d960f05191a6640381688a571f0c34c852a8f87006ca7a8a1f0f921f0a41ac9ff155d1e8e3d98ca4824f05d409386558f6e327c00d86550a0213523cbc5a726bd15aeaba801a824f1edc09381750ad51ca6b07801a8e0f) (ReplayFast.packedGroup 6 0x22cc4b387cb11e10a66490960f0532240c4f38906853324842bd82992b62242c49642998af60c1413c91b7101220fcad881530f960a64436419992da25144a489472abe202441594e726ee22c4325819886b309a42bd835912da23c446a88a686b3085c134857b2c1e054c1ac91b710120e743dd88bd0f962484434439d8a3a1ce414688290f650d664a289492abe20343ed88810f8d09a610b857b02be22ac084893512da46dc405914309b22a5c34688d50845085e019815f272a16f4180826906fe1864104960f06b21e143f48a132b621b943bb8439042e1a5c50a800d2be2353c09a9329068a072c068823f0e8211441ce8f21039e250c418873a942b057c3f48157130e2d84068950c94270c842de48cd90fa02742a693730f65213605c80bb0f790a9615288cc8d970dcc0a9884d03821b2a504c065240928060cd8a9a845f0cfc11749f38f4a21a224bc26722b50fb6ae1849707da3cda4bdc73712f510f621e89f3189927f68b8917293f330a44e1c12102462d7a013c9c3004e34da17ec59f05f9186e326861a93eb20ec18887dc93e71e2c21e8c370e0a2f9245ac8b513e31e9445e41db83b6411a4f6c5ff0e9a540490249e78f66245c14649e5896218ac208878124f6581a4f1c62b096218042ff8657102d1a7e31e93d10d3d276e3c282b28c3b276c30e45ef8bde4a524eaca9b0f6a27524efc7a51ac9276e4388045277927563d38ae8832742440c990888e5f402482581451e2117d681590a3028a3cda2f6c5f50bda17bc83545f5a1ce17d483845e98bca17a42f5906c85df1e648a582ef0e5d04063f7810126a124661b0958c8d731ae448c475f8ebe1ce44a14975906e092c417493192ea1fa2339c67312611da684d90a907e642ca35cc7ab0ed11ab694582048d4f42b435390c30d7242fa353d0ad0d4e1ab485e46a78d4e42b24dac7ab1bad0fb61f68f42892f0fe424b4477936a11da44bc9c7112d273e19894e49387009c08f8b84937b2ff41848bec936b0c4c1848bf685031df41408782935f1eac5d749238bb6248a4d6c68519a126ae26084c90229269e1c189a690e7155c43949a980824b8a216c42d1e3d269678f908907e242423a8c50b0ea2150a4d0d5c113f926765d394dc91ff4bd447f49998af2229a0b2c57b06f60b2c0b24995861e041c2e94991906e09a44c7c19b0fd126360ba851e92a305d448d43ab8756407a45bc12102462d8a301c4af0dd509de1a08001056d03160bd83570aca452c32d8603001a031413b460386ae15948a581050f321bf4325960f060205d428f87e9107620dc3fe882f2abe027412588b684ef0e3c1ab85652296192cb07878502ea0d1413b851f0fd220ec41b87fd105e054c1bd809d069a092c9974217802a04246f2813d001a04541ab856523fe233c4a8819b22961e6432d8603042e20da4a8c56506ae066c0eb914b0f32583c47b86dd027a47fc042800d00c6081c208490b84f20c148db8809107e0a66083856506ae075c3cc86fd05320d3441740bd906e02f43e247c38f8e0c143d942918f860c4c18882908f87242c18788bd02121f0c18989509307048428f497f8ba2175c375497d900e21863d287dc881b103401e83c68017002c430473b80161cea251c00b094500ce005803291ab002c46a497780162b920dbc00b036d21be005886e92eb002ca4144a9801612a24b6c00b15a9259e0058ab692bf002c66f4953801637c24a8c00b15c525360058da89297002c6dd4949801632ba4a3c00b19d525160058d389287002c69649398016353249bc00b1b3124d60058b069267002c6a2492d80163352493c00b16a5246e0058ba89233002c6aa490b8016360a483c00b18b9240e0058d0491e3002c56448e380163442466c00b19ed22f60058d16916b002c68c48b380162a9a458c00b18cd22be0058c969147002c6414899801631ca436c00b191121a60058c949077002c5f0483780162f42417c00b177d201e0058c469007002c61947fd801630823f4c00b15311f7e0058c148fbb002c62247cf8016374a3e3c00b1a7d1f160058c2a8f87002c58647bf801633223dec00b19991eee0058cdc8f6f002c5c847b38016342a3d7c00b1ba11ea60058baa8ed3002c6cf475f80163672394c00b15dd1c26a4083d508211c1e036805f08290c2e3e7912485670acc18547038cd6061a37fc1c52b0a44b2363c513256e145234cc73506060902344c0e71e1d19e62e692b08cef2ddc3d38b728cab35fc3d38d7a8c9b1e1c3c485b68c5f155c41d4617866247720edc2471236076c0ee8f648bc30f6c48285fb0f01177e12a896e8b13291c37e88af220e43f2153c2a70d8e361a2c3c4df012202ca1cec419073a105a2c2c44f264915b600594a28ad723342b590ed07ea433a2b5c3f92bd515a678b907501ce3db22a3c0e11f650926124800b0d11147e0058b2a83df0b040f744d58016569a252c00b1809127600587b11b3912464c580e301d63bd2124c00b15c62a9c1248ab6887b10f461c870117bd10f637f870317cd108e0058ab714fa20a457f4381a8d216da1bcc56503af002c0eb436b9e422fea14dc74505350c2e18587ab0f4e361a185cdf30f6a362a15cc7a50f62302a159c2b30f7a1da2159cc4b0f8e302a153c25b04aa3262137c565272a4ddc9d385bb04dd075e30b81d6854b))) (q (q (ReplayFast.packedGroup 6 0x515a26ac64d2b4512a679a90cd01d6421a24ec21712720c1445e44579ef203a4858445188a22c543d88ae888a31e943d58ae6884703ac0728f72882b42c40758f2c829b057c0a6821712a10fb62bf944887530ae460487ab18990e9654687b115390e3607080dd1dcd0dae20c83ed04910a46036905c827f00cc31d802705221fa44bb813f013a0c947ba4369882a553412443159e420922183c3a904910aee1ae82ba84930c1c1248bfa860f05ec3ef42dd8cb22d82124c7ab04910b4643584748493092460d42a58ce2180a124c2a505a20b743da82a5071218ecaba8af118f62df43d88c190492136c6c942dd82ee0a92168c2d10f623062152c3890d720a94013849c838f009c0e342d182ee1ed401383a516f9092697a802717c61ed4677421187820f1c2a59448841714c496f41ed8afa0842078c3db0b4e16940784193940e5292078c3dd001e00441834027804e1e2c35080f100324bd40bd831c804f1e2c35080f100324bd401384af096207b49bb86e502ee10e436c817b0f021d1c3028475010a3c840c941ed8e3a54c436c878283270b745fd8bdd105a2c82098ca71152a2a244ca8a8c804f1e2c35080f1003205ec078878b0d42006412f863b004e2794042935d25ea04c423a86e50416187c1ee86e90f0215ac123873305ba0dac1b48bdc804f1e2c35080f10032097c2ab858f0afe04e429b8193004e081c022913f2ac64ce4ae74193a5ca0b4404287830e3a2342013c8d30756009c4fc84830cfe2a5a078c19301e24ddc333865b0e5a19bc33684dd02621e141b293950dca1c3c30f820b04920034af8878123e207b418a8423121a04dc4d343158dca04c430f93770cce196c396878506ca03c426e866f049200343c081ed0c16155c2dd820b23fe05ec5d9826d0dd221d4abb858b230a0f720f6c1b303da027a124c0f1062a13749bb86670cb61b945b0866f04164e54387836503261cb4098878501a209240d98423121a48144d34249832613749bb866f01e2082c18a8b610aae03441b291ff02ae05ec5d9826d2a1a29c45428a930b8a2a1a0c9c17701e34ddc07883190cce196c39688552b6503c63f493770cde20bc9bb866f09ba192c3369399272a1bf425284d50ffa0dbc12a809d01e2238c466885b03260e32078c255023a216c12a830f01e24dc2098c4a90261064e252830f107504c63c586a10a3a006418a845726ee199c336866f0cb61b44ae081310e5a56cc3bc84510492064c3ef44578f161a8428e8019062a115c2c38a110822573c9bb45878c021b922c0c8a9290104c63c586a10a3a006432d881f0e5a04c22b6c035238d14769bb866d0952115c12f935d0d0615b49608581272a11440bd85570b1e15fc1f6851d1796303c5db85c717f51606042856da6ee19b49ca871d0e1e278c360451d94ee2dec59f8b79122e2cd2254c61f0dc911e67ef8fe51fd23f8c2548f8c88af1b3c9bb44518e3611e2211c38304be24bc9bb820b0dca1b3c0d99519047d0e9697a838917c64e646cd899508ea0e7625a825e86f30c743c042dd85ba346c0bd894286b3107c37c42dd86b20b745ad435982ee250a16ec2dd02be1ec41ac8d3085bb0e741bc82dc873b1ed46974379928612bc9ae8d251a4e2b3c2ef8c6086b3250c1ac8ce725ea0b721accb5b12861ed43d58d2f1a66192412f8d29132a34aa16ec7ab1a650abe1e2962107850a960cd8728853b01fc042806308210a6640985db1176137c21083c482ab1d6c0aa426f85ba20da12bd3550c2d085e3d287ad0031074e28f80bb0f890666034905c82ab1e943dd414d80321e2c447413f91321ec443440bd8c2e08ea01bc8110e6a283a00cc7e9100e066401b814d0aca075c2528a01017a042426a8a0106de006418f815504f2074c04d800d020a04fa0e9c11d10be1fec18780ed03a604fe09f884283a701c40828141001a3efc97c83aa82ab1ec449c401986de047442d830f0c764ddc9ca93990c961bf400c88b1128a26144994019a72a1bf49cc836f023a216c41f801901e3041c40140bd8212241c4a383092a4e216442f889d0ff602f4372863b2732240c4718439013a258c26c80f10e7611d423d93a0829b201c0cc812986f209a201bc8071402539c01b40bd82120a9201bc807033202f450088f7272a05f4084892f006e1b9431d9399063a21bc21c87810e8e181423a87690cae24dc39d814d128500de500843b125e042401b88f705220c7c09481d30ea6413c86090b10b8203847968015254e419402990c5074a48b41f2803f214d04a6084831f052204a40068581140224bc9ca88f706ca159410b80f902aa0abc13741558f0a095cb028155098e115a12bc7850d76161a10bc3650f0a085c1cd829d09bd085e1578769109e1d7c85d4129a72a50d408481570b020c7c14883650aca02d43c282170e66095cab78129002a045212bc581098228142a185150cfa05b404bc0970689085e05a82170e2a42ecab79135248a5554302884724de42dc83190a307ca23b210bc84f217502f60be80bd04d221bc23a8109094a0dbc26a838d10b221141328257107502f605a80bd070e5594a2b81c1042e09a62b684a4842f042418e886f1cde12941b784d5071a002c475420b86ca4f4c31d8987041506664c68a01255e201c2bd960f02a6085c1348359033246dc40489210532) (ReplayFast.packedGroup 6 0x12bc84584db048e21442d3808d09861c8422d850108b24f14211408d821a091c042814f176612bc8458851015a136c0a68423011a494c35c86cd07da04e40688583043a261c1d5421d85061c4c222414d810a422c3c3824717660c741418713029a1ba41b48c530472521492e8184829b23ec10586fa815b053c5d98085095e422c12380ad063a0c8c25086eb10a2189438c82112c2d02b60a78085095e422c26d82470846023410e8171029a15f405682a50c06576450680d1085617e431b8632854b2074a9c421d848e136c04284af0846053c5d9908b0aaa1bac42883ed241e512429b89bf2bb21c440ab84ee829f136c042814f063a1864794414f895e091c15293010bee053c31983230655053e12384af26020a942fb8085211604344088475029e1d9408684750c320214257908b11ce3c3c0918be8829f186434184db049e1d945e38123029e200447e821c8ecb08e43b248518f9221444a144db928a11dc3af94ef10de136c086886489b70e2c437894517d21864042824708ea048c78781390afe512412c8463038a136a4a2c4770ebe0c044a2872509e2460415e85dd0f0513c608984f0928b18644de838b0ebe0c0404295df11e230023afc75f17d20c145ed49438d721ba44bf8734926f009c43a862b2ac6191c4b28695113e49ec0d387210f2524d658f825b165914a658b80bb0a522ffa499cc4904b63022163c2c717d2096c5fa4923a9de2192485c247070e136c0b995110afe00cc48545698ad23c3248bc0710909242e437831d092123ee92b87750c6d0fa64758f3107d23cda478c3071e6123b607283f71ef523ae7c380e51e85235646a88e3095e091c1009223241e5432471c24704b212d4226820091ab091c8e2918123be505c25792bf08c502f616281c5017923463d88c48919b1eac61848a78f562cc238bc8a704b61c5a453cbff01762c7a38bcc2d01762cb2048c091114d12a612384a90e2e03ac1f590e08e2f3ce41f38f40831b1c5c0c647bb8dee1d3a231ca0304a505560aa87ba84b3118c12c825b1769118e2318c06917b1cdc39f8bf6917701041b448b38f5630e2454cc0104b630d2453c443084d22762be8f6e89eb082c21842cd80ae0b3427a48998906120454d488f800a0f1a446c7a716cd1ea648d87a50f5121e680f90a309fa42ea39dc4891535195632a87b50e7521ce893951090db25fc89b48698962097a14ec29d0835216e0bd87e890ab0eac103841a909f1a44592469d827200d4902869c8b8b05ec135c26b02ea2644123851f105e17143e248458f061e0438f86e88c7b21d4ab189650c7a1c7c9d147658d2a1d92421c217123520fe03f92a9119e268a416c2670c2e125a414c08506d51c7e377871e8fcb17fc45d412584f20492309c33b2a36185a308d27d047d16461b1899328b5012e2a9804a885b15f421693508387070c8634253980e2a341298bc884af0cec198825687cb0f9430943d187ca0f421e7c3e5079d09261f2859080f301e412443f787ee0922249c493049112262448248890f121c124447d88fa092224fc49f04910fd61fa824887e70fcc124407580ea09221f8c3f104910fbe1f7824887d70fac12443e987d209221f3c3e704910fe61fc82488bdf18441244587a2e2161a01bc267006d1586256856082df099c0b741018afa04022c9d325134115762ae85928a9717ec2a5405380a617ba33cc6cd0cf109de19b8276881b1744206418d90e600ca0b0c37102c105fe0bf818c8b570ce42d547df800a21e20b7c38302dd1f2e32687e48deb193437a47658c9a1d923cec7a51add1da63d887ab1b851d8e3d887ab1bb11d7e187830917b11d0e96c960d08351cee3d58de88bbb174446044ed88ea56c42cc442d8aa615f428284c1277a18142769173000a0a6205fc249085a468c4d24013817e004a2b5c56b2151136691584c10bb90d7e284957680f70acc6c3835f2a0a202c8a18a011156377426c8de70afa01ea1afca9b17c60dcc6c395052222216408e8247061220c46f38a010afa15ec453873310120d1c13c85570f0a0b0c0a9815f054e55d41d6879d0a221454331806d136e04d203dc35f1402155c184811f1156452c2c78ddd0c962c442bd8165111a01ec0828249001a12ac04d8dbf1baa15344ce473988ea4e142cc442b80ca10aa394c74313950a3e1478be28df307141aa837f0689125624a85428dcb03ec09a874b24091aee20b836b0956081a05cc0b9138a2c6205cc0b901762f3a342c6851525186603d824887570eac30c42a386ba0a8c0ae45478c1201bc47d44918922262c2a38f168ad3038c77744238ad2108cae945df8d7603ac0728f808757177c1d546bbabb624f235cc36926621ba21c6cd6b071a537c7a8468d865a3c22343c7b1178519be5dc866784aa2ff232dcc0717fa2c7c4cf8bfe8caf28845228a808c931a1c4d646198ec60eaa2c9c71528e915ae2c98f3a883715ac20d82488c17302458f889b1801177e0a181451e05171e9118923078916f6350898e8b0f4a1c948823a879b0f34124454b8806473a0aac15512bd14763f4817512ae09a2097c38722e227f42b882c1025d13ce4bf83c883e713cc18b820b14160a6c0f944dd80b62ed226ac66909aa1aa220ac64722a905360bb814c82e31d4c20a817104aa25ec5e1414d8d42053226dc387103a)) (q (ReplayFast.packedGroup 6 0x2ed409482590076051418b8bdb028630042a781070e0a07e423a810d17fa215c5ff414384d204bc5da80cd162e04a412c8bb3048e2ffc0f8880910fa51dc337810d014e11d40428619028505161348259019a2c5c097837b176a04a45d9803b048e05141078bff03e2202443e94770cde12bc0dc96170f920ef439a414598020514399874b05a105166008145021a2ff43c0862b2346021430c88f0828b0e0c23a943b1012224c2e18bdb06ba1abc22381b10d3904be3d5812984b204bc12a8128825f033412c8269176600ec123812f07063004605802711560c9431d8365272a4ddc39387150e6a1b040d9823f047a1dec19f822f13da1d3401a87572c2504be26680cd04b209a460580270c1611d44348619010a133431d839b025d050e1e685711e6d04a65e280270d0d023630c83cd1e6d0136a2a81868077023401d80af0962118c12c81c5048e0134094857f02e104a60a18129064653bc057808d007612c44324129807611ec04680af096204a404d89350e2e05340ab8144829b01c44ae41458076023405784b104b2050c1ad8129009a118c0e282470b1a0eaca2b8339056e503c8a5886482870134046803b015e12c42318259038a091c18e875f0b1605c438b8fbe82530134046803b015e12c42318259038a091c094831d0ebe162c0b8871714660d84b0995110072095a094c08d007602bc258846304b20714255824706b64afc2ac8329272a1bfc07b823f2a1e5432026c08d007602bc25882a50252023401d80af0962118c12c81c5048e05dca8491972ace233c065808d007602bc258846304b207141239509119e05dc8cb95670ab20d6c10484ab065207f410185d928f2162c9ca800105464ac433d82350b5a18fc2a184cb09ee050c23b8783080617d42f6804d07a221dc413814d01ca051499a8f5a829b00ec04680af09623c3c1638f1482873dd40728f288253023401d80af0962118c12c81c5048e033490791972ace233c1b080cb26ad03360bb80af825223ba01dc0af126209a40e2803b121605f201dc0af05020334931803b103a055c46940cd815e21bc1348931048e03344678281084503360e2886f000e0014907814d08ca0d840fe40af811a091c0ef8de512d611d4a8b80af00fe499c003803d02860334950920f070e0cac12c81c50312139418e875f142221e41d7927d22750cae315894f10e903364b581df015e499c0a1926908ca01fc6f295170656465448c8185063a0332195c2470afe05cc198833b070e07f45d940af83be37944b5951708ea0234123800500ba018c057831d06460ab40408775041625648fd858f0afe50c41e4832b1fa203a47aa94850162128412c432b848e02e42388528855b0644071824d849a43d20c8cfdd1f3e13f47e540af83be01746f2896b2a2e11d40468247032203340578463038a242c38b82ad126906464b5847508ee06420efc96b03bd0af6503877525220daa0efc247011a422c0ef8323057a18ac43a819906d50af60ef82a586460a0e491831c83bf422c01d881d0ad506463a988bd1f8a038c858414388ee0c8c23a8753117a115a065c157075502be31588752ac61e0440887e30e3d00ee07180e908f6091c057886f0ebe11dc06580cd007601fc467805f1eaa3e7c0a181571f2503360468247176624dc12c40cb88f6091c84585df02ae0332057c0e301d202bc7df92631ee902be0758f28811b091c04284db011a1864057908b019606442118f27264a3c8c1f983e71e564bdc7924191863a06440658085015e422c046861906ba05dc0ef82831e5e207478682a5060e2fbc08f8b26854b2c8c08f8bec850702342498489183906460c8828180660c720c8c0af011a186426d80851e4e124c244894c81970214057908b09b6091c06583230846055c0c8421d92fe57ea0c8c323019b20741d540cb810a186426d80cb063a3ca2065c0850c32136c79487250516133404695bb015e023430c80851e76127c2498667019902be042808d01960c8c057831d1dc61c94a77819108ea18645f48c0b09e2048c328922302763c3a0c8d5bb0e4a1334145861904b60954066c75b1e923c442e481911032205446d88c70e16165437686151e961dd47a140af81960c8c18e94ef011a186404280af019a09540a788f10a4657041e08bc50e4619420a7c7ab184d0336057808d0c32021412380cd0b2604be4788bfc819b1864123866f11e216148c095c109b902be0658323015e22a2065c61909b6021479440af804e22cc60040ada5e61b4c11f408d89b60214123808d126209a40e2817d0a3a12e4056408d89b60214123808d04b2118c0e280ad011a09642aa80af0162096423181c5048e0ca2057c21d064602344ed863504b2118c0e2855509b6021412382810afe04bc0b880cb019a02bc0c4814f23be238a057c387225202bc22187672172150ca6584c508790a06046821d0c6a24cc191858904b21c5c7ed84d70162021446a814e843b023412c8463038a15540428247043a122c1948280843b0234058825882e30e1ca2b8172829f23ac47683e8829b108c0c4831c815b122c0588422811b021412384af21160234998810d124902360a78085095e155426d8247015a19a4336808d064605c4211857d24a61124a0784d50b4e0974395815709520af421e408d815a19740a78bb3010a) (q (ReplayFast.packedGroup 6 0x37c0b188091126170c401855f06420df20ebc31903ad0c860bd861901d612b448b40eba5f2039625b817b0c320c844c78157003e03ac84680e51eb90df60b8835702ea0df4504815c896f05ec0b880730b3205d44c1419b80e625f20b8c4b702e205ec0848175241e03542d8815725f20c820b8c07302f6042441d81b90c3212dc0cd807106ae05d49079197095a05c42b184db022a0c8497c815c89b7130426d41718f8a1ff4241957302e1136e1d98527082613560349178896f05ec30c898f0b8a007c48b437d80e254320cdc17b0372066c1be43218c3206e419084ad803e263a1bec0710116245c40e832102ae24f4075c0e701d63dc2190c071146a03acabb419b82f6263c0ba819b232e20740bd8109037201c41ab837d0c3212b4315832113ea032c21144ad8ac60dac20d80690766463429a419b82f606e448b819b06fb12b430c419b82f6066a0efd5f10269022e04584b683af01cc0ba898f005e1ea2062c98f005e147a039c1d702f604244c783570f16077c9bb81b906fa0e5406285650f3217543c284e70382583c32581750a3e1ff43e2883b090601ca25cc5691e0d075e2b2817b03ad12ce80986c3202d12a630c943c894b1324218436386c64d848a589930dde272a250c76913be358a24ac64914610b9617294da892745cc18a448b8f6a2a3223fca9b0f4e2a7a238c7e310890d66555885b0f622a8a1a8c1411ebd0c160bd802e83ab11ec09fca9115262a1c5128358805f00bc2e2800b119600cc045960f116900be2e2800b1196022cb0787e9003e11ec01787cf12a6186405d81f106222574405809b100a07540a8402f8b8a002c4658860801700cc045857b0fd217140a986a100320dec09f8809001651b40e0883b02ce0992005c7e90af60dec09f8809003e1864019808b08f6002c4518907116200bc182955d013607560828357295104fea3e91b70f8d002e350801906a20dec0198153027e002c3e6413f8fd2007c30c847b027e07543e2802f04c904fe00f87e90c32057c23d813e88d70c241898d4288cf1b4c36c90da88b7085c49c4457838a270411d44499e7624bc78f44458f7a120c3df44438f6a2a6a0bec3f102f90e063c68380887b4a1c1b5439387260f2207fc4e301fd025e04b84948857564454643f381e61ffc44043f182ee0fb64c7817702ea12941f68807004e1ec43ee43ed8f1605dc29043e9887e011427095d887a3001c26089ab06ba0b721d7c33123f1006e3d2801a8703435487483eb1e910b362f982cc84c31acc130435ba1923cec1f590dc82d705ac844432987f20ca21a6c8c109c2166c195c1f9001e45ca194cffb028240c217bc32905ee0fd41f98f2a8653426479383f721550bde79183f921390b461a386bc856f0adc7a242c7a05640b41f78f0e85730f8c94382f6856f0fbc87242a58f6a26ba151cb1f0f6a2cb214bc59b0c521e52140c9b51ad909f68b3827b920a4b04789913284df43dc87283f11e8909a62be8741117e10c212ccf4504af43441fb90f6812f025c2a142359e8a43441f590e4845f0fd48684203917a26220fcc59d077a109a0f2d081211a0fd478f41df8b7a00620e9c01f292d06e62e2819a82ff07141c1911b0a4905ae78f83eb210105361989264826711a42358fc2815f198489f408b8966007e057808b124212c400f897c811712c4256808b015e1fa40ba851f0ffa1f144b7882e803f12b425880330fd202bc2e286a1004e05d41ab88cb003204cc1bf915f003e0c0441d851f028a002c132834f0d9621ea09fc1d30a3e09940798373023e05aa099c47b0ffa1f1428f8883106d007e0ba801f0d9e077a057c4b1094a02bca739216815f02bc2588033095a022c0998027064a04fc0ab813d2b1504ce25888ee815f12c4252892f242d02ae3ae8380811702bc12380ab09621fa4134851910760df44ba84ad08f605d41ab851f11960e540b88785272a4ddc2ea864b09ce0704039c153105e1ff43e2814d069a027420f81f10d1602ec34787a112ba2024039882b0f9a022c0f2827d026505c60b081b90fb905864f988ae828b20bc3fe87c528ee201a057c0ab028a12c4057893110fe24844be40af848e11fc057413384f605fa057c38306c2071409940ab896209942588033015620ea00fc175003d02ae25884ad028a1a8400c80af02ea02ac3f4830504f20d3c28f811f26b20dcc0b08809101621f44248171059e06a4137882e815712b4258830504f21a8400c834f040602bc0ba8033048e25343db81f90f7a15441bf86cb107a23cc14b953d26f2062c32588a301560802101c4b1045e080c3e2422f89620992101c0af040612c401987e9095a240c350801902ea249c2bc91b7101221f4a3b8907101a1f6c0a28881051a007e1bf801e840712c435080190e021bf40578175040618ac3bc87331332147a101c4b10fb907e63e387b30f8609e41a78160828b1a0c25887e9095a11ec0a6814483bf16e4055c3570b6a071405586f903fe06942d5859f23dd051625881450a3d05363e2814d0ff906e640387fd0f8a1c0423341899236252c3d7814d883e05320a2c175028905c63e294770ff9051636784b1028905362bb80bb268e07c20a2d37711dd02be25880af0fd1050e1c181c52a8104be2be960a819b04bc094878b019a0ae460440cd819a2c5c134812f06f6) (ReplayFast.packedGroup 6 0x19fc81241458016050c05280c500660c7c0c1878502ee15640a2857d07aa052447489b7026a0d8a0a4c00b0afa1e142ac8573098215749d885430b6e109433e414580164d7409c9155075600144c385730aba06940ab85908287002c05280c500660c7c494818326ba050c0a2862d029105160058143063e24a49ae85fb0291050e0058361087211542e34033814a00cc005862f0c0a17ec06283788067002c31785a503064e6421c855915424d8c9ae80a5018a05dc01981670eee17e44e68143073a04e20a1c5170bea11d424683eb038500ce005862f0b4a4ddc9cc935d014a03141b0817702860c7404295370c4600ccb09878103ee18420a1c015273201742a440a5801607140bb8383014a060c0a293990c5e10e40a18015241e09142fb860102cd05ee30c848b11c9050e0058145014a18bc0c1939908724ddc25e838306c2071447f89bb2c2607dc11e9171028617dc0b341458016029425e8383038a00741b0814502f6584c0c78065064e07dc9bb417b80160e0c0e280a5003a051417684bd26ba0d842ac817b086a0e5c2fd824524ee1fbc177417b801605140528183018a12f40e2838306c225cc0bb817b08aa15cc0d2800b23164d740ab8591001605f425a93610d760f4c450417d8016106c1b585c705a622820bdc00b06c215641774145801602941c18361038a15640a2891902220bba0a2c00b014a4d74062832505f610dc0dd83610f0a07141c18973058605dc0e8814502fe15cc0d2817b0b22178c2ff888b048a11d446782a30242402c8108f09200a1704014417b82ae051600580a5018a0c9417d81c507060d842ac8145119e17c41224145801603de1b080cb2c2502960058383018a0d840e28559028a584c48c80a501ee0c940bd82670476498c18580ca82f7031415980f78016051438683612c2602942ac89190706071407b857d025627ec3a58517140a0f54031845700d219d41338245096a4d0420d40f780160d840a2870d2c2607141c180c501ee05ec0ba94ec82f716a433c823c81ef002c0628559028a246407b807f02ea050a0b8c2a50ced03de00581c506c203140a2870d02e2477cb0980a501ee07fc0bac26710c905c61b081c5070625cc0b88267006e007c2c3831482e303144324167882e0c520b1c23d033208ea07bc383038a1c0c0fb80f722d208f20aec7790e9205720b0c5cd120105160e2838306c225cc0628157028a21920afc913056a1e0a0aed17507c20c520aac00b0ab211041314151838a4d548964149896a0bda0a2c79b0e6a19ac3dc410980160d842ac857d1356272435640c582f6002a019c4a7145d00be1e6902a80333c7c1f7908880171fa400587dd0f4a05d4403400b8016263c0be826b11960992005c3ed0a3e1f14084883b06e651f44058849131e1a84161801902a6202443e857902fa00cc135802f06fe0d5c1ca8301023e05241f680270016031413c810702ce0b3c0e081a910e608ec40e814510063c344958488805f05c40058975131e1a840a8801902be0354426817d005e04241358fb502aa05744a487bd088a0a349ac8489101246cc47a864b014e25a4496415d931e05f4017800b06ee15eca66880d106620bc4c7817d04d6482c3418033292e02147794155931e1a840a880190f1605541bb898f0d4200643c581530016042422d857b02c227c419794cc82a3057c0ba817d01aa263c017800b021209ac0b188d906ae232c0aa89f506ee1f14a3e8809101621f4402814500e2158c0ae810502a105d6039817c82c7026c426800b131e05f413588cb006605544ba837701da1f14a7187f6811719c44aa80b108bd002e005898f02fa21fc0cd400b82c6263c0be826b02ea06240c5865f0cd61dac005801f0c561e043748779071e022c2db881f13c20b4a045c5a70f0e1bcc4f4400b8312263c0c5876b02fa09ac0db8779131e05f41358109031606dc04286710cd61a8400c878b00161e4c22a808b078a106a005c17d131e09ac0c581b7010a19c40ba87110b26106c005851e836f02140ba861f0fda16fc06a8484831706240be8175131e0d54084826b031606dc30f86250eea1ddc4bc833f039226e20dbc17d131e09ac375800b02e1062e0be83550212263c13583951d6a185ca4e851f005e1baa0c4c17d006605d44c7826b036e04e40c58189035b007c0d6418b82fa05d428f898f02fa05d40db81390316007c084826b006606e49fc835503ae000c31586e90d0619c432581cf042e499c0ab806308f20deca1d880911ea0a543fc8946852b263c3508019069e0a4c3c885510ff9085e0e7898f02fa09ac0198175036e04e40c581b906aa0424309839506020dec165943a83af46fc93181fc8373007c31586e90972066420c418b82fa00cc0c4c0851e1d05c64c6817c82c7058c4c786a1003205f408483ed13e20d3c24e878b04d61c344aa895728da04140c581550382116c14a81531085058e22d821702fa263c350801902120fb44f88279006612740e8838912361ebc4a5837b0af6047ca8280bb09061fc440581892a8a212481a82ce81d725643c040e58246223445b403382f606e40bd8171006603940ba803502c60df409c80710642055c075958b03ae245a1bec83b100648040838fec864303942af837c82c705c40ba80e500e616640bd851f0aea201c019883b096e))))) (q (q (q (ReplayFast.packedGroup 6 0x335a142d0e7050a434a15ac7b11729026604c909084a3094454342b38c320d62157c2a500a6221a152d1a30782102c1e1859b285a0daa14ac48908fa2a42146c3cd21b90a26042826986b609a479883e71e6d0a161f58f4684f302147a5426b8c3e171447b83a884d30d6c1f783f5218d09964a08a9a84c72a6c61184831ba9097e2db87350ab508961128be883ef18d41ba81f70935097629980fa844b1eac5fc421f822a03ea10bc48f18450846243873a8417082c5488c23091e3562105c20b1536120456f420b8932120c6b6420597ce1eac5ed42038982218a0ffc26d0fc507f646c845083ef173c267877c8017453400541f38c7a002a0f7c431001502be057800a8097012c00541ed913a002a097c12f001507860f9800a83af151c00541c3885a002a086c10d001506e68a7800a836f212c00541b5923a002a0d4c20b0015066e108800a83170abc00541018202002a0c4c61d001506160f6800a8307183c005417f84be002a0bcc603001505de2a2800a82df18bc0054161830a002a0afc7ef00150576438800a8047008c0054151ac26002a0a2d449001504ae8fd800a8247454400541158afa002a088c5530015043e2bf800a821305e40054103895e002a07ec4ab001503ee2c7800a81ef163400540bd8b16002a054c559001502962ab800a813f15540054099a1020fdc78f405da5224a1c11f405384ba002a021c5fb03dd00ce268800a80531e1422840218f121e140f0401d8016512425787608003002c2ac8177038a0d840628029003a010c8ff80012c26063c010838312e606cc142861b068a14fc969810322ca3a1c9fe81ba80430c7409c80ca80030084062800100860d8401481c500660e0c0d9916b031e02f413386a5056500ce010804306c200a40e2923d0b4e4ccc10f815700b90086062800106c20d0419e815701490006005855906c2010c8ff801d00520314010831d06c2071404f81b302ae193400081c507060d844b9816f040a19941d885d70baa0572010c00b02ee007402192050ab20d848ff8029018a0714029875f070625cc0d9803305d645ac0c780bd044e00840af82048043002c31780990b6e008408880fc813317342ea877e80670d04000864d05f2133c01983610bae032c1024053801605dc00e8043240a0d8406284750052071494388790c0e48f474382ea8087010c062802903621d7c18e81b500c201ac0378011003a11d41b080cb10f202f43ac910f0f0e087a021c00b018a00a40d8831d00c201ac07b401d801600a406283610ab20074b098919254e010c0d8806b063a032a021c00b031e04ac2648268803b002c014801d000a01bc03589ab086100760058053005203141b081c502ee063c05e8267044e089407d801d022a02a447f8108803b002c0bb8361018a00a4029818f017a099c112857d013203ec0e2811100860814087821f003a14fc3c382690a2a14443c982e302c21dfa087c1c5040a0264133834113d60a1c04f81b30b2203f63c9877c81f7002c04c80a513d60a1c17481b30a0a04540218591056502f61b081c502a2044449f40a5838a00741a28001017902660e28607247a0bac3a580011362276a029c029018a0d840048011099203f408580fb013248f4052874b00a502f64d882b2814b002c2be85148133002c2be86070c12146a029c1c5247a0e0c4b9817f0c36276c33582670b6900ce9438166805300cc01480528067002c052817706c203140148033017a048c2ac857d0b1e219400582670962043c40e920f075602640a2410f801612c4133810d038a0b1411f81ff11ae043a091c00b02ee029406280bd006600a41b081390756055c1d5815f1362219205ec0a5018a0c7204cc00b0b16055c05e8571103a135c4d5851480bb07f4021815080a703141d44039a04e40dc2698fe68067002c05280c506c205dc2ac80330072026413391ff00920174031875f063a021423a887924fa048c029901a82470a243da88b680a717b480590231f3211bc1e78877104e014a04cc00b018a00e423a80a500660d840e281770ab20c7404291ff10e601740318613047e048c0ab8099007610ac43c927d0bfe18ac44f417580c64172091c929028500e600580a5006615642be8123007226ac28989b30b1d048e01480c502ea048a0bec65b1519048e00583612c2605dc2ac94f70e1a15f40528033005203140e2823f04764c7c19c833d147a150c0318847098e145c89a831d010a002c27a840f096244dc0f54033801605dca904029801602940bb80330052048c00580152a4201fc03183ad0861048e0058015018a0c7c494817700fe018c0a14029801600a405280c500660c7c494818302ee048c0a14145801615f425283ab26a204520a1c47502721d4c43c412380164d742be81231f4a0eb42884123801615f43c2855902ce10e43f795390ea2003c88c4029801602940628033063e24a40c1836126ba1e140bb81d10ab20f2c0a181230872492c1dc83fd005215f41ea84c10a8645e40a2811722c2584c2dd931f0d4e2a6c6118c2d0fe22cb20a2c56b01960e345488a9b09022a4a014c31f125211d409c8753040600a485985eb20c9048e0058143014a0314019831f125205dc0e881450bc6166c2fd860507a611d409c8029875625c4859872f117a17048128f2d20ca048c0144149921e) (ReplayFast.packedGroup 6 0x1c2493383e308ca4a8413695650ed6273a069c1930e8e18ac00f80d30b3a175c0fd40d38326043400f80532642087c3158747072217148ca826b0ee629041e4836b01a601141f195652b7e0c720c9c62b003e02044ac8279021e05140c18a4103260f2213cd23303a6007c315807912b2020413587730352465407d826f140e529413c94c704d909e61e493c509dd09be0d4826d063a256ca188a4084d718ac00f95630f0202a410f80fb010248cc4ac847100f2028c136405980b213ec2518fd483eb3e6c7d18fa113b23e52051c6e100f2256c05181f5040e0542131cf5906a23baa130d5630f021d242c0425d8f5620c4565425984024afca284243959a1eac56d41ed951620c454440898db6189430f80890a7207b211ac73504be17f4135823e845f0dac312861f0112097c5d98018842f09a44d4836a842b0454363420b95d2194c551413f827e29c20f6c61f0dbe097404441e39dce37b478741cf890611420e0c7530bfe1d3c37b82f4831b0a54093400b831a002a093c47b0152087c062812717fd05fe0bf83f116d905fe6b787370242226c5d08d670302202c455939522861f6467986fd0a060c443b783cb02ca1834038836a824f073c083836f02fe07b4b018809222220ac42c87b1160636b43d58dd90f0a539c1b29377190a192c04e82550692511c9c881e3023a049c66881c11192343a0f6c7b107e22e520ecc7ab172d05fe08380271199041e0cb81ed020e2a6c039820b02fe37343d8826329de4e641f88be31b8e26545c9417f832e11ec0bf410783da085c0ec82150932065c052847b020e087c54b410786f615ec0a9849928761eb44048b03112653bc9cc9395158a2bf437e854d020e090c35f4217832e11ec0878176842b2a440cb80730f6a082a0f6c899042e2a420ecca7b09322e020d7c74b0309065e0cb8899035e03144da820a835f065c44c8499160a1f04062820a832f308c548848f0f4e36ba0cac0130f5601420c4c4c30dde06da02bc5e70c2a476c02b4147828e19520a5c7ab1505051e0908170809f013c546808506d6051c941856b09122ffa0a3c6190f0257e4604404f87e20214546861902f230240a3878102ce2c7c9418f0f009e047c3a58be8828f0214546861902f230240a5814682f33d0c3b68f28829704543c087830e8e1d2c96d85db0c9a0eac90f8298828f02140278f0f1c1e3d0c7948139006a02f43b68c090f021e0c3a48298828327bc40d819681cb0484072411b84ea244413940df8b8a05e206cc7850751028e95e827280f317143744075824229c202dc33d073e046a027cc0302422c7a015c02b004a013c1f790ee805700ac01282b721bd013e0158025056e3cf2012c02b04de00ac11a8025009e3d14012930d2302028c02d82010565013e0818634804b3d1401285d10bf219343ba80bd009e42d40a38ffc804b3d1401580bd00ea3ff49868f89004a440c03c91812346416c26681410eb61ddc88086ed029501e607b930d1f123b148729103020610fc2a1807902be54c4262873909fa40cc93b8fd701b211fa03cc0f700ea3ff49868f892626576482d800700f21ce428b92591fae036406f8141828e42d206fc77726ee44044ea829306362a2203cd5d90012174427b84bb099501d676280bd009f0fa42ee402b809e0e9c12c804f0bf60b04b06811500ea050407b8ec51fae3d14b06811509ee4c148b385fb0056037c83790332126152c36f905b0c6a12d42e5875b00f24ddc0f6850d2206015c16688210dda20548808195051628a20a0c0a901f5022636a825f015609b203ac0a9011201d48b3804f028211ec36986df152202b418381890bf60b047eb960d22ce13048308ab48313013c7628a91060e17ec8bd800f2c1a045498283a7079614542a18733083a109c42e87710e9613ac5698afd156a0dc434885771111050610f960c811301d4086960c80eb4ddc23f404f80ea43dc868804f00ea0224b06917b000a57640f6843f00a501e608a872908424e6c26785b6809f01d4044807922ce030c86c90690bf645ec98282c11f920504027822f2195013e02784b50d421b7c233908501be4f2413081d10716353c84f8f7d261207648294141a05205047fb40c3910e045410a818b000e00148b985af0b360f0426f818881133b3474e85d1120101e603a8f331e9a17442fd8079285a0f1203cc09f0ba2384cb06917b022a00141e381ed087e03ea03acf45035e186403a807907f243bc04481151d8a459c83780c3042a062c7fe8007000a05042d780f7230a40ca10ac34d0fa5030e08a84f707f243bc7628619013e10fc08185430a1a2a6c28491030bde40cc16681410dda3ff496d9100811346f483785eb1e26221c41c92c12066113c7eb90ff1f12085404480c284af0f741ed859b111d06be306825683031d8c3ce8d70818f3d2c063818121ea0fd415790d68303186454880c725e6583408a84b511ae16848b384d90dbe435c7d8823f060e2ad2063c27921d60fac0c083ef21ae42ec87a92e323464c342ee800902be235c7c58fff220a050481c87eb24ee41cc0638fdc83030fac0a390d70bba3ffa093c46b1ade0c3468e411b864a271c1914119855e4b8c1b5401980324232061c0c30232046c09340c383021f543e888250fe606bc08f80c285971e142a142c39976333c5a38cd90b2e)) (q (ReplayFast.packedGroup 6 0x5643224031803e060c08780a700064fa402984ed041e0a5c315802700aa1cd402c836108aa0a74103815100621f943b987e30392091c043885500e2065404d810f040a028407693ec81431fdc3fd911110be4c4458f836f0239021e29d82f105da0d12018c10f06c218ac00f829d040e05440e8853b0006009c3ad86a10f024c5404381e705b2043c06a80a301424fb40c98249118e20547d480311159028e08780d508020644050c10f0329021e31580d5003e06fc1b592a9016e064412695b5055a049c0608a8680b3009c136869f0359015600f8183021e029c9f48539041e014c14b862b004e074c370804900b2000409d808700aa529410382272c8616cc46f815080b309b422a80a3053901563158027003e0e0c000813b294a0c0c41f843d0489012600f862b0dc2074c3a4872d294a02ac32080e904da0e0c12292a7087900f601e80030c56009c00f80550b360124ab1881706020c5c3a582e705c20b6c2cc8059232a520407d897f0bae14ec12386e113d2486435e88a680b318ac00f810f02e615bc0b4404980aa166c02483f10c56007c8ca821f0b01015602480030c56009c00f8059232a03ec02a85a70e92205c3c083170e61016600f81a90c56009c0878385277603ec02c94a51422169c3a49287102e111c398405982560a7202ac11529610126001862b004e007c08681450ac214e402a403d807a000c3158027003e02a410f80fb0b3214e4024856100ab256c39e805500b2205c39885a7050e02841c180d306d64a9ca4540d383ae455403682fe814309b41c840598e8a1d2439680a103fd015605480fb12b60c5c0f0826d08e1012600f80a901f6159c10f83f1000618ac01380590092015202ccb771aee35946b8815303e212fca1c405587e201545b58d5b19e20dec45c40558aa2007c05480fb0ace0fc402a8b6f1ace07c427c8809196e21f4000947718dd015625f8055169a33cc0a987f503e101562e1889122220e8458f4049862e098201ec0370006007c01e814512b605140878027021a166400f87ab16162a0c5828aad132a208c56581e1157900f6013801f01520fc410f85991522009c3d58a831616165c5824037818a2a32019d19501f5000e0628003003e02a4546802703520fc410f85990f560dbc56d8a830e7e0c24435825d28622c2a001c01f000600b6054821e800700cc01e82090c56007c01b808112b2034c1d983b701c6099c8e280e901c2100403f92a7000601240a0828b005a0d740ab948513ae1b8437b8734805b0514214862b0eb6007c35093690da200b47c08f551f0e09242f488c50d3647240d580551ed100b6016805921da170482c82488283009c06f81ea80b303740fa80591f9e3f340b68fac81c3007c315803d006600dc4ac80d3076e020407180e904ce47140a2810f004e1664104875b0d420dac503928722aa227c3aa87590092037c37b835d057e055c9b486d101c2050407380dd1dfe3bc477e816d8bca0e8c1244141803e357a070cf551abe03847708eed08da270a074c56f119e0daa071c145021e18ac00f803712b206b40e9847108b2036c119823910e60af206dc14101b63e040718f5481b7036c0748fd0828342347b880dd1f6d034e315801f007a00cc01b8959010206a406981410c8e5294a1883c88283034c315801f007a00cc01b8959010206a401382670276227c3aa864d0eb252949f0812b07921b84277822d0446497209dc6970419034e315801f007a00cc01b8081004e034c13380df2ac6227c891820c81a718ac00f8027035a1f8c0008680806f18ac00f88170f02021c2ed8037294a04ac07d853901a65814203872101be1f8a069c037102e176c3158781004e166400f80a10e26034c22c80df03a603e40cc824d016e03a4091cf8b03463dfa07cc8d908020ab405b40df8b8a0c72069c62b01be0c72050c6a904bd00de3158781102e009c00f85a70d2e00dc03c86e127a20c740a284590556274408780a0810f18ac013801f08361044a40806302ea169c370803724ce4f440a28539024500ce01e862b003e00cc09d8139021e05140c18087102e581414e4087810205044ac40338c56007c01983e3291100ce00f81a90c561e0440b803307a6034c20d80872a41034e00f81a900660f4c40b862b0f02014c0869605243e021e0848387063a069c15582a110cd00f6315801f04d6034c40b80870bb600f41b581bf0b8a03e40a0821f07a646540b6831d0f1e0a843e5826c81f3007c069818501f1050609d81390256043c07d40f9804e18ac00f826b01a6021c01e836b037e205c2ed814101f2529402283bb0b4e058439841bf8c56007c4ee81d28283007c0698817010e09ac2e2814104d9064e7a190ed01c23f5203bcf0f01c23e7a018c07700623c0a0a0c5c50bb604ac07d895b080e0c7201ec8170bb6007c0d48027080200f4019812b0b3203ec087813901aa0ab405b85c504dd021e069881704d618ac3ad801f0d42106c2088063010e06fc0c985e307a6180403c81d324ce4a84136831d253a000c0e8828b03f605042e091cd23060f920a0d0cf21da10bc0a041fb9ef63e1c7b58f5f1f16172c02b41938c56007c208841b00c6034c40b826b072245542e2821f030a4654136831d02da1e3c39182a10f95034e315801f0326087c3a383910b8a4654069841b0822) (q (ReplayFast.packedGroup 6 0x24bc1d440298a7e14c429b80f101320b5c06883d10052539c06683a4805300ec228402180ca00bc01084c109c611d4093801f272a01d4228806d0c32021a010c0bd02220194004812700a6040c00f84eb02ae044c2a180010f0a00a401084a10c3200ac70384331bf1019e0ab89150cf900be0048111024e019401784eb003e02f48e085430f0a044c3cb9159092500be00f84c108ea0f740b386d9005d01960328009024e014c081801f00ce020404686df04ce059c8b38f1300da14248b981150b4a02a40498757012202cc2a1808f067a0912049c0a902a245dc19883352afe0912046c053024e0024033808100ca040c00f8353011a03448bc91f1232e559cb21809307060454101823d13fa459405f81b302ce144436c8259098e033412f9377019d02360338053024e0024040835300ca040c00f823f05ae059c36c86b7011a0cc41c183af03be0542040c01f0da61a5c1fd816680cf002409380530206007c05e80f70102019c04d86d30d9e1a5c0b3917307b6459c4c0800f029a190c0a885431a9e131c000945504bd026e0338103024e02041d580650012014c00f823f22ce059c2fe808d06620e0c0a8923d0186353a046c49704824ebc19a80b302a1019e09380812aee0eac032800900a6007c04680d30136459c033816723e21ad436c85fd001a0804131802b019a489c0ee83811559034e0938009011a040c04083ab00ca0cc40a8875723e201a4061c053000200240938103003e059c14286d9221a56a4069409b820608f43cd83350eae0542046c01f26620232040c103024e0eac032800900a6007c36f826702ce459c040875709ae05440b088df01bd020600f812700121b7c0b3916700a6099c36b81030756026c48280811a9e0544198912a8137007c09380090dbe059c8b386dd005624bc02982670dae091c1d5830101e50196004812700a6007c907806501360eac07b83011232030c12386df0dae1b7449781670056459c079d133018e18647a580ed8f3e3d1a063c1031522082c121834b0276549442c9111297e2a4a061c103024e019490780050012014c00f82d702ce235c063879f0509026e032920f000a001c004812700a6040c00f8035243e0454101838301ee246406182d7017e026c0b3851103661b6426380cd26ee1a64067c62508a1030e08a8103003e1b7c36b816722ce16bc28495a50489026e00f82d7047e0236369816680cb483c004812700a6040c00f8065011a0eac90f82f32506059c46b86df047d023690780050012049c029808105ce487a040c103003e085429e8507098e059c46b86d90dbe1dd411a823f05ca18da032c0050012049c00f847507ba00d418a83ab0db21dd4017d37700e900260178045001100be081801f00ca221c23a812725c60f1491185db26ee01d43c1877901020b9c017808780a63c3c09080ec80eb114404681808013040c00f8065110e11d40938053000a0104907803502a20eac198833500120efc043848d005f186403a802f1525021e0c48735037a0912004c041001a02a400380090206007c03280bd0782026c2ce937d084e45da032c103003e01940c580410206007c032818b000e02a405e812702a205840068337018601ac1e0859d084e150c04d850b0756021c192409b803e040c8d188530ef20ea2035c4c10732070c0af921f025e4822032c0bd0152007c081805302b24b6c3e988c111f21304085859b0136150c19e834300ca48ac289916709ae2604122406586860cf4029801f019e019403582450dae08ea067c4c122e604d409780d88137166c2a081f9065649ac00781cb26a20404955834480a7014c04d80c52b69026e0628053003e040c095861908f6026c06789ff16d60fcc59e40cf819e03cc3d8865681e7009c3d58012819f04ac081809b00a6007c30c847b01e61fdc44280cf0f622e2c4408b48819f009c3fb88850f562e344408b4a8137014c5b682b500a6009c0ec4053860a0dec095801f01aa11ec2bd809b00a6539c06784a917fe093c9f740cfa9ce27fc3d580ce80a70354095809b0af60c141bd8103003e186423d8141043212a441a8c51198e1eac04e80cf01ea009c3fd805310be511a0a0c14118da093c628414184aa092c65a409b803e186423d837b29fe02ec4ae809b003e0214afa412b825605040628a74828304ec095c10303a9049e00f80848037006c3d8807313fd03b6062812701da29d2093c47b024e1124453412782760954093812a8277052c3d88027150104ae3d887ab1672009c59d4127818a383ca7380010256052a076c0c51c1e03b41238127000204ae88d803a824f040c5b58b6d01ee02f4707801f166602747758d4f23e23bec16b8f37079a11bc23a8f470fce1b4c2a1816709821612076c10316d6007c23d8f1f08921b741338b770056194c59940e38c3229c2070c18d1e76186454683a50f56009c54f40d38f3e031a055c41b055e0daa053c9d5028e186478796430909015e8b38f131e8e3c4478a8f431e1e3d2c2e086ab00ad028e2d383fb0e51028604c942502d5021e3a5831c80b34f449f0874e80ab465410f40538cae0c4c4ff404988da3eea01ec46908de3ef2018cde50f45000e00180310b8a0c640d695630baa07ca018c003003e06a401e805303060a5c10785390a7600c4ab18817036e0b8416d872d0092) (ReplayFast.packedGroup 6 0x2a6c3da803680e3004c1f88023005a0dac001830100e24ddca19807715361ac436190f880ef004c1f88023005a000c08387df060250ac038841b26ee52140068997232e4e543b9957508ea09d407c4071820e0dac4ea8147010e01dc073806923e23d7a016c3f100a9004e01681af07e200b418c802300060c5c0388301224e013c0a38171010e065c7ce80130146000413a808e814702b454d4099819a000406c404f9bca4e6400a9377132e0a74a42800c805b031401694ef063900b6038802300060c04016804f018a021c0118003032e40b2043c1b5021e05940b8404f8046000c2cc83f101c9008e011804f105203140278023010a059c00f844d001201969bb886480af1cc426582ca809f013c004808700460214051805701320194141409984e6026406cc46301b1019641c827c80af021c027802306020c6c18c808500121d6c1ed92c107ba24142cd800500ca069402b40a3810a021c027800900460c043ad80a306360c648ef92c1120a019402bc61900ad028e043804f00120f6c25a83dd0b36113400280a3078d036654d825104a5028ea988864809f021c1ee8005120a008c051841b0eb61de498a92db009d028e96c8087818a021408a80230146037c043809f01f60384432871d0f161e14aba94ef04ea038c094809908960d7ca224047808e1ed406c40e388862a32070c7790e8e0092043c4b501550096432867326ed008e04287750046009430c8f4b268203b2011c025010a1ddc0048087018a010c01180df801204340704023804658341464025810a1ddc18080df004603c4013831b06320424012867f1e1e07b40714027804e4fb2078c085153603c44ea937725aa1a140bd8f4681e3037c180831b06320196084806481bf031408a80df00120fc401940df8eee4e544ea40d98f4e35da069c043185901260dd803d80860124850803d215d012609980492149019e3d6806681a3143c93040cf8a1a455a063c49f0422375205bc00b0751026e48f9376804711d40118598812b02c404d408b84ea033405b405380120dac048805307510076004836b0122174404f80950c661aa429b8539003a02240cd822f02ae510c04540c388ee0c8c0a140bf81fa02fa03cc07912b6258205fc09f043d02d607e8084815b02ec140409b813e16dc33288c2812f1a347964079801201e204ac1450c61024e10f89048123104c134408f89661b24362902e811b18640428f3b010f12240214081935607ba03ac30f05a1019e3da8c0880cb2a6c54b8a7115162a2434281248027004c3d382648087010c3ad80090152031410f84750f6205fa029c0090c760d9447b85dd043a0542021c043185d013eb0692d9120a4b047898a350652015a021c027119a03145ff402b89ee002405480fb07e2000c01482a512b6095c0158009000620a2015c003010a13dc01480090c4a5834aec819b006a011436d82c72aee048458b4029800600243a18288804b042409c40218bba054200fc4b500130fc40628053024e0024012801f0dbe010c03a80cc803f049c00f8053001201940108029004a18640b39167015200ac36b8e0f009e11d47898086809f04542a1850d0f02274406f85091356483c899402b803e049c004802500ea033404c402582062a440148021004e0194004812700a6007c012804302ce026405486dd04ce00ac105834b027602f403389d1120a1d2c027406786da02041ee91730146166c30281c70f02019c9158301016a045c8894081800a01a44c3808107b226ac0ae88e10e4102068b3847504f610ac35e40438206007c46b86df008605aa012c247004a01d6032805300ea00040ab821280eb00840328009024e014c00f86d902ce15c44e98000804b00840138009024e014c081801f162e01d401286d927a2059c1609167058901d61238103152200a4010802700ca0414004812700a6007c325820b0716174c54b811500ea059c37180a92566260400285430a1a27444d54075822a040c00f88d70086189430f95a104bd00a6010802700ca0414004812700a6040c00f853d02ae0564014816711ae1b6436f802b225a05ac0668b171522082c1c585d3152e49ac0f783530dc900a6010806502b2055c2a085390a6614f4013812700a6040c00f916700ea1354162823f121a20b40158247012e0e0c014804f8856031a014c06500a600840ac85330a82040c29e8539003e459c03a84d5121a025c1c1934906ce08fc12382c5024e00ac0ab8009011a009c23d8619010e3c3c39c851500524f143b9804f11e21944613404f964e047ca7f8d3c8053013c0a782250612078c2198f228043014c00f802922ce008403a84d5047e091c48682c5024e02342a085390a6614f4032810308f605649bb809708a2060419d83670c321a8ca7f817917621eac5ba40758206007c959800f0c8500a601085330a7a01940048127003e059c36c86df02d6055c9bb807508a21ce4afa81ef012a4962010c0210152036405e8542804300840328009024e014c081801f0a6214dc29f815702b200a44c3808122ce03c403483d9058a002c01584510942060430c88f1164e02ec7aa84331ded023600f91670dbe02b2040c01f010100a6032815902ae00240938053003e00a4040c1670db21b7c9bb87b902d600be066845080530194004812700a6040c00f917d0052)))) (q (q (ReplayFast.packedGroup 6 0x3f400496050ef20b9c3c1401b802e006405e84128033045408780350ada006405e809080335764409800a802f043c08a8139006a083c00b856d0032006c05e802301220dac08c83bd09d23f0404a401b817a043c08a8139002e15b400380350032083c9cc809106d604641de84e9022a043c2b6802302721df40ac80a70bf20bb4178861b04e1006601193990a6e50c4025870d017a0dac9c7800713aa186479d8f031e523c4424f828e802f4e64007c00310c9002e0118782801310248d14007818a002c0218019000e0a5404283f100120cdc1b2835d001e02ac8bd8289051a046415285dd00d611d2007c019000e0214054800e8017006400380850152002c007c00500120464048821f0e85002e003808500320024055917b0512085c01040078016001c001800f064a006c191806d07ae0f542959273005d002e001800f06460c9413f835d0036002c133800700320fc4054802722aa455c16a80491141003e003800307e20024007805500360e0c94380172c860a4448682b8802f4a1c00d8383112e481c30287ba801f001c3a0800308ee0fc40048017003a003c8cb806923e2559c2b58f7500aa11d43a9814901ce025a00ec3f10152006c004912700c647fc19a8245043e05d200bc00b000e02a400d83310456003c03191fe801f000c23b83f10012009c23a81390ea60524065838c8017001c054801b001e002c0038003003601b41eb806f07aa017401d83830382225a005c0070006006400d800906460c941c1801700d20f5c031806f07aa058c0e28d4f001607f200bc007003602a4007c009043e1052003c00300320fc4054801b004e00a40078033002e0074192835d23fe001c8f88041007a0132003c35d0012191c05482bb28f2001c32c8053005a1932020c003003a0c941ae80170036009c01480330152003c8ff800900320fc48f8803d01660104048403d8012191c9d786590c9a21b4016c62706d1007600d8009002e191c0018027006600a400783f1005a007401e81bb00b20d941999643006a01fc248845080b3006c014803307e2007401e800108ea0064054805b037621e201ec3f106ba4bec902869d04ee4c9a016c01b0012005c3238003004e00cc17e92730f761934016835d2236296a016c0030036009c00480170c8e49cc9ca87bb0e9e0bf40198029001e006400081bb03420164373802d240e08dc118897302b6076c06d8358805b0fc4054801b2c8604dc9029165029a524200bc003004e00cc014800f00320fc400d800904ce00b400b8325037600f421d8229003a070401a813700fe57c4043401d901e225a00bc01b04ce00cc014801907e202a4004835d23fe005c00e805b826e01269029490803b09fc00d82d5016d005e1ae82fd002e1f5c00e893b01664b7445d4017800e005c164402d8006009c0198029001e00641f8801b0012449c11082272c8647c444b802d05fa0124192829f24ba0aa4a3c82b10726016c1b440498006006c0049207140e1eea019c3f1018500a600d800906620cec19e83830d4611dc01d822b045a00f2007c005004e000c00c83f10036002400782671a9e00a4019947901860c940dd81b1112e4db40e0803d0f76188407440338052003c0018033075201841f891270032006c1338d4f272a003421d925f121a4db404640338032001400489f68053006400d800f04ce353c0028011004e0fc4b2187a3005100be9ca83a88053000c00c800906d627dc36a9479064a0122007c011004e000c00c83f1003600243238029007600cc29d802f2c861e8c193800f06d627a43668d4f00e100be1f88009006614ec00d803b03621a5400c8043112e1eec17e871f13d24e5401780772119003e00c800500a6006c0018027007606c4008800f07e20024b2187a30e0e053431386cd030e4ddc6a781fc80a70024279403b88ea0fc4191847702721d4c0a4803b20fa0cb480840298036510400486e70c8e0014013800300320fc405481a9018627dc0d89579047a0cd40e687e12b8d009e1f8808e803318ec00d895700520ea400d8009000604340428571003203340134029815200240a285370a7204540298003004600a4042807901121e04049836a80f3000c01180090b3e169c2d6927b0db611840cd815700f10236004832308ee00f2043c009071a57fa03cc7212501014e31d83a8803b02a415d401b80a6002400d810f0306007403c94e727d901e600e8bb300f20214136801b021e00240a2884103c901e6029801d00060e92029c01b021e00240bb80530012000c046405387520076084801b818a006c31d801d00060ea200dc01d0006031406a804300120e941d4801b29ce014c2418c250f622ff203bc1cf0941014e5d9826d1f69006e32b801b0f6201dc53a401d8086007414a8053027d0076086801c80a7035402180b9010d0076051801d010a0314004814500a6583403c40a3818a010c004814512b6009c5d9826d0912423200ec085018a002491880a3015a4b04029801d0c3e0daa056c10d014703140218009052a028c23a92c10519028e062808f822a002401940878012021424486191df101de060883480e30024a3c8325033e06ec0ed842306b100b60a88161064a2252009c0c500260fc4016807100ee008c20d8003146a01140ab8087028e40b2043c997232e357a03bc0230006) (ReplayFast.packedGroup 5 0x9202bc81d24b20b7406a402ba73210e2013c0270055000e0018056800f001c063802a80ff001c161407d800605da039c073005501ee254802a80f3001c0be4077800e0a8a038d5f5005501be066802a80db001c03d406b843600aa034c00701dd01960ce802a80c7001c24a40618056001c153405d800641ea02dd4dd0055016600189b680ab001c1324053800e01f2027c0030de90136ab8802a809707a4015404984aa00aa023c0bb0055011604e802a8087001c6a84041800e2eb201ec0071b0d00ee0038be28073000c2a14037800e326201ac25b005500ce00380d68063001c611402f800603ea016d11b000100ae01b8007088500a600181b4804f001c04c4025800e2f02010c0a5154100760038c068037001c624401380863752008c0a50d25003e37880fe8013001c13a4005800e145c0c2840303ed000e0628003000e019c4688c0680070454087852f0a6e002400280110046000c007806d240a13bc38e8864801f003c00880bd002500460078009022a004496c8083080a03aa008c00f000a00240968783075613a405e841a801f001400481150a7214bc29b85fb07be58341ff91550006100c275806d0eee032c2b591b9020d00160048115001e008400285fb07be1ddc1ff915500da006a002c009001e045423a802b0a7614e4297801d019e0f8c3b98011000a018c1d5899710c9007605e8025003a04540878030804b1e0408a8475021e00ac05e800903ae009409c96430522505416f811b090a04c2012c0bd0039008608a801780461782007c009022a003cb06800a801f0024007810f272a045423a802b017a005c2fd88dd07fe4554036802102ae011c0a38038804314e4297845d020e357c4ea401b822a11d401580bd0a7214bc065856b08ba041a00bc009017a043c3c1877901a2005a007c0bd022a4b641ef80831211002605e8115001e008496e836b010a003c010801b022a4b74208847500560024a4280648013003c010811525ba0dac02780210e66045423a80090036043c015804713aa05c40a384bf205a3d7c06e91ae8043045423a8009001e006c087802b049a041c00e8777004202441d580cb008a204c0ac81230c4603244ea81470d110086004811508ea007400d802b049a041c29c840d010a06e4311815b0162032404589d4803b004c3c0400fa72a003c00d811508ea00ac08a8009021e4e540a38085058d006e9cc8019800e219200bc0130f05002608a810f0062005c00c8003022a043c09c8035003600244fb836b076a188c00e877700421c3404a8713240100860018115021e590c13a80e3019a23640ab958a803b14dc14d80248013)) (q (ReplayFast.packedGroup 4 0xdbc0164009803253bc01d830f068e031400284f70066035402a807f00ca213c7ec4007803200a4011809f005e555c003871d2a6202bc005877d088217e40274007813e00bc05a800509ee00a400b809f005e026caba80c500de00240b54005800e001401480192aea031423a939900fa53bc3c283f126ee0e6c2298155002a00344d5920f00e200240504005802200f4003801900fa007c0628475273253bc3c283f106ca4e54010840f0eee1dc40138009000a562c0ab805700960c3c015402d8c720472010c021007a1ed40694021800e0064062802100fa0f2c01e94ef07e211ec015807706da016c0238579101a44443ed885908e6047420f8035006100ae3da803a804300643c28007018a11d4052802d00ba00ac008807d003e4e64a7785a302ce04f40064011800e006403e801f018a11d49cc94ef0f0a0294008866302de2e1c01089cd00b213fc1e98036807b0fc40628078806f145c2d1802b001a059c02f818e805b001c00c939929de4ddc327852d272d00660628018800f03141d4807308ea0fc400340138f6a00c2003c78500ce004c01e80410af2011c1b6802d2aea02fc030800700f500b601e801300b620343ed87fb008e15e4018804d00da010c031802d00c201ac01b4015a9de005401f800d238e0202024c0350092) (q (ReplayFast.packedGroup 2 0x2001c75b0003000c000801a80070314033800187e2002400c94ef0152001c062800509ee4e549cc93770e361c3c0018001006601a406a80511fb1002600380130f6a0022001c78500a6229401c8003001e266a004c01929de001401d83f1272a4e649bb86fd0c960c3c00480010092009403a8045164e) (ReplayFast.packedGroup 0 0x6280010006019a000c01d0f62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31597 : (runProg 6 (evenMask 217) (s31597,get4 s31597 0) p31597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h44 h63 h64 h72 h76 h78 h80 h84 h103 h108 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s31597 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,Z7307,(R u1 Z8 1)⟩,⟨Z1144,Z4554,Z1144,Z1144⟩,⟨Z1848,(R (R Z5366 u20 20) u84 84),Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z5980,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3677,(R (R Z7645 u44 44) u108 108),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1286 93),(R Z4781 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2033,(R Z5482 u103 103),Z2033,Z2033⟩,⟨Z2785,Z6488,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R (R Z7824 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1413,(R (R Z4879 u72 72) u103 103),Z1413,Z1413⟩,⟨(R Z2212 u44 44),Z5618,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2959,Z6756,Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4277 u20 20) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),(R Z5277 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),Z5743,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7009 u44 44) u108 108),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7347,(R u65 Z34 65)⟩,⟨Z1177,Z4595,Z1177,Z1177⟩,⟨(R u109 Z1905 109),(R (R Z5385 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2660,Z6056,Z2660,Z2660⟩⟩,⟨⟨(R Z269 u14 14),Z3722,Z7697,(R Z269 u14 14)⟩,⟨Z1337,(R Z4799 u72 72),Z1337,Z1337⟩,⟨Z2050,Z5512,Z2050,Z2050⟩,⟨Z2840,Z6560,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z519 12),(R Z4015 u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5198 u20 20) u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2299 45),Z5660,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2986,Z6823,Z2986,Z2986⟩⟩,⟨⟨(R Z931 u84 84),Z4350,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5298,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z5783,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 (R u63 Z3220 63) 64),Z7062,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,(R (R Z7494 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1198,(R Z4642 u103 103),Z1198,Z1198⟩,⟨Z1953,(R (R Z5406 u20 20) u84 84),Z1953,Z1953⟩,⟨(R u113 Z2714 113),(R (R Z6144 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z320,Z3767,Z7721,Z320⟩,⟨Z1359,(R Z4827 u72 72),Z1359,Z1359⟩,⟨(R u109 Z2110 109),(R Z5543 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2856,Z6624,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4192 u20 20) u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1495 93),Z5228,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R Z5683 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3023,Z6860,Z3023,Z3023⟩⟩,⟨⟨Z1042,Z4434,Z1042,Z1042⟩,⟨Z1759,(R (R Z5323 u20 20) u84 84),Z1759,Z1759⟩,⟨(R u49 Z2526 49),Z5812,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u64 Z3279 64),Z7123,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R (R Z7571 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R Z1226 u20 20),Z4702,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1974,Z5444,Z1974,Z1974⟩,⟨Z2768,Z6420,Z2768,Z2768⟩⟩,⟨⟨Z360,Z3830,Z7773,Z360⟩,⟨Z1393,(R Z4852 u72 72),Z1393,Z1393⟩,⟨Z2171,Z5581,Z2171,Z2171⟩,⟨(R Z2887 u128 128),Z6715,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4242,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5253,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2363 109),Z5721,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3056,Z6946,Z3056,Z3056⟩⟩,⟨⟨Z1116,Z4519,Z1116,Z1116⟩,⟨Z1815,(R (R Z5347 u20 20) u84 84),Z1815,Z1815⟩,⟨Z2574,Z5853,Z2574,Z2574⟩,⟨Z3351,Z7177,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R (R Z7313 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z1148,(R Z4560 u103 103),Z1148,Z1148⟩,⟨Z1856,(R (R Z5370 u20 20) u84 84),Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z5996,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3684,(R (R Z7653 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z1304,(R (R (R Z4786 u20 20) u72 72) u84 84),Z1304,Z1304⟩,⟨Z2037,Z5489,Z2037,Z2037⟩,⟨Z2797,Z6512,Z2797,Z2797⟩⟩,⟨⟨(R u78 Z491 78),Z3886,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u12 Z1419 12),(R Z4885 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2230,(R Z5626 u103 103),Z2230,Z2230⟩,⟨Z2969,Z6768,Z2969,Z2969⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4294 u20 20) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z5281,Z1606,Z1606⟩,⟨(R (R Z2457 u16 16) u44 44),Z5748,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7017 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3527,Z7357,(R u1 Z38 1)⟩,⟨Z1181,Z4607,Z1181,Z1181⟩,⟨Z1924,(R (R (R Z5391 u20 20) u84 84) u103 103),Z1924,Z1924⟩,⟨Z2668,Z6072,Z2668,Z2668⟩⟩,⟨⟨Z283,Z3737,(R (R Z7705 u44 44) u108 108),Z283⟩,⟨Z1345,(R Z4809 u72 72),Z1345,Z1345⟩,⟨Z2055,Z5521,Z2055,Z2055⟩,⟨Z2844,(R (R Z6576 u44 44) u108 108),Z2844,Z2844⟩⟩,⟨⟨Z551,(R (R Z4020 u72 72) u103 103),Z551,Z551⟩,⟨(R u29 Z1470 29),(R (R Z5202 u20 20) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),Z5665,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2991,(R (R Z6832 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨Z936,Z4370,Z936,Z936⟩,⟨Z1723,Z5304,Z1723,Z1723⟩,⟨(R u113 Z2513 113),(R Z5791 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 (R u63 Z3267 63) 64),(R (R Z7088 u44 44) u108 108),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R (R Z7505 u44 44) u108 108),Z88⟩,⟨Z1203,Z4658,Z1203,Z1203⟩,⟨Z1960,(R (R Z5412 u20 20) u84 84),Z1960,Z1960⟩,⟨Z2731,Z6184,Z2731,Z2731⟩⟩,⟨⟨Z325,Z3795,(R (R Z7741 u44 44) u108 108),Z325⟩,⟨Z1369,(R Z4833 u72 72),Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z5554,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2860 64),(R (R Z6644 u44 44) u108 108),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4210,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1502 29),Z5232,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z5693,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3034,(R (R Z6866 u44 44) u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u93 Z1077 93),Z4450,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1763,(R (R Z5329 u20 20) u84 84),Z1763,Z1763⟩,⟨(R u49 Z2531 49),(R Z5821 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u64 Z3283 64),Z7132,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,Z7592,(R u65 Z127 65)⟩,⟨Z1236,Z4714,Z1236,Z1236⟩,⟨Z1983,Z5452,Z1983,Z1983⟩,⟨Z2772,Z6436,Z2772,Z2772⟩⟩,⟨⟨Z369,Z3857,(R (R Z7779 u44 44) u108 108),Z369⟩,⟨Z1400,(R Z4857 u72 72),Z1400,Z1400⟩,⟨Z2182,Z5589,Z2182,Z2182⟩,⟨(R Z2891 u128 128),Z6723,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z750,(R (R Z4254 u20 20) u84 84),Z750,Z750⟩,⟨(R u29 Z1554 29),Z5258,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),(R Z5726 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3063 64),Z6962,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z1125,Z4526,Z1125,Z1125⟩,⟨Z1821,(R (R Z5352 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z5858,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3359,Z7182,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,Z7332,(R u65 Z25 65)⟩,⟨Z1155,Z4574,Z1155,Z1155⟩,⟨(R Z1865 u108 108),(R (R Z5375 u20 20) u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2645,Z6008,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z227 65),Z3707,(R (R Z7667 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1322,(R (R (R Z4790 u20 20) u72 72) u84 84),Z1322,Z1322⟩,⟨Z2041,Z5496,Z2041,Z2041⟩,⟨(R u63 Z2807 63),Z6528,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u78 Z503 78),(R Z3990 u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u12 Z1429 12),(R Z4898 u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R Z2236 u108 108),Z5633,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2975,(R (R Z6799 u44 44) u108 108),Z2975,Z2975⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4302 u20 20) u84 84),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u80 Z1640 80),(R Z5287 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2490 49),(R Z5762 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3183 u61 61),Z7042,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3538,(R (R Z7377 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z1187,Z4612,Z1187,Z1187⟩,⟨Z1940,(R (R (R Z5395 u20 20) u84 84) u103 103),Z1940,Z1940⟩,⟨(R Z2677 u84 84),Z6088,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u78 Z293 78),Z3758,Z7710,(R u78 Z293 78)⟩,⟨Z1349,(R Z4816 u72 72),Z1349,Z1349⟩,⟨Z2073,Z5532,Z2073,Z2073⟩,⟨(R u64 Z2848 64),Z6592,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z557,(R Z4034 u72 72),Z557,Z557⟩,⟨(R u93 Z1484 93),(R (R Z5206 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z5669,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2997,(R (R Z6841 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z979,Z4384,Z979,Z979⟩,⟨Z1736,Z5310,Z1736,Z1736⟩,⟨(R u113 Z2517 113),Z5796,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 (R u63 Z3271 63) 64),(R (R Z7100 u44 44) u108 108),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,(R (R Z7524 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z1210,Z4679,Z1210,Z1210⟩,⟨Z1964,(R Z5423 u103 103),Z1964,Z1964⟩,⟨Z2750,Z6216,Z2750,Z2750⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3806,(R (R Z7749 u44 44) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨Z1383,(R Z4840 u72 72),Z1383,Z1383⟩,⟨Z2146,(R Z5563 u103 103),Z2146,Z2146⟩,⟨Z2870,Z6664,Z2870,Z2870⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4219,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1509 29),Z5241,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z5702,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3047 u127 127),Z6890,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z1095,Z4462,Z1095,Z1095⟩,⟨Z1789,(R (R Z5335 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2551 113),(R Z5829 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3319,(R (R Z7145 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3644,(R (R Z7614 u44 44) u108 108),Z141⟩,⟨(R Z1251 u72 72),(R (R (R Z4768 u20 20) u72 72) u84 84),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1998,Z5458,Z1998,Z1998⟩,⟨Z2776,Z6452,Z2776,Z2776⟩⟩,⟨⟨(R Z377 u16 16),Z3868,(R (R Z7799 u44 44) u108 108),(R Z377 u16 16)⟩,⟨Z1405,(R Z4864 u72 72),Z1405,Z1405⟩,⟨(R Z2186 u108 108),Z5599,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2927 113),Z6735,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4262 u20 20) u84 84),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1564 29),Z5262,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2393 45),(R Z5730 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3080,(R (R Z6975 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z1134,Z4536,Z1134,Z1134⟩,⟨Z1828,(R (R Z5357 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u49 Z2589 49),Z5866,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3382,Z7240,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3493,Z7341,(R u65 Z29 65)⟩,⟨Z1170,Z4584,Z1170,Z1170⟩,⟨(R Z1869 u108 108),(R (R Z5379 u20 20) u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2652 u20 20),Z6024,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z244 u77 77),Z3713,Z7689,(R Z244 u77 77)⟩,⟨Z1330,(R (R (R Z4794 u20 20) u72 72) u84 84),Z1330,Z1330⟩,⟨Z2046,Z5503,Z2046,Z2046⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z6544 u44 44) u108 108),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4007 u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1446,(R (R Z5194 u20 20) u84 84),Z1446,Z1446⟩,⟨(R Z2240 u108 108),Z5645,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2982,Z6819,Z2982,Z2982⟩⟩,⟨⟨Z926,Z4314,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5292,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z5769,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3207 u128 128),Z7057,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R (R Z7381 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z1194,(R Z4627 u103 103),Z1194,Z1194⟩,⟨Z1947,(R (R Z5401 u20 20) u84 84),Z1947,Z1947⟩,⟨(R u49 Z2682 49),Z6124,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z308,Z3762,(R (R Z7715 u44 44) u108 108),Z308⟩,⟨Z1355,(R Z4822 u72 72),Z1355,Z1355⟩,⟨(R (R Z2081 u72 72) u103 103),Z5537,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2852,Z6608,Z2852,Z2852⟩⟩,⟨⟨(R Z561 u76 76),(R Z4039 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1489 93),Z5219,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z5675,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u63 Z3006 63),Z6853,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R Z984 u84 84),Z4410,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1752,(R (R Z5318 u20 20) u84 84),Z1752,Z1752⟩,⟨Z2522,Z5804,Z2522,Z2522⟩,⟨(R u64 Z3275 64),Z7116,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,(R (R Z7546 u44 44) u108 108),(R u1 Z103 1)⟩,⟨Z1217,Z4694,Z1217,Z1217⟩,⟨Z1969,Z5434,Z1969,Z1969⟩,⟨Z2759,Z6404,Z2759,Z2759⟩⟩,⟨⟨Z354,Z3817,Z7754,Z354⟩,⟨Z1389,(R Z4846 u72 72),Z1389,Z1389⟩,⟨(R Z2159 u44 44),Z5573,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2878,Z6692,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4234,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1530 93),Z5247,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5717 u103 103),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3051 u127 127),(R (R Z6910 u44 44) u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z1107,Z4494,Z1107,Z1107⟩,⟨Z1811,(R (R Z5340 u20 20) u84 84),Z1811,Z1811⟩,⟨(R u113 Z2555 113),(R Z5835 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3333,(R (R Z7154 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3652,Z7638,(R u12 Z156 12)⟩,⟨(R u29 Z1255 29),(R Z4775 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2003,Z5462,Z2003,Z2003⟩,⟨Z2780,(R (R Z6468 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z408 1),Z3877,(R (R Z7819 u44 44) u108 108),(R u1 Z408 1)⟩,⟨Z1409,(R Z4873 u72 72),Z1409,Z1409⟩,⟨Z2205,Z5604,Z2205,Z2205⟩,⟨(R u113 Z2939 113),Z6740,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4270 u20 20) u84 84),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5268,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2397 45),Z5738,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6990,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z1139,Z4543,Z1139,Z1139⟩,⟨Z1837,(R (R Z5361 u20 20) u84 84),Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z5956,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3393,(R (R Z7265 u44 44) u108 108),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3433,Z7308,(R u1 Z18 1)⟩,⟨Z1145,Z4555,Z1145,Z1145⟩,⟨Z1850,(R (R Z5367 u20 20) u84 84),Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z5984,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3679,Z7646,(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1287 93),(R Z4782 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2034,(R Z5483 u103 103),Z2034,Z2034⟩,⟨Z2787,Z6496,Z2787,Z2787⟩⟩,⟨⟨(R Z455 u77 77),Z3883,(R (R Z7825 u44 44) u108 108),(R Z455 u77 77)⟩,⟨Z1414,(R (R Z4880 u72 72) u103 103),Z1414,Z1414⟩,⟨(R Z2214 u44 44),Z5619,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2962,(R (R Z6757 u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4280 u20 20) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z5278,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,Z5744,Z2435,Z2435⟩,⟨(R (R Z3104 u108 108) u128 128),Z7012,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z7349,Z35⟩,⟨Z1178,Z4599,Z1178,Z1178⟩,⟨(R u109 Z1906 109),(R (R Z5386 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2662,Z6060,Z2662,Z2662⟩⟩,⟨⟨Z270,Z3724,(R (R Z7698 u44 44) u108 108),Z270⟩,⟨Z1341,(R Z4802 u72 72),Z1341,Z1341⟩,⟨Z2051,Z5516,Z2051,Z2051⟩,⟨Z2841,Z6564,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z522 12),(R Z4016 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5199 u20 20) u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2301 45),Z5661,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2987,Z6829,Z2987,Z2987⟩⟩,⟨⟨(R Z932 u84 84),Z4358,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5299,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z5784,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7064,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3569,Z7495,(R u65 Z69 65)⟩,⟨Z1199,(R Z4643 u103 103),Z1199,Z1199⟩,⟨Z1954,(R (R Z5408 u20 20) u84 84),Z1954,Z1954⟩,⟨(R u113 Z2719 113),Z6148,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z321,Z3773,Z7723,Z321⟩,⟨Z1360,(R Z4829 u72 72),Z1360,Z1360⟩,⟨(R u109 Z2115 109),Z5547,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2857 64),(R (R Z6632 u44 44) u108 108),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z568 12),Z4195,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1497 93),Z5229,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5684 u103 103),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3028,(R (R Z6863 u44 44) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R u29 Z1044 29),Z4435,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1760,(R (R Z5324 u20 20) u84 84),Z1760,Z1760⟩,⟨(R u49 Z2528 49),Z5814,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u64 Z3280 64),Z7124,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R (R Z7581 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R Z1227 u20 20),Z4704,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1975,Z5445,Z1975,Z1975⟩,⟨Z2769,(R (R Z6424 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨Z363,Z3843,(R (R Z7776 u44 44) u108 108),Z363⟩,⟨Z1394,(R Z4854 u72 72),Z1394,Z1394⟩,⟨Z2172,Z5584,Z2172,Z2172⟩,⟨(R Z2888 u128 128),Z6718,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4243,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1535 93),Z5254,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5722,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u64 Z3057 64),Z6947,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z1119,(R Z4521 u103 103),Z1119,Z1119⟩,⟨(R Z1817 u103 103),(R (R Z5348 u20 20) u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,Z5854,Z2575,Z2575⟩,⟨Z3352,Z7179,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,Z7321,(R u65 Z22 65)⟩,⟨Z1149,Z4563,Z1149,Z1149⟩,⟨Z1857,(R (R Z5371 u20 20) u84 84),Z1857,Z1857⟩,⟨Z2626,Z6000,Z2626,Z2626⟩⟩,⟨⟨Z218,Z3688,Z7654,Z218⟩,⟨Z1307,(R (R (R Z4787 u20 20) u72 72) u84 84),Z1307,Z1307⟩,⟨Z2038,Z5492,Z2038,Z2038⟩,⟨(R u63 Z2801 63),Z6516,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u78 Z492 78),(R Z3983 u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1420,(R Z4887 u72 72),Z1420,Z1420⟩,⟨Z2231,(R Z5627 u103 103),Z2231,Z2231⟩,⟨Z2970,Z6770,Z2970,Z2970⟩⟩,⟨⟨Z883,(R (R Z4295 u20 20) u84 84),Z883,Z883⟩,⟨(R u64 Z1624 64),Z5282,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u80 Z2470 80),Z5750,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3158,(R (R Z7020 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,(R (R Z7363 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1182,Z4608,Z1182,Z1182⟩,⟨Z1925,(R (R (R Z5392 u20 20) u84 84) u103 103),Z1925,Z1925⟩,⟨Z2671,(R (R Z6076 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u78 Z290 78),Z3738,Z7706,(R u78 Z290 78)⟩,⟨Z1346,(R Z4810 u72 72),Z1346,Z1346⟩,⟨Z2067,Z5522,Z2067,Z2067⟩,⟨(R u64 Z2845 64),Z6580,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z554,(R Z4022 u72 72),Z554,Z554⟩,⟨(R u29 Z1473 29),(R (R Z5203 u20 20) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2308 45),Z5666,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2993,Z6833,Z2993,Z2993⟩⟩,⟨⟨(R Z959 u20 20),Z4374,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1729,Z5305,Z1729,Z1729⟩,⟨(R u113 Z2514 113),(R Z5792 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z7095,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,(R (R Z7515 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z1204,Z4659,Z1204,Z1204⟩,⟨Z1961,(R (R Z5413 u20 20) u84 84),Z1961,Z1961⟩,⟨Z2734,Z6196,Z2734,Z2734⟩⟩,⟨⟨Z340,Z3799,Z7743,Z340⟩,⟨Z1375,(R Z4836 u72 72),Z1375,Z1375⟩,⟨Z2133,(R Z5560 u103 103),Z2133,Z2133⟩,⟨Z2863,(R (R Z6648 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4211,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1504 29),Z5233,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),Z5698,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3035,(R (R Z6867 u44 44) u108 108),Z3035,Z3035⟩⟩,⟨⟨(R u93 Z1082 93),Z4454,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,(R (R Z5330 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2532 49),(R Z5823 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u64 Z3284 64),(R (R Z7138 u44 44) u108 108),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R (R Z7598 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z1242,Z4716,Z1242,Z1242⟩,⟨Z1984,Z5455,Z1984,Z1984⟩,⟨Z2773,Z6440,Z2773,Z2773⟩⟩,⟨⟨Z372,Z3860,(R (R Z7780 u44 44) u108 108),Z372⟩,⟨Z1401,(R Z4859 u72 72),Z1401,Z1401⟩,⟨(R Z2183 u108 108),Z5593,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2892 u128 128),(R (R Z6724 u44 44) u108 108),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4256 u20 20) u84 84),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1555 29),Z5259,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2384 45),(R Z5727 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3067,(R (R Z6964 u44 44) u108 108),Z3067,Z3067⟩⟩,⟨⟨Z1128,Z4527,Z1128,Z1128⟩,⟨Z1822,(R (R Z5353 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z5860,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3363,(R (R Z7208 u44 44) u108 108),Z3363,Z3363⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,Z7335,(R u65 Z26 65)⟩,⟨Z1158,Z4575,Z1158,Z1158⟩,⟨(R Z1866 u108 108),(R (R Z5376 u20 20) u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2649,Z6012,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z232 65),Z3708,(R (R Z7668 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1327,(R (R (R (R Z4791 u20 20) u72 72) u84 84) u103 103),Z1327,Z1327⟩,⟨Z2043,Z5499,Z2043,Z2043⟩,⟨Z2810,Z6536,Z2810,Z2810⟩⟩,⟨⟨(R u78 Z504 78),(R Z3998 u72 72),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u12 Z1432 12),(R Z4899 u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2237 u108 108),Z5638,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2976,Z6809,Z2976,Z2976⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4304 u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u80 Z1649 80),(R Z5288 u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2492 49),(R Z5764 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3202,(R (R Z7046 u44 44) u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R (R Z7378 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1190,Z4616,Z1190,Z1190⟩,⟨Z1943,(R (R Z5398 u20 20) u84 84),Z1943,Z1943⟩,⟨(R Z2678 u84 84),Z6092,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z296 u72 72),Z3759,(R (R Z7712 u44 44) u108 108),(R Z296 u72 72)⟩,⟨Z1350,(R (R Z4818 u72 72) u103 103),Z1350,Z1350⟩,⟨(R (R Z2078 u72 72) u103 103),Z5533,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u64 Z2849 64),Z6596,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z558,(R Z4035 u72 72),Z558,Z558⟩,⟨(R u93 Z1485 93),Z5211,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z5670,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,Z6843,Z2999,Z2999⟩⟩,⟨⟨Z980,(R Z4390 u103 103),Z980,Z980⟩,⟨Z1749,(R (R Z5313 u20 20) u84 84),Z1749,Z1749⟩,⟨(R u113 Z2518 113),Z5798,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7107,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,Z7526,(R u1 Z100 1)⟩,⟨Z1211,Z4682,Z1211,Z1211⟩,⟨Z1966,Z5426,Z1966,Z1966⟩,⟨Z2754,Z6248,Z2754,Z2754⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3811,(R (R Z7750 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1384,(R Z4842 u72 72),Z1384,Z1384⟩,⟨Z2156,(R Z5564 u103 103),Z2156,Z2156⟩,⟨Z2872,Z6668,Z2872,Z2872⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4223 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z5242,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),Z5703,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3048 u127 127),Z6893,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z1096,Z4470,Z1096,Z1096⟩,⟨Z1799,(R (R Z5336 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u113 Z2552 113),(R Z5830 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3320,Z7148,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3645,(R (R Z7616 u44 44) u108 108),(R u12 Z146 12)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4772 u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1999,Z5459,Z1999,Z1999⟩,⟨Z2777,Z6456,Z2777,Z2777⟩⟩,⟨⟨(R Z378 u16 16),Z3873,(R (R Z7800 u44 44) u108 108),(R Z378 u16 16)⟩,⟨Z1406,(R Z4866 u72 72),Z1406,Z1406⟩,⟨Z2187,(R Z5600 u103 103),Z2187,Z2187⟩,⟨(R u113 Z2928 113),Z6736,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4264 u20 20) u84 84),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1565 29),Z5264,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5732,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3082,Z6984,Z3082,Z3082⟩⟩,⟨⟨Z1135,Z4538,Z1135,Z1135⟩,⟨Z1830,(R (R Z5358 u20 20) u84 84),Z1830,Z1830⟩,⟨(R u49 Z2590 49),Z5869,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3384,(R (R Z7241 u44 44) u108 108),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3495,Z7344,(R u65 Z30 65)⟩,⟨Z1172,(R Z4590 u103 103),Z1172,Z1172⟩,⟨(R Z1870 u108 108),(R (R Z5380 u20 20) u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2653 u20 20),Z6032,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z247,Z3715,(R (R Z7690 u44 44) u108 108),Z247⟩,⟨Z1332,(R (R (R Z4795 u20 20) u72 72) u84 84),Z1332,Z1332⟩,⟨Z2047,Z5504,Z2047,Z2047⟩,⟨(R (R Z2837 u103 103) u127 127),Z6548,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4010 u72 72),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1452,(R (R Z5195 u20 20) u84 84),Z1452,Z1452⟩,⟨Z2241,Z5653,Z2241,Z2241⟩,⟨Z2983,Z6820,Z2983,Z2983⟩⟩,⟨⟨Z927,Z4318,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5293,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z5770,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3208 u128 128),Z7059,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,Z7489,(R u65 Z64 65)⟩,⟨Z1195,(R Z4634 u103 103),Z1195,Z1195⟩,⟨Z1948,(R (R Z5403 u20 20) u84 84),Z1948,Z1948⟩,⟨(R Z2705 u61 61),Z6132,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z309,Z3763,(R (R Z7716 u44 44) u108 108),Z309⟩,⟨Z1356,(R Z4823 u72 72),Z1356,Z1356⟩,⟨(R Z2082 u72 72),Z5538,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2853,Z6612,Z2853,Z2853⟩⟩,⟨⟨(R Z562 u76 76),(R Z4042 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),Z5220,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z5676,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3009,(R (R Z6856 u44 44) u108 108),Z3009,Z3009⟩⟩,⟨⟨(R Z985 u84 84),Z4414,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1753,(R (R (R Z5319 u20 20) u84 84) u103 103),Z1753,Z1753⟩,⟨(R u49 Z2523 49),Z5808,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 Z3276 64),Z7119,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R (R Z7547 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z1221,Z4696,Z1221,Z1221⟩,⟨Z1971,Z5437,Z1971,Z1971⟩,⟨Z2762,Z6408,Z2762,Z2762⟩⟩,⟨⟨Z356,Z3823,Z7759,Z356⟩,⟨Z1390,(R Z4847 u72 72),Z1390,Z1390⟩,⟨Z2161,Z5574,Z2161,Z2161⟩,⟨Z2879,Z6696,Z2879,Z2879⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4236,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 Z1531 93),Z5248,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),Z5718,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3052,Z6919,Z3052,Z3052⟩⟩,⟨⟨Z1108,Z4502,Z1108,Z1108⟩,⟨(R Z1812 u103 103),(R (R Z5341 u20 20) u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),Z5838,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3335,(R (R Z7155 u44 44) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3671,Z7639,(R u12 Z159 12)⟩,⟨(R u29 Z1260 29),(R (R Z4776 u72 72) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2030,Z5469,Z2030,Z2030⟩,⟨Z2781,Z6472,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R (R Z7820 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1410,(R Z4874 u72 72),Z1410,Z1410⟩,⟨Z2206,Z5605,Z2206,Z2206⟩,⟨Z2942,(R (R Z6741 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4272 u20 20) u84 84),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5269 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5739,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R Z3100 u128 128),(R (R Z6994 u44 44) u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1140,Z4544,Z1140,Z1140⟩,⟨(R Z1840 u44 44),(R (R Z5363 u20 20) u84 84),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2604 113),Z5960,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3395,(R (R Z7272 u44 44) u108 108),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z7309,(R u65 Z19 65)⟩,⟨Z1146,Z4556,Z1146,Z1146⟩,⟨Z1851,(R (R Z5368 u20 20) u84 84),Z1851,Z1851⟩,⟨(R u113 Z2615 113),Z5988,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3680,Z7647,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1292 93),(R (R (R Z4784 u20 20) u72 72) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2035,(R Z5485 u103 103),Z2035,Z2035⟩,⟨(R u63 Z2795 63),Z6500,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z459,Z3884,(R (R Z7828 u44 44) u108 108),Z459⟩,⟨(R u12 Z1416 12),(R (R Z4881 u72 72) u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2215,Z5620,Z2215,Z2215⟩,⟨Z2965,Z6766,Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4284 u20 20) u84 84) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),Z5279,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u64 Z2443 64),Z5745,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7014,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,Z7351,(R u1 Z36 1)⟩,⟨Z1179,Z4604,Z1179,Z1179⟩,⟨(R u109 Z1917 109),(R (R Z5387 u20 20) u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2665,Z6064,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z281 78),Z3733,Z7701,(R u78 Z281 78)⟩,⟨Z1343,(R Z4803 u72 72),Z1343,Z1343⟩,⟨Z2052,Z5517,Z2052,Z2052⟩,⟨(R u64 Z2842 64),Z6572,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z531,(R (R Z4018 u72 72) u103 103),Z531,Z531⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R (R Z5200 u20 20) u84 84) u103 103),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2302 45),Z5663,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2988,Z6830,Z2988,Z2988⟩⟩,⟨⟨(R Z933 u84 84),Z4362,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5300,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z5786,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z7066,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,Z7497,(R u65 Z70 65)⟩,⟨Z1200,Z4651,Z1200,Z1200⟩,⟨Z1956,(R (R Z5409 u20 20) u84 84),Z1956,Z1956⟩,⟨(R u113 Z2720 113),Z6156,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z322,Z3793,Z7728,Z322⟩,⟨Z1362,(R (R Z4830 u72 72) u103 103),Z1362,Z1362⟩,⟨(R u109 Z2116 109),Z5549,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2858 64),(R (R Z6636 u44 44) u108 108),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u12 Z573 12),Z4202,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5230,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2329,Z5688,Z2329,Z2329⟩,⟨Z3029,(R (R Z6864 u44 44) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4439 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1761,(R (R Z5325 u20 20) u84 84),Z1761,Z1761⟩,⟨(R u49 Z2529 49),(R Z5817 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u64 Z3281 64),Z7126,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,Z7586,(R u65 Z125 65)⟩,⟨Z1229,Z4710,Z1229,Z1229⟩,⟨Z1976,Z5448,Z1976,Z1976⟩,⟨Z2770,Z6428,Z2770,Z2770⟩⟩,⟨⟨Z365,Z3847,(R (R Z7777 u44 44) u108 108),Z365⟩,⟨Z1395,(R Z4855 u72 72),Z1395,Z1395⟩,⟨Z2179,Z5587,Z2179,Z2179⟩,⟨Z2889,Z6719,Z2889,Z2889⟩⟩,⟨⟨(R Z747 u16 16),Z4246,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5255,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5723,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u64 Z3059 64),Z6948,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z1120,(R Z4522 u103 103),Z1120,Z1120⟩,⟨Z1818,(R (R Z5349 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z5855,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3353,Z7180,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,Z7323,(R u65 Z23 65)⟩,⟨Z1151,Z4567,Z1151,Z1151⟩,⟨Z1860,(R (R Z5373 u20 20) u84 84),Z1860,Z1860⟩,⟨Z2628,(R (R Z6001 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z3689,(R (R Z7660 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1315,(R (R (R Z4788 u20 20) u72 72) u84 84),Z1315,Z1315⟩,⟨Z2039,Z5494,Z2039,Z2039⟩,⟨(R u63 Z2802 63),Z6520,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z495,(R (R (R Z3986 u20 20) u72 72) u84 84),Z495,Z495⟩,⟨(R u12 Z1423 12),(R Z4895 u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2232,(R Z5628 u103 103),Z2232,Z2232⟩,⟨Z2972,Z6771,Z2972,Z2972⟩⟩,⟨⟨Z900,(R (R Z4296 u20 20) u84 84),Z900,Z900⟩,⟨(R Z1627 u16 16),Z5283,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u80 Z2476 80),(R Z5753 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3169 64),Z7037,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R (R Z7370 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z1183,Z4610,Z1183,Z1183⟩,⟨Z1936,(R (R (R Z5393 u20 20) u84 84) u103 103),Z1936,Z1936⟩,⟨Z2675,Z6080,Z2675,Z2675⟩⟩,⟨⟨(R u78 Z291 78),Z3741,Z7707,(R u78 Z291 78)⟩,⟨Z1347,(R Z4811 u72 72),Z1347,Z1347⟩,⟨Z2068,Z5525,Z2068,Z2068⟩,⟨Z2846,Z6584,Z2846,Z2846⟩⟩,⟨⟨Z555,(R Z4023 u72 72),Z555,Z555⟩,⟨(R u29 Z1477 29),(R (R Z5204 u20 20) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5667,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z2994,Z6837,Z2994,Z2994⟩⟩,⟨⟨(R Z960 u20 20),Z4378,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1730,Z5307,Z1730,Z1730⟩,⟨(R u113 Z2515 113),(R Z5793 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z7098,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,Z7517,(R u1 Z90 1)⟩,⟨Z1205,Z4662,Z1205,Z1205⟩,⟨Z1962,(R (R Z5415 u20 20) u84 84),Z1962,Z1962⟩,⟨Z2736,Z6200,Z2736,Z2736⟩⟩,⟨⟨Z343,Z3800,Z7745,Z343⟩,⟨Z1380,(R Z4838 u72 72),Z1380,Z1380⟩,⟨Z2136,(R Z5561 u103 103),Z2136,Z2136⟩,⟨Z2867,Z6656,Z2867,Z2867⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4215,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1505 29),Z5236,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),Z5699,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3045,Z6869,Z3045,Z3045⟩⟩,⟨⟨(R u93 Z1083 93),Z4455,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1770,(R (R Z5331 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u113 Z2549 113),(R Z5824 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3317,Z7139,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,Z7601,(R u65 Z129 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4722,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1987,(R Z5456 u103 103),Z1987,Z1987⟩,⟨Z2774,Z6444,Z2774,Z2774⟩⟩,⟨⟨(R Z374 u16 16),Z3861,(R (R Z7797 u44 44) u108 108),(R Z374 u16 16)⟩,⟨Z1402,(R (R Z4860 u72 72) u103 103),Z1402,Z1402⟩,⟨(R Z2184 u108 108),Z5595,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u49 Z2895 49),Z6727,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4258 u20 20) u84 84),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1556 29),(R Z5260 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z5728 u103 103),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u64 Z3070 64),Z6971,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z1131,Z4531,Z1131,Z1131⟩,⟨Z1824,(R (R Z5354 u20 20) u84 84),Z1824,Z1824⟩,⟨(R u49 Z2587 49),Z5863,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3373,(R (R Z7231 u44 44) u108 108),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R (R Z7336 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z1167,Z4576,Z1167,Z1167⟩,⟨Z1867,(R (R Z5377 u20 20) u84 84),Z1867,Z1867⟩,⟨(R Z2650 u20 20),Z6016,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R (R Z7669 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1328,(R (R (R Z4792 u20 20) u72 72) u84 84),Z1328,Z1328⟩,⟨Z2044,Z5500,Z2044,Z2044⟩,⟨Z2817,Z6540,Z2817,Z2817⟩⟩,⟨⟨(R Z509 u76 76),(R Z4002 u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1440,(R Z4901 u72 72),Z1440,Z1440⟩,⟨(R Z2238 u108 108),Z5639,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2978,(R (R Z6811 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4306 u20 20) u84 84),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1654 u128 128),(R Z5289 u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2496 49),(R Z5765 u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3205 u128 128),Z7055,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3542,(R (R Z7379 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z1191,(R Z4622 u103 103),Z1191,Z1191⟩,⟨Z1945,(R (R Z5399 u20 20) u84 84),Z1945,Z1945⟩,⟨(R Z2679 u84 84),Z6096,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z300,Z3760,(R (R Z7713 u44 44) u108 108),Z300⟩,⟨Z1353,(R Z4819 u72 72),Z1353,Z1353⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5534 u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2850,(R (R Z6601 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R Z559 u76 76),(R Z4036 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1486 93),Z5212,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z5673,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 Z3000 63),Z6845,(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨Z981,Z4402,Z981,Z981⟩,⟨Z1750,(R (R Z5316 u20 20) u84 84),Z1750,Z1750⟩,⟨(R u113 Z2519 113),Z5800,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z7110,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,(R (R Z7532 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z1215,Z4686,Z1215,Z1215⟩,⟨Z1967,Z5427,Z1967,Z1967⟩,⟨Z2756,Z6260,Z2756,Z2756⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3813,(R (R Z7751 u44 44) u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨Z1385,(R Z4844 u72 72),Z1385,Z1385⟩,⟨(R Z2157 u44 44),Z5567,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2873,Z6676,Z2873,Z2873⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4226,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1528 93),Z5243,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),Z5712,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3049,(R (R Z6894 u44 44) u108 108),Z3049,Z3049⟩⟩,⟨⟨Z1098,Z4474,Z1098,Z1098⟩,⟨Z1800,(R (R Z5337 u20 20) u84 84),Z1800,Z1800⟩,⟨(R u113 Z2553 113),(R Z5832 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3325,(R (R Z7152 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3649,Z7635,(R u12 Z150 12)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4773 u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2001,Z5460,Z2001,Z2001⟩,⟨Z2778,Z6460,Z2778,Z2778⟩⟩,⟨⟨(R Z379 u16 16),Z3874,(R (R Z7801 u44 44) u108 108),(R Z379 u16 16)⟩,⟨Z1407,(R (R Z4868 u72 72) u103 103),Z1407,Z1407⟩,⟨(R Z2188 u108 108),Z5602,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2933 113),Z6737,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4266 u20 20) u84 84),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5265,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2395 45),Z5734,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3087,(R (R Z6985 u44 44) u108 108),Z3087,Z3087⟩⟩,⟨⟨Z1136,Z4539,Z1136,Z1136⟩,⟨Z1831,(R (R Z5359 u20 20) u84 84),Z1831,Z1831⟩,⟨(R u49 Z2591 49),Z5874,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3385,(R (R Z7250 u44 44) u108 108),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3496,Z7345,(R u65 Z31 65)⟩,⟨Z1173,(R Z4591 u103 103),Z1173,Z1173⟩,⟨Z1871,(R (R (R Z5382 u20 20) u84 84) u103 103),Z1871,Z1871⟩,⟨(R Z2654 u20 20),Z6036,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z263,Z3716,Z7691,Z263⟩,⟨Z1335,(R (R (R Z4796 u20 20) u72 72) u84 84),Z1335,Z1335⟩,⟨Z2048,Z5506,Z2048,Z2048⟩,⟨(R (R Z2838 u103 103) u127 127),Z6552,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z517 12),(R Z4012 u72 72),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5196 u20 20) u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2297 45),(R Z5655 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2984,Z6821,Z2984,Z2984⟩⟩,⟨⟨Z928,Z4322,Z928,Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5294,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),Z5780,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3209,Z7060,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,Z7491,(R u65 Z65 65)⟩,⟨Z1196,(R Z4635 u103 103),Z1196,Z1196⟩,⟨Z1950,(R (R Z5404 u20 20) u84 84),Z1950,Z1950⟩,⟨(R u113 Z2708 113),Z6136,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z310,Z3764,Z7718,Z310⟩,⟨Z1357,(R Z4824 u72 72),Z1357,Z1357⟩,⟨Z2083,Z5539,Z2083,Z2083⟩,⟨(R u64 Z2854 64),Z6616,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4043 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1492 93),Z5224,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R Z5680 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u63 Z3012 63),Z6858,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z986 u84 84),Z4422,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1755,(R (R Z5321 u20 20) u84 84),Z1755,Z1755⟩,⟨(R u49 Z2524 49),Z5809,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u64 Z3277 64),Z7120,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R (R Z7548 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R Z1223 u20 20),Z4698,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1972,Z5438,Z1972,Z1972⟩,⟨Z2763,Z6412,Z2763,Z2763⟩⟩,⟨⟨Z357,Z3824,(R (R Z7769 u44 44) u108 108),Z357⟩,⟨Z1391,(R Z4850 u72 72),Z1391,Z1391⟩,⟨(R Z2162 u44 44),Z5578,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2882,Z6704,Z2882,Z2882⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4238,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5249,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2361 109),Z5719,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3053 64),Z6924,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z1111,Z4506,Z1111,Z1111⟩,⟨(R Z1813 u103 103),(R (R Z5342 u20 20) u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),Z5847,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3337,(R (R Z7156 u44 44) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3672,Z7641,(R Z164 u20 20)⟩,⟨(R u29 Z1261 29),(R Z4779 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2031,Z5474,Z2031,Z2031⟩,⟨Z2782,Z6476,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R (R Z7821 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1411,(R (R Z4876 u72 72) u103 103),Z1411,Z1411⟩,⟨Z2209,Z5606,Z2209,Z2209⟩,⟨Z2946,Z6742,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4274 u20 20) u84 84),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1580 93),Z5273,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),Z5740,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6996,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z1142,Z4547,Z1142,Z1142⟩,⟨Z1845,(R (R Z5364 u20 20) u84 84),Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z5964,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3397,(R (R Z7273 u44 44) u108 108),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3460,Z7311,(R u65 Z20 65)⟩,⟨Z1147,(R Z4559 u103 103),Z1147,Z1147⟩,⟨Z1854,(R (R Z5369 u20 20) u84 84),Z1854,Z1854⟩,⟨(R u113 Z2616 113),Z5992,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3682,Z7649,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1293 93),(R (R (R Z4785 u20 20) u72 72) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2036,(R Z5486 u103 103),Z2036,Z2036⟩,⟨(R u63 Z2796 63),(R (R Z6508 u44 44) u108 108),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u12 Z475 12),Z3885,(R (R Z7830 u44 44) u108 108),(R u12 Z475 12)⟩,⟨Z1417,(R Z4884 u72 72),Z1417,Z1417⟩,⟨Z2229,Z5621,Z2229,Z2229⟩,⟨Z2968,Z6767,Z2968,Z2968⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4288 u20 20) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),Z5280,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u64 Z2449 64),Z5747,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7016 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R (R Z7355 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z1180,Z4606,Z1180,Z1180⟩,⟨(R Z1920 u103 103),(R (R Z5388 u20 20) u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2666,Z6068,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z282 78),Z3735,Z7703,(R u78 Z282 78)⟩,⟨Z1344,(R Z4808 u72 72),Z1344,Z1344⟩,⟨Z2053,Z5519,Z2053,Z2053⟩,⟨Z2843,(R (R Z6573 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨Z550,(R (R Z4019 u72 72) u103 103),Z550,Z550⟩,⟨(R u29 Z1469 29),(R (R Z5201 u20 20) u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),(R Z5664 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2989,Z6831,Z2989,Z2989⟩⟩,⟨⟨Z934,Z4363,Z934,Z934⟩,⟨Z1712,Z5303,Z1712,Z1712⟩,⟨(R u113 Z2512 113),(R Z5790 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z7083,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,Z7501,(R u65 Z71 65)⟩,⟨Z1201,Z4654,Z1201,Z1201⟩,⟨Z1957,(R (R Z5410 u20 20) u84 84),Z1957,Z1957⟩,⟨(R u113 Z2726 113),Z6160,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z323,Z3794,(R (R Z7734 u44 44) u108 108),Z323⟩,⟨Z1368,(R Z4831 u72 72),Z1368,Z1368⟩,⟨(R u109 Z2121 109),(R Z5551 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2859,(R (R Z6640 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u12 Z579 12),Z4203,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1501 29),Z5231,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z5689,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3033,(R (R Z6865 u44 44) u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u93 Z1076 93),Z4442,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1762,(R (R Z5328 u20 20) u84 84),Z1762,Z1762⟩,⟨(R u49 Z2530 49),(R Z5819 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u64 Z3282 64),(R (R Z7130 u44 44) u108 108),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R (R Z7590 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z1231,Z4711,Z1231,Z1231⟩,⟨Z1978,Z5449,Z1978,Z1978⟩,⟨Z2771,Z6432,Z2771,Z2771⟩⟩,⟨⟨Z366,Z3854,(R (R Z7778 u44 44) u108 108),Z366⟩,⟨Z1396,(R Z4856 u72 72),Z1396,Z1396⟩,⟨Z2180,Z5588,Z2180,Z2180⟩,⟨(R Z2890 u128 128),Z6720,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4247,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,Z5256,Z1553,Z1553⟩,⟨Z2382,(R Z5725 u103 103),Z2382,Z2382⟩,⟨Z3061,(R (R Z6952 u44 44) u108 108),Z3061,Z3061⟩⟩,⟨⟨Z1124,(R Z4523 u103 103),Z1124,Z1124⟩,⟨Z1819,(R (R Z5350 u20 20) u84 84),Z1819,Z1819⟩,⟨(R u49 Z2577 49),Z5857,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3357,(R (R Z7181 u44 44) u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7330,(R u65 Z24 65)⟩,⟨Z1154,Z4568,Z1154,Z1154⟩,⟨Z1863,(R (R (R Z5374 u20 20) u84 84) u103 103),Z1863,Z1863⟩,⟨Z2642,(R (R Z6004 u44 44) u108 108),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z226 65),Z3691,Z7663,(R u65 Z226 65)⟩,⟨Z1321,(R (R (R Z4789 u20 20) u72 72) u84 84),Z1321,Z1321⟩,⟨Z2040,Z5495,Z2040,Z2040⟩,⟨(R u63 Z2804 63),Z6524,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u78 Z502 78),(R (R (R Z3988 u20 20) u72 72) u84 84),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u12 Z1425 12),(R Z4896 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2235,(R Z5629 u103 103),Z2235,Z2235⟩,⟨Z2973,(R (R Z6772 u44 44) u108 108),Z2973,Z2973⟩⟩,⟨⟨Z901,(R (R Z4300 u20 20) u84 84),Z901,Z901⟩,⟨(R u80 Z1638 80),(R Z5286 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5757,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 Z3173 64),Z7041,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,Z7371,(R u1 Z42 1)⟩,⟨Z1186,Z4611,Z1186,Z1186⟩,⟨Z1937,(R (R (R Z5394 u20 20) u84 84) u103 103),Z1937,Z1937⟩,⟨(R Z2676 u84 84),Z6084,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z292,Z3756,Z7708,Z292⟩,⟨Z1348,(R Z4815 u72 72),Z1348,Z1348⟩,⟨Z2070,Z5527,Z2070,Z2070⟩,⟨Z2847,Z6588,Z2847,Z2847⟩⟩,⟨⟨Z556,(R Z4027 u72 72),Z556,Z556⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5205 u20 20) u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2313 109),Z5668,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2996,Z6840,Z2996,Z2996⟩⟩,⟨⟨Z962,Z4382,Z962,Z962⟩,⟨Z1735,Z5308,Z1735,Z1735⟩,⟨(R u113 Z2516 113),(R Z5794 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7099,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,Z7520,(R u1 Z91 1)⟩,⟨Z1209,Z4666,Z1209,Z1209⟩,⟨Z1963,Z5420,Z1963,Z1963⟩,⟨Z2748,(R (R Z6208 u44 44) u108 108),Z2748,Z2748⟩⟩,⟨⟨(R Z347 u72 72),Z3803,(R (R Z7748 u44 44) u108 108),(R Z347 u72 72)⟩,⟨Z1381,(R Z4839 u72 72),Z1381,Z1381⟩,⟨Z2144,(R Z5562 u103 103),Z2144,Z2144⟩,⟨Z2869,Z6660,Z2869,Z2869⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4216,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1507 29),Z5238,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),Z5700,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3046 u127 127),Z6889,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z1091,Z4458,Z1091,Z1091⟩,⟨Z1788,(R (R (R Z5332 u20 20) u84 84) u103 103),Z1788,Z1788⟩,⟨(R u113 Z2550 113),(R Z5825 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3318,Z7141,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R (R Z7613 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4724,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1996,Z5457,Z1996,Z1996⟩,⟨Z2775,Z6449,Z2775,Z2775⟩⟩,⟨⟨(R Z375 u16 16),Z3866,(R (R Z7798 u44 44) u108 108),(R Z375 u16 16)⟩,⟨Z1404,(R Z4863 u72 72),Z1404,Z1404⟩,⟨(R Z2185 u108 108),Z5598,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2921 113),Z6732,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4260 u20 20) u84 84),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5261,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2386 45),(R Z5729 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3076 u44 44),Z6974,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z1133,Z4534,Z1133,Z1133⟩,⟨Z1825,(R (R Z5356 u20 20) u84 84),Z1825,Z1825⟩,⟨(R u49 Z2588 49),Z5864,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3375,Z7239,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,Z7337,(R u65 Z28 65)⟩,⟨Z1169,Z4579,Z1169,Z1169⟩,⟨(R Z1868 u108 108),(R (R Z5378 u20 20) u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2651 u20 20),Z6020,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3712,(R (R Z7671 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z1329,(R (R (R Z4793 u20 20) u72 72) u84 84),Z1329,Z1329⟩,⟨Z2045,Z5501,Z2045,Z2045⟩,⟨Z2820,(R (R Z6541 u44 44) u108 108),Z2820,Z2820⟩⟩,⟨⟨Z512,(R Z4006 u72 72),Z512,Z512⟩,⟨Z1443,(R (R Z5193 u20 20) u84 84),Z1443,Z1443⟩,⟨(R Z2239 u108 108),Z5644,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2979,Z6818,Z2979,Z2979⟩⟩,⟨⟨Z908,(R (R Z4308 u20 20) u84 84),Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5290 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2499 49),(R Z5766 u103 103),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3206 u128 128),Z7056,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3543,(R (R Z7380 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1193,(R Z4623 u103 103),Z1193,Z1193⟩,⟨Z1946,(R (R Z5400 u20 20) u84 84),Z1946,Z1946⟩,⟨(R Z2680 u84 84),Z6120,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z303,Z3761,(R (R Z7714 u44 44) u108 108),Z303⟩,⟨Z1354,(R Z4821 u72 72),Z1354,Z1354⟩,⟨(R (R Z2080 u72 72) u103 103),Z5535,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u64 Z2851 64),(R (R Z6604 u44 44) u108 108),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4038 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1488 93),Z5216,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z5674,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u63 Z3005 63),(R (R Z6849 u44 44) u108 108),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R Z983 u84 84),Z4406,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1751,(R (R Z5317 u20 20) u84 84),Z1751,Z1751⟩,⟨(R u113 Z2521 113),Z5802,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 (R u63 Z3274 63) 64),(R (R Z7111 u44 44) u108 108),(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R (R Z7539 u44 44) u108 108),(R u1 Z102 1)⟩,⟨Z1216,Z4687,Z1216,Z1216⟩,⟨Z1968,Z5432,Z1968,Z1968⟩,⟨Z2757,(R (R Z6268 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3816,(R (R Z7752 u44 44) u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨Z1388,(R Z4845 u72 72),Z1388,Z1388⟩,⟨(R Z2158 u44 44),Z5568,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2876,Z6680,Z2876,Z2876⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4227,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5245,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2358 109),Z5715,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3050 u127 127),Z6895,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z1101,(R Z4482 u103 103),Z1101,Z1101⟩,⟨Z1801,(R (R Z5338 u20 20) u84 84),Z1801,Z1801⟩,⟨(R u113 Z2554 113),(R Z5833 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3328,(R (R Z7153 u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3651,(R (R Z7636 u44 44) u108 108),(R u12 Z152 12)⟩,⟨Z1254,(R Z4774 u72 72),Z1254,Z1254⟩,⟨Z2002,Z5461,Z2002,Z2002⟩,⟨Z2779,Z6464,Z2779,Z2779⟩⟩,⟨⟨Z406,Z3875,(R (R Z7818 u44 44) u108 108),Z406⟩,⟨Z1408,(R Z4872 u72 72),Z1408,Z1408⟩,⟨Z2189,Z5603,Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z6738,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4268 u20 20) u84 84),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1567 29),Z5266,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z5736,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3093,Z6987,Z3093,Z3093⟩⟩,⟨⟨Z1137,Z4540,Z1137,Z1137⟩,⟨Z1834,(R (R Z5360 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u113 Z2602 113),(R (R Z5926 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3392,Z7252,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3498,(R (R Z7346 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1175,(R Z4592 u103 103),Z1175,Z1175⟩,⟨(R u45 Z1873 45),(R (R Z5383 u20 20) u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2659,Z6052,Z2659,Z2659⟩⟩,⟨⟨(R Z268 u14 14),Z3719,Z7692,(R Z268 u14 14)⟩,⟨Z1336,(R (R (R Z4797 u20 20) u72 72) u84 84),Z1336,Z1336⟩,⟨Z2049,Z5510,Z2049,Z2049⟩,⟨(R (R Z2839 u103 103) u127 127),Z6556,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4014 u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1462 u76 76),(R (R Z5197 u20 20) u84 84),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2298 45),Z5657,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2985,(R (R Z6822 u44 44) u108 108),Z2985,Z2985⟩⟩,⟨⟨(R Z930 u84 84),Z4332,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5296,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z5781,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R (R Z7061 u44 44) u108 108),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,Z7492,(R u65 Z67 65)⟩,⟨Z1197,(R Z4639 u103 103),Z1197,Z1197⟩,⟨Z1951,(R (R Z5405 u20 20) u84 84),Z1951,Z1951⟩,⟨(R u113 Z2713 113),Z6140,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z314,Z3765,Z7719,Z314⟩,⟨Z1358,(R Z4826 u72 72),Z1358,Z1358⟩,⟨(R u45 Z2084 45),Z5540,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2855 64),Z6620,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z564,(R (R Z4190 u20 20) u84 84),Z564,Z564⟩,⟨(R u93 Z1493 93),Z5225,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R Z5682 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 Z3018 63),Z6859,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z988,Z4426,Z988,Z988⟩,⟨Z1758,(R (R Z5322 u20 20) u84 84),Z1758,Z1758⟩,⟨(R u49 Z2525 49),Z5811,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u64 Z3278 64),(R (R Z7121 u44 44) u108 108),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,Z7567,(R u65 Z116 65)⟩,⟨(R Z1224 u20 20),Z4700,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1973,Z5441,Z1973,Z1973⟩,⟨Z2764,Z6416,Z2764,Z2764⟩⟩,⟨⟨Z359,Z3829,Z7771,Z359⟩,⟨Z1392,(R (R Z4851 u72 72) u103 103),Z1392,Z1392⟩,⟨Z2170,Z5579,Z2170,Z2170⟩,⟨Z2885,Z6713,Z2885,Z2885⟩⟩,⟨⟨Z724,Z4239,Z724,Z724⟩,⟨(R u93 Z1533 93),(R Z5250 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5720,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3054,(R (R Z6925 u44 44) u108 108),Z3054,Z3054⟩⟩,⟨⟨Z1114,Z4515,Z1114,Z1114⟩,⟨(R Z1814 u103 103),(R (R Z5345 u20 20) u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),Z5848,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3339,Z7176,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3675,Z7643,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1281 93),(R Z4780 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,Z5478,Z2032,Z2032⟩,⟨Z2783,Z6480,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R (R Z7823 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1412,(R (R Z4878 u72 72) u103 103),Z1412,Z1412⟩,⟨(R Z2211 u44 44),Z5612,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2958,Z6744,Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4276 u20 20) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),Z5275,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2412 109),Z5741,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3102 u108 108),(R (R Z7002 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z1143,Z4548,Z1143,Z1143⟩,⟨Z1847,(R (R (R Z5365 u20 20) u84 84) u103 103),Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z5968,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3399,(R (R Z7276 u44 44) u108 108),Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31597 ok31597)
