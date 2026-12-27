import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s33835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555360443678942) (lf 16376004724) (lf 57349)) (node (lf 11068532865973856059404) (lf 810742501865848876) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027366537) (lf 138550545711156) (lf 14027366537) (lf 14027366537)) (node (lf 15638241445) (lf 16845930564) (lf 15638241445) (lf 15638241445))) (node (node (lf 1122437) (lf 3359035) (lf 1122437) (lf 1122437)) (node (lf 16308953267) (lf 1116998271643877440) (lf 16308953267) (lf 16308953267)) (node (lf 1071978771065159878) (lf 1116988373153251374) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 68727060930661) (lf 936845488643768328) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 810733704834072708) (lf 3178869) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543157) (lf 1144052856904466556) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164759) (lf 698134917183275016) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507192107241) (lf 82472901722126) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88255274414894044026257412) (lf 810733699330375708) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 95667980976156) (lf 8523358271) (lf 8523358271)) (node (lf 15101304989) (lf 1130533258909286422) (lf 15101304989) (lf 15101304989)) (node (lf 140204310421719) (lf 101165136543766) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1597579) (lf 3514795) (lf 108864805060676) (lf 1597579)) (node (lf 6936768500368374268044) (lf 819750800632234030) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679563) (lf 138551351017536) (lf 1679563) (lf 1679563)) (node (lf 7986798631) (lf 1130538760896692312) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049483) (lf 3293509) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322573461) (lf 1080976073842098252) (lf 134702322573461) (lf 134702322573461)) (node (lf 1712333) (lf 1116991671688134708) (lf 1712333) (lf 1712333)) (node (lf 132507057823949) (lf 134149546344456) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3825393685) (lf 3416479) (lf 3825393685) (lf 3825393685)) (node (lf 499763) (lf 688144) (lf 499763) (lf 499763)) (node (lf 66526963769429) (lf 1130534357481406472) (lf 66526963769429) (lf 66526963769429)) (node (lf 16443662515) (lf 7674521155976508391444) (lf 16443662515) (lf 16443662515))) (node (node (lf 15503581351) (lf 1135014318951071772) (lf 15503581351) (lf 15503581351)) (node (lf 175926223028280) (lf 7527055294175667142684) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 1130533259983028262) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440393785) (lf 107763145932836) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 11074084997) (lf 3424537) (lf 129756331606096) (lf 11074084997)) (node (lf 131404458762415) (lf 1080962877555081268) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939107644646129676) (lf 131955757547606) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282196226605860044900) (lf 6124949611188743929864) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1215997189164187654) (lf 3424597) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 31339772698647) (lf 136352529055828) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 9150666024534118629430) (lf 16309182611) (lf 16309182611)) (node (lf 69826572574827) (lf 90169349013516) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1269907) (lf 1597456) (lf 1269907) (lf 1269907)) (node (lf 1564843) (lf 918829986595848208) (lf 1564843) (lf 1564843)) (node (lf 778267) (lf 10403020812) (lf 778267) (lf 778267)) (node (lf 136905641320629) (lf 7674674278363839266836) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12416589989) (lf 13087801408) (lf 12416589989) (lf 12416589989)) (node (lf 1728707) (lf 9372062967922403770396) (lf 1728707) (lf 1728707)) (node (lf 843843) (lf 138004682637422) (lf 843843) (lf 843843)) (node (lf 136905641107641) (lf 114360350015526) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 4765048839) (lf 4765048839)) (node (lf 12953460911) (lf 1116999922186387510) (lf 12953460911) (lf 12953460911)) (node (lf 8707854107422429315212) (lf 9371729710346070769708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712081641) (lf 792716006916276232) (lf 16712081641) (lf 16712081641))) (node (node (lf 14161207443) (lf 3539297) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 1117015863829921888) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254295) (lf 9150666036628746534988) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203773485231) (lf 7969885229540465754124) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1573020) (lf 131952334995472) (lf 1573020) (lf 1573020)) (node (lf 4094009373) (lf 1144019866924613648) (lf 4094009373) (lf 4094009373)) (node (lf 2056395) (lf 1130522263658627092) (lf 2056395) (lf 2056395)) (node (lf 66528440279095) (lf 6125057705276382412822) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 1400875) (lf 16107462768) (lf 1400875) (lf 1400875)) (node (lf 1761479) (lf 112161863598126) (lf 1761479) (lf 1761479)) (node (lf 1990819) (lf 1130538758749208632) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675216444) (lf 936857585956028486) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9408965512754617893054) (lf 107764488110136) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 918841537910636588) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638143185) (lf 12214501430) (lf 15638143185) (lf 15638143185)) (node (lf 16443547845) (lf 1130533262130511942) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3350935) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 1135012667535679552) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978771065127054) (lf 9150593962542034059310) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129722466349) (lf 7674674271766769500168) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3691175943) (lf 3277175) (lf 3691175943) (lf 3691175943)) (node (lf 106115288719541) (lf 810733698323546128) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191327264458147414166) (lf 1130494775062216712) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507192074417) (lf 1098975075632054286) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12148056197) (lf 878301993364799516) (lf 12148056197) (lf 12148056197)) (node (lf 12953575607) (lf 112160655638556) (lf 12953575607) (lf 12953575607)) (node (lf 1135030266232406172) (lf 10403102742) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 140204310323383) (lf 118757322850326) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1089541) (lf 3211529) (lf 127556503011396) (lf 1089541)) (node (lf 8707709974640019669132) (lf 1080959579020197934) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 123158993305676) (lf 1663115) (lf 1663115)) (node (lf 15638257863) (lf 16846094424) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093893) (lf 3293511) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025301) (lf 1135019269370642508) (lf 134702591025301) (lf 134702591025301)) (node (lf 1974481) (lf 9150449851752004452406) (lf 1974481) (lf 1974481)) (node (lf 132507057627309) (lf 78074720927756) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5973155863) (lf 3539325) (lf 5973155863) (lf 5973155863)) (node (lf 516147) (lf 16643981328) (lf 516147) (lf 516147)) (node (lf 15101272279) (lf 16845438984) (lf 15101272279) (lf 15101272279)) (node (lf 9224480056519836713138) (lf 82473304375316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 127005875364007) (lf 11678277678) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559225) (lf 9150404801462079504412) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457315920) (lf 11141341222) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528306077785) (lf 134151425392676) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 129756868477016) (lf 13221601413)) (node (lf 105015105872015) (lf 1144013272338382900) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 131956428636256) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621361844068098148) (lf 76974940848136) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 9346855575561) (lf 3490135) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 139648916504660) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610133) (lf 9372080996614564446262) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826572574767) (lf 936845488912203788) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10478164980977407000588) (lf 107214463729680) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056371) (lf 819754091852234768) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 1130522263255973902) (lf 1827037) (lf 1827037)) (node (lf 136905641205941) (lf 101165002326036) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15637880997) (lf 688163) (lf 15637880997) (lf 15637880997)) (node (lf 11953940565911115702338) (lf 105564659515436) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1925349) (lf 1441947) (lf 1925349) (lf 1925349)) (node (lf 9187586568371679461560) (lf 882806693846089784) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 13355786375) (lf 3522861) (lf 13355786375) (lf 13355786375)) (node (lf 16174686381) (lf 1144021519950659638) (lf 16174686381) (lf 16174686381)) (node (lf 14027415695) (lf 9371864818334892130348) (lf 14027415695) (lf 14027415695)) (node (lf 7449976939) (lf 7969669054559328321544) (lf 7449976939) (lf 7449976939))) (node (node (lf 1946329107) (lf 3342691) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925158) (lf 1117024657037197379) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1117010363385823316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16040911023) (lf 114358605185036) (lf 16040911023) (lf 16040911023))) (node (node (lf 15033958556) (lf 138551552344080) (lf 15033958556) (lf 15033958556)) (node (lf 12953559213) (lf 1135019264605519888) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 10403086356) (lf 6510321749) (lf 6510321749)) (node (lf 69826975031351) (lf 7305658333195195957270) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7181033515) (lf 16644333688) (lf 7181033515) (lf 7181033515)) (node (lf 15503909063) (lf 131953073193006) (lf 15503909063) (lf 15503909063)) (node (lf 7315726437) (lf 1130512371275055172) (lf 7315726437) (lf 7315726437)) (node (lf 1139548161054703836) (lf 972891880533196880) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 8781587028970692018232) (lf 1335429)) (node (lf 130303739125901) (lf 963864889196724268) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044953874766020804) (lf 136351656640566) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 7449944167) (lf 13288562758) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 3473729) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 112155823800387) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395921) (lf 9372062977818008420398) (lf 53331750395921) (lf 53331750395921)) (node (lf 110016824881924623630630988) (lf 101164197019656) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 118209782145171) (lf 3424633) (lf 118209782145171) (lf 118209782145171)) (node (lf 136902151184567) (lf 1116978477548142608) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798001593970114710) (lf 1130511267736879112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085498367919587504) (lf 101164599672846) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 125906229502117) (lf 918841536836894748) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 131951865233436) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 1130537657895387172) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363702) (lf 134150485868566) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 4630585349) (lf 3326223) (lf 114362497499206) (lf 4630585349)) (node (lf 61026049777679) (lf 1144009973803499566) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 139651667968076) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911015) (lf 15838961772) (lf 16040911015) (lf 16040911015))) (node (node (lf 918820095354028164) (lf 3490125) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857885867424759972) (lf 117653516222531) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132506252353741) (lf 9150503894947532996662) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127393965) (lf 81373255860236) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5973155849) (lf 3441023) (lf 5973155849) (lf 5973155849)) (node (lf 417835) (lf 810742494416699408) (lf 417835) (lf 417835)) (node (lf 136354476007638) (lf 882790748511567884) (lf 136354476007638) (lf 136354476007638)) (node (lf 64329148440629) (lf 9002758786880050085908) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 11208532105) (lf 12080930868) (lf 11208532105) (lf 11208532105)) (node (lf 1597507) (lf 7896125283639350624284) (lf 1597507) (lf 1597507)) (node (lf 15101305049) (lf 138001058758712) (lf 15101305049) (lf 15101305049)) (node (lf 13872496543863466033208) (lf 891809494383247398) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 134155988795496) (lf 1006706695)) (node (lf 8781505959783715651750) (lf 918834390481076278) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 136355548954736) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712016103) (lf 5534689829625983565832) (lf 16712016103) (lf 16712016103))) (node (node (lf 10035389073414974177288) (lf 3539291) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802102669491) (lf 1080981569252753494) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762089264516544363790356) (lf 9372062987713613070400) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194347) (lf 7231952416195958210572) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537312397) (lf 112163272884240) (lf 10537312397) (lf 10537312397)) (node (lf 9224227824150015983770) (lf 1135006070465789968) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 747682760227078164) (lf 1810587) (lf 1810587)) (node (lf 1135043461982863540) (lf 9002983966861419020308) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 15637815433) (lf 14362632278) (lf 15637815433) (lf 15637815433)) (node (lf 13758931077) (lf 123156845821996) (lf 13758931077) (lf 13758931077)) (node (lf 1925351) (lf 1130517868027969592) (lf 1925351) (lf 1925351)) (node (lf 1040507) (lf 1044936280431722552) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208417415) (lf 3375413) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 105564055699520) (lf 1466419) (lf 1466419)) (node (lf 16040845521) (lf 9372026947921477763116) (lf 16040845521) (lf 16040845521)) (node (lf 16040943819) (lf 90169080578056) (lf 16040943819) (lf 16040943819))) (node (node (lf 5704687637) (lf 3309929) (lf 5704687637) (lf 5704687637)) (node (lf 9076653868811560468630) (lf 1135039060579942512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 1117024657037197396) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856946281) (lf 9076842996352382992396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1368227) (lf 10940022812) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 138546787287056) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 1130494776001740822) (lf 6241820749) (lf 6241820749)) (node (lf 136905775538391) (lf 972874286602321942) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11745452171) (lf 16912769148) (lf 11745452171) (lf 11745452171)) (node (lf 15637995717) (lf 100067638165556) (lf 15637995717) (lf 15637995717)) (node (lf 7852630117) (lf 1130522266879852612) (lf 7852630117) (lf 7852630117)) (node (lf 9335178535360133824700) (lf 1071975470382039128) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 129754720993336) (lf 1335431)) (node (lf 103915728511117) (lf 1116999921515298860) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044953874766020744) (lf 12885590080) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7986864231) (lf 13959913552) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740957921293) (lf 3178821) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973740197) (lf 1008918477656555596) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513262256791060496) (lf 9150449850652492824628) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 139104127639757) (lf 118756383326216) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117659959222418) (lf 3187075) (lf 117659959222418) (lf 117659959222418)) (node (lf 16711622837) (lf 12080021520) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 972852292208517128) (lf 5973401685) (lf 5973401685)) (node (lf 1085497268139327664) (lf 130851414065166) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10847144907794593103878) (lf 1080971123422527516) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1441187619047702584) (lf 6420241642551826022428) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827031) (lf 1130511269750145062) (lf 1827031) (lf 1827031)) (node (lf 9372058511608756486326) (lf 891809494249029668) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630683653) (lf 3162391) (lf 135253218738246) (lf 4630683653)) (node (lf 97318524510375) (lf 98966985932852) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947140) (lf 16643981396) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 1130538762775740532) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3244369) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424645268) (lf 131948912214083) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7718215763) (lf 9371909859828724056118) (lf 7718215763) (lf 7718215763)) (node (lf 9298240007368015970476) (lf 8707538819708075819020) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1261056277933621256) (lf 89620666875920) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1548459) (lf 1080958476085461008) (lf 1548459) (lf 1548459)) (node (lf 1007709) (lf 1130517865075179532) (lf 1007709) (lf 1007709)) (node (lf 68727329300565) (lf 891809493175287828) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 15637815463) (lf 12214362166) (lf 15637815463) (lf 15637815463)) (node (lf 680003) (lf 1080949679992766492) (lf 680003) (lf 680003)) (node (lf 843877) (lf 138003206242392) (lf 843877) (lf 843877)) (node (lf 136905775554777) (lf 11812519974) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 135255903092846) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 1080963977066709046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 139654620758136) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145189) (lf 7969660047360073564168) (lf 16175145189) (lf 16175145189))) (node (node (lf 10134659219) (lf 3440993) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 1135024766928781398) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400518164) (lf 1135019264605585484) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114734831) (lf 8560117989505461846028) (lf 17114734831) (lf 17114734831))) (node (node (lf 14832345229) (lf 117660831105040) (lf 14832345229) (lf 14832345229)) (node (lf 8389140541) (lf 1144014369366392848) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 1130504671472320532) (lf 1826971) (lf 1826971)) (node (lf 2023543) (lf 130851816718356) (lf 2023543) (lf 2023543))) (node (node (lf 1044931881714614408) (lf 15033720928) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1468229559387742274) (lf 139649520484396) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1990891) (lf 1130533261190987832) (lf 1990891) (lf 1990891)) (node (lf 2056427) (lf 1107986675215024184) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1140924423) (lf 3506485) (lf 1140924423) (lf 1140924423)) (node (lf 12282405043) (lf 1008913531800387648) (lf 12282405043) (lf 12282405043)) (node (lf 13624729743) (lf 9150404811357684154414) (lf 13624729743) (lf 13624729743)) (node (lf 68727060930667) (lf 91268592222216) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 810733704834072708) (lf 3375473) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279136309) (lf 1135043456478969976) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441649815) (lf 9298276029010826690656) (lf 119311441649815) (lf 119311441649815)) (node (lf 1657386792662171752) (lf 134149814779916) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 29140078338053) (lf 878296495806578716) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980091037) (lf 1135043453861691408) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 1130511268676403222) (lf 6241755165) (lf 6241755165)) (node (lf 140204444672183) (lf 7969822184643240591382) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1417261) (lf 17046683715) (lf 1417261) (lf 1417261)) (node (lf 15638143175) (lf 117659824472116) (lf 15638143175) (lf 15638143175)) (node (lf 6778560549) (lf 1130538759554515012) (lf 6778560549) (lf 6778560549)) (node (lf 14093884496544902398014) (lf 15570698344) (lf 14093884496544902398014) (lf 14093884496544902398014)))))) (node (node (node (node (node (lf 548869) (lf 1148555360443678910) (lf 16510222454) (lf 548869)) (node (lf 90673421238057828838834188) (lf 819749701120606252) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638143173) (lf 139650057355316) (lf 15638143173) (lf 15638143173)) (node (lf 16443613413) (lf 1130517868967493702) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 3391803) (lf 1006739467) (lf 1006739467)) (node (lf 16308920467) (lf 1116998268757762112) (lf 16308920467) (lf 16308920467)) (node (lf 999913480043151502) (lf 1135002771931168814) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129722662989) (lf 972874285662797832) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 98966516703364) (lf 3309941) (lf 98966516703364) (lf 98966516703364)) (node (lf 66524816023605) (lf 10469212176) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804653068487) (lf 698136016694919176) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192107217) (lf 828759097989333006) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12148121765) (lf 878300893853155356) (lf 12148121765) (lf 12148121765)) (node (lf 4228309039) (lf 98966515908636) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 1130537656955863062) (lf 16980353229) (lf 16980353229)) (node (lf 140204310421687) (lf 107762206408726) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1335443) (lf 3547567) (lf 114362363281476) (lf 1335443)) (node (lf 8707709976289488486564) (lf 864786796906020910) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772262603) (lf 139650862661696) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 14496235547) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479093899) (lf 3342661) (lf 112710479093899) (lf 112710479093899)) (node (lf 103916265447589) (lf 1117004868713644108) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206733) (lf 9150548929844295155764) (lf 15101206733) (lf 15101206733)) (node (lf 132507057823917) (lf 135249057988616) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5972877333) (lf 3441021) (lf 5972877333) (lf 5972877333)) (node (lf 499755) (lf 14362001424) (lf 499755) (lf 499755)) (node (lf 6510288981) (lf 1130537656016338952) (lf 6510288981) (lf 6510288981)) (node (lf 16577880275) (lf 7969669061156398088212) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282290311) (lf 1144021518205829148) (lf 12282290311) (lf 12282290311)) (node (lf 175926223011896) (lf 783712102706954268) (lf 175926223011896) (lf 175926223011896)) (node (lf 12986944728738600517712) (lf 1130534359494672422) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440295513) (lf 114360215797796) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 135253889826896) (lf 13221568645)) (node (lf 131403519221903) (lf 1080971125033140276) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114897932) (lf 136353804124246) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1621357445551800420) (lf 792710509358055432) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11745222795) (lf 3490133) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508519) (lf 138549404860500) (lf 65424767508519) (lf 65424767508519)) (node (lf 1089988771729391762) (lf 9372026953419035902006) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129856929839) (lf 6789149493632830849036) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1269899) (lf 94568939094032) (lf 1269899) (lf 1269899)) (node (lf 1564827) (lf 1008901980485435408) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 16845471756) (lf 680011) (lf 680011)) (node (lf 139104664576181) (lf 7969822183543728963604) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11879620745) (lf 13691543628) (lf 11879620745) (lf 11879620745)) (node (lf 1613893) (lf 95669054717996) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 138005085290612) (lf 942147) (lf 942147)) (node (lf 1121531563521933528) (lf 118758396592166) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 9597689991) (lf 3440941) (lf 9597689991) (lf 9597689991)) (node (lf 16174686383) (lf 1135007172595253302) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898083468) (lf 7527082324569524437036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712081641) (lf 6789077433839769534472) (lf 16712081641) (lf 16712081641))) (node (node (lf 14161436819) (lf 3162467) (lf 14161436819) (lf 14161436819)) (node (lf 135802505322663) (lf 1117015865977405536) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 9372026965513663807564) (lf 65426780905495) (lf 65426780905495)) (node (lf 16040943791) (lf 9076689873965052117004) (lf 16040943791) (lf 16040943791))) (node (node (lf 1835164) (lf 131954482479120) (lf 1835164) (lf 1835164)) (node (lf 8389107757) (lf 112155823800336) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 1130537656821645332) (lf 1663131) (lf 1663131)) (node (lf 66528440148023) (lf 90170020102166) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3154485291) (lf 16107044931) (lf 3154485291) (lf 3154485291)) (node (lf 1892551) (lf 11677630510) (lf 1892551) (lf 1892551)) (node (lf 1597603) (lf 12349300792) (lf 1597603) (lf 1597603)) (node (lf 14020088513050138345532) (lf 972886382975057990) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 108863999754296) (lf 1106053)) (node (lf 130304007577771) (lf 94568939421740) (lf 130304007577771) (lf 130304007577771)) (node (lf 14564335753) (lf 117659958689846) (lf 14564335753) (lf 14564335753)) (node (lf 16443547813) (lf 1130534361642156102) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3375425) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 1135014321366990912) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071978770662473870) (lf 9371954891426951331886) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68726792429613) (lf 7969822176946659196936) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5838659591) (lf 3342711) (lf 5838659591) (lf 5838659591)) (node (lf 12416639157) (lf 864776894657298448) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 138000521560072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507057856689) (lf 11812323342) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15369412773) (lf 864780749122306076) (lf 15369412773) (lf 15369412773)) (node (lf 12953575599) (lf 10469670940) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 16845553686) (lf 1826911) (lf 1826911)) (node (lf 140204310192311) (lf 127553416003606) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 872488965) (lf 3293449) (lf 129755526299716) (lf 872488965)) (node (lf 8707709976289488437388) (lf 1080971124630487086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 131955086458956) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 16846225512) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835717) (lf 3342663) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915996881045) (lf 1144026466477916236) (lf 103915996881045) (lf 103915996881045)) (node (lf 16175079633) (lf 9371810780636921724982) (lf 16175079633) (lf 16175079633)) (node (lf 139104127590605) (lf 6124985642184786214924) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3825377289) (lf 3359103) (lf 3825377289) (lf 3825377289)) (node (lf 516139) (lf 16912449552) (lf 516139) (lf 516139)) (node (lf 136904298930391) (lf 698136016963354636) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007157) (lf 9002749779680795328532) (lf 2007157) (lf 2007157))) (node (node (lf 8486322024707295297670) (lf 11677491246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559217) (lf 9371765730346996776988) (lf 12953559217) (lf 12953559217)) (node (lf 1585320401323098192) (lf 16845684774) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528306077753) (lf 135250937036836) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 134154915053656) (lf 11074183301)) (node (lf 131404458746023) (lf 1144021519816441908) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871693) (lf 136354475212896) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905372803303) (lf 792711608869699592) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 44531361898509) (lf 3539287) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855654) (lf 139646433132611) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327672045637) (lf 1116998268757901376) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826438324271) (lf 1062946278478807052) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10478164998020038606868) (lf 105564055535632) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1400987) (lf 864790088797028368) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 698140415546802196) (lf 1810643) (lf 1810643)) (node (lf 139104664461493) (lf 9002893894868871446548) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15637717129) (lf 1335380) (lf 15637717129) (lf 15637717129)) (node (lf 11953940561512599404548) (lf 112161729380396) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990885) (lf 2056368) (lf 1990885) (lf 1990885)) (node (lf 1121531562716496056) (lf 891813893100847160) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 10134610055) (lf 3359023) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607917) (lf 918839888039215168) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966988999) (lf 1080958476085788716) (lf 14966988999) (lf 14966988999)) (node (lf 16040960235) (lf 8707538817509052563464) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946329093) (lf 3178857) (lf 1946329093) (lf 1946329093)) (node (lf 9076653869361651925142) (lf 1117024662070427760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511405016791359471638) (lf 1144031961552699476) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114718383) (lf 8707836057283482812428) (lf 17114718383) (lf 17114718383))) (node (node (lf 303139) (lf 139648916504592) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 1144026463994478608) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 9933119508) (lf 6510321741) (lf 6510321741)) (node (lf 113038991888536552793096246) (lf 9076545764274534137878) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 11745468587) (lf 16643981379) (lf 11745468587) (lf 11745468587)) (node (lf 14430036103) (lf 136351119769646) (lf 14430036103) (lf 14430036103)) (node (lf 7852597349) (lf 936856485035114564) (lf 7852597349) (lf 7852597349)) (node (lf 1139548161054703804) (lf 1098992670099800144) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 114361557975096) (lf 1597573)) (node (lf 103915728511141) (lf 1080958479508570156) (lf 103915728511141) (lf 103915728511141)) (node (lf 972891882010476680) (lf 138550679928886) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7986815079) (lf 16845946950) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 3506497) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 112163272949836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843418129) (lf 9372080992216517935150) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104396091627) (lf 107761266884616) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 118209782145159) (lf 3449251) (lf 118209782145159) (lf 118209782145159)) (node (lf 16711622839) (lf 1144000075715018768) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 891787497707888648) (lf 1777753) (lf 1777753)) (node (lf 8892402629997261095088) (lf 114358739402766) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8412526040113556504708) (lf 89620667334684) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 136349911810076) (lf 17114325167) (lf 17114325167)) (node (lf 15101321431) (lf 16845668388) (lf 15101321431) (lf 15101321431)) (node (lf 9372063017957968232630) (lf 135249997512726) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 2483134469) (lf 3408145) (lf 127556637229126) (lf 2483134469)) (node (lf 11142328850567594852390) (lf 864790095440904244) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 14362001492) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781959) (lf 16846258284) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891447050372) (lf 3539277) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 117660831105108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16175079633) (lf 9371864823832450269238) (lf 16175079633) (lf 16175079633)) (node (lf 9298240007368016167116) (lf 6789077436038792790028) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1261056275651919880) (lf 3473791) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 94905178124558540946620442) (lf 864785690750451728) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 1130511268005314572) (lf 778333) (lf 778333)) (node (lf 68727597867093) (lf 9076545763175022510100) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15637733541) (lf 12080144436) (lf 15637733541) (lf 15637733541)) (node (lf 565315) (lf 9150503880653881835548) (lf 565315) (lf 565315)) (node (lf 15101305041) (lf 138001864065092) (lf 15101305041) (lf 15101305041)) (node (lf 13872496543862660726840) (lf 936845490657034278) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1543577607) (lf 3309861) (lf 135255500439656) (lf 1543577607)) (node (lf 8781442908838841073806) (lf 100066497560630) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629957) (lf 138554572243056) (lf 130306960629957) (lf 130306960629957)) (node (lf 16712016103) (lf 792714907404632072) (lf 16712016103) (lf 16712016103))) (node (node (lf 1225023080250851340) (lf 3318163) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 105015777091751) (lf 1080981571400237142) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632852) (lf 9372081002112122585152) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192090799) (lf 7305739392490930634764) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12684861589) (lf 10939432976) (lf 12684861589) (lf 12684861589)) (node (lf 4362575925) (lf 100061195714576) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 1130494775867523092) (lf 1827027) (lf 1827027)) (node (lf 1117027414004498612) (lf 118757188632596) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 15637880969) (lf 14362001475) (lf 15637880969) (lf 15637880969)) (node (lf 15369543813) (lf 131952938975276) (lf 15369543813) (lf 15369543813)) (node (lf 1990887) (lf 972878684984377400) (lf 1990887) (lf 1990887)) (node (lf 2072827) (lf 1062950678941237304) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 13355901063) (lf 13355901063)) (node (lf 3691421747) (lf 105558753960000) (lf 3691421747) (lf 3691421747)) (node (lf 14966988943) (lf 9372080991117006307372) (lf 14966988943) (lf 14966988943)) (node (lf 16040943787) (lf 792724803009429512) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801187861) (lf 3342697) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 1144046257687216240) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 1144046255204073556) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856946257) (lf 127552744914956) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1400995) (lf 10469531676) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 139646433132560) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 138000521674774) (lf 8389369941) (lf 8389369941)) (node (lf 136905775538359) (lf 1107982275423682582) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15772016811) (lf 16912449603) (lf 15772016811) (lf 15772016811)) (node (lf 13356277897) (lf 105565196386356) (lf 13356277897) (lf 13356277897)) (node (lf 7315693637) (lf 1130531062973005892) (lf 7315693637) (lf 7315693637)) (node (lf 2089087) (lf 1108004267401068632) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 130854232637496) (lf 1597575)) (node (lf 130304007577741) (lf 1135001675037114412) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044953874766004360) (lf 117660629778496) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7449927751) (lf 16846028880) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143965709) (lf 3195205) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025331) (lf 1008918473160097859) (lf 134702591025331) (lf 134702591025331)) (node (lf 1513271052884082704) (lf 918833285667848244) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 139104127639725) (lf 127552476479496) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 963870385950048390) (lf 3219847) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711688377) (lf 12214255632) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769431) (lf 1130522262853320712) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986913395) (lf 6124994653782087483412) (lf 7986913395) (lf 7986913395))) (node (node (lf 10847144912192639614982) (lf 1116982328255512604) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1441187619047702584) (lf 7084324429206577840156) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114587351) (lf 1130512369261789222) (lf 17114587351) (lf 17114587351)) (node (lf 2039929) (lf 1098975077108449316) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630814725) (lf 3326231) (lf 118761215164496) (lf 4630814725)) (node (lf 97318524510351) (lf 107214463991860) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344237589254090412032012) (lf 16912449620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642343) (lf 16375832692) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 25839664226315) (lf 3293521) (lf 25839664226315) (lf 25839664226315)) (node (lf 1499191) (lf 131954482479188) (lf 1499191) (lf 1499191)) (node (lf 5704933395) (lf 9150593966940080570422) (lf 5704933395) (lf 5704933395)) (node (lf 9298226494919463764140) (lf 9076473701182937939980) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 237595) (lf 107212852920336) (lf 237595) (lf 237595)) (node (lf 1548443) (lf 1116987273641295888) (lf 1548443) (lf 1548443)) (node (lf 761883) (lf 1044912086343442444) (lf 761883) (lf 761883)) (node (lf 68727329169461) (lf 936845489449074708) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12416508041) (lf 13087719478) (lf 12416508041) (lf 12416508041)) (node (lf 1614019) (lf 1116978477548601372) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 127555160834075) (lf 942181) (lf 942181)) (node (lf 136905775456473) (lf 101166210285606) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 135256305746036) (lf 4764852231)) (node (lf 11879702701) (lf 1080963973643788342) (lf 11879702701) (lf 11879702701)) (node (lf 8117504253868195217548) (lf 139654889193596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712016101) (lf 8707529810309797806088) (lf 16712016101) (lf 16712016101))) (node (node (lf 12013707411) (lf 3473761) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1144031966183538774) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 9150548943038434689100) (lf 1761367) (lf 1761367)) (node (lf 140203907735727) (lf 8707691942095406694412) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14832607389) (lf 123156241842192) (lf 14832607389) (lf 14832607389)) (node (lf 4094074925) (lf 105558753935376) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 882786895388696596) (lf 1728715) (lf 1728715)) (node (lf 69827109511283) (lf 9076897043945958047764) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1044936279761125512) (lf 15033172035) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1468229558381068294) (lf 98967723868206) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1925315) (lf 1071957873766367259) (lf 1925315) (lf 1925315)) (node (lf 2072701) (lf 12349472824) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1140924421) (lf 3359031) (lf 1140924421) (lf 1140924421)) (node (lf 12148170899) (lf 1080969474624847936) (lf 12148170899) (lf 12148170899)) (node (lf 16040681615) (lf 9371765740242601426990) (lf 16040681615) (lf 16040681615)) (node (lf 62129722712141) (lf 828759097586679816) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 85771907383428) (lf 3408241) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362543159) (lf 1135043458626453624) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415255) (lf 9372063005305799114848) (lf 135804250415255) (lf 135804250415255)) (node (lf 1657386792662171728) (lf 135249326424076) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 55528894341157) (lf 783715955829489692) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 1144050653250650128) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1130512368188047382) (lf 8389369885) (lf 8389369885)) (node (lf 136905775440087) (lf 8707691947592964833302) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 59926403915789) (lf 17047249022) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564253833) (lf 123157382692916) (lf 14564253833) (lf 14564253833)) (node (lf 15906709733) (lf 13153894427) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544365527102) (lf 1071986465498316908) (lf 14093884496544365527102) (lf 14093884496544365527102)))))) (node (node (node (node (node (lf 548871) (lf 1148555360443547838) (lf 7674728341350577111096) (lf 548871)) (node (lf 11068532865973856010252) (lf 864785697394393132) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14564237449) (lf 105565330604086) (lf 14564237449) (lf 14564237449)) (node (lf 15906676933) (lf 972886377069330459) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3506491) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 1116999922857476160) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071971074081079438) (lf 1144009971320127534) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 68727060930637) (lf 11812274184) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1237015) (lf 3162487) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 774704900767711248) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 1130484879457419272) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507192107185) (lf 936845489046421518) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11611185285) (lf 819744752848519196) (lf 11611185285) (lf 11611185285)) (node (lf 8523341879) (lf 100066027552796) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 1130538756467507222) (lf 14832738461) (lf 14832738461)) (node (lf 135805995245751) (lf 108861718052886) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1597587) (lf 3383707) (lf 118760409858116) (lf 1597587)) (node (lf 8707655931444491223180) (lf 878307492130979886) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 13690896460) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 14496784472) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 3162439) (lf 112711552835723) (lf 112711552835723)) (node (lf 103916265447573) (lf 1117004870861127756) (lf 103916265447573) (lf 103916265447573)) (node (lf 16174948557) (lf 9150593965840568942644) (lf 16174948557) (lf 16174948557)) (node (lf 139104396091597) (lf 792711609138135052) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3825393673) (lf 3473789) (lf 3825393673) (lf 3825393673)) (node (lf 499739) (lf 15033171984) (lf 499739) (lf 499739)) (node (lf 8120901717) (lf 1130538755527983112) (lf 8120901717) (lf 8120901717)) (node (lf 16577880243) (lf 8707538824106122330132) (lf 16577880243) (lf 16577880243))) (node (node (lf 15503646887) (lf 11544059948) (lf 15503646887) (lf 15503646887)) (node (lf 12953575609) (lf 7527082315773431414812) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348696) (lf 1130537658029604902) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528440295481) (lf 127554355527716) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 127557845188696) (lf 10000375941)) (node (lf 96218744414351) (lf 1116991674574110772) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323595) (lf 138552827412566) (lf 130306155323595) (lf 130306155323595)) (node (lf 1621361843598311524) (lf 6789032397843495747592) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11745222791) (lf 3539285) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508503) (lf 138546787287107) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610181) (lf 9298276005921082507318) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826572574823) (lf 91268860657676) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1286173) (lf 107213926793232) (lf 1286173) (lf 1286173)) (node (lf 2056383) (lf 1135002771930857488) (lf 2056383) (lf 2056383)) (node (lf 614427) (lf 936833944174329870) (lf 614427) (lf 614427)) (node (lf 139104933028069) (lf 8707691946493453205524) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15637815461) (lf 13690830915) (lf 15637815461) (lf 15637815461)) (node (lf 55531042086981) (lf 98967589650476) (lf 55531042086981) (lf 55531042086981)) (node (lf 106994141370981130044981282) (lf 138005219508342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531563521933496) (lf 134151559610406) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 10134560903) (lf 10134560903)) (node (lf 132504104607919) (lf 1135014320695902262) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027415751) (lf 7527136367765052981292) (lf 14027415751) (lf 14027415751)) (node (lf 1974505) (lf 7305586267904576503816) (lf 1974505) (lf 1974505))) (node (node (lf 7748434236364146507923) (lf 3195235) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1135030264486920288) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 9372062994310682837068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114718439) (lf 108861046964236) (lf 17114718439) (lf 17114718439))) (node (node (lf 15033958556) (lf 136350381572112) (lf 15033958556) (lf 15033958556)) (node (lf 8389107741) (lf 1080976068271767568) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 1130538756333289492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975260759) (lf 792724803948953622) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3020251147) (lf 16107724912) (lf 3020251147) (lf 3020251147)) (node (lf 1630343) (lf 117659421818926) (lf 1630343) (lf 1630343)) (node (lf 8929278100447367282850) (lf 16845832248) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 114852565098911132447113276) (lf 1107994371796418630) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 7969930289725995352120) (lf 1138821)) (node (lf 95119232770189) (lf 94563637682220) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638077577) (lf 123157516910646) (lf 15638077577) (lf 15638077577)) (node (lf 15369543845) (lf 1130537660177088582) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3408193) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 1144019869408149568) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 9298239972726016966702) (lf 1712209) (lf 1712209)) (node (lf 59930162339885) (lf 8707691939896383438856) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 5838921751) (lf 3375481) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297269) (lf 85767544340496) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076770979996205891734) (lf 1130504670667014152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507057660081) (lf 7674674275065304383502) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15369281669) (lf 878307490923020316) (lf 15369281669) (lf 15369281669)) (node (lf 17114341567) (lf 117658213859356) (lf 17114341567) (lf 17114341567)) (node (lf 6510338135) (lf 747687708499165220) (lf 6510338135) (lf 6510338135)) (node (lf 135805189939383) (lf 129752439291926) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 134153572876356) (lf 1409359877)) (node (lf 1433647) (lf 1135002774548742190) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 136353133035596) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577847527) (lf 1130534364192292972) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552966797) (lf 3391821) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322458773) (lf 1144026463994478659) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206733) (lf 7896125297933001785398) (lf 15101206733) (lf 15101206733)) (node (lf 139104127590573) (lf 6789068428839538032652) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5972860937) (lf 3383707) (lf 5972860937) (lf 5972860937)) (node (lf 516123) (lf 17046683664) (lf 516123) (lf 516123)) (node (lf 16711885015) (lf 1130485979237498892) (lf 16711885015) (lf 16711885015)) (node (lf 68727597867123) (lf 90169885884436) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11879637157) (lf 13087653934) (lf 11879637157) (lf 11879637157)) (node (lf 12953526449) (lf 7527136358968959959068) (lf 12953526449) (lf 12953526449)) (node (lf 15101321433) (lf 101166881374235) (lf 15101321433) (lf 15101321433)) (node (lf 66527500640313) (lf 828759099599945766) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 135254426697816) (lf 13221666949)) (node (lf 131403384938639) (lf 864791194952532022) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 138553498501216) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145191) (lf 6789041405042750504968) (lf 16175145191) (lf 16175145191))) (node (node (lf 44531361898505) (lf 3359067) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 139651063988308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 9150548936441364922432) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438291503) (lf 1098975075497836556) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10478164998020038606860) (lf 105557613084688) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056363) (lf 98961684070416) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 1130485979774369812) (lf 1810635) (lf 1810635)) (node (lf 1135043461982863588) (lf 108861583835156) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12416589961) (lf 688195) (lf 12416589961) (lf 12416589961)) (node (lf 11953940565910645915652) (lf 11543412780) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876163) (lf 1130511270958104632) (lf 1876163) (lf 1876163)) (node (lf 1121530463204868280) (lf 936849889374634040) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 11208351879) (lf 3408175) (lf 11208351879) (lf 11208351879)) (node (lf 16174817457) (lf 918839882200670272) (lf 16174817457) (lf 16174817457)) (node (lf 16040730823) (lf 1116987273641623596) (lf 16040730823) (lf 16040730823)) (node (lf 15906726091) (lf 82472499068936) (lf 15906726091) (lf 15906726091))) (node (node (lf 3557007381) (lf 3211625) (lf 3557007381) (lf 3557007381)) (node (lf 9076626847213796245654) (lf 1135039058432458864) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 1117015860944044116) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372026984762366017710) (lf 9076770938758344933388) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 319523) (lf 139646432993296) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 131948912214032) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 16845537300) (lf 8389402717) (lf 8389402717)) (node (lf 113039213249465437307715638) (lf 91269531746326) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 11611234443) (lf 16644595832) (lf 11611234443) (lf 11611234443)) (node (lf 14027382981) (lf 138550143057966) (lf 14027382981) (lf 14027382981)) (node (lf 7047258181) (lf 1130517868833275972) (lf 7047258181) (lf 7047258181)) (node (lf 1139548161054572732) (lf 13960085584) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 118759604551736) (lf 1138823)) (node (lf 97318390243469) (lf 1080971124496269356) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476048404616) (lf 139650191573046) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7047274567) (lf 1130534362313244752) (lf 7047274567) (lf 7047274567))) (node (node (lf 15944059559947) (lf 3522881) (lf 15944059559947) (lf 15944059559947)) (node (lf 93091568025198314593337364) (lf 963882481382768716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192721) (lf 7084369478396991160372) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057873101) (lf 108860778528776) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 100065692762246) (lf 3506553) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953526453) (lf 11543085072) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348821) (lf 1130512367248523272) (lf 53332287348821) (lf 53332287348821)) (node (lf 1085498367919390896) (lf 127552879132686) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1368103) (lf 107212853379100) (lf 1368103) (lf 1368103)) (node (lf 1144019871287656622) (lf 138548935098396) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1843423) (lf 138000521805862) (lf 1843423) (lf 1843423)) (node (lf 9150697582724241866934) (lf 792724804888477732) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 129755660517446) (lf 4630618117)) (node (lf 11142328842320922066958) (lf 918833290969448500) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162573) (lf 15033172052) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 1130537662861443182) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828892453707914) (lf 3178833) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002839869819446395028) (lf 123151745450051) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 1008906378532257846) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167084) (lf 7305586270103599759372) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1261056277933637652) (lf 3506559) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564861) (lf 918828887084204048) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 1130512367516958732) (lf 761939) (lf 761939)) (node (lf 68727597867061) (lf 91269397528596) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12416589991) (lf 13087703092) (lf 12416589991) (lf 12416589991)) (node (lf 581699) (lf 9298077833243826683932) (lf 581699) (lf 581699)) (node (lf 15101272273) (lf 138001998282822) (lf 15101272273) (lf 15101272273)) (node (lf 13872496542763149099064) (lf 972874287676063782) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 134156257230956) (lf 2617319431)) (node (lf 8781505959783715651726) (lf 963877534855512118) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 139654083887216) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908967) (lf 6789068426640514777096) (lf 1908967) (lf 1908967))) (node (node (lf 1225023080250851336) (lf 3375457) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135802505339063) (lf 1117010368419266646) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974708232082422267924) (lf 963882476215369804) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175194343) (lf 7674674273965792755724) (lf 16175194343) (lf 16175194343))) (node (node (lf 14832345237) (lf 5637693456) (lf 14832345237) (lf 14832345237)) (node (lf 4362575917) (lf 1116992771199516688) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 138000521658388) (lf 1827019) (lf 1827019)) (node (lf 1135041812513980596) (lf 127553281785876) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 828759099600830600) (lf 14362894422) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1026932878448541828) (lf 136350985551916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892547) (lf 1130522266074546232) (lf 1892547) (lf 1892547)) (node (lf 2089211) (lf 1071957878195994680) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 13356032135) (lf 13356032135)) (node (lf 3557187603) (lf 107215269298240) (lf 3557187603) (lf 3557187603)) (node (lf 16040730767) (lf 7896026214343152943150) (lf 16040730767) (lf 16040730767)) (node (lf 9224444023324234301610) (lf 6789149491433807593480) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626131) (lf 3244397) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 1144046255204073539) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881943) (lf 1135043453861691476) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856913489) (lf 129751768203276) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1466531) (lf 13087506460) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 1135039055815114768) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 1130504671606538262) (lf 6241820701) (lf 6241820701)) (node (lf 140204444672231) (lf 11812388886) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 15771984011) (lf 16913031292) (lf 15771984011) (lf 15771984011)) (node (lf 14564335815) (lf 112162266251316) (lf 14564335815) (lf 14564335815)) (node (lf 7315693605) (lf 1130533261996294212) (lf 7315693605) (lf 7315693605)) (node (lf 14093884496544902529118) (lf 14496956504) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 134152767569976) (lf 1204363)) (node (lf 130304812884133) (lf 1135014320024813612) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 131954281152576) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 1130533263338471512) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217707533) (lf 3227973) (lf 42334217707533) (lf 42334217707533)) (node (lf 99517816152213) (lf 1008918479804039244) (lf 99517816152213) (lf 99517816152213)) (node (lf 1513271053890756624) (lf 1008905279020630068) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 130307900154029) (lf 129751499767816) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117659959222406) (lf 3375485) (lf 117659959222406) (lf 117659959222406)) (node (lf 1116998273120780468) (lf 12885426192) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510288983) (lf 1130531058946473992) (lf 6510288983) (lf 6510288983)) (node (lf 16577896691) (lf 792716007721582612) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282355879) (lf 1116999920441557020) (lf 12282355879) (lf 12282355879)) (node (lf 1441187619047702584) (lf 9150359765465805717532) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2089183) (lf 1130517866820010022) (lf 2089183) (lf 2089183)) (node (lf 66528440393833) (lf 11812503588) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 9463472261) (lf 3375385) (lf 9076843033735778336848) (lf 9463472261)) (node (lf 131403519221927) (lf 1008905279020490804) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827885064449117683724) (lf 17046683732) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66528037642341) (lf 16846323828) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 25839664226311) (lf 3375445) (lf 25839664226311) (lf 25839664226311)) (node (lf 31339772796951) (lf 136350381572180) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309215443) (lf 9298167919530025418806) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007367613317292) (lf 82472767504396) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 221203) (lf 1335312) (lf 221203) (lf 221203)) (node (lf 2056381) (lf 1135001672419213328) (lf 2056381) (lf 2056381)) (node (lf 778323) (lf 1130533258238197772) (lf 778323) (lf 778323)) (node (lf 112434528969722038816768052) (lf 972874286468104212) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15637880999) (lf 12886237248) (lf 15637880999) (lf 15637880999)) (node (lf 1630403) (lf 9150548916650155622428) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 138004279984232) (lf 827459) (lf 827459)) (node (lf 136905775325369) (lf 107763280150566) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 2617434119) (lf 2617434119)) (node (lf 106114751783085) (lf 1116992774085738550) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707800064226900869260) (lf 783720898799976492) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712016101) (lf 81372987424776) (lf 16712016101) (lf 16712016101))) (node (node (lf 14161191059) (lf 3490145) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 1080987066810892384) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254343) (lf 9298122895628379537484) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194287) (lf 101164465455116) (lf 16175194287) (lf 16175194287))) (node (node (lf 8117414155484147122316) (lf 123151745310736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 1116998268757737488) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 1130511268542185492) (lf 2056403) (lf 2056403)) (node (lf 69827109511255) (lf 134150351650836) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1044936280432230536) (lf 15033983072) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12027736550504384708614) (lf 100067235512366) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925283) (lf 1130534360702631992) (lf 1925283) (lf 1925283)) (node (lf 14020088513050675347548) (lf 891820490170613828) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1188959098322862084) (lf 3424567) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16308936883) (lf 1080969471201927232) (lf 16308936883) (lf 16308936883)) (node (lf 14966907023) (lf 9150503890549486485550) (lf 14966907023) (lf 14966907023)) (node (lf 62129722712109) (lf 882802293115224072) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 98966516703378) (lf 3457393) (lf 98966516703378) (lf 98966516703378)) (node (lf 66524816023607) (lf 1144050657881211000) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164807) (lf 9372081028500401651824) (lf 135804116164807) (lf 135804116164807)) (node (lf 1657386792662138960) (lf 792714907807285262) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10773348923200854310916) (lf 878297595318222876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592311) (lf 1144052852273938448) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 1130522263792844822) (lf 15101305037) (lf 15101305037)) (node (lf 136905775440055) (lf 9002839852772854530070) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11068532865973856059428) (lf 783720904101576748) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15637995657) (lf 131953475846196) (lf 15637995657) (lf 15637995657)) (node (lf 16443580645) (lf 13154607172) (lf 16443580645) (lf 16443580645)) (node (lf 115457101795695841518534718) (lf 15839133804) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 548883) (lf 1148555359906676926) (lf 8707746009480191049784) (lf 548883)) (node (lf 97318390292645) (lf 918828892922937388) (lf 97318390292645) (lf 97318390292645)) (node (lf 15637979273) (lf 112162400469046) (lf 15637979273) (lf 15637979273)) (node (lf 15906676901) (lf 1130522267014070342) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3522875) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1135012670153392192) (lf 1482805) (lf 1482805)) (node (lf 1071978771065159822) (lf 9371909855430677545006) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68727060930605) (lf 7305739390291907379208) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5838659603) (lf 3252619) (lf 5838659603) (lf 5838659603)) (node (lf 8120705081) (lf 783712100156669968) (lf 8120705081) (lf 8120705081)) (node (lf 9076798002144061571270) (lf 1130485978969063432) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192074449) (lf 972874286065451022) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15369347237) (lf 819740898585133084) (lf 15369347237) (lf 15369347237)) (node (lf 8523341871) (lf 105563585773596) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 10066550806) (lf 16980353181) (lf 16980353181)) (node (lf 140204310323415) (lf 114359276273686) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 9076843027138708570180) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 918841538044854318) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1925323) (lf 117661435084876) (lf 1925323) (lf 1925323)) (node (lf 16577798375) (lf 14496522328) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 3211591) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973625493) (lf 1135019267223158860) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843409) (lf 9298167918430513791028) (lf 1843409) (lf 1843409)) (node (lf 139104396091565) (lf 6789041407241773760524) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5972877321) (lf 3506557) (lf 5972877321) (lf 5972877321)) (node (lf 1007677) (lf 16107044880) (lf 1007677) (lf 1007677)) (node (lf 8120967257) (lf 10402988040) (lf 8120967257) (lf 8120967257)) (node (lf 16309182643) (lf 9002686729286012026900) (lf 16309182643) (lf 16309182643))) (node (node (lf 100617059360903) (lf 13087637548) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575601) (lf 7896026204447548293148) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457348688) (lf 1130538757541249062) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440164409) (lf 129753378816036) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 9003074076237361938520) (lf 11074117765)) (node (lf 131403384971407) (lf 1135006073083625524) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 139652339056726) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621361844068098150) (lf 8707493781512778776584) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 95667109314694) (lf 3359063) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424633258023) (lf 138551552344148) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972254741) (lf 9372062982216054931510) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856897071) (lf 828759097855115276) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10478020865789331144716) (lf 98966985670672) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1466539) (lf 1144009971319816208) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 1130517865209397262) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028021) (lf 9002839851673342902292) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12416491657) (lf 13691805772) (lf 12416491657) (lf 12416491657)) (node (lf 46734412128261) (lf 100067101294636) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 1441819) (lf 1892581) (lf 1892581)) (node (lf 1121531563521802424) (lf 135251071254566) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 11208302727) (lf 3506477) (lf 11208302727) (lf 11208302727)) (node (lf 12953460909) (lf 1144014371850010678) (lf 12953460909) (lf 12953460909)) (node (lf 16040730827) (lf 9150503889449974857772) (lf 16040730827) (lf 16040730827)) (node (lf 2040041) (lf 7674521149379438624776) (lf 2040041) (lf 2040041))) (node (node (lf 1220629) (lf 3309923) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 1117024659922944112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 1080981565829988436) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140203773452463) (lf 7969930265536739541004) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1835200) (lf 136352529055760) (lf 1835200) (lf 1835200)) (node (lf 12953559221) (lf 1117004865827602448) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 9932333076) (lf 1810525) (lf 1810525)) (node (lf 69826975162455) (lf 7231871356900223533078) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7181017131) (lf 16643981347) (lf 7181017131) (lf 7181017131)) (node (lf 15503909063) (lf 123156980039726) (lf 15503909063) (lf 15503909063)) (node (lf 1876069) (lf 891820483057057819) (lf 1876069) (lf 1876069)) (node (lf 139104664527037) (lf 13288996934) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 8707800052675719594040) (lf 1204357)) (node (lf 130303739125925) (lf 107213927120940) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638143113) (lf 131953610063926) (lf 15638143113) (lf 15638143113)) (node (lf 1892455) (lf 1130538759688732742) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3440961) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 1144021520621748288) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192781) (lf 9298276001523035996206) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792233005) (lf 9076626821371245559816) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10256777044238822162438) (lf 3408249) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526455) (lf 1080949679992307728) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061472918) (lf 882780298318929928) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1085498367919587536) (lf 7969822180245194080270) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 99517413499013) (lf 918823944650850332) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 123155772080156) (lf 12819292335) (lf 12819292335)) (node (lf 8523620447) (lf 1130504672546062372) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957968363734) (lf 130851950936086) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 135253084520516) (lf 2483101701)) (node (lf 61026049810471) (lf 1135014320159031342) (lf 61026049810471) (lf 61026049810471)) (node (lf 42336231399437) (lf 138552156323916) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911047) (lf 1130537662727225452) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907278172292) (lf 3457357) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 6936804533563976614036) (lf 1144026468625399884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16174948557) (lf 8855355989767643299894) (lf 16174948557) (lf 16174948557)) (node (lf 130307497500845) (lf 9002677717688710758412) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5973155861) (lf 3408255) (lf 5973155861) (lf 5973155861)) (node (lf 1007679) (lf 783720896249823248) (lf 1007679) (lf 1007679)) (node (lf 16711950553) (lf 1130504670935449612) (lf 16711950553) (lf 16711950553)) (node (lf 68727329415253) (lf 792724803814735892) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12416508069) (lf 12080021539) (lf 12416508069) (lf 12416508069)) (node (lf 869299194305118384) (lf 918820091528314908) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321425) (lf 101166881923128) (lf 15101321425) (lf 15101321425)) (node (lf 13872496543863466164280) (lf 882802295128490022) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 129757942218856) (lf 13221798021)) (node (lf 7010555477762724118670) (lf 878307492667850806) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960662733) (lf 139653010145376) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145191) (lf 78074452492296) (lf 16175145191) (lf 16175145191))) (node (node (lf 44531361882121) (lf 3391835) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957927) (lf 1008923977362178134) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632900) (lf 9150666030031676768320) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735787) (lf 11812306956) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 85837127663780156267462668) (lf 107215269134352) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056347) (lf 1116991671687872528) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 1130493676355878932) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513076) (lf 114359142055956) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15637881009) (lf 1597524) (lf 15637881009) (lf 15637881009)) (node (lf 15369609413) (lf 117659287601196) (lf 15369609413) (lf 15369609413)) (node (lf 1876131) (lf 1130512370469748792) (lf 1876131) (lf 1876131)) (node (lf 1024123) (lf 972878686393663544) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355835527) (lf 3457327) (lf 13355835527) (lf 13355835527)) (node (lf 1080969475564880044) (lf 918841539252813888) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14027382927) (lf 1144008871808499756) (lf 14027382927) (lf 14027382927)) (node (lf 15906726059) (lf 792723703497785352) (lf 15906726059) (lf 15906726059))) (node (node (lf 5704491029) (lf 3228009) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 1135039055815114819) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 1135030259721961556) (lf 135804250415315) (lf 135804250415315)) (node (lf 1974385) (lf 118756651761676) (lf 1974385) (lf 1974385))) (node (node (lf 1351843) (lf 139651063988240) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 136347495596048) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 738675561106538518) (lf 6510321693) (lf 6510321693)) (node (lf 140204444672243) (lf 828759098526203926) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 15772000427) (lf 16912449571) (lf 15772000427) (lf 15772000427)) (node (lf 14564253893) (lf 139649654702126) (lf 14564253893) (lf 14564253893)) (node (lf 7047258149) (lf 972885277557686299) (lf 7047258149) (lf 7047258149)) (node (lf 1139548160517701820) (lf 1044953872617767000) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 127555697705016) (lf 1204359)) (node (lf 130304007577765) (lf 1116987276527599660) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044953874094915720) (lf 112163071557696) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7047274535) (lf 1130537660848177232) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740152582155) (lf 3547567) (lf 24740152582155) (lf 24740152582155)) (node (lf 93091568025198314593222676) (lf 963882483530252364) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1513271053890756684) (lf 9150404814656219037748) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507057873069) (lf 114358336749576) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117657878806662) (lf 3539321) (lf 117657878806662) (lf 117657878806662)) (node (lf 136902151184565) (lf 11677319184) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426882133) (lf 936833943771676680) (lf 66526426882133) (lf 66526426882133)) (node (lf 1085498367650955440) (lf 129751902421006) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10847144912193109418018) (lf 1008892084880957468) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1581121) (lf 139648446742556) (lf 1581121) (lf 1581121)) (node (lf 17114603743) (lf 1130504672680280102) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957162926262) (lf 828759099465728036) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 2483200005) (lf 3522833) (lf 134153707094086) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 918841538447507508) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 16107044948) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 1130538762373087342) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828892453707908) (lf 3211601) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002857884217955877012) (lf 123158389325908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 8855401025763917086774) (lf 5839167571) (lf 5839167571)) (node (lf 8855504637150434525356) (lf 7969669056758351577100) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1261056277933637640) (lf 3539327) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1548467) (lf 94563637493776) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 936833944040112140) (lf 761931) (lf 761931)) (node (lf 66528305913909) (lf 828759098391986196) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11879637129) (lf 12215148598) (lf 11879637129) (lf 11879637129)) (node (lf 614467) (lf 9371864809538799108124) (lf 614467) (lf 614467)) (node (lf 1013431976714764496) (lf 138002669371472) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 136905775554793) (lf 1107982276497424422) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 135255768875116) (lf 4764803079)) (node (lf 8781505959783715618958) (lf 1008906383028650038) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 138555109113976) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803301) (lf 7674512142180183867400) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1225023080250834952) (lf 3408225) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 101717107859607) (lf 1135024764781297750) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 1117004865827668044) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192058031) (lf 7969822179145682452492) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12684861581) (lf 13086916624) (lf 12684861581) (lf 12684861581)) (node (lf 4362575901) (lf 1135007169977434128) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 828743699054944276) (lf 2056415) (lf 2056415)) (node (lf 1135043461982748852) (lf 129752305074196) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1044936280432230564) (lf 15033172003) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1630279) (lf 138550008840236) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 1130531062167699512) (lf 1892515) (lf 1892515)) (node (lf 2056435) (lf 1098979475960266808) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1122313) (lf 3473717) (lf 1122313) (lf 1122313)) (node (lf 7717953587) (lf 963877535526600768) (lf 7717953587) (lf 7717953587)) (node (lf 16040681671) (lf 8264961095818015064110) (lf 16040681671) (lf 16040681671)) (node (lf 1941613) (lf 7305658325498614562824) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626117) (lf 3285391) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655861) (lf 1144046259834699888) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415303) (lf 9372062999808240975958) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129722695761) (lf 130851279847436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1351717) (lf 774708756574732316) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 1144046255204073488) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 882787994900324374) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672215) (lf 7674674279463350894614) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8633859947400709554314) (lf 17046986878) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027382921) (lf 12080283700) (lf 14027382921) (lf 14027382921)) (node (lf 7852564549) (lf 1130537660042870852) (lf 7852564549) (lf 7852564549)) (node (lf 14093884496544902529086) (lf 1108013063494090856) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 135252279214136) (lf 1335435)) (node (lf 130303739076749) (lf 878300895061114926) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996939) (lf 136352327729216) (lf 5167996939) (lf 5167996939)) (node (lf 7986798663) (lf 1130537661385048152) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217805837) (lf 3260741) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573477) (lf 1080976071694614604) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396716473473078755344) (lf 1080962874132299828) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 139104396091621) (lf 130851011411976) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1543675913) (lf 3391869) (lf 1543675913) (lf 1543675913)) (node (lf 516157) (lf 13690830864) (lf 516157) (lf 516157)) (node (lf 8120901719) (lf 1130533257969762312) (lf 8120901719) (lf 8120901719)) (node (lf 16443662547) (lf 6789077440436839301140) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745419399) (lf 1134996726765027356) (lf 11745419399) (lf 11745419399)) (node (lf 175926223028284) (lf 9371720694350722990108) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843297) (lf 1130522264866586662) (lf 1843297) (lf 1843297)) (node (lf 66528440393817) (lf 101166076067876) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 10000343173) (lf 3408153) (lf 127557308317776) (lf 10000343173)) (node (lf 105015240155279) (lf 1008913530995081268) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947084) (lf 123159664394326) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282196226605860044900) (lf 16846340214) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1215980696489771014) (lf 3391829) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 65424767508531) (lf 136347495596099) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430134419) (lf 9371954895824997842998) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 6125057699778824273932) (lf 1957999) (lf 1957999))) (node (node (lf 1286299) (lf 548880) (lf 1286299) (lf 1286299)) (node (lf 1564851) (lf 1144008871808172048) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 1130537656284774412) (lf 778315) (lf 778315)) (node (lf 139104933028083) (lf 11812372500) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15637733513) (lf 12885450816) (lf 15637733513) (lf 15637733513)) (node (lf 1663171) (lf 9371909845535072895004) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 138004548419692) (lf 876647) (lf 876647)) (node (lf 136905641238745) (lf 108862791794726) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 4764917767) (lf 3375405) (lf 4764917767) (lf 4764917767)) (node (lf 132503030849709) (lf 1116992771199623222) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132620) (lf 9150368781461153497132) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1908965) (lf 6124994647185017716744) (lf 1908965) (lf 1908965))) (node (node (lf 12013723795) (lf 3514795) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 1080987068958376032) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 9371909871923351961676) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114718443) (lf 107761535320076) (lf 17114718443) (lf 17114718443))) (node (node (lf 15101075613) (lf 123158389325840) (lf 15101075613) (lf 15101075613)) (node (lf 8389107765) (lf 1135012667535654928) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 1130512368053829652) (lf 1728667) (lf 1728667)) (node (lf 69827109511223) (lf 135249863294996) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1044936280432214152) (lf 16107044899) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12027736550504384708614) (lf 105564793733166) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990851) (lf 1130537659237564472) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675347516) (lf 13154779204) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1122439) (lf 3522871) (lf 1122439) (lf 1122439)) (node (lf 12282388627) (lf 1080971125838446656) (lf 12282388627) (lf 12282388627)) (node (lf 16040648847) (lf 1008901980485746734) (lf 16040648847) (lf 16040648847)) (node (lf 68726792478765) (lf 891809492369981448) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 98966046916740) (lf 3482023) (lf 98966046916740) (lf 98966046916740)) (node (lf 8120639543) (lf 1144052854756982908) (lf 8120639543) (lf 8120639543)) (node (lf 118211661586583) (lf 9372081032898448162936) (lf 118211661586583) (lf 118211661586583)) (node (lf 1657386792527921232) (lf 6789068429939049660430) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10773348927598900822020) (lf 810737553593761820) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592303) (lf 94568469331996) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 1130531059885998102) (lf 16980386013) (lf 16980386013)) (node (lf 136905775308983) (lf 9076626829067826954262) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11068532857727317475340) (lf 878297596391964716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14564335813) (lf 136351522422836) (lf 14564335813) (lf 14564335813)) (node (lf 15638241477) (lf 13154345028) (lf 15638241477) (lf 15638241477)) (node (lf 140204310388927) (lf 15973351534) (lf 140204310388927) (lf 140204310388927)))))))
set_option maxRecDepth 524288 in
private def p33835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a444d51c78062143a8e2c16d0c46066a8e1c61f104d470649088d70b4546fe45491b1033146f644488ab22a546ee0a88045016d46e61da861f09ba0f7210cc00b002e03ea104c21904120d428dbd0bf114d46d615480fea347002c00b91a2a3671e4c3ca862d0a6d46c6469885aa35f176437651ad8bd2191227ac4f509e215928d5d1a50c8946a632291a787b6469689888eaa347054407d51a18bb21d32287c3b30bee13141e6450d8a1a154c287519f8e3a18242f2519d898e0f328cdc3e10a61466602281511fe5465e164918c9057187c27183dc85df234c41542ed85da0cfc1775195807a45928c6c16d2319464e0b682c30336451c3235191801e002c08a518f8016045a8c6c61700ba066a15cc7770ef2046215ac2b9066e0ad28c5c59923130f8428350d38b3a1b64400411d8726434a08cc11d002e04623abc42109051d4606c80f88d7b1d5c2e587508d731af42e486b8a30f12b42be8462a30b1f3c2bb809d222e1a3c1009183924a219647f8864a3031224240808d018d21a644b8868a2ff1854322517d83c608da8bdc60d032545e617282d903ad45de04280aea2eb0e3c173517381b2045a8b8c5c70b921bb28b7c88911e545b630290a8a2d7036407f51698cd61aea8b3c085018d459604280b28f2f1c743a947938f26174c3cb516382e206ae31a81aa88870e2c2215161877615f41ea48878666225c443515f859a24c443ec91310f945763ea9096a2b70eec30683d49fe7021405847a79fe61e9a8acc17303da009a413c057104d455e161819aa2ab00642f251538c460f6e1da83daa2a30ed403083dca29f09e41a8514d809a03ea8a5c1710c6217928a4c59509052d468a48b510e662d328a4c7350e6e2dc2428c07d10a220a648d8828a28f238c47548bb91a622ea8a2d1311169209e1da83db00fa229448c8826925724ac49688bca28707ac12751419bbe0a2c6b1513f899e44f649188c192262302835c7cf20d544ee37580c7090544e62f287d7226f1c8c2b2491f86fe0e6a40dc91f1036235c2d2491192461ec440ec81d122144d61ac87dea26715b43ee43cb87660f2a898c919114905f60b5817c8fbf1f3c3ef47dd8f9e1f72897c7cf06be1f7a893c7d7224d44b614d8350a2570ecc2f683caa253082c1a851278e3e1592892c5ed0c89448e0f5808b018d02de06c80fa816b02d400680b6a227444c2d251218faa166c3c58804a23f198488ec4af0e31446e1c687d50ede201287dc37f21f544663e8875d0fe9445e1b1868f0fc544562d39113873e444646e88df11251fbe3ea838d0b2e2014316836d0afe1fbc33581028a6f165c886444383d6097412a443d887a14dc221510f8aee1a14835510d8faa0e3440344c982761694264814aa217160c3f74811884e1f642ce86df100e0d0433a41038fa61fb43f7871d0c06179207ec0fd001e040a407c0091022203a884c5010ac9441e3ea876f100a154c3944ff78b4e1fec7f7d06711a9210648988408f4f3fbc7e887a71fed3fce8838fcf0f4a3fca883c7ad0f463f62882c3931011440e1c88802848b022c12280c68b771dac2dd8644a203059c2c08160a1ff0a041a850fd84f20ba287bd0f7018d43ee1ac839ea1f3013407f50f7803a045a87ac37306ee064a5d9c91911d52e761d18bb3013a2e72879c0d9023520263ea88089207181422983d4902b2054481446b88ca11ac27f8564a1e343ac47650ef91a62282876c115003a031a875c91b10a143a638e8794a1cf036c1a850e581b2215602582ad01fd206640c88548123050c04850e38c5e18dc12850cd8afa108486650e1830a009a237c46f08da095286fc1710355437606f8114a1b7036408a50d983d6096c12a50d78bb21d3a86ad0bb0b4d434e3ea859d0dd6201a868c1710c6e06aa867c57d219b12b422d50cb86d20eba47ac90711e9432638e874ca18f15f422d50c58afe430e1b990c18fa61fba85fc91b1135231e49688c6a17b211446b48619242218285dd06911ad232646f88c8a17309841d750b79142234c42950b586d24252859c667083542c643a8913108d42be18d86670f95200e3ea8802a15b226c48d88eca1571cd41af87e0a15319ac35a509ba1361bea853c8751226248a852c1eb04a1428e0f586af030e088a850c5c70f21427e4108926a13b18b43c8509b925624b447c48fd8df6207e40f88fca0f70d8483d5099a0ce2472848c35d2121425e0b9817506a142560f58226a1271f4c1bb86b10fe141be3e7906ea1231f3c2bd87350fc1423e446884592422112846d0710735422e0c1836f0441422614a9087911a21ce4908872a10b0efc1e08564a10709cc14a50818a2e12dc269507f896e13a283ec687040141ee2bd86870fc541e613c81eb06de0d4283bc13b0af6052a83ac0e7026941ce3e783030e6a0e6c3ef9071a0d22232412c825118e13a2837c57b0fc1213e42788e39232215a44ac9370736208e4118894901b203447185c490df23fc437486b925a21aa836c0d9004d41ae37d87e311f641a6490891ea0cf24b4495506586de088a831c39f20c324ac496888a96cf0d5c09d839f0132224c0a688219042212a419c13b013205340698845124220ca1d1c3a318ce026c59d43a38132027c5b343a187460c7c1d045ab884611622d4c5ab0a6616a282fc2fb06fa0e8282ec4270901) (ReplayFast.packedGroup 6 0x5fa93cc03924f14a0e01d85f925060a2c942c8a3103205fa941c4c707994a060a88162a4ff0dd4111527d8682089a93dc5990a0d49e6263889b0799118e30b819888bb11742a68462a4ef093493ac63121bd467e8cf910ea4e71e64938c4c10e4a0392937c28701f9233e31a88cea1d31cfc2f248cf85ca43a244fc8cf113d49b610888b58cde495a405c389075d08ae01a84330455126e2d2880b11ad08ae24d88b7116a42fc898822aa4d7115c1ea526984f20aba933c1f30bc949962a9855b090d498e1cb8166a4c31e6438e87cca4bf42b4323525d82ce44048fc525b8ab2158c24151a98c2a17b48d452598ce6495e04381f68ea30dac1b387508c7f42b431f5255886244aa929c649093549462108458a49f0e441a8524d8b3e058a925c57f0fd149262cf8166a3db428c8fc40bf80ba47b2041c0cb010602fc88748a58bda2292923c15101f946961ed86f5234949164759243a262454a920c723098548fe2f486f70c8548f60ac8564a47715f422c52398bd61eac322510f806a443a91bc389075e0cdc17352358bee0f32919c10d07bd20c641888f2a4630cd4178522f91d61902916c2c12231488e13f80e4a42746dc1ef51f18842116a324c8b91139191e32485b90c8d41ee3d2907aa3af0a0c07251bf884a02428d8c433079508ae8f883ca817f08ac05f519fa15a46128c9d1850bda00e447690bf079946162f68642a2b71e743205119a2a6445e8d891c4a21f10cc89550f78f9a1c743e548ab9156454a876c5530ab6120a455c8ab10ae0662851c549214542ae2ca8756a147153424147e78c061f9a264c56f099141f68429212a0f7185c8c950798f9e443a419c361106524b602290789243185c91149198c3646fa489c36323092426027915a920f01ac87648ff80d643da47bc36320f923a61dd919e91cf1f048eb482b80c220aa46fc7cf222d1fbe3f7853691bb164488c414b8276052a3f2c7cf0fc906060b5818082ff05ac0bf414d827605320a7c13b029d051e09d8146829304ec0a443c987660f220ccc16d0331065e0b681968fef1f443fb47fd8fa21ff23fcc7d10ff11fd63e887f491a7096c85148d18f9e41ea44bc7cf21551f863e787e087bf0ed41ef47e38f9e1f8a3fdc7d10ff521fe44b887e909b225c4264837912e20da461c8df11b922c646f88c29113237c45848179112205a418c889106120b6444882c9027234c40948a991a622a2457c8ff115d20d647f883490eb244c43a480b9242202a199c921066522b649088ac910724b4441487b925a21ea467c8f7121122e648388b88013246400445c591d21712466c8e70b89151e4688546910723342a3480b919e151a199c8830665002640580089027204c0044817902e00228eec5d90d69471603091c4a2f705bc8bd50d38faa434a8a9c06122a5442e3e9910aa1eb05bc87a49038776240a122c06d048903960a080e48e531f5c39441f782e607da400c7d5100120163ea8804900f1f54403415d827e05720c9c16f03250f561dd83d48ceb1f6433a47ed8fa61fb23f5c7d30fd51fa63e987e8850b05d414244c38782130a3f8c7d30fe141be1b2906ea35716748ee490582e62412890c3912241434603a90d0a127160c849482f868e0d0417443d98c2a0ed48d583d8845720bc44c419b8c2e05b4910819a844b089419c822aa457153424352298dba1c4a8e6c6dd0e2d41e60a880f91767007405748a58c2648848cb48858cd61aca1eec61507ba2ecc8bf485d871e41e2425c84b0666237c4424857911221721eec16d076a215c452819b239a0f72167c2cf06a1489e210845ea28f451c321505d8cd64172912c62d0cd617928cec039224a42b48ce52238f4a455c910d1470c8946968d28642a1d31ee4874521f8ab6144290ec5990a15486e2108480a433235c45fc921117d46761d985ed2339485e8478398a42b109c3595213a24e159407084c2879b0ecc1e642a582a60a9407e521182da066a8f6c16d0c2e47b2482c66f120947661b98350a37f05b48ec8231237d483e064807c835701c40b882e50355483630a83da8b77185c0b6819b10ba2224479890b0b75482e2f587a922fd48260618026a383470445f52078c2a469a902c21106a145be416916f0c85477637591048a07140c8ee520390ba171444488e888fb11f42b24ff78b1e3fda900c39702c112262108564890b12142aa8488a3ff17dc266873c905f246441751fd8b3a4212440c92d11020cca8fdc36f056d47e62ca85b6a3ef02b407d51f58e3a1e3a41dc889107547ce2fd866b0e021ada8f8c5b907b546e603091b8a37b01848de9156a3ab0da4110491b8ab61554283489b9136246c03091d4a3df0ce41274839923220e28f6c2c1033547ae2ad8506a3d313ec16c8118a37346e48d89156a3cf1084243515782da455a8f2c2a901f9478e3928790a3c305440b0482b876a0b2441591c5236346c445451df88aa11242b251dd89fa15928edc5990ac946f68de885ca3b3186c1ed512982a2011405849058476082c04581f691cb1dbc2f242e38e420d4216ec2dd05c60d42450c91b11ca17123f3c6b30d6e1f9c8944815902a2282480c76b1202246448251d785521d4a8eac8a722a5474e0b6805522af18848ab51d18cd61ada8e7c3b300620f328e6c4db0576046a8e5d1a10d6547260f983509053)) (q (ReplayFast.packedGroup 6 0x16a29f3c5a527cb3fbc3fc4e65871e39929f1c347066e060c11153e186b24b329efc57b02991dd6372877510014f7621084a308bd4f6e0a6884d12521f8a9ecc4ab0b6d4f3e9e78486a7af1ac488553d58dbe17929e9c4a5244d4f4604d814ca79f459c037848091cb1dd447253cd808e087c0c94453888e114c2b253cb8c064e3a8bfc615006217b49e5917f0a4a147c90983cca79700c447688eb217e44c41e6851927214f2606d929c88c70154231463f8bda471c3d4863ea78f01341ea53c5821a30429d8c14102864ec29e1c4f70f25472e30191caa783184c3ce8644a77f01848d25147a17e44aa0ccd14703314ef62508756a7770b040cd444d889a1aca9d9c5f927654ee62fc803b277122ae03088aaa76700ec9d9491980c224629dcd23505224a129dbc03b0bf205f29dac6a90161455600d9154a7670f2c85b817c9157188c45552878bf24a1a584c0f101de2c229d8c16f008e009a935c605009249aa9d7d0bf21d60f34078817ea1ab43543f1538da1761f8a8ffc04d2719205640a91fea75b1c2c2fd86b6a75700fc07d53a98a422e4a4bdc97b013227f29d3c84f02f94e960a0814302e201d4013485190a205f29d1c563027e15440a180b5015e012422c516f8c920f2a6a2c5e90c8534ae2bd83650fc5345e2f7916e9a07219444843a387462c42680cd031a0203240658d169a0334040668d369a07340c69580cf1a894e8609f8160a73f10bc441539d827e058a9cdc7770a0d4e661de8480a6bf03c49af53978dba09420b2c13f02c9435e86b86b4a6f7012c9bd5395813e2cba9c9c5d90d7513ce02b84f2a723015c1ef538f8cd6452a9c6c141027e03ea9c5c31102c14e262e886baa4a7494c1e55387886e0f2a16bc2d7232137ae0a180c69a6337ac21a84311a6137ae69b84371bd54e1604d8944a707027c0a646958d2a1a842f2538187820ef4284439b8ada0e6a9bfc3790b0e4d74860873f26ed19c63ec86710ac94df62b792d4a6f70ab49a9537987760efc22c53778d3e1a4c2f253758e861d2c2f253738b1e4afc7f785a4a6e3174c2e38752a6df1a94230536d8ade4d8295fc385257d4dae2b79361217a16929b4c56f26c242f42d353678b52034c41bc83711c10c8e054815c840b156c2aa850a83ff081419181fea6cb02e4245521f8b32487c2455363894a479a9b0c361013205329afc5730e761f9489e935aa6bb0de43f6535b896e14642694ffb8d923fea9acc57725664c6a98cc58726314d5e1aa931ca6ab17643aa53538c16064a1f5c59907d6122a12bc7770b362012129c2570682094a46fc56b25be237a9a8c6a508b14d2e9a581d4a69f067417646db8db64d1a9a6c19d105e09429a5c60103254c463ae9310a693165c9a3c393100d4d1683087f8a687024c21f53418afe430299fc6bf032a0e2c128533d8ada225a99dc1e312254ce625f80e4a66f0db4860530ba616248a99ac59b22194cce2148090a5cf039c97353318fda4304952c603254a1ada8d7c5d3235d4cbe2bb87e2a65b037492052c78f624b1c3fc532b9102217c0fe53298b3a4432853c77910090a4e8538292a64f1b243fb532590d608da991c5690a421682990c60b0c0e1fc295fc58f257d4c7e29084d2a63b078c100531b8d1e15dc3f2531986f2430298bc57711bd4c3e4308873261d4c561948294a627198c0ef5311896e145c274530f84020cc414a530d8e8e1fb28e8c60323a14c2e46084d28d2f1a8c34b85e4a5db1644976530987021fe2983c4930df54b2e49492caa60b0d7c39d87e0a6074ae427452dba5ba1bec29f92db11f54c064618914925712dc28b875d09a624ac3fc52f38afe0ddc2cb839121822014403869b25e54bd61bb92f4a5ff060c15752fd8d921fea97dc27905654be684687e0a57715cc3d892bb0fc10e6e1cd92f7a0e21f8a95bd2b708714b4e1af92d30fc14bd62bf92e0a5e718b408152f1a0ce1fea977c84d1189245e4118916a5db1d743fc52eb86ca15ec33b87e2a5d3060c15852e78e560aca972c6c925b94b8e34287dc9ed3172c7b45079892641e2970c6a721814b7e49388c30b414b7684d87faa5b722b421f52d98c5a1e3a96bd1270ea54b56076814aa5a7429c14a52d1925e41a444b52cf8682088a966c5730e661f82965c73320dd4b263d892c7903a24c2962c7690ff14b0e08682cca5830e1495fc75f0ff14af61398880829f0d6c2b8809f01e6053a95dc81d12454ae64648934a56f222449352b5924620743da50478e66411a959c925115e10fa958c22103de1aca957c6030e9e3da62ec86b29cef04143ac82ea9ccb06741274e5f9ed23994030805f1cbd39967b48e7700ba39927b4c05300aa015c7b4506d80d641b28ecc7530e9a09e48ec52a1a542064a956d29706a149de03692769137124c44d52ab8b2e201291ac4cd24694aa6143817ea54f185c3d69124a54b17643a952a39102217c10052a1815a03f244dc89b07954a7e1a8929d8e420a1294dc60907a913ce30a802f0bde13ca94cc1f706a14a5e33981f6a52b1674949c3911009483e06e84c28b9317642e4875280a300ac028920ea2df00ac30880cf0dea13ce8b7807c89db13cc2768564a34b18448d2447d88f211f2948c15122ed4a3e2fc83caa36317e48d8528d8c3600ac0678826a5170e240b0528984f20baa943c0390516) (q (ReplayFast.packedGroup 6 0x539aa96c387189d54ae1c6947aa94312a4a50484b8276212aa94c4a5090e1b542f286950c121162726c0cf1c9951d6050821b28ea009aa93c53d117e134aa92c6a726314d964568835087e034c20e9364aa4707ac12d8222a5b7124c1c386c925b5540636f9500aa3b15d4a8e5521a2ce002c7f9551f8aea0d5ca8ec0ef0295546e9408166aa3323f444855178ebe1ec2a8ac36f055a544e10f815caa230e2c1d7528186de099c18a83af03060c54133836f2501543e35392cfa59e0ebaa55c383295148163e9836f0b0e4d7498c82a9053648140ae429986de0a64a55550d81de4d6aa85c3d5121201241105509871609741d7418f86de063ca5e54cb86de063ca65550586de4f5c3e99504aa0f004c01280faaa0b04fc2c3935d26321a6c10d87e705420572a81c59d100e201436f8782aa031b949ba54ff86de1d2c35687eaa9fb026c0a454fb8ae61f72a7cc36527a153de3af9002a0ef0d9483b54f587c6121233ac6970cea1792a79c42129b953c613c82e6a9df362c08f8d6ca9db3a1479f811f1ee953ae0918f74a7b70d942bd93daa9d3048c72e54e792521f92a55c20f06a14ed6a558e849e0b4ed41104ea5a0ce4b12725ce4b1d4a033c78254e58a9215342454e439c96390c0658e80a9c7108424554e180ca0452a6fd12322ce089aa6ec3e129b7166424054d98e9a0ada2a8c5990aa1535e07d82aea94b529476e52cb86ca41dc42692caa9ab1afc99453d58b3a1dd49ea8806a9a70e1c976429d853a0d42a68c36f031e03dc15754cfa02a3e240928e98a99b1afc40354cb807a0882a64c24506a14a0619f8341055e4a0484554c783be075c0339162a4eb019c93a54c58bf200ec44d54c38d7e1fdaa60d42f125152fe2c892fca97b029c110507f8a3241faa5dc6d9282952e61c8947aa96f15dc21a87e283d307a43658232a44f02b42c29226a81f0df4a0754b584f6036415754b384f60ac2a58c3590fc152be3a3935ca95b09640d68254a9573b3c0648f0aa9531d7c993422f845e1fdaa53c62d0f3152960648e90a947060c1348224a943198420c548d8e92062c15a5357a6ae0d54430948c83e707cc33a45518aa21422a4fc3e10825519ea3393d0a93b421408147af8e561ebaa4dc189055d51ee36c947aa6c716749b154998d4a442aa4bc35727a1525633387cca9270f84242549191220e62a47c6630e215236446839ea91705d4a2c5005886e4012a44c33f055d521e3ec81ef06a152161b781910e920ac2a41c59926c50b1e1638232a9031de4883547f989223dc5e8547d8d0e078c0fe5105815a4412a3dc59d100d08be198822f059551e683487e2a413031490454778af60d94a39814aa5771ccc29292ba864703dc191547583ae019c0ef5473a13e41baa38d35728df2194424546da2ce002c8b24ecb813a3b2aa35c74d05654c960f19325284551a607a80f7004d13f609f859d0842161427e8480a8cf423c1cf5193899a464aa32c66b0445518e2618564a8c314b436b545f832a43f2a2ec10d026947de359804523ed516e04993dea20f1674402434b868e0ce41a5926695bf0d1c19c82b0902b205491a4add95ba2b7c2f2427d84fa1d048834675884e19d2a2cc27b004d515e3a487c4a64b4c9442153a38e6614943d851058b0a05723c4c72b056d1e0e3c487828aa3156c2404425884610940fb44fd8faa44142b286330e4613f43ca445f8aa2158c9d1845ea4cf425c9338350a8ab423c1d054538e561f7aa28c6610e2d513e13e8350a89b0eec1de8410a897172c2e38794a7330efc9cc543f86de50faa24c1910449213e427817ea88f1c8c2f254458b3a2002a21c0cb1d9d510604581f6a87f088ca1ec29906a11b9e37385e48f071e0c2f2543b8db21c3aa0dc68f283550e6250845ca86f05442305435908a4f42a19c4a1244d50c61ba80ad044d244e1ac9317122624a4195942f90460e7aa16c88d27dd50ae1b7818304d24f8c15b5429a7c2509e494882327dd4cbe342932ea84b062c0ef54238af64d82a10c2630da61c42a0fc8d10af6427c9b0541d8bca1dcc0d482e88ee71dcc3be85e4a83702741005419846e21ac44554178da21b542f2541589521c5aa09c18303bd50462cc84868daf0f8428646d38da61b5c2f2540f85f60e62972c38725c94a8602292a09fef1f447fb4d458c2e35121cdc35907354c7e2b4931ea5fb0e1c97e53f384be4fca9e0c5eb2781503602b83daa6bf0d7c9af536f8b064dba96ac35d25a94ba61b792e8a36301ac08b4033806646c2a05c36127054b161c292c4a7fb16549fe54098b2a4fb29efc36527bd1dd62ce8774a7bb15f49ee528f80764a3a982c573260948d601c9234a80f01948b9531b86c64c6a467c4fb119d41ce1ac9072a79b181c9e653c985424f229e3c609278d4e961de93a4a6830db49a0535d8b0e4d728bdc04f22f548961c6910d244a2012a02c56b091e169a9c1c57927054b9e1b2857b108a41a40a592e720dd500e2b980ef06ca052a8bac19d22e94b162c892c4a8031dcc3be8694a7ff16441c0875d268a4fba949c59725254ff621084a3090d4fee2be84b10b6d4fe61aa8398a7ef15d49b053d18af24f429fac58f0b494fce0d086d721494fc62c6856f0b494fbe18383a0a7db15f425185b6858f419c3fd87f70a820b1c44053eb890e15342db53e98a3a) (ReplayFast.packedGroup 6 0x558484f9304ab2f05bc0b881d6907320e4087559586220ebaac9c4a92b1156461b482672af5563e01e80b0ab1b171c376556f821a55ba117c7d10ebe08ba181c38106060e72ac5c88b20ce4bb2472d57d11c94dbe1dd83bf2a024dbaabec5832af956263328718aacb075cab281dcab0f1afc12855858e3a1e42ac1c26104a556061c582612aff0c6c1d7557d8d561d143f450e98b06442c3f686990d5643a2abdc3892af30c3c1d755778e6e0a52abac6290bc952a625b84d0a7074c74a379382997f1c749b88790991721f4a544c77997e31dc1c28c8aaae70c1464455719cca0d1c8ba54818722520254eca9d108d091e121826e8117091c045556580824d4aab1d5652ac555be1c2876922be4b12ab6c6bf0eb21fd265dc2f7060a32eaab5c9290fbd51fe1d6947f2001435e30190d6aad31cac3e24239847220ba3fec5910ff9559e364901aaacb21344949090aac715ec96a556186ba15d4079814a92630df41ce487d84e624bc498887310fa207414a82cd02461ec2aafd4f9213e4cbaaaec2652a21539e2bd836529ce4f7a786c01f002202c2427c047008a0aba231c84f08c51b9e76a8e8901923c32370c6e10dcd555e1f0848aaa970d5410055438cda122aa9ac2b300960ac2a94d35d02c5546e00a800b016554060108013015d538e2c194328c9b12a432683e3082913f637584fca5871a1c719408382ce020c13092c302cd526e0868c3ea5870c54961548d8bb217443ca547fa142400aa2fc6030d69514e31a8794a89f22543fd52c3a586059a9eac1f126654cae3038dbea653181c35a531b8ed21ff2961c08325730d9ca88474184f21d243a0941ca3931f648e452978dc61ba42f24ec98fae513a725c3732619022e04592969c87390c72580c9019a3b22917c6390dfd0c8e2c28371064547f633294148107020c18a8166a30721149b050a18e3a42843a651378cee07f288dc7632585429e95c84e49e3312fc2b240f786e203dca4d4f1786aa0e7a6ddc59929c52a76420813495331cac073935a93af2a6454e802691130e4485346cd855e182c15946738eb2144215ecd030401046e039811a846b182c3a641e98842129424386d12a5106563ac87c48107059c0b18371027e020c3e9858726ba06541c690970fa647f499441958106058c9ae87430e8e4c6430185870fa60dc409f951b17ce06544ec8c49189e277462586c9046a0af413c91d9116a19bc0fb815d0bca00540f442bd9896313c60682ff2a8508d61c48c0d05fe4c6a0f4c1a529e20ba43c69172832b058c1b88be701064d743a187472a3652645e8819504da0eba0cad3190712276462789dd189630a4606875f26ee027417f953528da0e9c7ec8f03213a3f547ec82310c6a3eb2041cc4d2aae546c0f48163032a020c1b8838d027e1f5484b89dd046a0af4606423586e204fc1c687d5212e27742ce910d186a20143ac8c490d0e0d8c11a911b04ae19cc9ea82b9187e09eca46810d098605540a8856508421ae4614809d1d7108d611a8c4a83fb0ac41a8817703c207f215ec2792a96540a11ac2ff25750656626951b02c60dc40f48bd101060d8c5f381e31892313c34386c9032a08d448e86cd0fc508d6a9687cf20ce21ac16387f7046630343ac945e832b1b240f183630f9e0cfc1c482b1181a05dc163885f28f9020e626816306e207a415e838d2aae04fc3ea90970e56546c1b18be703c6460c62494d518521a1c2c28083111221b411b823507060654606912129e223fc78b8f190c0642a2444d0690fca1b362b98c3481072774a6a8c49071a1cac05e859d0842443440291270fbe18b436f89250bca23a4432881f0c0640aca3f86f901061bea15ec1e92a362f445f38c4d1892313c0f1952d06c61a1c3649453123a24944358865103e08dca80947e83d354acaab816311121bbc1b891370cee2f9c6268c4f13b6275c0f1952d0f9e0d8c13683af067e0e2415882b3181a30d40bb80e70ae607f442f886510d624943f287330e721cbc62586630f9a144c0f4807703ba065425482330d7e1c5a0f4c1e303fa218c420885f10d604e409982c1057a08cc0f4932b0d9a20349178dbaa26f058c4448371027e27644ee826d075e3f6c19f834507120ac41598c0d0316055417f8c4b0cc61f143888719282e11c42339136a6370e9c7ed4889911219dc0b18be70e560dc4aab81e3189a27644ee8363230630a42c294531246249446088650402024c252842102ba47c461a80e7078615cc9ad84d9187e1494a6e931b1895556e0eb81df00ce437aaacc42506a1555ea8d8bd0911309b40b18be706e20ebc1c4888918963034951c2ff1fb52226395951b17a2447c0f18c2923063132433c0dd01f5151610092a310ce1514444843eaaab160c35287f0aaa7007407d55518af2026c96d554fa8de0802aa6c6072151552e0c582b0858f0e1c43582c6aa9319940ee554787020e7aaa2c06b0229550e3af901b213a407a117c38320ce21ec11788808c5718ac86f46738faa0ac41a8818b0ce62392aa0c04922ed54fe3bc82eaaa7b19843e6553ba2ce002c8bb5539870e1b2411b553780ee04ca965c0ef2595540606586faa6371d243a09416a3070d8c98d9183283532fe1c18387197d4ca6a809328aa6b0e9c76355338c6a1e42a39d473284554c61c683aeaa5f198c38c54e7909a)))) (q (q (ReplayFast.packedGroup 6 0xd6484655eba0d24c5aaf4c9c7134e4c5c4fa55e7a62e2caa66cc56d0ad615a466c55e58db21674031802709524e62af1c55b0915578676b8e8302563cf2aefc2b30e3a1b32a35cf711d06047c79e4f0f918616a2674c51d0a4e148c6744ed79f9e39ec0968f368d9b1b34a3540c99e1e3a2c0648ed6abbb011c0ef53598d1e0d8c9ac454583c61512847d40b211e3c5a44ac381112a4bb2472c5df0b9a1d4a408c7750b3a239434c881091cb43a4472833510094e0e04f8689270547469ae91d1263155e630186b6a8ff06a43748252a44b0a245925107827e489245ac36b2af10a260b38289071a22d488352258b0e527245ac16306d60a241c687d5027e425c45a858726ba4c6438e8603244922d645a8289071a058c1b583af062a51fcaedcc4b0d7a327480050a98bf642a245ac167116a0a241c691070512058c09f858726324d7430187d506f20e3484b871d244b16743ea9085244933be1c69106994f182c3a74c9d993a33bc6534c9d8e6a3272aecc24505b922d60b383ad010651fc6258c4d17f61cd418288b4abaf10842508458abab0c3c18a8284a2ab56fc8aa85e4aba73eec88c900aaba3182c3aa55cf8c0e064aacad17b0326181c22c549b81923ba28afc3750b0e457c98c547f82ce0a241c6831b04ae020ca3f8119181a526caca8f80ab53526c606559585ee2fea956c01d04fe4ab2a5ec185297955ce2988ff485bf1bdc7f640df85be037aa52d4a51e2155ae01e8ff2aacf007400b80c6a88f4214a238564a2ab455401080c6aaaf11fc23a841085e305d40118019022e0bc2a96c59d08da4432a55c6ad0e8a1faaa3fd48105114d1e2cd934681bf037c3928284a8fb0d6417a930520e2247a882c37522094f2e03890dca6370e1498d53558efe045a9a9c36d24070e24aca515f8436057289cc2311f71435e1a9829483cb079404b8200a15f1a1c839509b8096088230ec61d0c421fda0cbc16d2406065a6edc21b04dd371e1a9839e9aaf4f340ef4cbb86b21f8a117d067045e15049604c8b897a159263fc771097a141a63bc7710ef61a5a624c633227122d635e901c90db03c49ad46f98d5250c22ddc35f0fc914ee2e386072ab50f169aa86ba85130a240b38163263219dc9ae83790fa61f6c041853b04ce4f5c34d957b078a16ec1338603027e0e2c0f590972b520d4439085e503424a5c85245bb989e30346248be70d92312c61494ab0926426a1e2c16306f214ec133957b26321a6c9eb935d0c06161cac095cd2afe0d04a858c49189e020c5fd831b10da1e6c4ec89dd17ce30346148c350bca1b2417b86531f923f448af8c7f07d20f141ec8fca8a774d742dd86f90a7609846278083181a312c3af8cbf200514ee37c85bb26ba1cac6278c0d18ee312429d8be719762f44625835b0ebe322a37cc5bb26324d741bc85870fa6020c1c4957b04c2180c09f87530bb20a0445a45bba6324d741bc85870fa6560439f86f90b7533ee2cc95568b77313c63b831b0e5604fc04187d1189214ec4368be70d9216ec5e88c35181a0d6c0f180f105ee0a5443888811aae376c9e4866b116b22d41a845bb989214ec18d86c913ba0e9c2dd4c8985ee0a522ddcc35181a03c417b85ba98ff30fc60682f722bd22d645a81f702ba003400e80fe90db09cc60646f9989e0de41c487d3027e4d7418d9581263219dc30185870df21adc337835104e23124436853a910f14b4857486d97ce1f44a96886d092630a2436cbd1186a30a41ad81e30ae202742a246f98c06020c34c89dd0fa6425c3b990e90ca606943e582ed2b92037c37c842109e91be608b800b00fe4d4c0ed45bb9faa3cdc33593cb26f61bb432981d68513059c0b18289189a099c1b5957b0a7630342dd82f30a76303413992d3186916ee17b8fda851331340b1836b01060a241c582612b020ebcabd8bfb17a2312404186871ffa435c800873519f6312c60687350ebe51fa144c53b051231dc60685bb04e60bdc9698c7e8b7714ec1398bd10f9e0d8c624868703c616ec1d6831b1b8e312c44387352ad516ee29d82f728f90a2629d8bd118921a1c041830f051216ec64495730e6a406486b901c8b7714eca3e8305189514ee0418bfa85130c3c6248be70f360aec5e8868703c654b4a3e8289125e21b447d8c4f0d9252fc3fb8233046e1be405e85ba85131a1c1b19069051214ec3f1547d97a21a1c80c947d2ace313aa3ed0a90cd65632144c1e306c61f3c4308333051251f29ebc37727ad56e60c295b8ab9b0ddc39f87ecab532b94ad495cb86ee0d42ae4c31305d1571e0c3955aab8b18243a955c3830e075aae0c2210cd6181c35955bf803e006406346c78d8e18ec37e55bd8dd656c2166c2f7059956ee39b935aa8bb19dc11252bd87064af264ec733193921e628f945c8a730d7409d887110f22204410853925a942c685892d499df1cdc677555f86ca557aadcc0ab044156de1c6957eab6b1c9c25f8284ab670a04174522b8a9248aaad8c25b033a0e3c852544f8702513aad7c4c10e51457e1c2931b0ed204348af55ad9d0a3b3c0678feca4c349843e555ab8fae0a0c1a855a98bbe009414255a7803a003c05855a5803a02c2969c73b0ae603c496955a38d7e1fd298dc591263556869e793d2845f09cc117559f87c21062a33c35728cd567638c84750e21566e1af932eab33) (ReplayFast.packedGroup 6 0x1eec3d2861300aa455c47188eb024a46b46c047bb8fb21f4c45244018c5e17c4200405d838a0f2468e8d091a0e1e943dd805d14aa3484317882b1a29017602e907a94ab1f643e986ef0de2347c452c21726511eee1e485f1114a3442314c05f038a0d241a282e707921f5c3ea86290f7634746848d071a4a185c05f863311c617c43c888eb1a221e6c89247bb90b6295431987ba94ab01541de87d90fae1f540b785f10bca179c3058c7518f61e6427b8a5498f7361471c87ab2775295630b80550fae155c3ea855d0a161e443cd93bb0c8a35e46c18d7d14aa23b263ac1251afd295685f91c68c530f243148d0910b704946b847bb824a3612314c6291c25193e2f486f10c8118a69168d8a80bf0d241a282e70792155c2ae816f03ba18043dd8a550c1e194c32786250c52144471f8e5f068a0d241738db11b6a0d341a282510faa017c6b88da3058a138c63a8cb90d9232da02fd15710b622a402f8d7298eb31e463a875d18f529560b78349068a0b9c1e481dd0c021eec3ec87d70bca199c1de8349068a0b9c6ca8dab0aae15741de85110faa38fc1618a6914aa1d745304d959b2e35d46e7882b1bc11eee3ec87d70aae1f5431387990f2217943dd938091d31e9471f440188da37b21e4c1c3039636f447481c7038606c44718d951b62185c05f8d73080223b485f83c91b8a0b0c8ab91c51b6a0fec6d88dc50f4a36e48a983f31b65454e0008041233a143c6aa8dc3055a45aa1e4c8e31b62100447690bf22621f642b0834f0aae153c0b791b91b72454c6da83bd0c6631242f883f70c0e182c6d98db71b7e0f246e151b9a2620fec8a98db4880302fc6b986170faa05bc8dc92391b8a370c2008db907f61ee427d8db52d161e4a474c1c7038606c40e587d302de23ac6de8d951b62185c91c8dc30c1646e46e284011b721ee486444018c2e48e46e187d9254e1eb46d9864711d218b42008dc10dea36da8dcc6170f4a191c32285ed1b6617c420284011b7236dc8dc86f51b6a18bc6e045f18fb21f5c0b783bb0c1a17921e4c5f1098a10c41e4569b8c2a185c6cd516f886217cc8b7849ead330db43f656978b96130ab4ac3172ab92dd6247868521a92da65b48b750d1e2d925b4c6890d0e2da2b49c6250c6207621efc6170c89017e02f84e307bd205614788148333185c0cc54b1870215b4a5856918d923fdab47c3630d0e4352986c3730afe4c32264c4c920dd24c617e8930a7e303bc83b90bd27e15a361c68804ad170aec8e25689ad123a640978e5cad1304c40958f52ad0f0a2c1468f5cad0b04a47365683825a3d228a8c62322a159fe01d8180a7e314549f85345870216449a29634a613163cafb93088aa7154c2db5055acfe4152b25c3672c960eba9f2c58f27c94b3e1b492cead030d041d7567fa0921314815567d8d0a4122b3dc36d0fd559e629385a8a38315a42c691c126b559de2c0815caceb15ec2d090bb20dd55be139956ea9630d649fa93e711ae2384834882329621e841ce5323922252c2216c5210e6615dc3e784b70b1a4c8c46a88d7117e41a426787e10fba0c942168882ace70d6434392f71e2d59c637d881f11b524561b694989193232448a566f8dca167424055af8b1a146c2d2530ba60a1cec98542a7870e4f9a14cc13f0532153c15354fd8af253f28bfc05722fd52ae1bb94aaa6fb0d749be53d581864f52371c2832b5d07ce37181f287bb01841ee53318afe4cc2495c59112554c3e1ad930ea1ab15b486a548b86e251a4a4582b6a42f0d5c90b55ab828256aab36d2cb187959ae3bf8506acd327ec9789667870e26b2978c58f25e21692b32c52717a9598e1b187e0acc315b42b789a0acbf0d840a6565d866a0baaa3cc35928f1596e3198798a7534ea45c55217a42e0532b2cc99513421ccc4ce56578b1e163462356558b1e2cb2b29c07122e559462cc8508abc7154caf1564f802a002c05755138c6e179233ac5e503de19d2153c36f054e544aafbd5f712694f969f285a6a5e34bc446a564d8b1e4c22b25c33f066a0ac28f5d1eb09154d6604e9358ac93163c1c083552229591e00f80aeac8b163c1c09114ac8716a488883a0ac83007400780b2ac7305bcb1c563f8b0e1fc2b1ec909082958ee1c08ff6ac7305cc11156378ada15a4563563586b2551ab19c6070d7558c68c290ad225558be0928f70abcf579c58a51a18c06468435d4ccd8ebe1da4666562d8702444ab15c381298122c64588892ac534b9c595562787120e2c86856258ade15ac2b48bae974f1d7c5d356238ad615a4549562186e64dd43f855ef8a9257bab0fc52316414f9e2c793e6ac3b160c22c53938b964e4ab0dc69f0d4a0f52b0cc37129160acc158816f28d1585e2c28458ac2b05bc0b881daac27584c58a560782de581ab09cb0328162c7ab08c09b16fd4e262e39388976b15b42b7856b1769583e2b6856b16d15836006800b018d4016802900eac17060c35d560980460452b03c17103a934c66988e30a87b027404c8b8885470a8ca1e524f8faa09e492756058c121d32b01c617233d5806011801101f557fe035806d29e12e6e04d8b9aabfb0d541ac8a1aabf715b4a5855f986e204fca2cd09728b20d42afbc8c30b4d57d683883a0abe7174c2e3874cabe31aa42529226abdf153424054c186b25304a5855ed8a4e148c61c508da7c2)) (q (ReplayFast.packedGroup 6 0x377c6ac86f7232518fe6de8db31b8a370c6aa87a50e3620522f4d16b0c9e375c6e68ddf1baa1bdc31f45bf823616e602881ad1b691136018925487bb01440d6932b023601440d6816f1b6a0f263ec87d7077a544a1a7c051036606b40d7811b02da183c2f883c902de0f7408d8051035a1f642b0834f0aae153c0b7844d0c2636d46e28dbf077a181c624444d80a206b40d98dbc87bb0f7437b8dbc87bb123430787d90fae11341ee94250bca0ef420a444d9b9a37cc6f486131bf204946bc85050bd10f762b0848d0a9e19dc22c85b90b7e00c421883cb113a42fc47a88ed0d2236f430986470f3611347068ddf1c720f743d684f71c3d113639987351935046e02881ad0792046c68543df89f617a208dc051035a06cc6de8051035a1f643eb861507be0eec30685f1229618d4320811b11d246b432386ef0cd21f643e98dbf089a36da334c6f51b81190602881af035a36c21efc051035e06b46d883df00ae0144320917f0cd2387c0928d8323521e6c3d28e3909f60f72334c0510cd20ab48bf8057025604946b08d4d119e35943d291a88cd3182c3eb87d30ea919061ef8df7025604946ae90e51af117a63eb87d50c6a0b943cc43df80a206bc30a8057234e0f7a1eec7d70faa0f721efc615247237921eec6350f1d08d63d4912480bb17b48e7405180a207046e5405180a238ac32a816f0c02066c0e282351bca01743ec87d70bca36d41ef8dc50cce0d241a282e90faa36ac1618a6914c21d741ee43df8cce1f5c3ea878f0f22136c27d82bb10b60f7688b9150846b01441e48d1d038a342a0cdc7d90fae0ef4aba405180a205b202fc047042a4592028c051079218e40ee823500be015c8d486150236066c323411b80ae481a02fc23500a20f2431c81dd1bca01740b7805f1b32015408d91d311c623ac30b907b033746b437787bb1be9046e6f487d70faa37e41ee85050c66179c3cc82bb0335017e11a83c90c7207742f6805f217e23b4323864507be1bbc308969b0f76368c6d0846d0dee367202fc05d1bca08d402f8641023617a43348da5246a354a334c5ed0fae1f5402a819b057604ac3278d5f09f6596a08dc5ed00620f2c215805d1bca08d402f86410fb21f4c0b7804b01b219a402a813103360aec07f80fb0316060c35d811b1c1205443148d3482371f642b0834f0aae153c1de811b189213e4710466981b2012c3ec8561069e155c2a7816f1b36369c1de8c49031603fa320c5ed068a0d243ac861305d2191447688eb217e238c8e98d9b1b4a01cc8e392351b3e354c27c90f280bf17b43eb87d30c161904309864511d6238c8e98755055a017a320c60b0fb215843eb834f0aae153c3e9816f0c820ef462485e9055a1d52320c7d70fa6383c09886691c0d08d66f287d70fa61e6c3d582351c7917a60958d6487bb1f642b0834f0aae153c6fc8de905df0ef4624405f8256354a028cde502da190445280510f5a1eac70f40519bca017c0b68641114a017432780d910b617a402885eb0262387a028c3df11e204c417783dd00a201ac6a445e9879218e40ee89190be21f4c2f485eb1a7e38bc10a8457271124666f2805f02da190442d924507bd229630687d70fa61d54156864f826204ac6b046419b5605b402f85f10c1a379402e87d70fa6193c31686410cd31ee43a646418be2183c33486410256358a334c5f10c1e183402780d907aa0ffc3348e151c2e24642f587ab1a8e01ac1ee4669a48623ac91c8e350dea4a346a28d3f08ae38ba327c05f1bca46f471f4641a48a48e20b6c3c91a51017e2f8860f0c1a0eec1e4863903ba37943ec8561069e155c1a2854f0faa0d240b7805f1a1234540b68c490c5e0ba46928d210f4a0b0c52a83ef1a36190445287bb1986296c68f85e90cd2193c47688a10eca0fa465b48a5879209a49bd812f1a09190669286390faa348c3e485eb0e36330452f8cc70c82098c4768c790d96228202fce131bca0f2431c81dd00be18341dd87d90ac20d3c2ab854f02de31246d58c7b1c7d216e0988d9e880304c4703405f8be21bbc3dd805f1b36382402a85e90de2382c31689211c1d017e2f8860d07761f642b0834f0aae153c0b78c490c5e017c71b86f120ad017e2f8862f00be38b46d185e91149017e378813107de3872015c02b019e01f202ec3c90fae0d143ea834905ce017c0e2805d1a1a365c6eb8d750c2e10046f08c751b9a216c65c8dcf0c66049c3cc84f71ba9216e2f687d70faa461432286ef0f361eec84e885b1bb132e630b805511d6238c8988ca7a466471263ac3c91a1a07146eb80550fb215841a785570a9e05bc1dd860d1892373c90385f10c5a37742ab816f0776153c3ec8561069e18346248dcf079234340e28dd70c2e1f5c3e98cb91bbe31d40c18217194e37643cd91ac997317ac90593bf1baa0ffc6e84c75a2f60cf43e9834926f6049c6ea87b92bbd10061e4805d1a1a365c6ba805f038a375c8cb88e311d610049e08ddf26f6047c6ac440180be071402e8dd71b2e35d48cb88e311d6185c10b8401247e3762200c05f038a01746eb8d971aea465c42c90bf0792343410b82151bb234bc31485e91b2e35d48cb88e311d61d6430b8d950c86100442dc6f11bb918a601585e9270d017602f81c50c52017463a862900be01746d5885b18f7015483d48a580aa248242dc85b0dde) (q (ReplayFast.packedGroup 6 0x341626489a299c35a041104cc78afe330e2cb85b68d2304fc2c086909983097485a4cb9877a0eec65bc4a7082131ee84c93e0947728241dd90551f4e4064b438a3a98f31d543e64a1586ce1d52504ca0915421a3c50a4a098d0a1a1c5044c758b261422624c38b22852b4e2bf85930b6d2b3e2718eb695673c3c4934aa5a43213424eac10d13a92a5e2cd856494d313244c847ad8b3a1eb24c1c389075e4d4c1b389a1260a260a530c3bd078259aa52aca930e662a9251bc57d26f1257e2ca939892af1d7482b45af8b5e159240ac81520ed246613c836f25fd23a61b482672b6d193e46b8845280519061b396948b6715ec95b8d2a899319a451b84c90b66178e2da85ad0b62386470d90848b67178c32084c9028a004c01080b1123216cc32788e88b6716cc81d49198c8224643278e291c4a165484249198026051401085e301621324474ca9312ae23a404d84b31dd123a64ab955f1575216e1de83bb0966199420847ad877a0f049cd42cd84e60b32334c641099215ec33485a90b4e193c2c5858d0b1e144c1de83c115662b342838777123119a63d686690776235c422906927be34ac049867728711eb632087ad11ae211483493df086e34aa3d6c4c90af616a42d385130b16163c3d689fb10b61eee1de83bf09521eea42dc85b2abe149c4b3485b8a4e2baa3d6c58f0b1a162c1de83c114aa12a43d685070eee2bdcaaf896e8f5b2b4caaf89588cd313242bd866911d2169c2c58a608cd3190446b87ad1525190626486410cd212a4250895f10b6271a530c3bd078216a42d385130b1a163c54b939b155d216e2bd885b12c653e404d8849108a22bc46b843b14bf14fc2d3495f804a006c009802112be275a51fc09b12ad19a6264866891d359e4552485b86ca15ec5ba932f0d0a14fc95b485192ae4f4454946418cd216cc32046698776408a2f1c4ad0cd113261b2857b0992178c428885b0a2614b42978acf11d22ada42dc85110b629a455b485b8992214442d851306ca15ec9658ad511d312dca8e80ef119f211c46084d090b714a452f48518992144c2bd88510856124447488d70b4a24842c7852d10b64b2c4ab485b90b62bf2428c4c90a2615ec42888d7139e24842968a6090a312341dd884520d2233a2f1c9cf10a21324289857b2b321eb446b85e314c214b44908a3e94c34b2c4f64921924216922f1c4c9091a14bc33492cb15491326264848d077a0eec20885e30cc2298256ec381073929862ef87db0b9a1d342468669077629a4530896712a21ccc428902c94c329a400981450042123433480b10bbe1f6c2e6874d077629845528733205a193c8254a6187762982534c013028a0084246866901620eec4ab8a9314c3026c4288ede899312341dd83bd0822178c33084c914bf2b8c9658ab68bc7132424683bb077a10442098a5f03a6072c2f18a37947e566455b45e3891a05143ed85db0b9a009400985df004203ec3a682b50cd21acc05885e31526566451b4a5f891a29561dd83bd0cce1042334c57d0cd1178e42885e292bf176c2ea85cd0bbe257caaf8adc947f257c0418a3e8bc70eec2f184352055178e1dd8ede899312341dd85e30992235c422906911d2233e9ef8d2b012619dc22e94031525178e24683bb077a104c2c5858f119e27ec24685e3077a009400983bf0042579424148cf9282162c1e083bd1242141c2c7848d0776104424a88cf15d64b2c55d49218b1e16342c5848d077a0efc56d84810db22b4c24a8958899315ec2d284c90a3a148c55948f58a4e147456a485b891a0ef41df8aa5091e16743dd8aea899315ec2d2848d077a0f04264885b0cd2152428388f50a4624662938ac091eb1ddc2918acc90b70ef41e0885b15262abc290859b27362a9242dc48d07760ef420883c1091e216c467918a91d30d944229069296e4f7a467c6610eee2bda42dc48d10b6123c1df94dd0a4e2bf436c8aea90b7149c55244c9899212341dd83bd0822255c24a86651575132642d8365108a41a4264485b891a24bc42d48a5928212444e3485b877e0f048c5956d29b92146219843127b5205684f8d2a8f771b6424047ad908a41a483b84cd20dd1c6e39580e728ed1a463ea8597210919a61df83bb26f2116c33b809327b5193e26284c728ed19061dd8dfd1c0216bc84244af895e5132167c2d3059d18fe2e385d10d6d18deaa980ae8c5305442f8d553225117a602b802f10a116fe2f786428b730d8c343856d0fc511b6335958d0d650f3601d83cc889b15fcb4c423589223382115c50f215a08d202dc05b019608aa200c05b24190f7e31c841087bb1984a2643c981b246c21a7c615281905b60af80b4823725a4342895080a3046c2dc816f00a20f240c5818d0c16181c1ee834f02da06bc0d681b31b7a36c46e18dbf1b6e113420083f507bd1136378846d1b8110063d5864711da42fc91a8629024a35349238d2c87bf00c41ef8ddf1baa1ea492f850e87bf45ac32743dd87ba0d3c0b6811b00a206bc6f48ded1b9a04c41fa8df087bb0d3c0b6811b00a206bc0b7860d0792373c70183ff08010d3e0b68051023605bc1a7860b079206bc6e781251af604ac8728d5e869f05b402881af035a06cc0b7834f07ba16fc31b83c90be2179c0c6818b07be36f437b864311da42fc2268dcd024a35e21efd16b0bd20f7c31f8dd71b9a) (ReplayFast.packedGroup 6 0x17341df83bb2a02116c22e85830d6934b6228858f1fee169c18f88d7128225d4a1a89c692c7176c2e686b3106627744f289ed138e27d44e786850a42411a266c4cd12c534960958f22944f289c3428a2e899b123c2664d2386b24cba690c35922252a8628e9112928b0d9c4a249d58ace114409f90848037167c0b3859f02c60dac1c682571a1a009400d8117290226ec4ea813f0faa167c2ed85cd077656040bc859d210a25240ac89c70d663af47c184371f19258e550849112c5347e2468d1c924324842d44d1d8b3a0ef400d83bf004244ec2404d1b8b4622bc46d4d15a2220e72688d3d726dd2bee4ce84c915f51ee63dc89749a1b0ef400d83bf0042167436c848b023a031a670c56d0ad62aa24a4c13f0b0a42124a2c317075d1ee626489f488a315bc2b5899082f326b467093d702f200842ed81f706f204fc3e985cd004a004c2ef8451295e064c142835106360e9c6864451951e33849eb89dd02f2279401085db03ee4c6433b8a650b160de409f87d3004a006c2ef8941137627b424a92e513f604541c6859b13aa0bfc1a895d51f0105e69ae8a8f2632277467083792af60c3c1c487d3027e161c532872b27ae05e400980250042176c0fb835104f203fc0ae84510f720ef41dd866708291ee61de802500360eec0db81d108221ee4296811705d905e601085db03ee0d4413c82bb077a34440bc81b713ca25144a48967060a574a4a2c9ed092a251450f8527060a40542059012928b12542c5967911aa419c97e859d13f505e600985cd0042176c0fb835104f2064c00d80c703b60b744f280130b9a064c1de8d15129225144b383051f3e407c8058e9102f2470a68ac9ed092a345418289b49a2b404c22894a49a23279431c89b5128227b418284950a4e59e498087b49a17167437684849a0f0e941a84ce1951e4c649ae858706f204fc3e985db0b9a00942ef86b71a0e33840ae926d043e342c4729203050a0d441d28d0d8baa199caad4d0ba6320de42c3815d043e04fc68483a524093426a4483ae99c32a3c98c85db0b9a1adc683935d06f20544012801301fe21541548ce09a0f0094009915f074e541407f4a8f84da4d7498c86a706f2161c547815d26f61754683955d075e0e24332955a9a0f4d741bc8587151e0574012801323692bf635293188fd70ddc35387ea95cb0ddc9704a3b8b0628ea571d56125de134a56cc1391082223c1ce4ad581fe05724a7c3bf07761aa44a744618cee118255bc6a7266d14e60f0853886070e041814a8f8026008448a952501652a161bc815c90170c244054a4f86ce293a53cc279072254fa181c3532b160c0a53bc35925f129963e9813f0b0e4212530c1551ead293e13c8309056525461ac940e8e5f09e4184838905cd143e85e85a8899b12544a844cb899203bc56343b1870e4bc20c0c02500260eec0c09085027e0cec6fe87ed01f635a42668ac7099226520c0c3bb1c02014419e87d30faa0d242ea80250026177c53084cd1ada03fc158818106321e3c71f83b10e662c043ae8ad887631f542ef85d50f1e38fc1de8e13004a006c56a84e3022e362a0c0c50f0a5a136c19e8051069229840128013077638042668d6d01fe0ac452784cb0a1e144c2fb83bd1c261f4c2948a6515c62bec3978a771c7e187c0c088a722a24e446d581bb1a5106061dd8e0100a2364c01d816b0fa6176c2e683b1217e43ac450928f030219fc21581f90d7638ca53bc7d515fa163c3e98afb0baa177c3c88309150a0d64b164a658a520cf40288349004a004c1dd8e01099a35b407f82b10996144c3e987d50baa177c3998ae5160229943ac879106122a2c53ac38127cd29963e987d516020cf40288349056238fc3af830b14c929861dd8e010bee293c1dd8e0100a2364c01d92850799293e0288d93004a004c143829101fe35b2287c3bb1c0201446c9803b077a384c4198e290a1e131444c8ab72262149c28e8ac122a236aca4a86670376105a1e0c3bf078238ec71e8564929f1614056846090b7235c3ddd06926091eb624885a68cd3097484a442f885e2a143dd8a8b0b0e216c4c6442f8f5a29dc2b3883314f2253c3348a7f0f762a2c2c18a6f091e16342d088d514ea12dc2c3898d0276004c1dd80211c4e4094441842f01623bba3d6c94f106629e43348a7f0f762a2c2c18a6f091e159c2a483bd07821eb42838a61151e1d64527858f070a1fe465ccfef0b41253e4198a790a4629d23ddc83314f21eec4a78cb90a3a29da65cc8330a9229e43348a7f0f76253c65c8a8514de1a142ed85cd0fb61acc1de83bb07821eb42838a61151e1d64527902b0b1e0e143fc892f20d244cc2628a749973149c53c494f8cd229fc3ed85db0b9a29bc359967c8f771614264898c8cd320cc53c8669131a1614537894f092220cc53c85670a920ef41df87bb0952120454786bf0dba3fdc1c38a248cd30ef41dd8669150a198425484108cd305144198a79002600843348a8b0b0629bc53a8521129e02c4248809b09523b9a42dc83314f219a45458a750a42160c5378145002600844a780b101363bba419c85b106528ee1df83bb26a120ce2ca8cb90bb617341de8013077e177c1dd8021094e104c24180b9281216dc2b3857f0b021acc05895070cce07440e981cb0e9a089451d8af112d22aa44d08a1d092620ca51dc2b51475))))) (q (q (q (ReplayFast.packedGroup 6 0x46c4ee85ad10650f062b984b701e24c2a19dc33b13e906060c083c081f7046c4ee83dd0afa03ec2588a370d520eec1df950108b50f7619d869107ba29a455447a18b6a20ca1eec7a10676058408d89dd106603ec2ed85cd00260eec01085b10b5a02c43dc86bb1a6242141ee809f27090f761dd83dd1a7a10c469947a18676058408d89dd106603ec00980210d2216c42d680b112761e843dcc26b085d1e864d085db0b9a0eec35d89791a621a3c04e8d3d21091a4608d89dd095603ea217cdc9210a0cf41a6805104410cee08d89dd106616b42d880fb0fa6421419d8dc90e0a43021eec8330b6a20cc69b8d390b6216b4842411b885e0f7408d856b0fea29ba08dc11b085f1e84348858f07ba03ec35f842f10162a3c67087b890171e8434883dd0d7e34b208dc7a10d22163c08d85a68feb1e8434883dd0d7e588cb1d47b9abee599c3fd47a187ba2292348c0fb1a1a27ea08dc0fb0d7e2354833811a8bc70d9c40544cb8b1e1fd2228c3851fed10be36e80fa87bb0f7407d83bf077610bc228961709931c147f6442f81f634441ee80fb1a1a1afc217858f099215bc7fb85a7063e235c42284cb0295132607d8d0d085e163c1ee86bf134215b47fb85a7063e0e041c3838511ae26344be898920d209943f089952cb20c444c14451894a03ea1eec0fb077e0eec2468a3b08a21164b0b80fb1a1a10bc2b3848d01f61afc2f187a109920f7436e85130d211e862b385e301f61afc57d84c9132a148436e8691876225f22f1c48d01f61afc56386dd145e0e1c97885130a420f7457d445181f61c043548677091a28ec68686bf077a0eec2288b010ada104436e85132cd111464fa8451125e41a42b687e306c6269a228c58f01f61afc3fd83870dba26b208dc7fb07020e1c36e8a2481f7046c68f80fa886f10dc22890530f42405a228c79d0f56407a21bd01d20b61e94828415594122bc450e8689155103ee07d811b086e1674228813f0faa421434889dd14ca0e3400d8513100a1d6429884fb13ea273c2e685df0e9a16a446c8155103a27b439987b11eba04847c84451823610dc3488166886f03ec2f1816282b7099ca09411b93ca046c2ea85db0dda056c2e683bd077e10dc2ca857d146e120c1218dc9210a1f4c35a8d3f0f7110de4a0811b02b603ec28986bf077e0eec4ee849508a210dcb0b8677098f59c42d44451892a163c26383bb077e161422d80932c2e19dc69f8451134e23ec43092dd0cd30cac18f8200898f0efc1dd845d1a5e1ee2228c3bf0776585c33b86fa886f0efc1dd845d1a5e10ba08dc5d50bb603ec2e685df086e1acc22885950a5e14a43c789e5098e25bc4b3811b12ae2562263c5cd0bbe1d344fa85e3092616c452a83c088e30144111445193ba13342ed85d50dda056c11683bd206211444558fc088a308f47f644378bb61754228859513ba15642a486ed01f61afc28984370fa6176c2e680250bbe0e2c1b693370d6e07ac12e83512baa0eba21bd62313f610dc97844518baa176c376815b077e0ef424187d304863724842857f098d056e07d85b508a2176c2ea84710dda03ec35f84a102b612844ee848d0a26176c2e685a911aa235c8339069098e1acc428813f06d642146a381590cd1214621789490b1e1fec4cc899113420c7c99744c794ca058a0adc9dd08e2123407d85130d7e16a446a88db11c2419c40f882302b629940b4415b93ba056c2468a8b098e163c3fd9635063e29fc5ba8a6e898f2bdc55786850df511464ee8471091a17542ed86ed0d7e17343e9833d00a21144250815b0d662a2c7199523141111464ee848d09421f4c2ed85cd0d66353221bc3811381056e4ea87d319c103ee07d84a11a6903ee0ad8d35091a20cc4ee86bf08a203ec21b84c7133a169c46a88d720ce2114428831f0ff62b324cec83313ba163c566494989921144246842f1552163c7fb85a7063e25a4a1a88d6898f10dc0ad8d350d7e131c4d1443781f6056c4ca894901f610dc54949499066277400d80fb158110de41989dd0a4e10da47ec361270510de07d815b002600840588a3f1ddd03ee41989dd1292006c0ad8d35091a1afc01280130776008405880fb1a0a26644ce89910a4e59e48128eef11b610dc47e4d059066277429180ef1ea529862d4852113d925260ad8d350d7e27ec263c83313ba1234696442f9a0a2c020adcd35091a20cc4ee85db0baa173409f89490dda11c453284a10d66354c842815902b610bc4e785230b5219a46a3442f827e34d44a484711aa6421441989dd14ca1afc2ed84a119c21734359848d07762a2c21783591abe28248248a612056131c566858f21a9357e69a894908e229942ed85d50dda128409f8d53210a056c0ac85cd0d6607ac12d82269abb2aec3428a929aa720cc4ee8d35129211c453286bf0bb6175437684a119c21734359848d077a0eec010833d069a01446a68e331c5238047098d930bea2a2c5048223045208f48948dab24f235b2545ca8b2c762c026a6cce112c6351c2d38d498b1e27ea6a3c8d720d257a24b1c051069a0cf412e8222929320cc4ee801b0faa34d42e685df08e22524532874d12c535161b683ae9a6b20cc2ed85d5077a0eec69a8413082207440e98d1d02c61bb41b595109a7f0efc1dd8585015a116a69ac83302cd312612e8c489a5f1ac4b0e445d8bb6) (ReplayFast.packedGroup 6 0x4cca525c5972d19290e1f887c8947f166c4004a3b8b0e4c649ae8a0f2af128de2bf8a2f894e47e2515c3730fd9289e2cb857f100a28244034a258aea03cc57146e58dca1b7c2f2421d805e01549d39210841f083c10e8350943f0b141608fb685873dcc1618f64943b0a244ad4a19892e45149064a0f86ee5734a5590c10d361792504c62d218219ac08147798ef24a4a01bc037275d18be335862f0bc927fe2b485a493f7210c48e89f487a30f44054845a93eb4f7c69580930cee4f724f6c359259a41c44a849e5896e163427349dd86921f4c19e8051055e1d524eac59d084e1b7c24347f18f2a493c3c74609809249ac1ea86090fe1004e009906c939f004cb0c49c78026522a33ac0130ce9270600996209377004ca2c49b5802657e24d6c01328d120460098810934f004c63b49a3802643a23a0c0130e81268600992968dc3004c37041e9802607a24cec013282d26660099474932b004ca814991802648224c6c01324cd0d2e009834a8f07004c3c14989802650024c1c013276125f6009938e8d2f004c34b497980265072369c0130da525d600994208ee7004c3b9496980264dfa4a0c01326ed1a5600986949277004c9ba492d80264bca490c01322b123d6009914a8fdf004c3f741038026040a2f2c0130bc9009e009802690530d9c684482784364592314c03b007a18a421593b3079607e4451892d10324aa23fac37f10de5242309c0cd104d0b8603882e121b517ae30985eb22b516fe31180611136481c2df433b8ada163c19d4691808a4a422efc57326150a3e493882126f90a363ec87d30bf61aca019c0510066363c6c8828f1a9d00ce8a0828d05223562015c033105200aa2edcc0f0d0e304a2eac7d70fa658122e6d5eb1119133630a85be898b01c417544738b8e1e3a230c0ef02911176009822704460214870444f868e0ce4157442f8026181c9c743bf801e463a1dec52318dd0eee1c08f1682371ccc2b9892a8027004c08d89dc832b1254b2140138b3e004c0b341798702163c2b68d2081f70c1c2b793f5222200961ab8adc80370e4440340139282046c4ee801b004a046c00980fb02f2097422181630b0a02b469f8473085d05e6012845d01f6176c2ea85cd077a177c8aa94e5090a12344f289fb135a046c4ee8d4900260efc1dd892125ca02b423040258236058c012811b13ba117426688f513da352407d85db0baa17341de85df077624ec8aa8179090a338435985a711aa235c833906913ea25d44b48317139e113c3f187dd063e1cac8159055098a27ec204819527cd113e08d89dd08ba133447a8d4919c2169c46a9067089e1fd4348497586be4c146ae87e292d3117408d89dd12d2290a47ac11b13ba006e00d88f49243046c4ee849512ea27ec2b7895891eb00944f64179823605e2348ca271455113e57b8aaf0d0a2c02012c6910026046c4ee80250ad6271c2508d3e804b1a44009811b13ba03ec47a802513f6149c9b995b11375009607d8013129207ac221825d071604fc22e8369004a177c3ea8d1d0b3a46ac1a8908514ca5764142844f27c523d63cd811b13ba03ec2ed85d50b9a0ef41df85df22aa122c2c5859d0b3223d449088d520ce11744fd87f51359113e2ed85cd089e1aca010c389004125be18490fc92d3287c52589678b1e4bf24afc49512b30e1cb484957871a35124a7cf0b22723ffa4a4c38b04ba429222ec01308ba09ac07d8663282924ee009892f86d2560222ecd0d13f6004c08d89dd08ba24bc6868d491276235483388d720d209ac4fa89ed2582225c4dd85e3136924ee07d83bf0b4a169c47a848d29b924be009811b13ba33844a796608f5b163c3d647b999724afa22ec11b151e058a1eec26d2af5004e08d801302c505561b0951c80430c2494440138026161c54785db0b9a24bc35b93368027004c254845c802724bc00985cd0bbe1ee43a6811b0bb61ad407d85d5077e0eec0aa826122aa273c67d853120a9004e08d87b913ba1174246802111ae41a40098a1d141e286439983dd2265004e08d89dd08ba12343dc8013004329844e7401391ae41a42ed85cd0d6a004c010893b12d212840aa80b31d962aa249dc5b906c62aec9668aea8f731174250811b13ba006cb1b845d091a03ec2ed85d50b9a0efc2ef8155127645544e78cfb0a461ee42d489f513f6235446b906720d21fd43f1836313fd24ee0aa85db0b9a1ad41308ffc925f128422e48fb84da0c6c98948e58ada598a452cfab1f521e747d2485184c255ea419d18311ad200e33087ca8feb4bf44f247b98b1e163456d454986da55fa257c38d100511c696f85b888bb269c07d83bd2bde0eec25792510cee0efca6e845d023627744f2891508e2144c4fa856d06c64e34490445d81f60ef41df8481095e1bbc2ed85cd077e0eec2a484590d6a11743dc836d023656040bc47b9895e1bbc1dd83bf0a92116422e85db0b9a1ad43dc836d11ca1fb23dcc5db0b9a1ad41b6811b062a202c0bc47a1833a560a257c5db0b9a12bc35b87a101f60ef43dc87f490170e2c85c47f58bb6173435b815520811ee6af79336895f09b433284ae8f43046c45289dc8d23046c0b144af81f61c5a238c665095d0f7625081548677206c3f14181869a11c208dc0fb0f42257a07dc11b13ba03ec2c083dd06761f6c41985cd0bbe0604297874c87bb)) (q (ReplayFast.packedGroup 6 0xdf44db43cd879a24f2314ca4701e22b0a1e6c3cd018e053c18c828b02cd031e1e68a1f157a18a4063814f02c20bcc4f482a9136e4d744e5837d211a27c20a3c099028d1d3629189fe818f27a450f89b71b921d3455e837302ea05bc15b872b132618a41e682f3029e004400f89850b0e057405989170ebe161c3e990970032008c2f0801f02ce27dc2cb83932632031c225856515c6130a48bc7b1122e0e824c2c14f02c11d3631483cd157a287c17985cf0bc205d40b7874d056e0dc44c28a171406286c4f68a0a930b51544c249938c520f3455e8a1f05e6053c2e785e102ea05bc2898167152a28441d0888d108a2b5c3a682b706e226164c993f7130a266c4cf837d21192b5e2bf8d2a9327264ca118ac2952b285c2928a0a94230f341798629029e0e844469069157a059c28985dd0b9e00442f0817502de007c2538d090e9a1ad415b8371015e4f741ea8ae107c2284456b9317152934260a78167094e16542898af98afe16da570c41303a61042551c3712ced2a56551851f15292b5e57c851f15ad284650b851f14212af650f83cd029e0c7250fc629079a0c2c50f89e892ff25fc68f4a5382ae0d4250fc14f02c2372417985cf0bc2287c670874f19c205cc0ba816f134a26c44f887350742370c446835120d2055c6a6912e943f053c0b0816705e60dec4d293f9111a41a41aa8019003e0e3c0638391066a00440118a1f13e2294c0598a8581fe59da529c5dd0bae173c2f093fd0dda1d4caaa4a1fa59a272a4bbc39302e205cc9cb43cd879a18a60a789bc879b34bcb03959702e205bc1e682fb060e1994207840707fa10344b28ae712ee44647ca8faf1f6a3ecc94185f9092a124c3148f2e92ef05bc7f18f991fc23f740978495092617e479c862995c22a8c31490cc879b34bcb03959702e205bc1e68665080e0ff4206896512ee2b9a1e6d6072b2e05c40b7840f080e0ff47e48fcb1f2e3eb47e785f90c460184292851f24260f324bbcfc91f963e5c7d694c51f99212e2c38a84829f25dc1c4814f143e0cd40ba816f062e0ac41578a53109605c416187b71579294e00c90da943f053c18a85e112ee0e341c485d70f22212c0b88a530587342450f82c31edd287e1648a1f1f5934267ec8a1f1ee5294e00c96089097053c4bb838b07120e3418a8abd1096294c52e96070a4a19945108a670bba175c3768a590d92103c7f8484b92ee0cd40a7817502de0e24501831505620e2c510838d14ce17742eb85cf10961d1c3768a591aa21ad47fd484b863634220a7c977029e26c41c48023003204541c489b705ee0e340b883a51f5a175cacb8f6f1fae0b247ec87b72b09053e0a7884b13e1352e35f894e909726c439d89ca829f1cac9ae8977066a1fb42c1838b07120e341bd89a513ee26c43e8835b1386272c4db89a912e2053c13981e3109528d66a58a3492ef372c4bb4abd862a565a4bbc17302ea25dc1b68d46948b173c2f0875292ef291455e89769a9f1fec37985a692ef286c1b5897706ce2804acc8a0a957b2af45224d4b8e6a2a8a553cd4b15da1a245534d4b8d1e1a1c54f4abd86d6352c55e8d4e9aa3298c3438a589a9f3b3c0b781fb1f39353676681fb1f352af60089646948b05cc0ba8d46947328e457c8a470e6e2b0a51ccabd14721ccc5224abd8e6a1cec55e4d4b9b92425c7fe83a90bba173c35a86652b2d35260b9817506d2351e6e4835094832904573873515d91ac635883772c7134fe18d94949a7b17742e7817302de3c3435982289a730da4008817302de007c1358f052c7134de00c8023022d34d635996389a6711ac8f54d3194264c5c54f49f5911a211483489f48eef05140b0428b9a3a173c0088173004617840ba877702be03e43aa8d31075a0eac1d3828b06a200ce01989b09a631ddc18d8d2f8cce565a696c4b328a11dde3bb89ca9a5716549ec4d21870227da3bbcd210022008c07f85cf0bc234743aa89b1137a27c439d877713ee0e04637477782e23cc400c80230ef204544db8f27021a0b244e887771eb531be63793049a4303c44d84d1f932603b451c497f81de03c44bf4d1d8a5e28da688c011003e4bd4a4c80b2931f25dc04e898e9a1b004400f80af27ae3c32684c6632b2d31be49488231b8d0a2e0088023027e341407c8d091362008c00c8c6f022a378c0b8816f1a1a0a2c6b782c11b1934366a882c11a9534264db8c6f868605c400c802302ea31ba682c011004605d40b794d699c304fc3e98379212d32e62eb81710bc205d417382ed07221e3a545ca8b074131de311919e98df0b9c9aa82e8973f0cd41734b69871e096259ac78322052c063c38a3e849f0e3c0f58255027e0dd41a8827f0502093c05080a7004d2bee0ce90fc95ef027404d8b9e95e32da459a8b390d0a2cf2575caeb1cce3ddc0958f2095d72bac72b81251e812bae090811f1d11005600a800b01612b8e2cc83e127792b762bc809b242d2b6e3589430959b2114a8f4ac78d1e29fa560c73712552aee2fe90c881ab20dc06a4aaf8a3a1692504ca0910092aa62c689fe95271cdc2694a8f803a005c4e747818f0e1e042f24a8ba2221692012c381060e4bb4830802494ff0d6497b839e94df161c35880ad286529a61f0965094cb1ddc39f86e5147d298690c84d2885f0e046e3424f83d6093c84a842f044129560f580a10186) (q (ReplayFast.packedGroup 6 0x479c13686ec86332694008801f027e02bc4b880991a810bd6924893d134a27646c9826f063216042f085cf0bba175c8aa82f5095616dc4d489f12676270c9fe84210eae1c141f79616863348044de42418db24d8a118c2310632090449e4319872627da120cd9304de56fc18c89f72b7e1b6412089f1134a244c4e14319950e28145468a230db24cec1208a6a846308c44de42f58b2a059a118c2312b7e09bc6c995fd06f60e7c44690691116419c4f889a5262e270c21084a504821afc38287090ff6585cb0a858b07e61d5a120d3fd02cd08c66c989f1048208fc1c782631b2657f41bd839f111a41a419a82f50632250c11889610d0e256a18cc31927fa251a17acd3105ea4cbc3438a06928f098c144431984c6364cafe839f111a41a42b6858f1976284c49c8319143d24e624a968e863315b41cf888b20ce4b14b22858f15a2123454f87fb08421afca6e423182ea05bc1588d090e5624e409f89530ae608c4b15837b22ba25aa118c359073e2234834817502de15cc98293e12982251c4b2872b063208c4158422982e605bc1ba822892b7251c83989650516256c6cac56d14fd364e063893c9b23061ca914d8f833e03141294d8d86da268a6c2c7170cd61c626c1d4310cee43526c0c1dd0082075a6bfc27f267135f62ec86b69af744046954d7984be42526bac3792c7d35ce2fe85fb0fd135c61b195f50fc535be7a1811f1d151d06186874093bb1f5c4ee49e58a2a2792107c051041d0f462c283d088c315d42304d6385ee55ba6b0c7012151357e1b49508951f003c547496f871225ba53cc30d14f1352e2fc967e86970d041a54181867a06026a4c0511b2521f617c887c9333029c4cc4d378fa65272697c7d3220d0b1e3e882c692f30e3c4bc4d1586da4cc2688c14125591d061c787409a1b0dfc9ab4675933a19d229dc5fb0a75340617f911a90f30bfc43c4ce1827e4812663c36328350a8e02882a2916b0e2445a499584da55fa1a6c39113290d2e1a6834a9973166c3c088049587166c538c36d071a2826504910c84af0e3412b4a5d83d61be2528cd150b490bc60b882f0940705cc0ba87d5071a0d424ebc7d32b95253e04d93da8fbf024c05693db13151c2eacc8a708d6327c44e189b712a215dca3c888c88b70e4c1a842f580220064011817502de007c3ef8cbb0e5615b42bb82b113ae0a2c51a423186e248020b2c319051503ce17a827321ad031e06387d30e160ddc079909702ca099c6a440f388b61c2c1bb85dd0bae05c400c802302de007c07983a5074e0e2c1c4950f1abe1ac4adf86ed225204544a78d4b04623e3c0908f58929f0e2c4d4470d8b1e4b9222dc0c701e60e3422d470b8022007c38580af19c203cc1d3814e8e1703cc0638d5f074e116e670816281e7059c063c57f1ac203cc6708379129e4bd4688815d26ba4c6422d838f14a2031cadf870b0e1a280c0e68a5d1aca16da52ec0190b2645cc65c4a0382e20044011816f14b9116e0798379129e52642bf92f526324d74688815d08b633846b081710022008c0b78a03152a56fc52880c70e161c346638d6514bb46d40ed4a518e0a031a501c3970bae17841ca879113ee280c4f489a513861d7c04e8efa94072944501809d04c63b3a4a7c45b01e633846b0894f148b0e3c1c98a4513ee27a43af89b68daf14a436b4a45872627dc1c9838f14ba0e8444590670046006408a85e10bae1e441bd87f7158627a44db86bf29ee08fc1f0921e929f27840798a45263219dc22d8d6119c20e4452e95bf072e34041bd83790afe0e84448881f129e1afc37d84931352343406589c326ae4f5c4d24d0d8022008c7858f111bb646d40ae494f94ba56fc1cb817104620c74154815d1bb6253c4d4423182e23eec80d8f11046226a2522c45b01e633841bd8d6113d20c1c4f083a11116419c522875913524c9c4fb4a4588b635841cb80f319c227a418389e10742223c42083950bba175c3768d0106f204fc2bf87d30b9e05c42f0817502de291417681051a6e3434289875320ea0aba686c9f70b2656fc4d486c927fa34cc4e18493202129160798ce108b60e5c1ca830b1ac22914680d35d01e5263e154831c88b703cc0af89bc82031fa46b790c081e748044de84a702e61f4c1b681751a1a357c1d383510ac61564079857f0b6e358c130845b2b7e101468040f39a1a03cc1368d5e81e74bd46868d2f1ae2263c9008d610b9e004401185e113162a045198753020229c407987371d5d34be686817502de0dccb0082af02c20eb46af498f9a5e263a6b8cd610afe173c2f086a50ea61fa26b7c3730ea535b61c0837f146135961fd84849ac717742e7934104ce1ada6b0d30d05152da60b8817316d1357e0b9816f06da08840a74d5d892a5a4254fc491092a2a7a6acd2011465354e0b88369074e36ac6d490969427098c88a8943092a284a6a8c17502de0dbc1574d0586de0c346824a5d860e29726a6c093219934be04c809b140d347e0ba816f23f5289625b8a2495f70c2c57d4d0982ea05bc38dc2b10e360aba52ec2fb14b931be3ae9344958727a497689d0957b165c9fd4a958b2e1b6a523d0bb2b5d287e6a88a0285933dd41649002943731bc19492d2942f1994a5d4a118b9e178418583130e9d282e2939372933f147c3b187b093373a647c4811f1ea5264e29089fe930b) (ReplayFast.packedGroup 6 0x44513424f8022093a22ec01108b9004e0088012833700440cd46d38022271a33ac0110ce91ac600889c08d2f0044a234695802226b2314c0111a5d17d6008881085df004417745e58022269a2f0c0111345177600887408baf00444d045cf80221b820f4c01103d11566008899c8aaf00444cc434d80220d321e6c01113210b9e008878285c7004469b428b80222622118c0110d2d08a60088978843b00443694175802225d20b9c0110ee505c6008896882df00444a0416580221a520a7c0111275040e008892c81f300443f740c78022040a019c0110bc9009e008802680470b8c3f6401f824604bc7b74019824604b473040118022058c019816f02e60f341ba822102a2004400c802302ce55ec6e58f3f022a254c7ba83a502423f6a008cd9300660f34008801f02be34e200fc9bd003e0a2c0088033079a48041ba89432c7219dc0ba89f1018e41c411840c7997644d42bb8a34803f004401983cd02e605bc83286770d52007c18586b1062a26f200fc17300660f34845801f22523542008c16500660f340fc814f05ce004411483692c7234f422b842b01f100460b8816f006600440ea83cd029e0b9c90080c6802300cc1e6814f05ce480410e8011018f0c5406342e7806617742e78375015a34d2008c1650066053c1e681f90022007c05892010856031c1b4963908ae03e20a7c033079a05cc0b7814f211608841ba8228843b00cc1e6817102e605bc0eb840707fa103410e814f04420dd40b0421d82ca173c019816f079a17740b9821d05ce3c34359927e85cf00cc1e681f9085602b407c421d8bae173c019816f079a17740b985e120ca354435981512402031c95c91550439059601983cd0bba173c0b9802302de0a2c0b290651aa247dc8454175937a165c0198977079a17742eb85cf02e617840b79201027e0dd42c09155044212cc2db815102ea1b646b241758c5200cc2e781710bc205d40b781d529b20c72063c94b018e262c2ab8a7b1296031c543898b006605cc0b782e72abe422c8328a6b0cee1f7a2abca870516256c51940f98b9e17843a78011004603e40b7897f14723cac9d98f4a829f00cc0b9816f23aa053a22cc52722250e6e41196348687078ca9c42f186861564403423f813e51c4a05421d8bba175c685875683f715dc53f4033843a00cc13289bd03f60874019839b04be0bc411f89f685e30d64690839f111a41a44e19317134908fe1cd96351116419c019821d0dba129422c823f29e627449a292c50eb20bc44db445988424ff45b4941113b226dc4e887692c990eae2c9852b27f500ce019839b9b2627c2019c93d00660e6c0fd83ab073608741308a7a8757087412d8261140a2a342c78938873700cc17ac59f24c508c61d0963506022922114d201150e262c3858d58806700cc0fdc11d043900ce50e821d04b6364c114821d045a17742e781710d6a00cc0e681cf02ca07ec6a48dab1c6634a471585f500aa066437b84a71c3507ee0fd8a45137907ee173801102e6006400f89b5134a27c44de89e113d226c469090ae8067364c11482e7027e173c2ee86b5043a175c0088173003217840ba816f003e08c4019898d136a054c0ab828b0e9e0bd47a4901d1f3e3b7480c829103f6280217ac9bd060e27a2019c33d0b9e177435a8e331a9215842ab82e70b0205d40b789a5154e07ec2568d430b6e11640a8852f0baa0abc01942e7a402262c5028a7b1296507c543422984c2087617a826705ce08744a382f51b2608a45268a6714c6288452c90fb0ef2222c52b906712cd08a66c9894705ce17742eb86ed05ea0eac50e896104520e6c5168aff15da1b2417d901a873735b40ba856d06b23654a60839f0e56222c97490670736163c0bc964d257e59143fd85130eb21bcc3e38ae6873728c4524947d159108a617389470756364c50e89611ada0bd417981cf0742222c446906720d225941ac839b2bf619dc39587c315e64cbc555822902d11f0e1ac856d0b1e05e4b2692bf2c8a1fec28987590de61f0c5734961928e0b9c546896114f6252c511896b870e15b46ae4965945a2bfc4b38aec8757364c4a3821d05ea1de44de42e785ce08744a382f51b261de41d5821d05ea099c52643ab9b260bd44a3821d05ce1de44de801900460eb41d58a031aa604546f182c11b11258617a8d9304ce2a1a3bcc9f1130a1de42b989ca845302b4114477986b20e7c4469069240229fca6086770e5608a40a880ad1a3e0a2c520932f14690b9e0b3826705e9087617a826702ce0aec17a81f91b2605c40b7877905ce0734508830b039e28e47e28ea120a23ea42f78617043918a63ea8391212d0b9e0b88019004605d4314839105ce0ba43c581168c5317842e785dd0bae45543bc894705ea364c376896102be26f49fe86b3045205446a889e913860c1c4f090191e921a1431449618bba175c4a386ed0bc2173c8aa82f51b2648044de83ab27fa34f23bcc94705ea0a2c1868d510bba175c3bc86ed1b26173c2f08d0502a2455411493fd0d65256eab18a8092a704fc1ba9096928f09a417a4943815a1aa411443198cee1c3a17ac93d05ea0eac1d38d930022007c18c8943212e04fc057897b1a81250e4fe8a2d0bba173c13686b5258628a218cc5e10b9e17742eb915505ea0e9c1d58d9313e2269499d89c30632280c84b85570942)))) (q (q (ReplayFast.packedGroup 6 0x272c2c7884b012624c427c8a7d087629b44a68495141e4d9a27cc97313960e6427c91050702212c2c387d30b1e1f4409f83b307720edc45885a50936235c47088bf1046220c6ba872b099e2762441c3b3076a115c2258def09da379a27cc399139625cc2c787d107660ee41da83b71106182424d83271bde379c6ad84f9024235da498c973073224c44e548b18ad222c221dc43b129924c62c78afd110618244f848b193fa4414449ca0d06aa0e042c7839f1116224c83388c30ff616a435f848d29e51f0e1d983b90ad22a944ff47b388fa14421ccc39913951e2e1a9873711620e721ccca0913d6139c504839913e61e2c4b985870f661e0c4fc47b3937e25cc4fc83070f66278c0ca893e8f67434c9ae87590e56245a3c5c4e713a5151e2c387c28733274c4fc893f0732151c4f589bf130212544e68a011341151e4f58399060e15b43ed81950f162234447889320d220744618cbb0b5219dc246854721a61b643ac870f0c721eca3c5c3590b3624c41ce837b100a1e2ca3d8a5a87330e64502895c9413139c4fc8a0913a6095c4df4a0f81722b8a504c397140f0e640b34a05810628f443f8ab494072a445588a730b36251a500d2190b5127f61cc8883156a15c454d48838ad215ac548487f8ae621fa197ce05148637ba193c3b9076e169419788d5064e0c9444149f78ada291c44b49f187660ee41db8dff1bf6126a4f4c35306020cba273c4e7139927863959092865f0ee41db8a51065a0cbc24d443b87660edc2b584910875271e3ae89c693b727144df8915127e12544f149d99e2e28324e8c59d128d1f0e2ce87c289cf0e6427389da93731cac9ae460986f2161c304884b009a4f1c1ea86051ae9265e1a980f106022b6245ec7c10fd9139e45e859107660ed42b48997137237bc6f383fb09ce343a4dcc8bd132e15a42c883b51372139e2d283b307720ed446a88d7118e22fc273811f09a126e64dc8e05080a344a4dcc3ef07e634624cbc5690b221f441dc83b7093510ee68d843a930f0e644ed848f130354ac4f148bd87320ecc1dc83b5117a265c2c685691552235446b88c7117e139c26884cf021a039c078872b130e26045278168917b22f44f989f90ae60e641dc83b513b6163443f8aa91366235446b88c7117e139c4d08105021a27ac53c89b8917b272c4fc85690b1a0ecc1dc83b526ba4c643958603099e22f446384e7021a0d344dc49cb8732276a467c0f1119d271e18287b0936f0ecc1db809b0af210ea4d5c6a927b926861d983b91341268e0ed83ad03b122c645884d4919f1cdc26a48cb8ae629fa43fc3b307724c1439d913e887310e498c454795d22ae42a38aee887319dc21c439b87261b821ccc4a707320e6c51b89f289d7073c0e6841a8883376c92843998a260e6422089cd07660ee426bc57501de233ca8f4399873614a4297851308820ee41da84d713d627e44b989d313e60c1c1bc899d0dc226e41bd810d0ec613ac465882310fe0e641908d008b674c541cc44d78a5e27ac22083810a52144c4e983b9076a16443ae90a725d90e6e1cd85130a5e11044e6854713d50e6e49f839b09ae11042d9857d070215ecb1a8a7f111a19dca19884528b516ce220838128ce2a44b1a8acd1119135e49f839b0b6627e44d186ef09ad268e22089c513c6525c54a88451356223487d45b38afa330c4fc44d78b6627121cdc4d7139a0e6c4b985930b0216da1cdc9a30882274c4fc85910a321f3c1dc83b71c460e6a4d1c5970b6e16044b944d78ae62732220c93f094e135c22089be908f15ec1d983b901de233ca014441936e14dc2cb83b3076e211c2bd89a30b6e15f44e2809b29f2212445784410d0a1b644f149a386ca144c4e689a313834bbca8e49a38af60ecc1dc89a2908f03e44f944d7894e27044df89f3136e27e44e6857b02761f3c1d983b9076e500c0778843108e220c460858b0b22135c26889d30e561ccc39d851307c227ac4d98c7f062e28bc3e387cd0a96428caf7877f0cb614242eb89068b67278c1d983b7092616ca4e1c52f281127064df857f089a1cac4fc83b307720ed451785130a5e14a40af89cd13d6274c4b98575099e1d742c884e5137b231c45e49b782be25ca4d8c91515e926b61bc86e0887322b421c49a98b0228ba48dc91b29b9269e183908c934b1bac9a445b38d0a16ca2a3c3b307721ccc2b9913f27c10e6e1cd8546934703bc26849a18e6615cc267499d87221b824ccc367229d135626a853509b126460a8909b01fd263618592fa931707ac19b827f044635e40238026931309a44c2c183298d25fe2bb87ac92f70da44ca4979894642aa4bbc36521a9177e34c80328a7b148c98285df124e14f4461874c92eb0bdc17d8c9892e332746528ced0e7633e22f8c0450be125a612d8e6492cb15b496892be92c30e3c130830f2699256e1c4826122ea4d3c0ce83470eb2568c12849538b52169c2c7852198b2148461e494b8ad61eb24a3c38d06da160c3ef494389461d5a4a0c12f1ca524f644988c31116419c1c0858f0ada353c6ca41fb8d0a07ea49dc5950946486a496c49526d1204633595428fdf180c3368032802300446c647df802228223e1c01114e11e0e0088ac28f03004465c477980222cd2317c0110c5d1b9600886e48ee700443c0474f8022283a3a0c01114751c2e0088a648dc3) (ReplayFast.packedGroup 6 0x224c192893118822f3c0cbc1972ce5224e5f282c511260c941cb816121f625ce44690690946489c33b8cbb032f15cc61940038006065a40bc003102d00260018008919b000c46648a1800622822e2c0030b892036001880c9027000c409480f8006203a449c2c5064a224c4aec93112ba310c183908d186525761cb890a91270c9444982c492630dfc5f2491b911a2114a8f8cd491272c8c620859506b2246c449888d20d24cbc613491b984e0d642bb868520f229fc35f837b100d0c9648d83251261254613284b10dba502449d83f90e2d1c6e5d9811685171c6433b828b0e350c961628325171a270c62192cb18650c966138951058a2e34192895d164653e4426892904ca12ac36e92eb0e2925b66af81bd129125766138b232a5612aca7c884d12522124432884320ce026c5f28c43188e24f48488387179e2fe49ed826b0cee178c38a884729850c964a882c5171a0c9413289558dba34b2192cc27064a2c8a3f2c52f2a79043e1b4810e864b53e44268929109221941b2857b17ca12ac619852f064a24f45e743258cc209ac38c83250cee0c5c3f2873b17f125465c68b231882557c613494d8ae61cec2dd494784d654c249fc4b32a5d24f60f18cc69263058448dc2c502be306a485c52f1af524061f28942918b14bc51748b184be2972449d0fb2c6a321a441c68f013a249449388af1186297c21f487f87060b32416c37f03c650649fc481b9b960d42196c25d06591fc685d967882b70c540ad47e39d921fc23e1c35f16e90c6646a88d720ce41a43fd87e30d7e0c62388c26b12890b1616281668b1709e49734557815a3302162c2c516461c4414442c58e220b140b1939d164631146208c470aae099c62084950ada1f0c5e7858b06c61a1c88686bf20d5155e24a838d0faa15b41b595b7188659e446b88db20d2207c2dc8897179e2fe40c183151036422c1a8822304f619dc917855690372b7c227872b02a251743ee4711858a54ac62342c5858a30fa2e1c6dd12910b1616281631646170c3888c4503d609742c78c411036125446a88d720ce41a4416831f06be1fe45fc92b9062e0c24423482da65e360c6134711988a15b4388481b8ada163c2d3874d092a339a388cbe512be31022e1c2c502c60dac591826b0e222974622838b0b1e309c4bf88d520ce170c60592c112f6310a2e1c26b2406170c40d471182c60b14622856d04d6163c5918be5070e57c4613894b0922235446b8ff720ce41a435f87f90eb220b4423831b0cc61c443e286770e5644ca416c26b06d6480c416483b8306422c0a88828858b30fc1628b230b1e31143e1cbcf12723102162c26d02c61f0c16282f306d65572162c36b1076480c08c8c450ada2f946058f7502520b14153483b8b1e310c6228bcf06c60cbc61947c38f8620ec3f987932006211e621875f181520ee3e1858f105b178c40dcc43188a2fe4293856d07691f0e18d8fda8f030084b29896e8eeb08c44c5476b8b0e2ada370c3770dc108fe347823e8e3755a43f2470b81e22a4a1dcc36f030609e438d419186d2493c18482e703222b7a1dbc38120c64bf21dac81b112d0cbe96690bb13250cb618b92b8864b200c330871921ee1c5c3168230829307ac12d8ada827724f4b1a410f84d6480a001c003140d00161ab940e80070cb408789cb000615bc1dc83b7000a27cc3e7813b093616344e689d325960c92087c003000a27cc087884715950016002832d02920cb400189cb0ade04ec1dc83b5076e126c4f88e2707de38420a4c3971396000c2c681490b52235c45688bf065e280c4db8954865f272c38580028293162c4a3898713890016196810f0006272c2b78acb01de001446288bf109a235c0a485a912da026c24a89b115590cb608789cb065a0cba087c9cb000615bc1dc83b70fa204ec2c7810f09351cf636f87808e1703bc00245f58ef61dc401945c386124ae22e0c66d218116f61f084210942536a001c00313951686073884a89f30c0450d44e78b22513a21dc3e10ff61fe435f8759123510e605180a9004d0ece2fe85fb1ae90e662ce85870fa604fc2fa935d26321dd43a7873f0e8a1fbc38585650986007400780dd0166212a197c5230a4e2afa196c5230a3a2b2c12b8ab0864f1a1c6b8432584ae27aa001c003021f148c4e6407d98fe10441e785588007139c1cc89cb0006274c2b6858f0fa20ee41db807d09360cb49f387590ada0c942d288d720d21f8439588bf07660ed44e6887f134226cc4f583170a5a0cba03ec07d0fa215b44e9858f07720ed41db849b0b4a235c45f89a102f22a0c29683e11c0901f6539856d07720edc3e8858f09360c942d288d720d21f844708823065a4f9c2e185c10b7a27a4a58895112021cf2001c4e70006274a003c91502cd000e1cc89cb12e6000c4f989cd072e163c1d983b90ad24d7439584cf117e235c2d189db092224fa001c3991396000c54483810b1e1f4456283b9076e15a43a6849b11c20c94a1740038732272c2c7897309ce10ec07384f900061f0c5378892800b0ecc1dc856909a1000e073858f07660edc00180050ad6168421c88d68007039c2c78003000b1f0c54840038ad612442c785c3000e001400185c10b4a29d419388d9060e0bec420876b121620b441d807d021e04ca27cc43b01ce0e644e5858f0f8629ca21dc9730732)) (q (ReplayFast.packedGroup 6 0x215642a8c38846b125411a4a0592ea2812503c2ff180928161838301192d280e1828c949403161c3bd874e93ff148c5b949fd96f21cec5a749f98a46149c5b749f38b1e1f0a4bac2ff12e91a76357869d006526de4db802693e307ac12d822093d7510c7f647478e8e424a4f4cff513c753ac79f40d581aa16a24edc73309a50a76028829c93b3152c25f8ad493a743e401f8416939b40547c081271d2114f6078853c939716a441b80d6938b174c2e38754937f3a5ca4d8f12936f24848df498b83d6096c4a1497b807e212a4b2c0ff004e0284425495d897a1ca24a1c375297924c6af19650814f0284053491b86ea04fc0f5838f12e64d7498c89018d5a1d4a47dc1eb04be0882339c47d0ce522ce29687de913f15a42b58c2490ab1cec3998bfe90732c6458d8965165120c61188d910ce91fa639b92bf0ebe0be496447e787c2105a3efc4a908751dbe25e87548e17167c15081628d83259c24a8fef2cf116fe1678973043a0942150c19700060a841b685bf04ca057cac0876e8b7f065c150800302be16fc360853104da1c2a3d3c3a5062a4a7a360c587266e52bc9e6826d0d811dbe298870b987e310c2938ff48c6b005c00580fe8b7f065c001836d0542212c31a957b02be4d742c38ab726f61b0499b85310b7e1e4c9e48693027e1f4c62186650f4e0e94154845f06a207dc00680fe8d830db4abd831b0cc623eca6381d724ea1f2c358c40b0e2d18d6001826d054116fea9580028b57047c7a4446382423e22150c0030542118c0af8b2313160a22150c00304c20a8206dc13f03d6264406d89d688c7000c150819707330db4ac042a18006057c0cb8b2307320e341448587266e19dc23182a08733000c0cb8b230b0e0e640af8c3f266e19dc23182a1187d118e24a8c4088bf007406d92988543595c6208be525ca311a105c587027e0db43e9933726ba180c34d820b0fce008c150875287330db42ce87de8007065c0b3857f00064bd41cc86a515fa1fa4258845f0b2a4f4c0f483c7aa8249421ccc39902c10ede01d85f90b7d0e6660d83c702ce000c0cb92f526ba4c6434f86930b2a12ac1a183b716464d7498c895d12f61cac33b8bcf27f222346138bf9073230ca1a1c60906850ede255857f0b2a16dc98c86930d3e4d741bc92f5152a1b6486986290c6618d438e8627090a4604a36956700c6212c42a88e703b50e6604e80f1261d0d0e3a1814f0ab21934a7a83e3232a018c240884b05fb10a434a40039882058460d8167032e000c1cc846314de310c59193ef179e0d544478841111a21cc430830712f610ac619852506860bf45fc86c30ede03c439b80f3052e09d49478ad9026a226403c883885fb0bf42bf83b703e61ac21dbc8310146024c17e842109460f4409f85950afe1f4c2b286770d561a640ff814f006605dc26086c10da50d0e0b380031836065c537839908c6310c44f93ef111630cc2928bcf06aa223445f886b027e16542bf87d30842159425a84a304de2f941db83430a6602e4385894327fa2fe41f191af0dda130c34c85ab01ea03841f783f328d5227e0b38003032e118c62348318646165442593d501ea1a54360c3cd1201118e21084a30b2a04fc2bf935d2632449c355869900660f8cb3743999a3a065a17ec3e30dd224ea001cc41032e059c17e811d18362c8c001839917620d5c66f838110610e661e38b23032e059c60d82fd0006118c1c0839888c704745df8cf7292e2114a1643c7832e34740b34003984e34749ae872b263219dc1bc839b045a15fc24984a7145e144c3048c43060e245c7f690230742404c448881f0d061bfc37d863b078e1d6c3af86c1000606d47e043c7845a33ac1e3825b036a07340e092a51f823a5c7d1828708c50bf617e8c409063246c1cf42fd984e0bf460d893116460e66a338b8c85fb2c8c2498c1b032e059c2bf8379218219dc17e839918862f94364951927dd0e662bf8379218219dc249930d07022f945fc86c92a32371a17ec19702ce306c5918399188e310c1bc899d0afe124c86086770fda1cac2ca8c0b05fa0e84448881f0df61afc51788010a261d6448b43998732311a3c5c21b10951dbe180852501e21e2a0f4c421224e07a2362c3550a46444a07dc52701f5029e05380268183030436288310c891db6947889f0ed91c2e292870a8b9f1dbc2e7486986aa12542b5809d0d1226fca02853f087e22cc4118869136d26fe1aa88d711c2218441189b7934a0cac78b49b381e204d24d8c73701e24c7a4d2c09d0d1208024d0c72301c2130a4c9c6ad0d3600ca4c5cce92ae51b0e39b80f121ad1a0e31e86830dfd19ee361867b0df50b7685282dd0e4a514a4c3c5cb23b926062b287270985204e40988cc92db15b42d390bb262d084e5de8ba7177d081e103821306a1211e4238c469217337c66d875f1959224e17f8f7e8e27097436e84ab12da1c5a0cbc19718890c9633187c4832f0b1419288930e2604745e7897b1e2e22348348359032e310c9668c32832f0e5c0cb890b1881065e4bd819692ff15cc65d495d860e0c046514713858a0c944498713134a257490049738fae43fa4aec97b06b225cc1cf4713864a0b14449811d12ba047461386dd095625ec12f857714fe19dc332871292bb309c4ae897b8702311a4aec359073e2234834932f1881224e19282c512ba) (q (ReplayFast.packedGroup 6 0x37e98c86ad26ba0f841b4957b266a037c2048753197e1c8490f8a210422087c1a883a503bd037e98c83e10b320da4498918b0c0206ac06f8629041e19541d281dc8a2349243b7859f02c637240e493350bfa20dc2c485991fda11a428887d30b0e0ddc2b245898bfa167c0b1924903924cd41b4876f2af63724a498cfb0ab615342b084270b124d7433a840b197e462a33ad3190d5a4d741b493b50422087c300840903be1d4c1d280228c030f842cc8931231606ac314865503b1162641b85118f5a1eea277ca9b0a1911b60118992839719ac31287010dd907263b78dc9039611fc2cc85fd24920da42cf957b0392018c04084ef08da1b54332959d0d4e08c425e9567022a2a1c2c485110a26071c4c44589a246459c110446d80c60da4abd847f0b3246bc84e846d075e058c4838341107614448b389d888db0da40e383150c0207bc23686ed26e254a2277c06306d211ec23f84750b320e344028675075e18043028ae109de189c47386ad0b11239e1b4815922461d52300c06306d2537a0e4c1cb24920da43b7957b24ee11d42fe859f03920ebc0b181dd03aa0d041c6883b0c4a1804a85892f0cca527c3768513140a336411a8a1e8393072c92483690ede55ec93b847f08ea1cf431281c90cbe19d40f786650dd91cf620a890903b11c1e0c08369287e0eba381c5270a46335a0f7c1ef28c919d61c6873c8397167c0e58162844f0e244b941cb844e1dbc92486750e0e1c0451381d303964b3a33ac8e7044e1b543b785991b921c0c028821f030e1c6433a846712fb12f491e470391ce49241b4876f2af6089c36a876b1b92556c18a897d04621c0c10887d7144e27ac3928d0693d717f435e86e314b125f6254871891cf1dbc11384a908a327ac7854227a4921dbc2cc836914fa089c312957b0dda07bc335842707c2088c98c848303061234228422794fa46bc8b892490ede17f411388e726ba4c6410f897d03ae0c543a948e78bfa49243b78a7d06d255ec41b822708da239c0c184518d7e1142473c76f030249241b48599044607bc37681592d262ac441b8fec844f16649da91af06d255ec84e917124ea089c9ae93190c5e239c0c1875291cf212c9ae822103ae0d0467088e71559089e8b8836908da089411381c72d0129f6924876f0b320e3440288370faa37242fe8a7d02b23fb423385652bda13bc7fa4ab188ce01fc50e80a694fb1dbc9da85fd14fa102caf68ff4955b1434283919113b12aae2cc847b14711dd60d387751a8d093e12e8c49034e093a511c25d03d60da451140a59892067c0524aa58b320e2c0f58369148e159455380c508f60f345528948954f16642218c490dd24f2c8f18510954b56ac54f4775850206a43ba4a9fa1ba54cc2884a978e6e30ea41bc495092230aa313c7d5152d0f9e1f386270a1903462d4883701a108d624a8491046a32bc9b98ce2953712f43c84a3f97da2f6c99e8bea944328fc425498999b21d644c48a2095270f848514a91814e0544546c1111afd2a260ec969321bd2a068c88015150128863dd82a714412a1e4838a689447330451182229507148c5dc4a5d94f21f324c2c6670f9626143e587cd14ba182ca634a81ab4a045253ec9eb1e2529ee3eb869d030129e6208841900864a6a539d6891d225a0c80a45ab8b563e02538c06d00c607722fec5fd24992506af08ed7026225022afc55f148d29b674181291cc129ae044848294cf05048734225a5620892532d2150ac9298e0c18adf211517f692485fd1402221a2fed2490bfa09ac52fc5990a5a198425483e10e2e1c6463f86d504611eee3dd8be294bb43dc63c4a5b9e7a3f3c0908f7094af19c437649458ada15a461d45fd8bfa492418b876f128a05440c18828928b17f4924876f128a0d048454a518b762f8a526c5f50f9517f692483692b0217f48828ae3125f559cb0680fe8bfb17f449792488eab089c30382208bfb49241b485fd04ce480a2fec52d0ede29343aa815902a217f43b8924906d20ebc1a2833f027e294452b933914b301fc0534a578ef616642808565084e199cae385f494a3199c3e695d103bd1d569248369075e0d0411382210c0e1acc2ec87552929293618d92488edf099c92445fd8f8e1f2c2fe876f231529264b9869c88a333642288a20948f1574ada8350948b1584a6e44518b1e3fdc228831f181e301c5ba8c128123009c053809093e72fbc5f68bdb17d227cc5f047bb97da14f45ed47ad99b216ec5188a210f5a256446b8bfd0f76314a2ddcc3d12b230da149c2930b75290e13980ed1911290643391de947f18d486d464f8c9e1d3251ec4110086106251dc59b0db51c5638b87150c9608c251cca1d079913de2cc90d30db213dc5144a358e92195c3e64a3384d254ba3b9c773147d28c66158be112be30c2516c69d28911c3624a870c8b832ee497e8ba285c71704171465d8cba570a1bbc3770a9612f43f68901218128a621084a50901289e7f68f0b019a3a12511c0471fe527f65a889fc80fb14b4252859907c2198403e85bc944330f4601853d18b527f64fe8b6e943f404c7a7812b1d2d28760a08f18936f148c61b40a5936e02940134a1b96122c340768b4c942717fc1ea445b8faa07ac22d4a1196f22dbc29e8b4e941b089c112804b1241282603590da940b1a6c2e48d74940728144ba8a031951) (ReplayFast.packedGroup 6 0x2f622e0cc53262e2f4a2c4c52718a11326649931718c112ee2938c908937316c601959b18a90dde29e8c3683570d940d543438bde17a20d5c35f170504f6342868917ad01ee03d813d0952247a09ec07b0a5a0f842cc8c7f24921b0c1b687d3068602940d58377027e04f20d5c56b0356148c230c5bb19090dde1bb848f092219d21bbc58f0ad6169c46a88d720ce21141bb89590b12287c291846126c217021bbc56b0b4e235c4228a8314b24da4a7e80ef18d50d0e03d852d07c2166463f924906da1f4c2cf8e25014a058c09ed4af0b0e4c649ae863f0e821fbc40885652c1a45944ec407babda04f4248807b09520f842cc86c30fa615ac05296550b4a235c422834306ee1afc58b961329265374af79181054e04fc2ad806b0ce50d0e361813d09222cb209ed5ed00f612a49248e1906da167c81d81630b0e4c649ae83430d264dc406384c9089d01ee03d80bb891e1244593407babda15ac1f08a470d861444052807b17d215ac2c785a70b32295c5e1407b8ad6291c2c785a711b620d43e880a507c21664361838712b20a9c7fb86190d7e1b2c2888bd313be314404e875b13961cf4069807900f61a3405c80bb0b8a33ec40b841d027a16ec25d849a94b32c3ca058b38948f1b0c29086c3035602941f085990b5215ac52341ab892206aa52bc689013a290c2634a4791b6207c52346698d1202743344a47965a31545ec87850d120274521c6bf0e7928865e9940b172111865cc846118b916262c48b06943f287c04d809d1731287e9ca8b0694232bdc589809f167d1b0e92487830b0e4932048c92101210d7618386c2806f17e401b40c3a35e030a155c35d14850a76155829c92ab098c4aa4a058a2a2aa2467c525119d26661c48998878314641e042db85b64f2a500c0a50e1525a60f589688f6f1edc55d49eb871e2bea4cfc25d2571262628e91c0930b0bfc4cf497b8b2a4faa3a0c1710e8124c62b785a28c530de431440fb985a2e2407d8c30923f14b41f08661082228f41ea8605294229740e6871891cf0dfc5f5488786fe0e045f7483b86fe2fa241cc08f03ed11661aa845886874c64349869f0b0e2b949ae8599068520de1b9814f0fd9206e17b90828f172cbc5a0878b168d1eee291852719e91ee64b693170d1e14fc95947b3813e2cca3c5c58f12d91e1e1bf8f168f0b1a2437d477586aa247a3b7c58f0f711cf646b936511b51ab6638868518e517f65b28b6b0d922d022c4d40b165d11b634a884a8887064c0258047109507be01e897a81bf166496b40c3a2e218ba052c59f2492037c12e836907160ebc061838b04ba07ac1b480a48187037c06192490b3e09741b4838b03de0eba061d24901be030c1b4825d2af5030e92480df0b3e4e7412e836907160ebc22181630bfa11b467080c288db492406f859f02c604749ce80d11316162459688391655110e06880df023a49241b481eb0716167c9ce84430dd256040b1846d2c1e1ab4596470783d61dd236fcaab2b611ab606889f9008119d62918b6c8c032ca458c933d1655037e06f92490b3e4a0206fd24901be09ac068859f02c61dac300867480832ca49b98b1a807f010401f444f8b32466c2549181148a5374a4995ef00d6156c3d940678306504c01f81d700ce273c0508a6286ef4bc41c38b16807f00fc22794ca84174f5c1d3931904161e2a021c04307a90a6698c8162846b1b241d840df8b3e492406f80d1250203f450d82671e7d037e11a80df24920da4133957b120e04fc2cf92810b32034433a87d306ee28142c3935d0f664dc40634235a4920c6c06f82672ace58342cf9281046a161c4b2874f0ca629c211ad24906360da4133957b0a5a261206fd24d0c021ab49248267027e167c94083e10c020da4abd80d10cea1f4c1bb8a0526ba4dc4ac286ed046a0a6406f46ad8b3e4924940859904ce03441b4838d100a201c3c386df0c5219d650886bd16a24002300d24906d2099cabd859f0636221c0b1852d140226122e1c0a702a24ce2288cb27162e256459643d98f0a56ca11ac3e124b608d214cc599090a539467d921f08161584699423587c21664a498a9321da295a0d5cb77091e2daa068d24906d206ac6af838b0b3e03440f7c1630b86063e9f981eb035e067c47d9523014e56ac11840d181a249240d58d5f071609740f583690b3e0296adc80a502c6441405689f100a2299c1e640a586d209740f595b911a60e2c2218c49014a18c40d795ab03de00ca061c0c50186357c1c5825d03d61c1c14c818f23961b4a068c1ab0a2202e408e924904ba37246af838b03d617f41b4859f2af60c540b18a4713160f34ad5858907b201dc0e381bb13e22524049909d23163364289823501a116261b481eb0716291c3e985870b12275a1ecd24903560e2c1b481eb0a22167c0b1898b079a56ac12e8dc92af6357c18a8a47018a04742cc85fd09b60f843008949034206bc0de9533153e548c8e483511c56384c71f846d255e1acc71e85e70f3a0f62300c3e108ea49dc2eb865f0e79162623e8aa488db1f4c98c858708d9144692481ab023a09746e48d5f071607ac2fe836912d20c5452383e1154e206a0e4cf07019a3a0a0d5c1c9249206ac2cf816304ce0da488280ad125e0c54b40908a83932b8c0d5c59f02c61dbc924836903560c54b40883a83571dbc0e491fd0a21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10403d859f02ce166c05282570db62ca4593848f2cf2235c42290692c26113caf340c1889e058a05dc25702cd010606f80bb0082037c052807b01822f645968c55013a1b0c4348c5b0732308a060c0a50ad601ec2c785a711ae236c47088ad106a207c41181890182034c07b809d0d12035c21e86ff00ee0f0c31c852d0fcd03de2c785a711c2208c5e4811326121d6482f89eb178d034e60e83bb17a5030603d80a5031215ac2c785a711b6207c41a88d720d222b443088450f3608b407b818d013a1a240ff80d7087e034c37d86ff0bde01e420f80c0831b01ec052856b0b1e169c46b884520d2062407b838b04c20c6c2a4813d17ae2dd43e1876f0fba0c7c5e2872b1fee4f9454786bf0eb225846c7811528c103de2e080f7144106262b5858f0b4e238441188d720d22114b098b152bce03dc1dd8b1c81ef0de4ac0404181be22cc06f80a50ad6235c46d88ad106a207c0208491249203dc5ec841d18a903de020849111b6207c41a88d7115a15ac07b841d00f60294020924d06d612442b58851099503de03d80a501be235c926813f0716163c83488d520ce15ac2e0858918a21f4c2c393730312303a020c8d720d2211446a9067014a15ac03d96552c2627e459680f72bce04fc020838b0fa6161c0c4c261061e06744ad83d9022211a41d983cd03de07540c6818908850ece0ce947f1cca0ecc356882e88d3166418782610ce611a423a85650a022582339c19d1cca19cc417441d813a1a2421f80d30df6107405c86bf19f51ab63c6819d1cca094cab8834b23e613ec2828605082119ce0ce859904a655c42339108876735d40f9814f00660eccab2445981721afc3d0442f8d5a25b43448cfc877b1d3459040df81be493403d859f02ce0e2c1b5899481bf15ac4a9859f01be059a089c42f179103de58e9655162a2cb4594838108b1037e46c881d11ae41a492680a500f609941b580df091a12444fc8b292bce1b7438b935d2aba18e439583bc81bf49341b5807b04ca236442088d720d222b446a9067027e02942b580f70b0e4cdc9ae955d0cee1a7c08981370ce6037c5ec4673a6ba161c99b869f0cee0dacaae813f014a15ac26580df813a037c21f44cbacca19ca09bd24d00f6099445a411393f22cb445a804081ef02942b585e91106163c07b89cb0ce64dcc46f8c5681ef163c132838b026e0c2413c895b033a27ac07b811102261d6401384cb03e2561a09bc58f0ad627fc46f8c5718020c14187819d04ca256c082813700ee55224ffcbd517ae225c5e249d9871e453a06fc41d062a037a04fcb03013e2c524a9c9d92caa12444a949d98ad616942d3849113f122ce2b588b312a6163c2478c5493972f1c4b68c1285f70bec608493187023162217c42f1789247e2c393190c7e20da06dc0db10951c1e0288706916715aca0285890b49220e3dd93172cc9205e29185271941204695f8c388fbf0c244cf47b9a56a225a3c1d0bd126117f6a05809f2a9d113e2c3878280f701ec5f0889f00f64924227924d0bfa1ee412b8c308f731c0c58f87b91862151c61747b9814a2f2c6158741892a2acc2dc45fd889e01ec3f985fd0a4628c45b145fd870e1fcc9788a310bf9113e03d92492a5630c4227807b0e82148c6124741870e163c3a085a4889f4924a95807b186201ec381924d070e163c2cf82a70b4a4bc43ac88d50d7e419c09f844f0fbd1e162c78c2d065e30921dec2f30f6901ee1de848f09222c9c1de8491162e0ef4248924900f619d6a958b2c80f719d41de849100f60e1c595858f06c64c5c347891d0676419c28987de8ceb0ef424880a51629132629e8bfc897759b45cb43bd80f615ac92483bd0976132433a809d0d8632343448785191e095c649894b11b6207c2cc83e114861bea3c2cc8d0ad6149cb3c936711ae131c05c88ad0d7e10fc20e8cfa8d8715ac3dc4675899212ec052807b24922d1433a82570d85132625d80a5178512ee1de807b249212ec264878504ae205c12b80a517b11e16924807b077a132425d80a510224cec3dd856b0b52236c40f809d2676314c62d813d0f0a166c1f08a42902302945eb96650b52235c8348bd317aa1a14899878b8e662f323b7cbd32abe2dfa264c4bb014a2bc4264825716ee2df459f96552d1d132605284c90d862de434696788d874c5c49388c313f216a2264c0a5167a2cecb3c88d720d244cc3998b36897702942b5858f12b2169c46b90690b810ef6052807b0ad649241de876f0976095c3618c930992220c63046c3a49201ec05283bd0ede252c46b906917864c5c5f644bb877a029403d92490d8654ac25d8ab309911dbea9586748d870ef4052807b0ad6163c2d388d720d21b0c293807b014a0ef42c78bc311be2fb2361cc8f262e317a33ac78b16890ef6052807b249219d412b86c30ede20441de8817a676316a408c6752492095c361876f0b1e0e1c3a0894a8edf27fc2b5858f070e169c3a0c8d520ce22ca361c5a911ae41a446a9067249219d412b80a500f617a42c7838711651a3646b90692bcd19d6af68675249254ac052807b0b52235446b906720d217a42c783870fbd19d628985a911ae41a4924952b014a01ec2b585e9070e3fdc35f85130ad601ec05292492a5616a446b90690bd20a9c3ac924d027e167c227467397aa1dbc5e34619813a58422f4cc5b262e) (ReplayFast.packedGroup 6 0x46462c8c15021a1d8c4494251862a1f4c2b5851d0b1a12442d188d7117e21841b5813f04f226645ec8c55187a027434481ff02ee2b7c54c82ae83e314742c6849100f6167c35c842f0edd069e03d924d05422cb403381890ad61474248858d0b46236440e884111ae22b44308c0318b2069c62a8bd9182a0274344898510f210f49dc81fe834f0e242b5851d092216342d188d710c231545ec809d06b61a244d284c7263a4d9c0f086bf17de02e413082548313493403d82a10a3a0dac2cf83dd023214c47c4810d1829036e2b5851d0b1a12442d188d720d217a2033c07b249a0a8428e858d0ad6169446b88db20d2207c06d8b2d0312069c18b94af092215ac62a8c5b04ce1a143ee86ff0e5618e403341a78a3a15ac2c685a50922235c834831b09364d746af872b17de16ec1d98c0283130a842cf810f02324a04087831b1806305408682f71f01036e03d924d054231642ee87930232305408686c2802749340c480db0922069c2b5807b05420dac2888013295e4d7439581f12b022f6c1d98be283e3257c2dd83b317f9004e03d82a11296235483392c511ae2184248856b0026132c60786691821004e03d82a10ad6252c46a906711ae21843f3832d11b6207c28e858f0712116446e86bf031a06741df826104a2094c0f891650026212a22cc49118a22f5404e868926ce116437d432d865a2fac5f486698cd24bb2288c18900f60a8406d894b11aa419c9628491034e161c2b587bb295e4cdc9ae872b0f864d4c28847c384ba086c42580e7131229423ddc2a11296235483392c50fa60dac09f85dd0b4e30441c581eb04ba23744eb86bf14aa262c86c89491b1e0f340d089b50506264c6ba8d910ea51e8613f91b10319177613388b4831301ec15080db1296235483392c50922069c28e836b0b3e4d743958189295e0f74288cbf1091f30241d9c0f113110626150906706d60624132957283130f742d340db80f615ac150851d034e036c2c785a50766235483392c5164e2c6c247851103122ca446e86bf04c206340ce8d8f077e094c8b9916510950ece15088d520ce4b141b583dd1635036e03d82a10b1e15ac2d288d520ce4b143b587d306d604fc2b58b271636123c1c4851103d609743ef824f13ae031413f80a701b508363b49302834f08343d0849100f60a842b5858f0a3a169446a9067258a235c834836b027e167c4e5838907661ae42e08959027a1dbc18887ad0f7609e48e485dd25f654d4158829d03e2273c0d382e9031605ca3ddc4910ad6169446b88610f762f5c600809d06b64d9c4d280b904c2078473247bb92da1f0c5e247ad978625b45f6476f8a6241221d9c07b05421e84106856b0b1e14742d288d520ce4b1424889cb06d60f72196c3b317a908363d0807b054215ac2c7851d0b4a235483392c50f761dbc106832d0f5a303c60987c317e11eb612e81eb06d604fc18882272b62175c0ce865c841b1eec3d0849100f60a842b5858f0a3a169446a9067258a0834607895917b9083603d82a10f421eec3b784910ad6163c28e85a511ae41a41b5813f07120c441068be917da27cc34282790fba521ca42872b02e62a3c010896f00e2045a106c3110b1e01ec150851d0b4a2354463906706d604fc1c3895f054e1fec3ac86bf0f5a09e4010896f186e5214082807113ca045c8b983d72ace2a3ca5a89dd29ca2664106815c8edf15ac2c7851d0b4a235483392c511ae41a43f3883310a2303c609876f1821214612e88b49067235c83488d520ce2fa45f6876f17d51f9e4af94d318a11eee3d0849104d612a47f647a180f60a842b5858f0a3a169446b90690f76579c24782a10a3a1e8459347bb8ad6163c03d82a10a3a169446b90692bce01ec150856b0b1e14742d288d520ce4b1458d807b054214743d0858f0ad62cac59385110f861f7c58c47a1854215ac2c785a511aa419c9628b1b0ad6163c2d2810f11ae41a446a906716521804a6987df162d1dbe3b7932e8f1b01e48d4476f863e4bb236dcea511a91b0e3b18f928d5b33343ae8ca88ce71c1498c45a7a58a2f74a698c108b131d8c60a44fb821a4f143ae8c1487b34b1460843b3a9a62f0a1ccc51f0eba0a9a09bc35506a6318a03dc59f00f6059a07dc0fb182d01ee03d83b304ae162203dc3b3014a04dc03d80410b1e30ac5e58b1f12720e6461743b38766029409b8041185630c46168bcb163e149c24a85a911ae2114834936d0b722e242278c2e8767029409b807b071601042c7924d027e30ac6168bcb163e149c49c8495185e16a43e9858711aa419c13092bf180e0c3c0ce818d07b211a47f483b309f613d423d89608b372f2c0aa8c24826f04dc03d8a3b0b1301046184137a49a0dac03d9581026e227c020841f985a282c603441d97124b545fa43bb906616a2199c263291d0cae17b89b282271a2408942bf857e0cca0f9c2ff06b609cc078957683df2c1496a8b30831b0c3c4ad411386aa423c19585fc81ef012c0ec40df862a202a069c1f3006501062cf804102cd03065e9868f18a50106069849100f601041c9859b014a167c12b86db01be030409e80f7013a1b0c3dd94cd098d03de2cf80a50082034c060807b0b361b6c06f8257092215ac5ea967911ae41a45ea813d17ae1e2c3ee40df84ae12442c48bd30b52027446b86c3108a314c2278a2081a7)) (q (ReplayFast.packedGroup 6 0xc34a4081ef056e082c4ab41ef81f6093c9268371061a520400981ef185a30bc6158cd92b5e235c45f90690b722f2c0d38c24849f093c924430da97203ea127c24f249a151c07d42ddac82546c08b424f80f6004c07d8197290208362368bf4832b06545d280f1175d065607680ef193504eea9580fa826f149c1838a8a81f7004c61880fb026e01ec09d800282f314742c783850ed205e429a93e6826f04dc07d820d0a3a004c60b8381032a30ac44f8a7525e21d6436489eb17c106560098c2b17ea14741808195163d083607d807b000503ee009807b01f6309c09dc0130a3a163c09d853502f2301a09dc34f0db6301a07dc0fb026e04ec0098c2b113e0db42c78013069e2354833896717c2309410695811859083646a88c720ce1d7483f8105031904ee265813700260b74615962517120d3c46a88d720ce21144b3841d17c21f7c2cd40fb99b2004c09b80fb041a30ac617824f0276305a127c013069e2354833896717c230bc46b90690b722f2c0f58375258a301c1c7813f0b1e01ec3ef8b1f17ea12541af90d50cee258c12787a106a1083603d82a101f72ed409b8013041a2e241a78c2b185e235446b9067108a41a49628967083a23446038be117961f7c1b7830d01f508362c7801300f62ec42308cdc826f227c09b4179a58a04341064137898e49340bc83790026107c09b94af05ba14741a78a7511ae23843ac875d0ed222fc4118cb119ae27ac0d38c7d0f0e319a09bc41f0702163c0099525026e2a84265441f86f2004c03d8491295e0a841a788d520ce305c20f8c2d0612534caae8be08923004c03d83790b0e0a8428e834f17ea23646b1881d0fda301c395849b138e30b20bcc01318621244009807b184e14740bc8c2e899701ec15044918922131e0098c3089234934248801300f6131c150851d069e235446b906720d24b1426544d18a3a0d3c46c884111aa231c15387590ece4a24466810511522794a068132899701ec60b8c2f180e19040878be117960a9cb3187590e5600844b79653149d131e926801300f60a841a788d520ce30bc61692ed063e1e12248c01300f60a84248834f11aa419c9628c070937305c1b58389132912460098bf5002601ec150846d985e27dc61643b58a4e0ed2230c64f19a90c36186858a88b303b454e443f8d2a0572216c10d18091026261801d002e5904236433986720eba1fac10d18250d3e2c68aae80270bd40094347861653c20f7c07b032d07b6086887e81b70c24934401381b6167c0b380130b3e07bc0f642dd80f61c2a0f6c1ed0922004c2b5807b032e163428e85a311ae41a41a386b905ba1e6c2e0813d20824124a96840908160ffc81a904f1d3a1e3481542dd868e15ac03d81970a3a12442c685a311ae41a445688d5118e07b4009859d0b8204f41a787ad0dd646ac3ac83f5027a15ac28e84910b1a168c46b906912da0b721a7c13d0b3a15ac28e84910b1a168c46d881f11ae22b446a88c7071a1bec35f88090eb20d3c1facbd7013a10fc39e854307ae13921a7c13d0ad61474248858d0b46235c834933b05bb1f743c58bd483db004c0f682558b3e07be2a3816283db004c47481ed00f615ac500851d092216342d188d7117e0da412a826703de069c61d4255802654ac500851d0922095434294d5098d0956500849118a210b461b41eda49a04fc1b48013071a1f5403d81ed03d6097422d86eb05ba46aa0f6d52b0ad6280428e84910b1a168c46b9069147e07b413388b503df0464609810d1ee907b62b58a010a3a12442c685a311b6207c46b906911aa21ec0f6959b16ea1a1433d8bff135e0c7c19087dd0dfe1b1c3418d010e5a1eac5f88267061e22847e78fcd114e0fd42058fcb069e39ea0f6cbfd267a314206dd249002607bc0f6807b0b3e036c28e8255249a52bc29882b702323e24217c10d16350ade9ae874b263204fc1b3924f0bc619bc48f87050ef107be0f681ef2492004c03d8b230a8e09562b5858d0a3a1a342d241ef83da15ac03d8b23016a163428e85a511aa235c42288bf03de502c07e8a1b161a35ac7588d67096e4e7c26841ed83da095458e801300f615ac59182b7162e0c544cf42b78a3a16342d288d9103a210446a887b06de2c6c1c188e9165221e44c28d0101ce1cac1388183056d0d1ea95801284ab2c74009807b249a151c591856b0a3a16342d288d720d223a430041ed963a09541b780130612036c4a3834703221cac2a3856b0a3a16342d288d720d22c9c9718b2a83230e443ea836f04f204fc1a881ed290e0c24a688191139e008403890fc868f004c12a80db068e53fc1a6434786de0c242b5851d0b1a169446b82792c522c0a12ac07b249a2c8c12a8b1c865b2d2c1828b5c84ab004ca4080130ad614742c685a511ae41a42a3860084a71cdc43642518c5a1f8a0f8c8871b8d069e13c830b03060abc54c92e883130d1c19c82b281b701ec5914067830627c2009d24900f6004c92682a100ce2cb40c481a70ad614742c684910b46235c45f836b01b652bc9ae8c030e5656044368460834f06242b5807b249a0a8428e858d165a12442d188d720d2019c2f494af249a062403d82a100ce2cb4248856b0a3a16342d188d720d217a49ae81710c9617442e385d3063609b4ab288f523f906260c481a700f649341508b2d00ce07c418a82510f26) (q (ReplayFast.packedGroup 6 0x1f403d43eb80f619ec12b894507d60b0a262c58f046a2c9c5e9936b17210fae05283eb09fe26dc262870d2c3d13fe27f807a87d7315461e8bd90a46195a161cc531656257c62d408ba49207f404580a500f624540fe952b128a57b41618b2917aa316462b83630b1e0ec419d936b0d7e19dc1f58b92858707f4136831500f62454a9586c10ada149c1b386eb0d7e0ec461e92cb172e04fc1ee82c28dd716f403d42c38ada149c1d882c3187a16149658b96858715b429384210b320ec461e8c150e660bfc7eb8fcf1faa36c40f490a109ea49dc16146c18a4e1294a9580a5122a0d9c5958bd718b6163c9b58b95027e251450582a70762304c3ac86bf071209e44b79483148a5322313cc570a4e193a045d24d0116029431386c117a62f5c58a896b17b11b064a295ed0ade193c1b1865718a21d9462a4657846a1d04596464f98a608d462d462780f60294890862717a62f5458a864f178d189e03d91210116161409f84210c4e12d4360894506c657b432b8c51186e303c966873305fe248c95d88c1103a1d8426784d30f6a00e4b18465786c657b40f186870b721d044918925124e2ca459088c110ca230c39982012cf2133c049848d0cad1b066298c571656304c327c49505fe0c542509012889f31441978c368117113c2b785692bda02940458bd3046a2f622b7cc37187230f43608b20811757b403d808b09ff0e1c97886bf0b79022e03d81e3089e1f4c09f80a518aa2cb462c84952cf223544358ae30b7a02e404586bf046e26641c18c14898b148c5e643eb884212942cc85852b41083e2529250840f15bc2b48b8a83eb0f84a4f8a130831053e0fa814e8277245409d41fd97b607f49248137040e083c5f7867b17da0d9c1f58be502f20f745ee43eb8b1e15b418b8367014a2f8c5e185230e9a235c83488e50e560fac1c482790efe43f415881b30f890fae18b8bdd070a4f9c3ac852d0f8d083e1b3838d1329081e27f8bef0b1e04dc33d8bed040e2e043278be2840f163c33d8bed17d20c5c1b3813f162e0fac49c8bc314024414056817917c6039c07a8bdd13120e2413c872b290a0ac4a438051041e081c14e8173141a13144174583892a12847c344ff826e19ec12b8be917da2f942b6834f11ae41a42dc88e917850fae58b849517d107f692481fd0b3e2fac09d8163122a2fb41f595f117850fae1b1952b17de163c1978be283fb04dc92681fd17d60fac50091050a4e163427f80e70b4a235c45f8bed0a8e2f8a27fc56d0dd50fae5f68b1717d21eec5e141fd97d62c5c5f48527092a16a446b884503fa2e049b693d7178507f62cf928103fa163c4e88bee83fb2f8c2b48beb0a4e2fa458b84950b520c5409f88db103e235c43088d5118e1f4c1b38bc313a22fbc9b98bdd071209e427f831f03fa0a84988810500421cbc0d291f5226e35d20fec31f027e0d9c1c482790ede1f4c4cc8be90b0607f42cc94e3143a496421c95ff07d507f65e187d30cee1a640fe86fb029e510435f873889ff1f4c09f8bef26e62f744cc8b17092a16a446a90670b064bc49f392ed0d7e1d641508021084216644b78565048a13fcaf142858e4e0a12315c62b03a91eee29387408b5716ac09581251e511eb60eb8d812b9d1e862968a4c8f1b39b474881211cb91e2e25b84e885670c5415944e9821a1d8c2744789821a1d8c41288d48f0f12847f446c38ec62d6228dc51b0d851e163ae8ba88ecb163c197473987d236ea365c2ff2a2d13461c3851d0ada4bc436582a70eca1cac39c92fb01ce1342386c6870e191de63ae876916a91dbe2b095588ecf1d8c664450f892a143c9b6473d99be1d8c6594715a09a40543d290448e0728b401946eb8ad2320a36dd5f1026d1b0e3ae93e68d1b00f48bb468381ce441233dc5831c9519a64c384c28caf0f0c8f84641866e48c2300c073022d0f1630183c48bfb03648a64019a8d6006478e81271ca517a6316803288c30d4c230839c8bbb12dc28b84e48b830cdc5cf45bb86c217f22d1c87d0ff1166e45693431095162e18090891b8d140e1aa850288870de42c39321088515ae13887888a8f12dc4ed4535870231ec976451186160ac220fc493083d140e98e8d030ee9132e32b84c78d461c6224dc5590e291246173929288db12ccac444658e8605ba127c577049d1186843829688b3145ca54443b8be220a2213c44d2682180c1b6857f0fa60e2c12e81eb1b92008c4c985d70342252220fd2e50a664b6a17ec74301ea04fc3e982fd0986109c2b2441d894e14a4a4f436f88ca140a17ec13f0fa6053c3a180f507c6195426184150aca01fc17e430d9fbe3b3c2198fec858b3f247e684331d8d0ade8048edd0866404a127c37f158d083609f837508b5082e253843a80cf0dbc03341ef85ee116496a4137841a082c09b801300f6167c92694af0e0614c408c82a103de3e22106c59f02ce082c1b380fb0b3e01ec162813700260834617838d0b1a23a44ca8b1f179624e4615420d8b1a07bc6038c2f185a30943b182ff20fe23249d1420b81f6167c105820d0a8e059a106d24900f6082c150851d026e03ec009811903de2fd41068f89180e0bdc7c087bd19dd082e09b807b0232004c61381ef01fa065479441ef821a301a09bc20b049e4934009807b03de52bc6138c17113e30b42c681368417093c184924d01f6) (ReplayFast.packedGroup 6 0xf04590834f11aa21ec1bb847117861674a40880503da2f1a1bbc34f11aa21eca95838d17d21674a40880503da303a147c08b04ae065c28e838d051e2cac24a85a911aa21ec5f6859d2902201460981ed8eb207b2147d52b18a5022ea95808b051e0ddc3c184950a7a16e461c4783826e161409f87830a7a2dba3c1d33d1246230416184b513622c82147c08b2a56314c5958c57092a59e446b88bf026e161409f82c3096a26c461d408baa561e0c045828f092a16e45ea941f172516e63f8933c851f1e9c59d8b11051e16e23d3d5631605022e62b852701151e0ea958c531722558c62846538f0655822f0c0110ca60c6c1c4877d034a1784ae489a300ca09fc32881168f432e6c632478d8dba5052109c64f04251e2ea63955b138a1f12361c6c316f51e26136948e8f0f019408b478584be4292287c6590a1d13a628a8a2489b7136c61b84e9144a2ff23bfc3372cb9178617582ed066e06942f04193aab61eb429d81930016437a2aac55519a21d8c65541ef821a07ba009c0131855193e3278bc10ec62eaa3b7cc5718761d962c6874d0ad21cdc90c886c8d5b30841818c5689b315cc26c45478ae6151a2aac4db0d590b8e2aa82e28ec315d4a86407b850e01ea020c28700810a1607182848e730ea43d345bf871e16fa388c99101f91c364e980fe831f0dd40c742e38a9a0b8a22fc14108bd008e3eb80228e172c5c4968b808ca30db4008957d22161a6432887a0897712ec60443d998b20f64621470398b630ec62b87e918251bae42d8a048d9b30e44fb8bf68d834904869469598024b345ff44d98e764c1489e84d88cf7499406190ec87472e741d1465794222daa238c49508e116263ae85888c9f1da43c246279222598a2d3c5630edd161e2eb83cd2959160e1be8c128adf161c98c8693106d1426aef89ea89df09e48ba44e9986e145462044d18c3250f45e544bb902230f2003c59f000d122e21083cd07d216642eb848a895f0d84aa7965e891300bc0bf445998aa303c9b98c50889f3a542718ea287330b9c571432f8b3e059c14380df00f50c9657182430b790b9e2cc8421147107260e48fe8857f414c81984e31f150a9e2d5878c84b3175c12c427d83620ac2135c6550cbe00ca11ac1a10caa07720c8c4ef0a11037e1b380de8317172c2e3879882ab3494734407ba49207f4020807b06ce05541ee948104f20e2409b867b062e14741b384db128a0d3c32788d511ae4b9c833818b03222e5ca5f8b90832309e418b948507120d9c09f9105290e05cc3c0418b869e235c83481a7031631542dc8bd883170d3c46b906911aa419ca5f89df17a61344b314155826e49240fe804100f619ec18b859f031606440aa823504d61c441a086f902c508d62b6834f11ae41a426d81190a3a08d45e38c152cc60a9c3958759064908d62b6834f11aa231c46b87cf0b1a0e0c0bc810d187a2f6483f8d871f02078c1b182be8323304c0bc8c5a82ab055428e8945069e193c11a88d7187a22fc83493f10b722e5c5ec9105015a039c9ad872b04ce298a0c5d52b0b3e058c09b807b0cf60e3413e84db027e16140c58191220a03d426182c38faa16742444191826e19ec4a2834f11ae41a446a88c7071a09f418b858d0322043433381a720fe1d6425794570dc9069e61b85b91799064660785b9178d062e26d8119026e314c6098b2b021a160a0aacc0f02f231520a7cf75075a3e0203dc1370a3a0d9c03d8915128a0d3c46a88d720ce22fc834814f03220e2413c830902aa4b9c0c58b9313ce30e462c84d12cc657c45ea418b8b1a534c25d8c3d065e151c1b180e7220a2f620aacc5b0732315a0a7d52b00f7167c28e858d029e01ec2b6834f034e235446b906720d2534c0c5928117b101ee0a781370a3a01ec103834f0cae189c0d388d511ae419c42288bf29a630f40aa950d13c22f6203dc14f0322136c2cf85310a3a15bc2b482c300f6069e628823518b101ee09f813706ce1f4c4cc8a0511aa231c83383090a3a163426d94d318aa2cb424a81a7020a41fc3ac896f0f0201ec93481b11281069e09f87d313321cbc03d87868323064461e81791811064628e858d140a12dc46a9067118e169c62c84e91829053e09b851d06ce16340a787db0ada0d3c46b88bf20d2062c173827906124b9c2278191034e2e2a0c8c279071a0d9c26d813f220a02b40c894870f0257cc38e82670e05113e13c87db179a2f545bf8547027e16140738695249d0b9e2b6834f11aa231c26d859f0a6204dc28e811905ce113c604810d1f11113e28e858d096e4fc45c984e917090b9e2c6851d0ada0d3c46a88c711ae41a40c582e711b2210445f910501ce113c61c88791811113e2b6851d0a8e4f147c442e7979a2f543c58bc6831716e41b1844e829f04dc1b3814f13a2251461d834f11ae22fc0d38945069e235c45f8845187612dc62b830904f20e3409b836709b62f5c0aa8b95027e1614927876f0d2a039c98f84590e560f0c158818b0f020b9c33794368d2b057436685d924ad053e09b851d0b1a27444a28c571876304c1a784b70f1101ee185827906e606b40d181a505620abc0a78694802710ac00940418e1601ec21580408caf2e5c5c893a90469143e350871889ff1084252859914524f3c1f483eb82ca4f4a045cc5316562f5c2878b9480f749240fe808b07d6)))) (q (q (ReplayFast.packedGroup 6 0x28040bc81ed17e100462cf9263002103a621091da8023004c1978c01011603ec0d380e9065e001c2cf813702ce05240fe80108293163c009832f102e06a446a90670fa6022c07d84210b1e004c2c2832f027e001c5fe8bff092a4afc0f98bf0826f001c04580fb0292004c197859f054205e45f98bf1029614c409b41a980260cbc3a685a9092a327a09bc1790a3a0cbc2218013000e2ff45f98bf1092a04da0d3c013065e2c62074c013065e03460458c02814b0344619401385ea004c07481ab0a7a492400380a506d60e2c4ca8c3881d3001c052808b01f6034492480a50276004c1508d631826492400380a504ca0dac90182a102761dba068c13f0dba03a2052c0130b1e07c4052853d01a2147450089b712722f32068d24900260294003808b01f60d7c19d86770aae15b42c785a511ae41a429e81a6814b07c4924836b000e0294293852301a2560467840d1811603ec28e82a1000e12542c2842109420c945718db707a20b9a052c1f1000e49241c580130b1e0cbc04581a901a202946298c37088615a4078874d04c2081c2a48458814b07c40d480a5043a12542d488d91082235483392490026163c197808b01f6001c0088c3b18260e1419587f9020a1d64a3040118b3210841b5838b0b0a04fc3e980112afa159450e85d30ef61ba41f4848b0abe36ec054823b155a22f41d7421d81161c0c24a85a911aa419c114808b01f610842cc821c8453022c25d421d811603ec2c2813f0fa6159425a85a911ae22fc2b480f11372134a103c8d9108223548338261061e06340ce81052a6e07520f9c261031a11a427a8fe88353492400982a11ac606a4150808b01f6001c6298c37181e052c3b28c508353004c1508d6303e21254052848f1372304a0a5c311002255f49a985d30ba21df40d482290472052a052c0a5249107c60f8924906d6560400341f19652022c07d800703e20a842c2822d084212841e88ae30b7a0f841cc824d1b5622ac70941f18eca2c82009c0130a7a022c61e40138116004c0f8813b18b507c6045801301f62bf4669401383e2022c07d8585000e49240f9848d092a33f421087d307a20e64150808b002633ca0f9c08b014a316c1b580072b02001c04580fb0292148460a8c5917b216a446b887303e630f20fec3110ca1052e13f814a814b02940034013a6ba1cac00941f181162cb20f6c38f06ea04fc0f58973220a02b412e82210eaa01440258a670b0d052e176838f2362096209bc261061e06740ea8fe9081a075a075c1eb071e25cc10e825f03d60e3c4b9878503521c1c118822281d31664a4180c5145212942c28421148a28741f48565087212f41f5407b8b8a215c908401381e203a2003c01303fa001c5f6853d17c5004e926813f01d60e1c0a581370b0a01ec00982a0835715b42c783b4802706ac03e8012835715b400995ed03d901ee0758387029615b428d80130db604dc03d858f02f20d3c470882321f606ac1b581f1040e2f141b184a50cc20c62103c0130dd60f7460441f18d9a14f45ff41ab97e61bac60c414b802603ac09b8585070e04fc0a582a10356492448a894503db129497886bf008106ae03e95ec8297004c075813724920dac48a817907ba304a075c08b00f6300c0038c5b0a7a30f2020c4210b32291464584fe800f04dc0038013808230dc0098c5300f61322009c041186e15a4009808b18aa2fa41c380eb1722052c4db84c4829730dc2b4808b18aa2804849851b0e5631443a384da81d7004c0208c370ad2022c62a8be9070e163c537832f17a6110c5fe89b706b60ec488986bf183a03ac2de8c4081d7022c62a851b1ac631442f08c0e8027004c020c13701d612540a58041140206ac2c781f103fa2f8c5e185690a461d34385964901e2235c46c8bdf10e6210440e820717d607b429e8bec83db2f0c1ad84430bc24d740f68bdc840f03c41ad873703e60c1414a8bdd026a1ec41388389061e39da0f8c95f12ce0e1c3648569126630cc5e6886f141e45f20d5c14b1402010409b842b01d612540458bef187a300c5ec85690a4614f41ad83bb01e216a462d8b9711ae23842218873104607c461181ab18b217849ae8c1503db1cac40d41ab892a148c2d488d9103a236c40f88d7117e21cc078835b0e6e26c446781f3060a1b1c14b84b90eda1ec20a5c32f01d6052c0d5894512be07f45f686eb17c506ae07581370296163424a81ab03da07f45f18bc31ac61d942b4870b2c922f745f584430bc22f7a0f6c49512ce24d446193e883571254849872b035607f45f184e913121a0c5c041ab92be29bc103414b8b1a12540458c3d18061454375865318b62e5c4dc83b281d7022cb2a8b27162e2cb497e893511860ef2074c569140a12dc28a8a6081ab037407f40bd885a000a045c08b2491029613088b481170474045409583d609741b48cc11b922922045c25500f654ac045809504ae065c28e8b1918022ff43a088e91789025604581fd00f604dca958c0116322ffc5fe8527092a1d042d48bc511ae236c50088bf103e163436380a5012a4414073854717ed025629384950b52235c42289af0ada2e0c0d589772cea052c9ef86810cf21cb407580e9012a204a052c079017a0352045c08b11d2022c052819703da0f044fb8c3883db02943b7819681170e340458257032e163428e828f0ada) (ReplayFast.packedGroup 6 0x414c3cf904485f31e8c82542c99eba3d7c3ce8f5485330b247dc41738d124c1a0b8c54b0aa5027e268809f163d05a63ed86ef02d2042429787db0dde05a456b810882d305a417c869f0d2605cc14c81710c960c4c26442f982d21a7c349829905f205cc9c584c98a5e1f2a17cc1690d261a9c35293ad26a6058214cc16704da4d4a0b4c169218215fc14c416985f2198c387931906da12ac0b442f985f20a643ed86ef05f20424382935302cd0be617c935d089a058217cc73f0e8a1562173d3192cf6492c0b442cd8a5635ea165c38109d10996264810881f71d7c1c287d105f209cc833887b01f622043fb82cb067609940f0933e852b26142b58d0081b70d9c06d4203aac2427c4a641098212059a100c08f06a104260c2816d0a4e04243b587eb156e1cac2b3828905ce081c0ccd0b1055504261118289040e149c12f8915021205ee04e828e821314c41ad82f70a4e24541b687d305ce04fc98c935d0cee1a4c0849641253a05ec19d925703c64c741a8885f074a0e9c6d68daf257905ee173935d0e5604fc1ad82f704e60db43e9838b06a207840bd886310ea0a54078830282f70b9c98c867706b60802084c2e726ba1cac98c8677027e0d6c17b82730a4e0db43e9884b01ce4f2414a887110ee21ec432931d06760e2ca95958106a2051c13881e10fa20e143af820311020b34165817b0cca04240cc8d3a8a6305140b1452782962c9a291c75d0ecd11ce2e584728a4325743718116829315f421081488a3b0dac405445d83f2117432b451b806a10cc06792528a2b296c00fc01f1e3a04a479b44ff8c321e8404c8bac89eb1af407e8a1b13fa3d72231c4f508c604a40978f2888c7118c7a944f5a02a3d240918f80832b286c30c819489df1fb48608023120113b61d0908706b913a61aa85cd0739136e35585de8937132c24d44c98dde052a262c6770de21ebc6ba44bb8616246225ccf8b1d36047c7aa44ad8d5e0f3c8c3449fa00e403c2198eda893b14645124499897e03fa24bc57f14550c8619883210fea08da16fcffd05be3fe224ac52f095a2be2245c7330ae64c8a243c2850ac90d1e18584ee84cb0cec132834e82db020c12f40c384c209b4061814b068d030e253848704c2125458b816d02be2e0404c80f926821f4c245826704da0eb424b8beb1a823b74774830505fe124c5ed8bdd17c2266434c94410185125e9868bdb17c603f40788eb082db098424a934101f2099c136816d0186057ca9d4495892a09845f640c38842128c2ca80c2890f099c1308bc2818725e40618486892b099c130849517850f1e251857d078e4f7224ac15f0b2a122c343826704da098424a857d2812128c21084971c624f7471992510aca54ec1f790ec892f50243ed8497219a45b41f7893a892f024c9ed8b80892b1a1c3ed86b9016a3bd450f8b41283e2e82247c57d24a1122e136826117d111e623c8f251ef604ac735447988f23d1408f8e8c88f304940908e5a82ab11e40aa8131025e394223cce631ef204b478f447198a2315c3428c2c834f07f40d344699f7e3db42718fc688bb284404c8bb6827b04f45e58687185d03060608c2a88b309846e4440d821a303a1f5c34900a20aba1f4d2b50fb9015602a802a877b164497243bb8bfe181438c43b58d0a20521d9d03d1de210cc8134007800e25c21d8c00714310e66003916e86ef001cad4434f800e48921a3c00716850cee0038be6865f001c24c432b800e127a192c00709390c660038cbc8607001c61a42f5800e32d2173c007171d0a3e0038c288513001c6064271800e312a12fc0071649088e0038bd08323001c24b4185800e31320a3c007189d03ae1b08146818b064436a855080e701cc0328414802b0054ad8825b0446097c1ba8270802b096c4b48085002a04fc1ba80c5030a364407540c5802a56f41c7837503d604fc4b9825b2b62067406283130cba175a062c38f002a0dd40f5813f12d256c40ce82bb018a0a24035811704fe11fc1a88e13223236aa144c19d071e0d1c12d8015116a03140cb95b10d7e0a2414782e706a60c042738c3118b641e462a42e7984656c435f86ad183a307c60b959b21322372147cbf318060e045fe8c0103f62fd2144cb1d16322ca41818b2c818b00544b480c51521005600a827186d20582111c6dd2b6100564b4808504b607ac00a81850446011c05841858d463724075401584b656c44b4819d03d6021400a95a71fe6563c22e8185110a17ec0ec425f83d6570484a425986820baa12ac5fb110908ee3eb87d9006508e62c088c4845308a4116422f8afe1d3a116c393255508a62e7934884430cd493e421d88f213b2103c00717f507f60fe8bf70e6630020fec735152d07ce2ed8bc683e315cc31341ed9cf63f340678ec68357033478141a986ea24840538220834f215462b4179800e576a0a5c007051105262ca856482770e0497641378a2e4f8489e85468107001c04140fb85f208ba068c7790d85022e38f84c2802701fc0ec4011938e2434487906710e64c543fc4007a49a001c04580fb002222c4009832f01a2300c5fb8bc50b1e0e042b486c481a3001c04580fb002222c4009832f17e6300c5fb8bc5027609942c785230e9a300446b836320d20cec34a8677223d00462cf9263000e0cbc0098011034e03442c7808b01f62ff45f98939178a)) (q (ReplayFast.packedGroup 6 0x3063e9804100b230f41058b8b14de2f34020830700b20c0c2518421187a082c5c5858127fe30cc2de8ae307a21afc55580b9105a2f8a052c04100b230f41058b8b186e4ffc6198381060e0e844459067111e20743af87f70d7e13142de80a19642010461b8059187a4ffc619820b17160c1c1d08891103e0c0c612860909261bfc03dc4a707c214a41ef40599642010461b83070742223c40e8891103e223483488450606165c02c8c250926525c6918b8b18760de498c935d133a19dc3958c090df6261435f825710022c0417180c080b3016405c83030afa0e5c08e940917c6559c0b0813f058614a41bf83030b2e0c1c1d0888b10f630cc92092931002302435f832080b30c0c2be8041072e2c84251811d281225e41fd83ef144e110486640418606010461e8a95240204fc2c08059184a2af4120956709ee1b04161405986060c1c0208c3d152a2f8c36c830309562c8433291fd0e1e09a433b82bd179901061cb8161014a0e040508c2527de222c8338115179a0c0c57e8c3b06b204fc43593ff186612c42be89c917c607840f180931a1a0104345867f0d7e08cc11b87f7058e187402c875b00f502960508c2527fe02920f0c303027e164c258857d08424f4c02086d50aa50456056856281432c841c0830715ba2e2c21593ef111a41a408a8c3b059615dc53f8897179a29dc33b8bf70e56528ca1580a1225104569f7888f103a22344308b2107020c1c56e8b8b027e10ac18187d325ea0de45e6931926ba027433b869f0e56140caa58be303c2098c7678fdb02a2546cb2085bf181204544f1951689c314a4569441f8136107c5f1449593863092105cb21186e0e042708bcd1e2e222c83383030b2a044c612855116ce14cc24a820b187204ec61944e1828a0e042af93d709c1158e4d583028abf30ec1ac83810606157c5904551986e30ec1ac838106060e7c0fd85508abf519c1cf855193ea30922a3d11707b5145e38e85e889c32e2c590946718490946128880685c3138475a423d847a0b8208dc51702351176508845c812b0e2c04a44e9862a13a21ccc03107310b8e2b182e284ab1c0412a45018a0226821f5c33d07d5125e24b816c8a834c340b642fd8abe0bf229ec3530b15082e294820a88ab0c3c39c429386be0a4a1f6c23b0d2d095e00180f9032d02ee05d823904ae0582170c1b721a2105214ecfcd1fa61bdc7e840fb8a7a14cc2a087e101f62472122c1eb06d20e2c1a8413d8b2614ac9f683e1118a129c2a890a28237046c2a387330ae60c7c46089230fc1030625394dc80eb04f4060404f80ea097c2ca860d009e45841f783ed0b6d055626085d68247055409141ab9f9a06ac73d407587de06bc1f981ad048a01d48dd894080eb01d41f781af07e606b473d8fcf024e3dba03ac24507da0fbc1f981ad00ea072409781311ca646ec2c7407580ea09161f681af07e606b472181ed009e4e940d683f307de06bc4a0858f05c245ac122829c80eb013c306807507a905562c3815480eb01d40278085004e01449d283ef035e0fcc22a85690b0e0554070847c8ad3021430691290d22060c95045518a9a537423f91010cce29e469f415982b202d222ec45d18d108762d8821c89df105423f871688f31b9c2a88e4d1d4d00de1fc8036865b0cb4204c301060e2d3a01bd35d0f7e4c642bf8d730b5a16d43e98529081e199432a80370d6e4a942ec866d0812159201bc15f00064c6433b935d06f215fc34d8993106e18a438f8721006e0e6c12d81eb131613bc1c7831d140604642b481ed02a211e4072819f12c915a6068901e806f15fc98c869b106e057c1bc80370ada59dc6ed8569133a072c24288ff29d915b62bf93190d3620dc304935d02be054449784850dda040c4c78a03056e2c7a01bc57f26321a6c314883706f2057c2b6859d006e073c0dc821b2cee24bc31a917305da280c37380cd019e3a9a01bc57f26ba4c644c991270d3618a441b81f90c120de40af85a302a208442778037090a1bb4081831d140604640d58aea806f000c23d88ff22ce20040368395057600dc7f291191e66047c7b5403780f200dc7d88621242221648758f99276e3f7201bd1190c3e138c7b38f1b07b63d8401b88a68b3b07142d2456d83f2182498c83790b3a15b42d2c21f0b4759dc2cfc92f1c8516760e781b9043659dc31a917305da280c73a8e871d1e20ac731456d8b3a06f473e8e811cde39ec9d984930ad916760ea831d057639cc88c8e7e824705546b78123024e39522c7ca6d026258ba23cc1d5043e11e20ccc5790331022e23e821d0115163633d85d724c9161e0908129024a39622b6cbfd060a0c04667456b886a40122b4c31d0acf0464153455f8afe05b2298d3190a6100060c883b1116e00048a343bb87760f522abc0d11645154e35081650476322a2a8c0cd019639122a5c3810a3d152624f8ed108623b5228fc5910eba147c96344cf863a075a21fc371087d053628b857b06ca1ccc96684b71246249c4608821099e05341e18d4c8a7b0e142d14011860a147c3ae859100210c4e1c283128a63430c07e452789561212274c2670306592a190c3211a010af61aa81e3013a0af43ba43b986160ee2268c4b10d5228ca264c98b0dbe25a2189c2ff0ebe1b2c963890f0a66549a17cc31320a20be482d431386261e743d4904c8627) (q (ReplayFast.packedGroup 6 0x61c03e87890442119c4be855880fb19dc2f29569052501a61a7816704da0ddc08c8f6e800f00640b3834f02c609b41b489950682250c003833f2b02198c18d95b70996126c38c8717014a174c35f85132ab6087c9998069004e130452f82a106ee046407280e700f901a61a7816704da0064331871906360da4ac0849b0ba6556c10f8e4302c626541a08083002e01a4851871102b901f6099883d20ce051c98d82888033059c1a7952b0106081c144834f0dde04240b3827101f6051a003c00706d6057c1ee834e800f057c00383b50106065c103811906ee053c17b80188097077c0d581ed14e2087c91491668033081c17a8318800f0064296815f02da012c0af83b5000e1af405481c900f902a60af814a80fb3c240668fea8097012c0af814b078a01b6332878c8097057c041814b00ee583449783e100960d3c254866507761052025c5850096441421084a10b7a565493b89a30cca0d3a00cc01902be052c45a404b861e012c0569105125e08d404a404b8b0a0dac09f830f00962a340ae8439015201b49a58a70809701f40258051093203a203ec30f03aa0674497401982be052c00c81c9018900660af807d00ee045400c919103ea057c0e44019829600620e4c4a9069d04560af83e10b32020c03b836b02a228245568a69097e12f487c892f0e1a104c1f3811508ea4d1c3c8401980ee0062062c077046e07240a8812d1dfa033479d407d95c60f14a9584a50b320f842de807d0dba241c06243c582be0d3a1dac15f069e0dac3ed83dd069e1bbc08443659316067c01340c181820f6a046c08d010a433a18bc4b70a32135a112c1430282009a0ccc199044a2c9c1da8b1e844b19d40b4c22506ca05a458d875f05fe4aec02c416982d22ca2112c225164e09b40b481450bc613d2112cb1f04071a1440a819981de01620b4c199028a286c12f8169164e2c7c112844d0e56080c5918059093a2c62101c13d04bd06660b48b27163e150402c80ef044905a60cc826d02d2178c58d416984da05a40cc825f0a5e198449f867704060c4408783c50f99080e5a98b4904062d5a0ccc199003d08961da8b2a8333066412f822504da0c5c2978a35013508960cc854101be2c5c18b8367028a2c7c59384b109d2099c0c1874908760892258c8fd162906662598b190962066458f44b39a3a097a258c73b165502966c280a4895f01842a3449fa3a21ae224ac529145d11b61a9883f108221cc44785b288cb10d461544419d8e3f340658f0285eb0f0417a441f80724ebc47643df8bda214c87590ef11da44ac249864287a33ae477581291db50eae2da901486070c0c40543878e6a1ee21c1c75d0e790dfe23f8414864f15cc1934359860e0d6444a420184021592080c5d30b8e18fc080435f893e15ac2a4435b86161af2128c25110090d661ab835516fd0cd607780f11705099612f8271051205b4103814704ca03ee3af873506be03ea189c5250625052e136814a86431c74ae24303866a47ba171c60500850b2e0d18012858f22d40b142bd81c2538215cd101118905561e6814902aa24ea155c465092d0a2e24886cf00350906392878e846f390c12f423391720cba0f0c1e107b5082e37b83b083df23ac32141e382e231d20f0d14506490456330814a81db44ac075c649032103068a2832e817712cc27040b9877e593c38d4023a24e20e401140a58f9a1f2c28b8716813734b429787e5127e19ac28b880280b301ec61d8303008230640af8b8b00b22f34133801f1872558c5fb831507724a8c604407b8606010460c815f171601645e68b2101f24d0497a93d7084e30f433b8c37083e309202cc07b187601640f18b2100823064181815f171615ec04c84af0cee1a1c61b826d08d901ee02c81e31642010460c830301f24d0461e867702be2e2c1b080990b764c742578c2510be14cc48a906725fa30da02cc01f008230641818be301860e2c02c8c3b0afe0db407c844d268255ec61e872b0c06037c0af8c091b921d4c5fb8b8b070a09cc1558539004501660208c1917c6007c59083030fb6057c06f8b8b034e51ca00fc04118320c0c18d8059187a165c07c815f1496222405d8c3b17163024619857b057201ec5f180c301be2fdc07e801f03dd01ee0208c190606016461e815f171603e461d8b2111d22f34a11884910ca02642cb8889181214dc35f838303c64c9449e88f7017230941208c3680b30c0c0208c1900b230ec1b693410a82560433b8bf717c601ec5e6835b00823064590830302be2e2c04c80ed263a51bc075407b80823064181815f00f62e2a02cc059186e010460c83031642057c5c5955f092901ee2a08bf70606010460c844d0e56099c9eb9353184a06646044059860612ac0208c19164205a461d830302be2e2c02c8c2529f2210c833809b04da198c18d952f0e2e19dc35f94e70e561f343e289550a561d645f18c33070e1ff202cc16918760c0c0208c1902be2e2c1b2857b04da198c18d8b2109620eac268871718662f3435f942310862134833892926360a2c6044041872e05840208c3904720c0a020c303008230dc02c8c3d07024ffc619807b187607ec61280a18a52502203dc3030082016461e820b171616045908c3727fe30cc18383a11122207c3e980a51812030461286090142124c3448bcd09922f8c364807b0df9) (ReplayFast.packedGroup 6 0x12b4003423b935a001a11ccaf9000d08de3708006846b109c00342338e26001a117c7e5000d08b64ce800684530e6c00342239276001a110c979000d081e5518006840b1b5c00341f5952a001a0f6cd2b000d07ae4bd800683ab27ec00341c9889a001a0dfd677000d06f6a04800683674d0400341aba5ea001a081c103000d068668a8006833f46cc0034193a2c2001a07cc0f9000d063e86780068317164c00341878b2a001a0c2c597000d05d6255800682db128c00341678b6e001a098c5b1000d04b62c08006824715fc00340e98afa001a06ac007003619ac24840d38b5a001a068c4c10dc9028667f8769198902460508006809f03542b2404b945e001a00ac007002a0dd40f5813f033a013c54a804b01220344a9987d70e4a0d44125824901a64f0c29340d3800e00540cf819d009e012c0488a9506ea0344a9980d321b612f453440d3800e0dd40f59677014e49c4ad585050496092429340d18cc617943b880e88123001c025804f25ea00540cf819d1316029404880d102460b34069412383420dd441840d3800e0dd4b3b80a70d7a1b8a068c0070b26436c0b64091800e012c02792f5002a067c4c583750a5604b435e86e3014e2a12025c007009e2a5400a81a104b6067405283750122034c47d81b3035e06c402585b52399012e08c800324c2280c06884a90095034e0038015009e02440ce8119033e096c0528375014e034c0988123031e0c741258d2c8263067408c81a10362548c11884c10506478407240d3800e4bd412d81eb025a56ac069824b037e1ac2096c1a10462548c0d980e99b2205d2069c4c105061ca4ad5824b0d7a0ccc33187c11aad02460038a95033a25543c9404f800e00540d0819d0b0204fc098804f0122034c3cc818b0bb216541f640d3800e0dd42c0813f0faa165c243845a8123001c00a819d009e046409881a1012208bc0cf80a506ea034c05680a701d2364411491e124e5048e8f0812281d319b408e818b0d65034e00385610ab600540d08091045e096c1ba81eb13e242543aa81b3036219b43598109088e03a420d404f800e04c400a81a1012208bc0cf825b13160dd40f5852b0ee2059c0c38185009e42543aa869d2429013e003898b002a067c09880910a5606840b38187030a1dc41ba80ad009e034c003852b0cda04b42fa926b0cb6105a0c3c1a1033e096c1ba8051047627c40c08a7b0c0a0a341a485c30a0a105a0c2c0070b260dd42c0813f0aca287424c80a72ced059e1ba81bf036227c4a91926b028f001c1f08cb68263001c00a81a1012208bc0cf825b033a262c1ba8581027e04c42c9852b02ce051c0dd81bf03621f24a9181a90c0612fc11d8a6482cf001c2c98581027e441453d90db093208142b24147800e0244098852b0b2600540cf825b131607ac2c0813f009e295401384bf0a16141c235834508dd013e00380910a5600541ba866721661064027816713e104c600380910a5e001c0988015033a024411681a10cce4982098c01501220dd40dd81af037a27c4056810902f2059c20d4091802a067c12d819d131602941ba81eb027e280c18e811d030e04c42ad855d06a2092404884bf028d04c600380a504b6047400a819d030a1e4c2948007002a07ac1ba8187027e04740ce80a504b60614a9987d706a209241258131094e1212098c007023a00540ce87930b26029418e85810a0a16dc1fb8130830b001c18e8a03030a04642c9815d231106160c28006830f047400a819d014a0c7450181a1033e0dd40f5833f06920a1416d818714ce29541b24187800e096c1ba9677014e0a0c3c88185828e164c294850a828f051c0014131a99e2734098968482f7305c3428c1c825b001c2c0813f06dd005600380151351049e4cd812729d239b2093c12d024e3ca20bcc4a7000d05b624c850a802b001c2da8014829727f480e401582da005405281090296001c18e85290acd052e0038015014a042418e8a0304b605b40a58529000605e48f081ec82f31af408c89fd085e3df20b6c00702be0054052837503d6262c12d852f0a52102c2078a03063a000c08c81d700a205b407f8a670726051a0b6c007063a280c1ba9677043e1c647b7829d0819059e93589092a45034e6c880d28297005408a814b02c705740afc9a9000d057629480068297001c052831d14060dd41cd800304b6051e3c98fd9023213ec7b740d181a210bc7bf41338b6a001a00ac0070b0203ec48d8014822b08e4003410f883a001a084c52f000d03ee462800681d3001c2c0813f088a16ba00ac13f03d60e3c1ba8973002a56c446985d6818b433400340a582be001e003825e810759cc2b9805880fb1bd47ff40698466227200fc659098d001e0038083069e059c136801f00d20b1c331831b0e2e1c6436e86d50325007e0b18167069e129414780690636007c00382230d1e15dc0bd83630106081c3e7848d04da0dac45a851d132a0a2419d837b04e61512034c167069e54ac1368163116a099200fc18502ce0ed40b1400782ce0d3c003810f0106058c1da826d02f10066254952e800f0d3c0b3826d0032198c0b180072b3a19dc52f82a1069e1bbc0848083040e4d7c00f4007869e00640b3816304da0da44ca83410df20d14ac0866306361bbc08487db273a020c0038289040e0a3c17b82730aee01a42cc878b02ee))))) (q (q (q (ReplayFast.packedGroup 6 0xf5402ac04d024d01263778f7500563e343798f8f078610c458f81d1091a39b420980cd08fe3c02015c48d030e00ac0b3854d0246095435c83630436085c0dc83f107fa3af47b18f6d1f060154736402b8bf612340c3802d07f2103c0dc8f8320ba39b472f86b70436085c75e802b1ec500b62028e6d07de3e1402b83ff1f0e100c7c5802d085601240678ebd24d6082c7c64049805a0fbc202840307fe10ac7368f8500ae3e2c30a80c0805b1014736824b1e5200b4069813107de3e1402b84031f1618541ff8f8702ba36246c589091ec617bc30991a51e023e3c23d8565009209142798343001e0f4c37786f703f2130c6be8f8c809339b40678ebd29da012412183d52ace5a5a125c3ff1f0e0fbc7c284031f1601341258245019e033475e91991e01092e02680d307fe3e1c6c48d8b0496033c75e81511481092e21583ef1f0a015c2018f8b0c2a0ffc060c0c11f0d091648483d51ec6181427986f71f1908ce0228d891b16054418b85f0843b27043b042118cd60f9a0cfc71d033d082618382fa83e3000c48a819683970e84838897e807300e41e5419b96c22d6c5ae8b5f0e661d740f8418182ea0cca058c6050c5d02ae031816081170ea4683408587de0312037c0e101c60baa031c085014a018c05a95a72ad602c48cc9521046608d412e804914463da403789491abe0b5c0458d291b16047c6aa408b88b20dba037c25506fd018e052818100de022c031868d22ce1ba4055408b80de11fc0c08457014a10540e58267048654ea037c181084203a4052818704464f3c144845900de45dc00782090bf6066c23e808b02e10826074818108ae088c052818708424f3c144845900de1a348bb800f0d22106c0458a45014a02e4a778d288117087423e808b039219a2037c38b00de084410d90e30155060621080a5030e0bdc1258049048a4f3c052824b05ee0124122916700d6018c0c082092346349c6c4811f1ad1060613381808413029412582f7009209140a4826b0e4e1c8c1048cef235e072cace426b8292029412582f700920914ab380e90316130a122c45912c60f3412280e3029102ae1c583690156448c34e95ab0799072e0c3828d01d2097c210840307f2099482e84810bf609ac38086251b921f5c89383ed0aca072467787270d6a09140e5428d814a02d4ad395210466372411a8a231abe0a347b4836fabaa09120f1c15d03c506beb1e8607035e589c8659168867b0c541b7424d88f64e4c3d69277049a55ecab381872aae0cf4098815d28c508ce05280b504665482173c2e7046e1ada200c5ef09110f9e301851680fb3fb403e8ff887070e0c658876919c90d6606e8867229a011406243418a32016219cd32d02910c5e433814885e3150407e42ef86820ce2145c35908b90a16278811683eb061c2b241a78aaa0c5c327405b82ba103c20283fb02c2006450181a703ea1bbc8198ef32052016c78a8ff904c606dc49788ff0b8206fa0fac01912ea1bbc0fa82850c8e1e943d5828b0c2e18547df81b71fcd0a2e8cf8643205e40b42f38796850b23b447590bf11c6443c8108fdf238a06dc7de41f59dca00644ba8a030dde185476f85ed0c8623b447590eb11c644c48e284011d8a3aa40ce81b1125e3b049438eb0834f0064196897507f6101420784a903ea069c77441f5895240fa0d3c4a9206212a4811861509521bbc2f680350c8623b447590bf21d6238c1e591c5013a4edc7d181c303623eca0c2c1a7203903de04080f681974e249c9878e803754ac254801b2202062a00dc0cb142e1c14a22818500360bc413481f52a560064a46944b02c20bbc142828a85df4d749b88628851706141459393271245a43ca9444847f114c1ea41f5830a1b6486982f1003208fc0ae839b29725234142952b019607d425491fd04d21aec177816086230c1c503428581d20a12177c2ab0c120f8ca7a864d00c64602142c42105de088a11fd52b030a12a4206422fa78a310a0f6cbbb199633d46368cd7047e3202065c665095250ea04dc9bf019603347244019803254ac142401987ce07b41368311003208bc301809a882f19040df41ed82c2042409681ec881b44040b3440b8f662c2a170c40b05c22b3c77042e189ba0b82205cebb1dda137c77143e78cc2042425481bd07ce1f2c87b8a5d0c660f843cc43e786360a121edcc310a6a30ba1e3cb1d165214d459043c5a11a2dca1d5c17f21e2190a1cdc4732972512a155c2ab05390e4e091818a871f042411c4327860e0c9a1bbc33500b10dbe05280fc86d703f48a68367296505a60b48b7a84130e9c1044365a51e42dc6a5418b831605740b34363830e12021a7c26d22390cee48a8ab7016905a6588816916f10cce136871684a3061412840a18a46028218ccb2d165605a458142db88660b6a17bc0e92bad031e09180c685eb061c0b342db81962c7a166cb291726519c60f42c79fbe10cc767408d809a240a003c08d000d0ae62478006853b43140034293892a001a147c3ab000d078e0f1800685170a2c003428992a2001a05dc0bb000d026e04d8006850b0ae4003415582aa001a141d1ed000d09ce51b8006829b0534003421d843a001a09ec13d000d00de01b800684e3431c0034265a476001a12fd3ed000d095e12b800682e305c4003425ba292001a0a4c149000d092e1e380068493) (ReplayFast.packedGroup 6 0x5d46c2421182da489a107c15d231501260a0804884171c7c9074201821217520f5c30108c1078658e81c787022cb20e2cb1d1652071459640d181a2307a020c4f9008106765bd83c516f904f627f840b163d01aea138d2280230c7c008404b863601ac09e810908c6061c084866721ee1f2c3e6825f00d6029407e8219278e1d2415680df22c6076c9d59567028e05e4025922b0dca529a09ec13d023101ae09e8109037a067400c806a833b0294ac880b480d756440358109014a06740e386b9013e01d41e841c7814a0bc20cec06b0212118a035c187021205e4025806b071e0a0c0f5854f038e180400c8389290204241fe959103c2525487b8d1122e22852035c10900d6045cab38d5f04c2037c333819d2aca52520e3c109038e29ca0f0c261033a0c0a0e3c3bf014a02da0e2cc6f165506e61548496832701cc8b94143828608020bfc1792b3d0516249842b028a02d40bc8ee882b3088c21080e9030e0564316867107d905c61b382b2805b113c0164159a4821c8c210816d030e120c11181bd02124b6408e956680f71e4c021822f00f6302c17f901f075a400a03dc793008608bc0868c15014a04345c2815903921cac03d857502bf03bc10e831f12550566052810d170a304cab18bf102b2048418a901e82b3304cab18bf120ee210c83394d301be2f72021c1190001002e02181271212002c544412f8706242a094c42f0001049e0ba83ba81db04b409f847307d903ae096813f2c0a1124893409b81d6026c4df80cf1c9d03ae04d8ea881a72ca45ea80d198ae244c61640c1825a10fa05fc0e90d5257c410780bf069e058205fc4030379023661683db182d01f61868b1e804f020403f802680d3048c149405f86c21cac10e4057a1a2589c02ac30f05d501263eb84c1029100f607480d1058500e689888e30c46329a01ac5ef075500c676f84311de900ae0af83f707fa0fcc1f08031006a409481d846300563f0c0db8ff4805741142f690151c4a38a4000802b017e1c5442c8339217e17c48878eee806b00c400081291fb60fcc0188001025240241fb901307fa405c23183e1038606dc7cf8fbb0c2e0d04150803b0bda0d0407e8b23050e0f7c0bf403187fa000401883f307ee13ac7f681bb07e60fdc275803907fa3f7c01e8fb9058e3b3c01a8617000208ac800912b2c62226416f807d11c6084414c918c807b06ec1f983f709d63ee40e383f307ee13ac01c8f9d0c2e00ec11589e9200205448f2403987e60fdc2758ff4806341140949017039a3fe2015c617058248848c64001800205e47c3400180023e0c0158049007200640008f83005a12340b880312ca210647c28f89005609cc0218197073613747c9403980023e0c016848d006228f420c8f8b0056012c14182e3025a3fcc01c403180023e0c1f9802d1f16049c0008f83005a00c4025802b0466023401ccebd1f1a1bdc232403180023e0c1f98e6d005a3e24015848d0dde049c02693c704663e4475e87a9019e191c47788b9030e0cac0b3843512063e32015c0011f0600b40de4001805603a42158001078612346c48d8b007239b4018803d07f23e1402a8f8f0c4a061c15c8421029217ec82e803307da1c7c7c98f910c3e17dca0691b707950156015842b0002186ca0688a71eea42fc0e2928f1ec500f60de802a807300ac000840f037900ae000848d00aa103c1fe80390056012c61581232bde10c412a8f8c80731994000cf8b00723dd401e8f0105b63af400086ef0dee3e3437a821b00be3e3a01ec03900aa00f41fd8f8b0786555c0258f8f025a1bd4ab58ebd086603ac887403d807212341e1803d082100e61e180c5007212347c580010dde1bdc37a8f8d1eea3e3c10d81bd030e015c3ab8063048d015e23f83fb1e0203347364045808a18da01cc0570072000202bc3c3018900e67c58f750dea3e3c37b8f8d0dde17b46c48d8b0436017c215805702920cbc1ac88b71e5242fc01c40579f161bdc7c686ef0dea3e3c7ba821b00be10ac02b954d1ec601a49474057891a3e2c37b8f8d0dde1bd47c78f750436017c2258d891b164d7435580e9030e05240529127048e1b942c640019f16015c21580011cda00c4076400180ae06f402b842b1f160fec0008f8480af00f402a8f891eea07347c0812f1e5205442f840559cda015475e8057019a3c048cc803d024d015e01e8e6d00962c7c2188f8d00aa3af40ac821b1ee901560678433163d012601e848d030e059c20385ff00aa064a01ec109091a05740168f830092103c1fd8f8b1f0a015c000843108663e3475e803d1eea086c41380b30852096a02bcf850c2a12340c386ef0dee1bd47c68f751f1e41740e181b71ec63db41db8061095e46a459182bb0ec63e4c31687950f260844a258f690ffe0b9a024c02d1f0639b402483f91f16015c37786f70dea3e347ba8f8f08fe3c040668b1f08663af410d805f893e02d202bc5ed1cda146c75e82331e523dd42f6851b1d7a015c0668f0108fe017c7c78f630c22107c32140578bda0e641928b271f1a22ec38288f11f1e184432140499cda00b42468f85082a00ac7ba80491e0212140668709164d0126015805703723db431181e1019e3af48cc81cf0b5500ae3778f7500563e34024802d07f2103c7c18f851cda10c42f98031163e226c0dc8f6c809301247c184070bfe)) (q (ReplayFast.packedGroup 6 0x4bc050894f0425002e0c38035000e00a4ac98dc90cca0874a0a802b0262078c005963322d24e4c30284c3005a076401384291b961592016c66502ea00ba005c035000e199401494152b2605d434f800b005a00be8689275082900b601a801b005a0e5401495930cca50541d287ad0daa0aaa016c1870052564c34f87d3006a37243329415005604c40f1801b003205d4016802f014a09ac19d81c906da390c1d7802708aa0c5404792d6805f061c3e98dc90cca05849ae8379005e1eb40eb81dd0e860a7c01384c3028500be1bc935d0fa6006418e829b131e0d4492c884a805b001c3328029282a00d4ac9869f00161f4c6e4821d005604c40f18019288211ec0aa813d01020d4487a837306da133a003c187007200c41eb81e303e200a4123842b1b92199410e9415005604c40ba86ef277a00bc0038405005a000415f805309c60482003c66502ea10540038026807300a41238665282a01242ac40318052091c33294152b2600c43178049005200c40368029048e1994a0a81e308fe00ac1f783fb2b261a940f880bf1b921afc10e81310a26006c00c8175005e10841f280c5027a49b421c803903b2077417980472b9e0a8c18a837b144e2c540cd835509ce067201cc05702c100d6014806c8063199401482471b920874a0a802b026200bc81c81870cca40cc0ba90310052091c2158dc9282a00ac09886ef084215640c89127117640dc47885ea805f061c316842107d900a60158031080a0fbc0f1826d2742199400d80190dde08e4239802f1d2a3a6c30a803912120f547388029009a00d472e828705220c8475040398032006c2398158805f00640f1801b047211cc136802b00620fbc9d0802f0b5601340ac83d4805f061c0f78001023e00640f1801b047211cc1368003020e042c0f6802b006210149d0826304d204c433281b503820c2c16a82d1012e00bc25c8e2b0071025e0c381311e5a352401cc04d054a013c2d383d4805f047c377816b005e13342f784f311da23ac875880f007205f404b8f35248e3b1211cc001005600c420283ef03c609b400186650dde0afc016812503de138c80f81b5038211a47d5803911d613320f7c001024a047c0f6802b006210141f7826304da3d34805804d061603f407f92472ace0714b0d931883db00ac018840507de078c13680030cca006c00c879300020afc016812509f609b400c86ef2072407c30a81c1063a3eac143802f006904861d89042806300c409080c4838b078c001801b003205d404d81c4834f0fec1254121806210840c3803102ea09941318705279d00c60c3826304d200ac0ba80312c8251b409083fb14d6009a09ec18706922602090c03104d202d40a881e304da000c33286ef000212e4153810d036a07040908617231a215c47986430bda17bc7d041219e6a047c73c40318cca05d437780310002069c179812502420a9c74d8e491d263a5c122919f0e0a184474f4121805619940ba86ef036e0fec0908ee520623efc81996032041048600081a70242078c1368003021600c43328175027a3b7c7748ef31d6217b48d282450e0a3bda09ec18700fe00ac1fd81e304da000c131801b02ea04f43399180834f000401881e304da000c01585130cca05d437781a7036e07341fd81ef1f76405c809900918ee402a0d3c26d0cca05d420a83d70472212c9ae805901ce1cac0d383a103d908e63328175082a043400d86ef027a3b7c779824f0bda190c131860f0c2e0aac11c80fd036a3aac08f8e40849f098c47688eb21d6238c8c68239036a07047208ebf023e10049378eaa84733914761811f21a2069475682ab01f907be33286ef036e07341fd8ec31db23b447598ed30c4617b401c81ee83db006c00c8c1f1846305c2c8875d0ae217744de935a834f12dc00d80191116223446388bf09a614cc2b884e5185a1d74618403183c609a400d8019034e032c01841a783c609b400182690cca006c00c817500621c148d080590002023408581a703da10dc0e08239039a22941d98efb2086416468b8ea28473006c00c84fb0eba02c404e8b2c834f09b400c826304d2307c5ea8beb049e315a018c1a703c609b40018269003600640ba8059011a00c40f6809d163a07844d38b2a83db006c5ec93ff179100c60188ee8834f09b4134801917aa03460688b288163199400c8efb1de61e943ce8edd06b63be2015c18703c6199400d801902ea097c11c8167032e04b413982830f2602c4134826d04c604f405a82e10056061c0ba8167025a097c05a82390cca006c00c83c32c0a0be40f68519034e3bb2058c18704e605d40b386652b26505414280b1005700ac20d4283830e09cc0ba8167025a078c332801b00320a0ca0a92d902c20f74187877e850b19940ba8411147a240a139c18702ea09cc0c3828502ea08e412f9593272656442064285830e172c0ba825f0cca0a0ca0a86dd0016106c01584108507061c0ba827384da10320f1c17507c2078a135c55700f504f6136826900320e8c145813c84bb17e420f415582ea13ba080c123020101860aa82208073018401c425582da13f20d0c04b034101ee025807a807b050401e40e181c20a12125c1750909007e0ba801e848f05d42874245824614c201bc13f006d090e0969514833f012c0cf414782ba051a119c0e9058508ae0ae8a68843b) (q (ReplayFast.packedGroup 6 0x2df40e3801f800e004c58f81fb164d006e0038013163e2c9c00d801e804b217400a401f80d6007a011c3070a95006e3ed801b00b1007e5b8801b803e48040098525060e2cac304823b26ba0e443958b1b122e1d8c00d401fa4022cac0098609165a149418393ff00370e5c001815d02f20f84087814715c207447e740198c72051a00bc049007a00cc1f18222802706f40ae8b23002e004c1cb81e102122cb459483c7060e009409d8b2b160624dc537882327f22c5200bc1870faa05740b6842100260e5c9d08161023a08cc00b9241003a559c07180dd13aa479c241910503ee1ffc5298084802f05740098397274208cc00b8b23252a04a200bc1190a024a52009cb1d00962ca40488b23014a016458192cb16564f5c0e4805f1629003e1f082230442551425f8049213a083a006c04117fd002e0338014800f001c131806c800f002c0068175025a062c003866503562bf4304837905ba005a006c007001605d4096818b077e0464332800d001e501c06c917302a603fc300807304f20c2cb1e929b0561003e0c3802300160034009801f001e02940ba812d0316000c00388ff02ce006410386bd0036026c0e6805b0309006e00d801903c22c7420489fd0a3e034a011c00b001a004c0ba812d0316001c1df88ff08a2049c03e401f800e05d4096818b077e19941348375024e005e0c981be80270034003800b02ea04b40c583bf02320294332801923c20b7413484bb2b26505409386bd279a01cc8bc81170dc6004a007c00d000e002c0ba812d0316046447f80a50cca006c00c8b2d001e478416e82690976564c51386bd279a1e1c8bc86e3282a004e134801f0ab1003e0c38175001604b40b380a500362cb4006818b000e23fc228800f01361c14a0381cd080a30c41af820700b500360c3800702ea002c096818b11fe00340b3400f830e001c0ba800b025a062c47f8167034e026a006c187027e04b400d801902ea10848f393bd03d20f8c36880ed0c020fbc371816505ed002e0b0817504da564c005815d03160f84142400b84da564c3328181001a001c00c8119077e0c3c2f195912af61d4435e87ad01720cdc17280710c6214840b2800b0162001c08c9591061e199413695930bc61eb4172957b0032003435e81810c6201c419b852102ca02e447f801b02ea11440b4400d800e02ec0b0826d06da55ec08c400b8cca00641d181950591001e006800b000e00a4ac98665043a505403686d5001e004c00b80230bc60582011c6650a76582caad4017802600a4ac9800b001a1994a0a86d5001e0c54185802e802700a4ac9800b001a1994a0a86d5001e01b400e8dc9043a078c00d801901fa1af400992d90ab208c430381f7002e157407180232ab64a2c03740238116058200bc1870052564c33294150016003407e80190daa003c35e80130ab2078c03680072b4e37240158131003605d40729223069214ec2b2831d08f611441354013a4e21b8a007c2ab02de03f426091d6801b061c01480070016003c0938017003a3724332821d282a00ac098851303c605d405282a1001a1f4c0d5935d06f2590439581bf0182039c027847b08ee01b420a845f00ee0dec00982f30272016441f8841096e22fc44784d30ae22f2c9fc8c16802702940ba801300620b1458f4013814a05d4721805b088100360068029000e002cb20801f014a478433294150ab200bc2609222801b078c15080a50052001c005800f024e006c00c817500b20c34046400b800e1994014821d282a564c01581e30036006400580130072011c00680270046032c0168081007d00b60118027008e00e405281c48047061c3328029282a564c10e8007006a004c01c800b03c600ac023800d06161b540138dc90262212c9ae837902de00b41698022804f00a4ac9926b0cca50540ba805308ee10a4013841480a7199401494152b26002c0f1802b043a001c0098039008e003418593cd02ae00d49368dc902ea096c1fd81d91b960b3a006c66502ea1b540298057001a022412d83fb03be58cc2b795ce80af199401395dd0165014e0c38dc9026219940ba8053004e077c48496330886212c17e935c80a7061c00d801908524ccc09e80ed04b1011e0c380390026002c01a800700523724332821d282a00ac09881e30036006423d946d2c1a04f409386d502aa03b401f82eb05da1dfc1a281b1037e159449784c30e3e0ac201fc30b037603fc20b4039801600e41878160807305840058007002602d401c8027007e00ac20280292b26372433294152af6178c1b6824c807f00a40b0830f05de4cca01cc00b000e199401494152b2605d40b0830f2af648dc0ef836d035d004e005959102c2002c01495930cca004c053821f0595004e1ba8029003e002c332821d282a564c0f1801b003206fc01c8013005a145c31682410306144201cc375037e06ac0059591006a068c01c830b037624bc0e2403986ea06fc0059591035600d4014802b003205d401c86bd125e00c4220814a80731994a09803f030606a2018c01902ea016c2cf832c80270dd433282ed061600b40df93cd0026029a016c66501ee03fa005c00b035600b4017c1e3032e00640158513005e0004086822f085a304c02c8209091500be00d81e3032e006427d8000805b078c0d58197000e00a4ac9867700360064052807b04d6) (ReplayFast.packedGroup 6 0xe5403c802b014e3f6c337912c80f34d7498c828703f2090c6708f9f051e40247ed836504360ada007c00b02c200441b9800d26ba08b411480590e561d0c3a5852500f20c1c48b8759001d01e60059319182e00d4602805705fe00dc030802b043606e44254037851e404a008c161001600540088307001a18241bc80590a4a00dc5fa80310742015c0bc888b002e419c001813b180608b418e9012806f002c0088307001a182402c803700f20ca4276407980161cdc1a983070a4a265c1ce8077111a043c45f800304a6008c2b88c30806f002c00a801100b203c439b8307001a18241bc852526ba08ec11693710b920dec18e808b03d6265c14790151fb651140bb8077006e08f40ed4011802a002c1bc813f001a048c60b803517e6015c182801126ba08b498c93710b920c7404789930116017ca22846720250046005805917e61cdc0788305001a305c01a80570ae218242928c23002e000c0088ac0802f05740bc8147021e074c806400d80f2003400a801680f301e43bb8b8680f301e4006816080f3005400587770122000c9ff8017172d019e0ae817e80c33fd40998fec80bb108403387d30fb2080403c82f680b70a4c1504043809a043a013cdc9075a374a012c4591bd500563cd800a801f1b94a22400b801e0e5c0b08027002a002c00680178fa604fc0a4842102da03a49ae93190c06017c3a980bb09b60c8c04883e309860184ab3400d8fa604fc0a4842101d24d7404893190c06017c34c80170985002e013800f001a24c40128c570016020c5ea400d804e315c0138015001e1f5409f814900162f5402191ab04aa14041a3800c80870094013800f11ce020a005c027002a003c108800b0cee016447388ca802b0054013800f004a0e5c6168c1100ba0df45c981fb00b6315c5ea820920be22344398043063a2ffc7ed935d0e564c64079821b0b41010e0078025002a009c6088c2d00ba2e4c82f8891103e222c833837d03f6315c02d8bd500ae010c0b183d88087009c012935d0e960a7433b869b0df61afc3b9822f00850056013800f004a0e5c00a8279185a01745c9808d18ae03440fd8bd511ce0834498408d804e30b402e8b93002a0dc405a813f004a015c00783970fa608b44988c5900b62f5442e8beb02f2023483394bf02c6000a046c025004e0dc41168c59027e1f4c42e8beb0d9209e4007888b11f20e8437e82f30c724ba425d8147015501760138025001e0234089820306f624c45ea823718ad005602e8027001e00941cb8c2d17fe015c1a9809518ae040c49882cd18b20e7c05a8015111622445f59067103e52fc364800300321bf204ac027001e00940fd820311ce00545c9405d804e00940078c2d17aa044c038805b1726315c1bd823b1261016e0128057001e0d5478b868900b622344488861115a20d440f81ff012a10f402980bd0dfe05ac19881e70bda184432288ed04ba42fc87588a100ba1004398853c816b18240138c2d02f2003c06780cd0232009c012805718ae02d40fd90411262181406040cd82ba05e406640cf8002033c013800f004a04941d0888d20d2034c61640cf82f2033a069cd230c12315a067c027004a003c1cb925d080a3a5c02b8c2c819b03340074027804e003a066c39724b9032e09f812d0fb2108c0fa409b830e03aa002c09b000903260c3823e815302a40024007800e05ea061d359000903060c380d4817f001c08040bd82e6001205dc0070b1902d6003847080eb001c03a40b3800e07ca058c00723a102ae0c382fc814f001c48f40a1800e20ea04eca2700090266ad68004812f11e40024095934a0012047c00725490236a3380048117061c314408981920012042c1e5000901f6003932880f3001ca2f407192260012037c187279d01b600391ca80d7001c0d04067830e41f202fc187224d016e04e800480af124c002405381ae0012027c0070d69012e00386b8809301e40024047819a0012020c0cf000900fe0038c52807b001c62a4039800e303a01ac007183900c60038bfc805f001c5e9402d800e2e42015c00704dd00a60038c2a804b003c0128027830e04241cb8179081900960038c50801f001c007802500963142012c02502c1003e0078025814a045460f401b823202f4000400b815a002a007c1610096006c00780f903664f5c11a8677000a2e4c62c8c2d2aa22faa007c00502c2006c1b4804b1726315caaf8c2d04ce003c1c68cef037a56441d782f323d20244117814e801f00140258c571726557c61681d520ce05b40128027001e0f644b495b101561ba404a402780963164048819707b216440c64025800a012c62c8c571726557c61681d520ce2faca5f8091032d003e00783b917fe566402c401b82c200140258b9317aa507c1b0809918ae03e40d9836d028a19dc61681bd0036210c424906710ca4c740ae80c32af60f6200dc3612a3a0162009c13f004900160028b1d0026029400d87f306322c0c0258b2903921cac0918013163e15e400d82931646057c02c401b965a006c00980f9014a2cac0cc8b02803f0f0c0a3401b963a0016002812301f6006c594400580b2001c00d8b2700262c7c00f951f109a24a46918b79108a22341ab800516ae5204aa38b7c803f2c0c014802716560e0400f4029803600a400f837d163652045944029825a006c07d8b78804f)))) (q (q (ReplayFast.packedGroup 6 0x1ac301875300be1094113401b801e00340ae96888033005413c800306ce003c9348017abbe06b44b7401385e6000c1c48d450022001e005830500b2000c05280068023178c001400f801e03f40528002801f000c052800f062a000a007c015002e0ab4001800f043245cc00d80450026004407c80bf001247d43c04013802e0ab410c801b008a000c1b3800f22e6037c0de80190025006e00180df001a056cac882670c55006607c81b30e86136c00481a50e5d004e00a800d0006004c06281df2c0a453410083a70bb2117a00bc003001e07242748219008a45cc00880e92866011400180c5009a0dac8ff83cf10ce014406440138cbe100c0c794390846013a008c00d013e01d40258eb91c8e049476d400f801a003c2fe810e801f0034021800e801b000c052800d0022020405b800f90ce08aa006c01102ba01fc001800d001e0d9c0b8898d062a0ad486e81c30a290046005807f01020894001800d0392004400981fd1eba000c006807f010208940088013014a0dda009c01506ce05c44c6831503120cfc12880088023000c052800d280e004c07e93ab06ce004413d800905620e340e183ae80270cf4001401184f209f4397400f8016000c05280590a4a00340e481fd066a3d42006c015001e004400687b70e3a58140a3401180d20036001800f033e0e24006836700221cbc18481b7075d0046001800f001a0d9c0cf83890f0e0efc032940705b200740a080db07d626ec0e182ee801b00549b8800c801f00540018cef001e00241c480110f0e501c13f830f05d206dc0d880db1a8a1af2008c015000633bc0078009071200842e486bd26e206cc301803305020152007c00f040a0af4107400f802a000c1c4800f0d7a0d9c010830902220ebc001830906ce02a40e193ab24d1003e00a815d00060ed40d983930c060fdc286927b02221c7c9d5875301b6070c2f1400d802a1af42e4836d018d002603d800b002a1624423400798024b2c5c1400380161ddc006805900060024003800f005a00fc0148013027e0dc44d3807104f20e04050802f08b600f2007c00b060e14941d0888b111a2244447887b20d220d440e93e1172a30bc1b8805700c2004407381bf006e024c02980770616073c0e08c130b060a540074011801630bc02b8061060e0e844478841026a04e403b80370616073c609810d001f019c150400780160054004800300b21494006877718422e1c60b8035000e1ccc2b9805729f6248c460800f05e6008c13c80112102134c150854301862f24974806d02ba4122008c00b001e00d40068c210006305c02c8733000e53ec492883500ae00243bb8b8706e2039c09581bf0126014a007c00b006a00346108003182e0164399800729f624944578923103a015c0048777170e0dc42b9852507d24e8c31c801101ce06fc01b8093061610f46028763001d00460058c210e66001ca7d8923118215cc84084d5001f007c15040098016000c02c8525001a1ddc0fe800918422e1c5f98c17006a0c1407884d90782015c1e18017054100260058525060e00242b8800f002230041d080f1122e223423681350eb222fc08295bb09a60a8425a815d24390046a14800a801f2e0c27c8b948007016400687770006003c5c18b9509f22e1a007c00b001a000c0fe842b00b2003c004c009007e13e4018400980160c1c29283a1111a223c4308873117e41a4420881d27c21ed44f78c010c7618f407888cf06ba0d4c14b813904ea09dc947803b009222644518009101a20640be867d0109003e005800d000601642928c2117e615cc1e0830501e213641c382a107860062001c00b00b200343bb802b00062e540078b86800706f40058011220a039c02c800d02ba000c01c801b023204dc1fa80008073004409f802b00720c2c6f281488073002c099815d220a03d4056855b041649041388403061610da015c00b002201640068777060e008c6108b87097602b407381bd02ba000c08d8249069a308a008c00b00b200343bb801116fe2e545c383270059008e188800a802300440de4013801600fc01a89ed00710046006813302ba000c0088001021a008c009802b01320544a76402b868e00aa009c011080a0fec00981510189004e1b880128047002c001810d00b2003400d8c1301660c1c0e540138026008c0dd8fe722323ee2011c01504f20abcaef81b105d900461b8815d027e03a408c8011280e01744c6401186e204cc0ae81190022008c0df83c90009008e00a837102a2026c4c6401180220c8c099815d01d204fc06280730146038406582f700ba01f43694013802a09e4015830b0a11004620183f905ee3584111400fabea4f82006c00b00b2003c0b08011001a048c98c935d0cee1cac037801300f2020c60a802300b5020e00580590a4a002c183935d0e56245c3b18069054101e60058525182e00d4611857100ae301417f875f070a0c4c36592c701ce243c29f859a802700549ae87432632180c09f83730fa6276400980bf069501be0b093190cee003c006812300de305c01a8bdf1846015c1de805a80df002c008816126320164292800f001a0c1c1d0888f108201e40378083043612ec1858edd01ce00dc020813881070c2c7ed406f802a4d743a19319005602c405f80611fb61fbc24681b900de212a03cd35d2632182409f83730fa6) (ReplayFast.packedGroup 3 0x1af40fe8f468027005c008801300060c3c00f40178026000c00b83ad003f002c02c80190a4a003c0068003003739547a181331e8201040238ead00c63bfa00cc003014a0cd200bc00b002a004c02c85250006003c1b3830901b609e400b8003001e293c06d860b06120fac13c8367014a00340d98743042e006400d8999003e025c0998088803f213c04380ae803700340018983004e04cc04b4019802a0e24482802523b1004e001800f014a00341798013003600741b39269003206cc10b9689054e04cc08b80b904c2559c002401d8016005418280590006003c0528b83000e03bc1338261024606cc0e4836d1ad2)) (q (ReplayFast.packedGroup 2 0x3a400280a505ea0574004811901f2095c000810d170a05346094007801a0272002c0030712003c0528013000e004418480db2bfe0054007800d14e604cc0024015842a593a008c00b000e01642928003001e003400e80190036001c1d68002800f000c1c48011061e005400580590032003c0018d45000e) (q (ReplayFast.packedGroup 1 0xa9a001c003000a057408c4003801e003453980018002000c00683ad01310006001800f014a000403180051502003400383ad054d0006005800300b2) (ReplayFast.packedGroup 0 0x2f2003c00680030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33835 : (runProg 6 (evenMask 217) (s33835,get4 s33835 0) p33835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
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
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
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
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 51] [12] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h64 h72 h76 h79 h80 h84 h100 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3258 u128 128),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R Z1119 u24 24),Z4318,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u100 Z1857 100),(R (R Z5245 u15 15) u79 79),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2552 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3589,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u93 Z1293 93),Z4542,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2024 103),(R Z5569 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2745,(R Z6821 u24 24),Z2745,Z2745⟩⟩,⟨⟨(R Z510 u106 106),Z3842,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u12 Z1425 12),Z4732,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2231,Z5954,Z2231,Z2231⟩,⟨Z2867,(R (R Z7067 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z908,Z4139,Z908,Z908⟩,⟨(R u29 Z1557 29),(R (R Z5059 u15 15) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2359 109),Z6276,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3037,(R (R Z7352 u64 64) u128 128),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,(R (R Z7740 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1142,Z4374,Z1142,Z1142⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5266 u15 15) u79 79),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2590 49),Z6648,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z281,Z3639,Z281,Z281⟩,⟨Z1343,Z4608,Z1343,Z1343⟩,⟨(R u103 (R u100 Z2057 100) 103),(R Z5635 u106 106),(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨Z2772,(R (R Z6882 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z568 12),Z3875,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1469 29),(R (R (R (R Z4777 u15 15) u72 72) u79 79) u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2254,Z6016,Z2254,Z2254⟩,⟨(R u113 Z2928 113),Z7180,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z969 84),Z4184,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5106,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2456 u64 64),Z6432,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3056,(R (R Z7530 u64 64) u128 128),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,(R (R Z7811 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1183,Z4454,Z1183,Z1183⟩,⟨Z1949,(R (R Z5299 u15 15) u79 79),Z1949,Z1949⟩,⟨(R Z2650 u20 20),Z6718,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z3710,(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1368,(R Z4664 u106 106),Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z5702,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2789,(R (R Z6958 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z3984 u15 15) u72 72) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),(R Z4817 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2305 45),(R (R Z6098 u64 64) u128 128),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2976,Z7240,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z4212 u15 15) u79 79),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5191,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2497 49),(R Z6480 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3094,(R (R Z7611 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1232 84),Z4504,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1975,Z5430,Z1975,Z1975⟩,⟨(R u100 Z2671 100),(R Z6767 u24 24),(R u100 Z2671 100),(R u100 Z2671 100)⟩⟩,⟨⟨(R u65 Z447 65),Z3764,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,Z4698,Z1403,Z1403⟩,⟨Z2199,Z5811,Z2199,Z2199⟩,⟨Z2828,Z7002,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4034 u72 72),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1508 29),(R Z4858 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2325 109),Z6208,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3008,Z7307,Z3008,Z3008⟩⟩,⟨⟨Z1042,(R (R Z4238 u15 15) u79 79),Z1042,Z1042⟩,⟨(R u103 (R u100 Z1796 100) 103),(R (R Z5226 u15 15) u79 79),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u113 Z2519 113),Z6528,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3181 u64 64),(R Z7652 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3263,(R (R Z7696 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1124,Z4336,Z1124,Z1124⟩,⟨(R u100 Z1861 100),(R (R (R Z5251 u15 15) u79 79) u106 106),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2556 113),Z6584,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3613,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1309,Z4547,Z1309,Z1309⟩,⟨(R u103 Z2028 103),Z5578,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2750,Z6831,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z520 12),Z3855,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1440,(R Z4755 u72 72),Z1440,Z1440⟩,⟨Z2237,Z5980,Z2237,Z2237⟩,⟨Z2873,(R Z7115 u24 24),Z2873,Z2873⟩⟩,⟨⟨(R u84 Z923 84),Z4144,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1580 93),(R (R Z5064 u15 15) u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2381 u106 106),(R (R Z6290 u64 64) u128 128),(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3043,(R (R Z7382 u64 64) u128 128),Z3043,Z3043⟩⟩⟩,⟨⟨⟨Z35,Z3352,(R (R Z7758 u64 64) u128 128),Z35⟩,⟨Z1146,Z4406,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5280 u15 15) u79 79),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2604 113),(R (R Z6652 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z291,Z3649,Z291,Z291⟩,⟨Z1349,Z4616,Z1349,Z1349⟩,⟨(R u103 (R u100 Z2062 100) 103),Z5660,(R u103 (R u100 Z2062 100) 103),(R u103 (R u100 Z2062 100) 103)⟩,⟨Z2776,(R (R Z6900 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z575 12),Z3879,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1473 29),(R (R (R Z4781 u15 15) u72 72) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u100 Z2273 100),(R (R Z6028 u64 64) u128 128),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z2942,(R (R Z7187 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z980,(R (R Z4198 u15 15) u79 79),Z980,Z980⟩,⟨(R u80 Z1644 80),Z5135,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6446 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3066,(R (R Z7565 u64 64) u128 128),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,(R (R Z7826 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1191,Z4466,Z1191,Z1191⟩,⟨Z1957,(R (R Z5303 u15 15) u79 79),Z1957,Z1957⟩,⟨(R (R Z2654 u20 20) u36 36),(R (R Z6730 u64 64) u128 128),(R (R Z2654 u20 20) u36 36),(R (R Z2654 u20 20) u36 36)⟩⟩,⟨⟨Z354,Z3722,Z354,Z354⟩,⟨Z1380,(R Z4670 u106 106),Z1380,Z1380⟩,⟨Z2152,Z5707,Z2152,Z2152⟩,⟨Z2796,(R Z6974 u24 24),Z2796,Z2796⟩⟩,⟨⟨(R Z693 u16 16),(R Z4000 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1495 93),(R Z4826 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z6144,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2987,(R (R Z7247 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z4225 u15 15) u79 79) u106 106),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1733 u36 36),(R (R Z5211 u15 15) u79 79),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2507 113),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3102,(R Z7633 u24 24),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3534,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1240 84),Z4512,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 Z2007 103),Z5480,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u49 Z2682 49),Z6772,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3774,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1408,Z4711,Z1408,Z1408⟩,⟨Z2212,(R Z5840 u106 106),Z2212,Z2212⟩,⟨(R u103 Z2832 103),(R (R Z7015 u64 64) u128 128),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4044 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1528 93),(R Z4874 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),(R (R Z6230 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3018,Z7323,Z3018,Z3018⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4242 u15 15) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1808 103),(R (R Z5231 u15 15) u79 79),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2523 49),Z6536,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3205 u128 128),(R Z7660 u24 24),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,Z7708,(R u65 Z22 65)⟩,⟨Z1131,Z4346,Z1131,Z1131⟩,⟨(R u100 Z1865 100),(R (R Z5255 u15 15) u79 79),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u49 Z2576 49),(R (R Z6599 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,Z3617,Z244,Z244⟩,⟨Z1327,(R Z4595 u106 106),Z1327,Z1327⟩,⟨Z2045,Z5585,Z2045,Z2045⟩,⟨Z2755,(R (R Z6838 u64 64) u128 128),Z2755,Z2755⟩⟩,⟨⟨Z554,Z3860,Z554,Z554⟩,⟨Z1446,(R Z4765 u72 72),Z1446,Z1446⟩,⟨Z2241,Z5992,Z2241,Z2241⟩,⟨(R Z2888 u128 128),(R (R Z7127 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z927,Z4156,Z927,Z927⟩,⟨(R u93 Z1592 93),(R (R Z5069 u15 15) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),Z6392,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3047,(R (R Z7396 u64 64) u128 128),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3390,(R (R Z7775 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1167,Z4418,Z1167,Z1167⟩,⟨Z1936,(R (R Z5284 u15 15) u79 79),Z1936,Z1936⟩,⟨(R u113 Z2614 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3677,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1355,(R Z4651 u106 106),Z1355,Z1355⟩,⟨Z2070,Z5677,Z2070,Z2070⟩,⟨Z2780,(R (R Z6916 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z585 12),Z3883,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1477 29),(R Z4800 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6062,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2956,Z7224,Z2956,Z2956⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4202 u15 15) u79 79),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1659,Z5159,Z1659,Z1659⟩,⟨(R u80 Z2474 80),(R Z6452 u24 24),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3075 u64 64),(R Z7569 u24 24),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R (R Z7841 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1196,Z4478,Z1196,Z1196⟩,⟨Z1966,(R (R Z5307 u15 15) u79 79),Z1966,Z1966⟩,⟨(R u100 Z2662 100),Z6748,(R u100 Z2662 100),(R u100 Z2662 100)⟩⟩,⟨⟨(R Z375 u16 16),Z3741,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1390,Z4678,Z1390,Z1390⟩,⟨Z2158,Z5751,Z2158,Z2158⟩,⟨(R u103 Z2816 103),Z6982,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4016 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1499 93),(R Z4836 u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z6182,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2995 u106 106),Z7275,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u84 Z1034 84),(R (R Z4230 u15 15) u79 79),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u100 Z1751 100),(R (R Z5217 u15 15) u79 79),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2511 113),Z6504,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7637 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3563,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R Z4526 u106 106),Z1254,Z1254⟩,⟨(R u103 Z2011 103),Z5505,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2719 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3799,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1412,Z4716,Z1412,Z1412⟩,⟨Z2219,(R Z5847 u106 106),Z2219,Z2219⟩,⟨Z2841,Z7025,Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4122 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z4887 u72 72) u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),Z6244,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3028,(R Z7336 u24 24),Z3028,Z3028⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4246 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1847 100),(R (R Z5235 u15 15) u79 79),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2527 49),Z6544,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3209,(R Z7669 u24 24),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,(R (R Z7726 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1135,Z4360,Z1135,Z1135⟩,⟨(R u100 Z1869 100),(R (R (R Z5261 u15 15) u79 79) u106 106),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u49 Z2586 49),(R (R Z6626 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z261,Z3632,Z261,Z261⟩,⟨Z1335,Z4602,Z1335,Z1335⟩,⟨(R (R Z2052 u36 36) u39 39),Z5605,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨Z2768,(R (R Z6868 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3866,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u84 Z1454 84),(R (R (R Z4771 u15 15) u72 72) u79 79),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u12 Z2246 12),Z6001,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2892 u128 128),(R (R Z7169 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z959 u20 20),Z4176,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5088,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6412,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3051,(R Z7503 u24 24),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3422,(R (R Z7796 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1175,(R Z4442 u106 106),Z1175,Z1175⟩,⟨Z1945,(R (R (R Z5295 u15 15) u79 79) u106 106),Z1945,Z1945⟩,⟨Z2628,Z6704,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3691,Z300,Z300⟩,⟨Z1359,(R Z4659 u106 106),Z1359,Z1359⟩,⟨(R u45 Z2089 45),Z5697,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2784,Z6927,Z2784,Z2784⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z3978 u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1486 93),(R Z4809 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2300 45),Z6072,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2963,(R Z7229 u24 24),Z2963,Z2963⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z4207 u15 15) u79 79),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5174 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),(R Z6468 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3081,(R (R (R Z7577 u24 24) u64 64) u128 128),Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,(R (R Z7851 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1200,Z4498,Z1200,Z1200⟩,⟨Z1971,(R (R Z5311 u15 15) u79 79),Z1971,Z1971⟩,⟨(R u84 Z2667 84),Z6757,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3760,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,Z4688,Z1396,Z1396⟩,⟨Z2162,(R Z5800 u106 106),Z2162,Z2162⟩,⟨(R u103 Z2821 103),Z6986,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4028 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1504 29),(R Z4848 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),Z6192,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2999,(R (R Z7289 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1038 84),(R (R Z4234 u15 15) u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R Z5221 u15 15) u79 79),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u113 Z2515 113),Z6516,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7641 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3569,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u93 Z1281 93),Z4536,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2016 103),Z5529,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2736,(R (R Z6817 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R Z506 u76 76),Z3826,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1417,Z4722,Z1417,Z1417⟩,⟨Z2224,Z5866,Z2224,Z2224⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7035 u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z900,Z4132,Z900,Z900⟩,⟨(R u93 Z1536 93),(R Z4901 u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2338 45),Z6256,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3032,Z7346,Z3032,Z3032⟩⟩,⟨⟨Z1095,(R (R Z4251 u15 15) u79 79),Z1095,Z1095⟩,⟨(R u100 Z1852 100),(R (R Z5241 u15 15) u79 79),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2532 49),Z6564,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3234 u64 64),(R (R (R Z7677 u24 24) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3259 u128 128),(R (R (R Z7687 u24 24) u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z1120,Z4322,Z1120,Z1120⟩,⟨(R u100 Z1858 100),(R (R Z5246 u15 15) u79 79),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2553 113),Z6572,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3591,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),Z4543,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2025 103),(R Z5570 u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2746,(R Z6822 u24 24),Z2746,Z2746⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3848,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1426,(R (R (R Z4751 u15 15) u72 72) u79 79),Z1426,Z1426⟩,⟨Z2232,Z5958,Z2232,Z2232⟩,⟨Z2869,(R Z7107 u24 24),Z2869,Z2869⟩⟩,⟨⟨(R u84 Z920 84),Z4140,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1564 29),(R (R Z5060 u15 15) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z6284,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3038,(R (R Z7361 u64 64) u128 128),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3339,(R (R Z7747 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1143,Z4378,Z1143,Z1143⟩,⟨(R u109 Z1905 109),(R (R Z5267 u15 15) u79 79),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2591 49),(R (R Z6649 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z282,Z3641,Z282,Z282⟩,⟨Z1344,Z4610,Z1344,Z1344⟩,⟨(R u103 Z2058 103),Z5640,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2773,(R (R Z6883 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u12 Z569 12),Z3876,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1470 29),(R (R (R Z4778 u15 15) u72 72) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2255 12),Z6020,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u113 Z2933 113),Z7181,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z970 84),Z4188,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5108 u106 106),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2457 u16 16),Z6436,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3060,(R (R Z7545 u64 64) u128 128),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,(R (R Z7817 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1184,Z4456,Z1184,Z1184⟩,⟨Z1950,(R (R Z5300 u15 15) u79 79),Z1950,Z1950⟩,⟨(R (R Z2651 u20 20) u36 36),(R Z6719 u24 24),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨(R u103 Z342 103),Z3713,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1369,(R Z4666 u106 106),Z1369,Z1369⟩,⟨(R Z2133 u106 106),Z5704,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2791,Z6960,Z2791,Z2791⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z3990 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),(R Z4821 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),(R (R Z6100 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2979,Z7241,Z2979,Z2979⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4218 u15 15) u79 79),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1712,(R (R Z5208 u15 15) u79 79),Z1712,Z1712⟩,⟨(R u49 Z2502 49),(R Z6484 u24 24),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3099 u128 128),(R (R Z7617 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3530,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1234 84),Z4506,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1976,Z5434,Z1976,Z1976⟩,⟨(R u84 Z2672 84),Z6768,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u65 Z452 65),Z3765,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,Z4700,Z1404,Z1404⟩,⟨Z2209,Z5813,Z2209,Z2209⟩,⟨(R u103 Z2829 103),Z7007,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4036 u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1509 29),(R (R Z4869 u72 72) u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),Z6224,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3009,(R (R Z7319 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4239 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R u100 Z1797 100) 103),(R (R (R Z5228 u15 15) u79 79) u106 106),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u113 Z2520 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3182 u64 64),(R Z7653 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R (R Z7704 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1125,(R Z4342 u106 106),Z1125,Z1125⟩,⟨(R u100 Z1862 100),(R (R Z5252 u15 15) u79 79),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2557 113),Z6588,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3614,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1321,Z4548,Z1321,Z1321⟩,⟨(R u103 Z2029 103),Z5580,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2752,Z6832,Z2752,Z2752⟩⟩,⟨⟨(R u12 Z521 12),Z3857,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u84 Z1441 84),(R Z4757 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2238,(R Z5984 u24 24),Z2238,Z2238⟩,⟨Z2879,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u84 Z924 84),Z4146,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1581 93),(R (R (R Z5066 u15 15) u79 79) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,(R (R Z6292 u64 64) u128 128),Z2382,Z2382⟩,⟨Z3044,(R (R Z7387 u64 64) u128 128),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,(R (R Z7762 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1147,Z4408,Z1147,Z1147⟩,⟨Z1924,(R (R Z5281 u15 15) u79 79),Z1924,Z1924⟩,⟨(R u113 Z2605 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z292,Z3651,Z292,Z292⟩,⟨Z1350,Z4618,Z1350,Z1350⟩,⟨(R u103 Z2064 103),Z5662,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2777,Z6904,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z579 12),Z3880,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1474 29),(R (R (R Z4782 u15 15) u72 72) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2274,Z6030,Z2274,Z2274⟩,⟨Z2946,Z7212,Z2946,Z2946⟩⟩,⟨⟨Z988,(R (R Z4199 u15 15) u79 79),Z988,Z988⟩,⟨(R u80 Z1646 80),Z5137,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6448 u64 64) u128 128),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3067,(R (R Z7566 u64 64) u128 128),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,(R (R Z7831 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1192,Z4468,Z1192,Z1192⟩,⟨Z1960,(R (R Z5304 u15 15) u79 79),Z1960,Z1960⟩,⟨Z2659,(R Z6736 u24 24),Z2659,Z2659⟩⟩,⟨⟨Z357,Z3724,Z357,Z357⟩,⟨Z1382,(R Z4671 u106 106),Z1382,Z1382⟩,⟨Z2153,(R Z5735 u106 106),Z2153,Z2153⟩,⟨Z2802,(R Z6977 u24 24),Z2802,Z2802⟩⟩,⟨⟨(R Z694 u16 16),(R Z4006 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1496 93),(R Z4827 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z6170,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2990,Z7254,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z1031 84),(R (R (R Z4226 u15 15) u79 79) u106 106),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1735 u36 36),(R (R Z5213 u15 15) u79 79),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2508 113),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3103 u128 128),(R Z7634 u24 24),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3536,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1242,Z4518,Z1242,Z1242⟩,⟨(R u103 Z2008 103),(R Z5490 u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2708 113),Z6774,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z470 12),Z3793,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1409,Z4712,Z1409,Z1409⟩,⟨Z2213,(R Z5842 u106 106),Z2213,Z2213⟩,⟨(R u103 Z2833 103),Z7017,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4046 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),(R Z4875 u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),(R (R Z6231 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3023,Z7330,Z3023,Z3023⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4243 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1809 103),(R (R Z5232 u15 15) u79 79),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2524 49),Z6538,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3206 u128 128),(R Z7664 u24 24),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R (R Z7711 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1132,Z4354,Z1132,Z1132⟩,⟨(R u100 Z1866 100),(R (R Z5256 u15 15) u79 79),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u49 Z2577 49),(R (R Z6600 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z247,Z3618,Z247,Z247⟩,⟨Z1329,(R Z4596 u106 106),Z1329,Z1329⟩,⟨Z2046,Z5586,Z2046,Z2046⟩,⟨Z2762,(R (R Z6847 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z558,Z3861,Z558,Z558⟩,⟨(R u84 Z1448 84),(R Z4767 u72 72),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2242,Z5993,Z2242,Z2242⟩,⟨Z2889,(R (R Z7151 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨Z934,(R Z4162 u106 106),Z934,Z934⟩,⟨(R u93 Z1594 93),(R (R Z5070 u15 15) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2409 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3048,(R (R Z7397 u64 64) u128 128),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3393,(R (R Z7786 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R Z1170 u24 24),Z4426,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1937,(R (R (R Z5292 u15 15) u79 79) u106 106),Z1937,Z1937⟩,⟨(R u113 Z2615 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3679,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1356,(R Z4652 u106 106),Z1356,Z1356⟩,⟨(R u100 Z2073 100),Z5679,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2781,Z6921,Z2781,Z2781⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3884,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1483 29),(R Z4802 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),Z6064,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2958,Z7225,Z2958,Z2958⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4203 u15 15) u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5162,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2476 80),(R Z6456 u24 24),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3077 u64 64),(R Z7570 u24 24),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3495,(R (R Z7842 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1197,(R Z4486 u106 106),Z1197,Z1197⟩,⟨Z1967,(R (R Z5308 u15 15) u79 79),Z1967,Z1967⟩,⟨(R u84 Z2663 84),(R Z6752 u24 24),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3756,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1391,Z4680,Z1391,Z1391⟩,⟨Z2159,Z5752,Z2159,Z2159⟩,⟨Z2817,Z6983,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4022 u72 72) u106 106),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1501 29),(R (R Z4842 u72 72) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z6184,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2996 u106 106),(R (R Z7277 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u84 Z1035 84),(R (R Z4231 u15 15) u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u100 Z1754 100),(R (R Z5218 u15 15) u79 79),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2512 113),Z6506,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7638 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),(R Z4527 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2012 103),Z5508,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2720 113),(R Z6806 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z478,Z3800,Z478,Z478⟩,⟨Z1413,Z4718,Z1413,Z1413⟩,⟨Z2220,(R Z5849 u106 106),Z2220,Z2220⟩,⟨Z2843,(R (R Z7026 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4123 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),(R (R Z4888 u72 72) u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),(R Z6248 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3029,(R Z7341 u24 24),Z3029,Z3029⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4247 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1848 100),(R (R Z5236 u15 15) u79 79),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2528 49),Z6548,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3211,(R Z7671 u24 24),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3331,(R (R Z7729 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1137,Z4362,Z1137,Z1137⟩,⟨(R u100 Z1870 100),(R (R Z5262 u15 15) u79 79),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u49 Z2587 49),(R (R Z6628 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z262,Z3633,Z262,Z262⟩,⟨Z1337,Z4603,Z1337,Z1337⟩,⟨(R (R Z2053 u36 36) u39 39),(R Z5618 u106 106),(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨Z2769,(R (R Z6873 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z562 u76 76),Z3868,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 Z1457 84),(R (R (R Z4772 u15 15) u72 72) u79 79),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2248,Z6004,Z2248,Z2248⟩,⟨(R u49 Z2895 49),Z7175,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z960 u20 20),Z4178,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5091,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2420 109),Z6416,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3052,(R Z7509 u24 24),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3430,(R (R Z7802 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1177,(R Z4444 u106 106),Z1177,Z1177⟩,⟨Z1946,(R (R (R Z5296 u15 15) u79 79) u106 106),Z1946,Z1946⟩,⟨Z2633,(R (R Z6706 u64 64) u128 128),Z2633,Z2633⟩⟩,⟨⟨Z303,Z3694,Z303,Z303⟩,⟨Z1360,(R Z4660 u106 106),Z1360,Z1360⟩,⟨(R u45 Z2090 45),Z5699,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2785,Z6930,Z2785,Z2785⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z3980 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),(R Z4810 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2301 45),Z6077,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2965,(R Z7230 u24 24),Z2965,Z2965⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4208 u15 15) u79 79),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5175 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2492 49),(R Z6469 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3086,(R (R Z7587 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,(R (R Z7852 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R u84 Z1228 84),Z4499,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1972,(R (R Z5312 u15 15) u79 79),Z1972,Z1972⟩,⟨(R u100 Z2668 100),Z6759,(R u100 Z2668 100),(R u100 Z2668 100)⟩⟩,⟨⟨(R u65 Z440 65),Z3761,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,Z4692,Z1400,Z1400⟩,⟨Z2189,Z5804,Z2189,Z2189⟩,⟨Z2822,Z6987,Z2822,Z2822⟩⟩,⟨⟨(R u80 Z713 80),(R Z4030 u72 72),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1505 29),(R (R Z4852 u72 72) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z6193,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3000,Z7290,Z3000,Z3000⟩⟩,⟨⟨(R u84 Z1039 84),(R (R Z4235 u15 15) u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z5222 u15 15) u79 79),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u113 Z2516 113),Z6517,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3158,(R (R (R Z7642 u24 24) u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3572,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u93 Z1286 93),Z4538,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2019 103),Z5531,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2737,(R Z6818 u24 24),Z2737,Z2737⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3827,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u12 Z1419 12),Z4724,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2225,Z5867,Z2225,Z2225⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7036 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z901,Z4134,Z901,Z901⟩,⟨Z1553,(R Z4902 u72 72),Z1553,Z1553⟩,⟨(R u45 Z2339 45),Z6260,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3033,Z7348,Z3033,Z3033⟩⟩,⟨⟨Z1114,(R (R Z4252 u15 15) u79 79),Z1114,Z1114⟩,⟨(R u100 Z1853 100),(R (R Z5242 u15 15) u79 79),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2549 113),(R (R Z6565 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3235 u64 64),(R Z7678 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3260 u128 128),Z7689,(R u1 Z11 1)⟩,⟨(R Z1121 u24 24),Z4326,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u100 Z1859 100),(R (R Z5247 u15 15) u79 79),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2554 113),Z6573,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3595,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,Z4544,Z1304,Z1304⟩,⟨(R u103 Z2026 103),(R Z5571 u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2748,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨Z512,Z3850,Z512,Z512⟩,⟨(R u12 Z1429 12),(R Z4753 u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2235,Z5964,Z2235,Z2235⟩,⟨Z2870,(R Z7110 u24 24),Z2870,Z2870⟩⟩,⟨⟨(R u84 Z921 84),Z4142,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1566 29),(R (R Z5061 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2364 109),Z6288,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3041,(R (R Z7369 u64 64) u128 128),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3341,(R (R Z7753 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1144,Z4380,Z1144,Z1144⟩,⟨(R u109 Z1906 109),(R (R (R Z5278 u15 15) u79 79) u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2602 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z3642,Z283,Z283⟩,⟨Z1345,Z4612,Z1345,Z1345⟩,⟨(R u103 Z2059 103),Z5644,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2774,(R Z6889 u24 24),Z2774,Z2774⟩⟩,⟨⟨(R u12 Z573 12),Z3877,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1471 29),(R (R (R Z4779 u15 15) u72 72) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u12 Z2258 12),Z6024,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u113 Z2934 113),Z7183,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4194 u15 15) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u80 Z1638 80),Z5118,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6440,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3061,(R (R Z7556 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R (R Z7822 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1186,Z4458,Z1186,Z1186⟩,⟨Z1953,(R (R Z5301 u15 15) u79 79),Z1953,Z1953⟩,⟨(R (R Z2652 u20 20) u36 36),Z6720,(R (R Z2652 u20 20) u36 36),(R (R Z2652 u20 20) u36 36)⟩⟩,⟨⟨(R u103 Z345 103),Z3715,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1370,(R Z4667 u106 106),Z1370,Z1370⟩,⟨Z2150,Z5705,Z2150,Z2150⟩,⟨Z2792,(R (R Z6970 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨Z671,(R Z3992 u72 72),Z671,Z671⟩,⟨(R u93 Z1492 93),(R Z4824 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2310 45),Z6138,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2983,Z7243,Z2983,Z2983⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z4219 u15 15) u79 79),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1729,(R (R Z5209 u15 15) u79 79),Z1729,Z1729⟩,⟨(R u49 Z2505 49),(R Z6488 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3100 u128 128),(R (R Z7631 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1236,Z4508,Z1236,Z1236⟩,⟨(R u103 Z2004 103),Z5455,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u100 (R u84 Z2673 84) 100),Z6770,(R u100 (R u84 Z2673 84) 100),(R u100 (R u84 Z2673 84) 100)⟩⟩,⟨⟨Z455,Z3767,Z455,Z455⟩,⟨Z1406,Z4704,Z1406,Z1406⟩,⟨Z2210,Z5815,Z2210,Z2210⟩,⟨(R u103 Z2830 103),(R (R Z7008 u64 64) u128 128),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4038 u72 72),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1510 29),(R Z4872 u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2328 109),Z6228,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3011,(R Z7320 u24 24),Z3011,Z3011⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4240 u15 15) u79 79),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 (R u100 Z1798 100) 103),(R (R Z5229 u15 15) u79 79),(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u113 Z2521 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3183,(R Z7658 u24 24),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,Z7705,(R u65 Z20 65)⟩,⟨Z1127,(R Z4343 u106 106),Z1127,Z1127⟩,⟨(R u100 Z1863 100),(R (R Z5253 u15 15) u79 79),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2558 113),Z6592,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3615,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1322,Z4550,Z1322,Z1322⟩,⟨Z2030,Z5582,Z2030,Z2030⟩,⟨Z2753,Z6834,Z2753,Z2753⟩⟩,⟨⟨(R u12 Z522 12),Z3858,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1443,(R (R Z4761 u72 72) u106 106),Z1443,Z1443⟩,⟨Z2239,Z5988,Z2239,Z2239⟩,⟨Z2882,Z7120,Z2882,Z2882⟩⟩,⟨⟨(R u84 Z925 84),Z4148,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1583 93),(R (R Z5067 u15 15) u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2383 45),Z6350,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3045,(R (R Z7391 u64 64) u128 128),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,(R (R Z7767 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1148,Z4414,Z1148,Z1148⟩,⟨Z1930,(R (R Z5282 u15 15) u79 79),Z1930,Z1930⟩,⟨(R u113 Z2612 113),Z6676,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z293,Z3672,Z293,Z293⟩,⟨Z1353,Z4619,Z1353,Z1353⟩,⟨(R u100 Z2067 100),Z5674,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2778,Z6906,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z580 12),Z3881,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1475 29),(R (R (R Z4783 u15 15) u72 72) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u100 Z2276 100),Z6040,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z2947,(R (R Z7214 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4200 u15 15) u79 79),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u80 Z1649 80),Z5139,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2468 80),(R Z6449 u24 24),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3072,(R Z7567 u24 24),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,(R (R Z7832 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1193,Z4470,Z1193,Z1193⟩,⟨Z1962,(R (R Z5305 u15 15) u79 79),Z1962,Z1962⟩,⟨(R u100 Z2660 100),Z6737,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z360,Z3733,Z360,Z360⟩,⟨Z1383,(R Z4672 u106 106),Z1383,Z1383⟩,⟨Z2156,Z5740,Z2156,Z2156⟩,⟨Z2805,(R Z6979 u24 24),Z2805,Z2805⟩⟩,⟨⟨(R Z695 u16 16),(R Z4007 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z4831 u72 72) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z6172,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2993 u106 106),(R (R Z7264 u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u84 Z1032 84),(R (R (R Z4227 u15 15) u79 79) u106 106),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1736 u36 36),(R (R (R Z5215 u15 15) u79 79) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2509 113),Z6496,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3104 u128 128),(R Z7635 u24 24),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1245 84),Z4519,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u103 Z2009 103),(R Z5491 u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2713 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3794,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1410,Z4714,Z1410,Z1410⟩,⟨Z2217,(R Z5844 u106 106),Z2217,Z2217⟩,⟨Z2835,Z7020,Z2835,Z2835⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4047 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),(R (R Z4885 u72 72) u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),(R (R Z6232 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3025,(R (R Z7331 u64 64) u128 128),Z3025,Z3025⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4244 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1845 100),(R (R Z5233 u15 15) u79 79),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2525 49),Z6540,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3207 u128 128),(R (R (R Z7666 u24 24) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,(R (R Z7717 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1133,Z4356,Z1133,Z1133⟩,⟨(R u100 Z1867 100),(R (R Z5257 u15 15) u79 79),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u49 Z2578 49),Z6616,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z249,Z3619,Z249,Z249⟩,⟨Z1330,Z4598,Z1330,Z1330⟩,⟨Z2050,Z5587,Z2050,Z2050⟩,⟨Z2763,(R (R Z6855 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3863,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u84 Z1450 84),(R (R (R Z4769 u15 15) u72 72) u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2243,Z5996,Z2243,Z2243⟩,⟨(R Z2890 u128 128),(R (R Z7162 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z936,(R Z4164 u106 106),Z936,Z936⟩,⟨(R Z1604 u79 79),(R (R Z5071 u15 15) u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6404 u24 24),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3049,(R Z7489 u24 24),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,(R (R Z7790 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R Z1171 u24 24),Z4434,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1940,(R (R (R Z5293 u15 15) u79 79) u106 106),Z1940,Z1940⟩,⟨(R u113 Z2616 113),Z6692,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3689,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1357,(R Z4655 u106 106),Z1357,Z1357⟩,⟨Z2083,(R Z5688 u106 106),Z2083,Z2083⟩,⟨Z2782,Z6923,Z2782,Z2782⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3885,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1484 93),(R Z4804 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),Z6068,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2959,(R (R Z7226 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z4204 u15 15) u79 79),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5163,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2479 80),(R Z6460 u24 24),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3078 u64 64),(R Z7571 u24 24),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,(R (R Z7847 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1198,Z4492,Z1198,Z1198⟩,⟨Z1968,(R (R Z5309 u15 15) u79 79),Z1968,Z1968⟩,⟨(R u100 (R u84 Z2664 84) 100),Z6753,(R u100 (R u84 Z2664 84) 100),(R u100 (R u84 Z2664 84) 100)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3758,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1393,Z4684,Z1393,Z1393⟩,⟨Z2160,(R Z5796 u106 106),Z2160,Z2160⟩,⟨(R u103 Z2819 103),Z6984,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4023 u72 72) u106 106),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1502 29),(R Z4846 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),(R Z6188 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z2997 u106 106),(R (R Z7282 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u84 Z1036 84),(R (R Z4232 u15 15) u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1763 u106 106),(R (R Z5219 u15 15) u79 79),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2513 113),Z6508,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7639 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1260 29),(R Z4528 u106 106),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2013 103),Z5526,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2731,Z6807,Z2731,Z2731⟩⟩,⟨⟨Z491,Z3813,Z491,Z491⟩,⟨Z1414,Z4719,Z1414,Z1414⟩,⟨Z2222,(R Z5850 u106 106),Z2222,Z2222⟩,⟨Z2846,(R (R Z7030 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4124 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),(R Z4899 u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),Z6252,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3030,(R (R (R Z7342 u24 24) u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4248 u15 15) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u100 Z1849 100),(R (R Z5238 u15 15) u79 79),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2529 49),Z6552,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3232 u64 64),(R (R (R Z7672 u24 24) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3333,(R (R Z7731 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1139,Z4364,Z1139,Z1139⟩,⟨Z1871,(R (R Z5264 u15 15) u79 79),Z1871,Z1871⟩,⟨(R u49 Z2588 49),Z6636,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z263,Z3635,Z263,Z263⟩,⟨Z1341,Z4604,Z1341,Z1341⟩,⟨(R (R Z2055 u36 36) u39 39),(R Z5633 u106 106),(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨Z2770,(R (R Z6877 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3873,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R Z1462 u76 76),(R (R (R Z4773 u15 15) u72 72) u79 79),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u12 Z2249 12),Z6008,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2921 113),(R Z7176 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z967 84),Z4180,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5099,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6420,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3054,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3432,Z7806,(R u65 Z62 65)⟩,⟨Z1181,Z4451,Z1181,Z1181⟩,⟨Z1947,(R (R (R Z5297 u15 15) u79 79) u106 106),Z1947,Z1947⟩,⟨Z2639,(R (R Z6708 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨Z306,Z3707,Z306,Z306⟩,⟨Z1363,(R Z4662 u106 106),Z1363,Z1363⟩,⟨(R u109 Z2121 109),Z5700,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2786,(R (R Z6931 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z3982 u15 15) u72 72) u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1488 93),(R Z4811 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2302 45),Z6084,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2970,(R Z7231 u24 24),Z2970,Z2970⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4210 u15 15) u79 79),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5180,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2493 49),(R Z6472 u24 24),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3088,(R (R Z7596 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1229,Z4502,Z1229,Z1229⟩,⟨Z1973,(R Z5424 u106 106),Z1973,Z1973⟩,⟨(R u84 Z2669 84),(R (R Z6763 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u65 Z441 65),Z3762,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,Z4694,Z1401,Z1401⟩,⟨Z2197,Z5805,Z2197,Z2197⟩,⟨(R u103 Z2823 103),(R (R Z6991 u64 64) u128 128),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z722,(R Z4031 u72 72),Z722,Z722⟩,⟨(R u29 Z1506 29),(R Z4856 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),Z6196,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3005,(R (R Z7291 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R u84 Z1040 84),(R (R Z4236 u15 15) u79 79),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1789 u36 36),(R (R Z5223 u15 15) u79 79),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2517 113),Z6520,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3179 u64 64),(R Z7643 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3575,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u93 Z1287 93),Z4539,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2021 103),Z5556,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2738,(R Z6819 u24 24),Z2738,Z2738⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3829,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1420,Z4728,Z1420,Z1420⟩,⟨Z2229,Z5871,Z2229,Z2229⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7041 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4136,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1554 29),(R Z4903 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z6268,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3034,Z7350,Z3034,Z3034⟩⟩,⟨⟨(R Z1117 u24 24),Z4314,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u100 Z1854 100),(R (R Z5243 u15 15) u79 79),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2550 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3237,(R (R (R Z7681 u24 24) u64 64) u128 128),Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3261 u128 128),Z7692,(R u1 Z16 1)⟩,⟨Z1122,Z4334,Z1122,Z1122⟩,⟨(R u100 Z1860 100),(R (R Z5249 u15 15) u79 79),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2555 113),Z6576,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3596,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,Z4546,Z1307,Z1307⟩,⟨(R u103 Z2027 103),Z5576,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2749,Z6830,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z516 12),Z3854,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u12 Z1432 12),(R Z4754 u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2236,Z5968,Z2236,Z2236⟩,⟨Z2872,(R Z7111 u24 24),Z2872,Z2872⟩⟩,⟨⟨(R u84 Z922 84),Z4143,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1568 29),(R (R Z5062 u15 15) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2365 109),(R (R Z6289 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3042,(R (R Z7376 u64 64) u128 128),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,Z7757,(R u65 Z34 65)⟩,⟨Z1145,Z4388,Z1145,Z1145⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5279 u15 15) u79 79),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2603 113),(R (R Z6651 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z290,Z3644,Z290,Z290⟩,⟨Z1347,Z4614,Z1347,Z1347⟩,⟨(R u103 (R u100 Z2061 100) 103),Z5645,(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨Z2775,Z6890,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z574 12),Z3878,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1472 29),(R (R (R Z4780 u15 15) u72 72) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u12 Z2261 12),(R (R Z6026 u64 64) u128 128),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u113 Z2939 113),Z7185,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z979,(R (R Z4196 u15 15) u79 79),Z979,Z979⟩,⟨(R u80 Z1640 80),Z5132,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6444,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3062,(R (R Z7560 u64 64) u128 128),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,Z7824,(R u65 Z67 65)⟩,⟨Z1190,Z4462,Z1190,Z1190⟩,⟨Z1956,(R (R Z5302 u15 15) u79 79),Z1956,Z1956⟩,⟨(R (R Z2653 u20 20) u36 36),Z6726,(R (R Z2653 u20 20) u36 36),(R (R Z2653 u20 20) u36 36)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3716,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1375,(R Z4668 u106 106),Z1375,Z1375⟩,⟨Z2151,Z5706,Z2151,Z2151⟩,⟨Z2794,(R Z6971 u24 24),Z2794,Z2794⟩⟩,⟨⟨(R Z692 u16 16),(R Z3998 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1493 93),(R Z4825 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),Z6140,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2985,Z7245,Z2985,Z2985⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4220 u15 15) u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1730,(R (R Z5210 u15 15) u79 79),Z1730,Z1730⟩,⟨(R u113 Z2506 113),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3101 u128 128),(R (R Z7632 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3533,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1238 84),Z4510,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2006 103),Z5478,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u100 (R u84 Z2674 84) 100),Z6771,(R u100 (R u84 Z2674 84) 100),(R u100 (R u84 Z2674 84) 100)⟩⟩,⟨⟨Z459,Z3773,Z459,Z459⟩,⟨Z1407,Z4710,Z1407,Z1407⟩,⟨Z2211,(R Z5839 u106 106),Z2211,Z2211⟩,⟨Z2831,Z7009,Z2831,Z2831⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z4040 u72 72),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1527 93),(R Z4873 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,(R (R Z6229 u64 64) u128 128),Z2329,Z2329⟩,⟨Z3016,Z7322,Z3016,Z3016⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4241 u15 15) u79 79),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u100 Z1799 100),(R (R Z5230 u15 15) u79 79),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2522,Z6533,Z2522,Z2522⟩,⟨Z3202,(R (R (R Z7659 u24 24) u64 64) u128 128),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,Z7707,(R u65 Z21 65)⟩,⟨Z1128,(R Z4344 u106 106),Z1128,Z1128⟩,⟨(R u100 Z1864 100),(R (R Z5254 u15 15) u79 79),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2575,Z6596,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z239 65),Z3616,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1323,Z4552,Z1323,Z1323⟩,⟨Z2044,Z5584,Z2044,Z2044⟩,⟨Z2754,Z6837,Z2754,Z2754⟩⟩,⟨⟨(R Z538 u15 15),Z3859,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u84 Z1444 84),(R Z4764 u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2240,Z5989,Z2240,Z2240⟩,⟨(R Z2887 u128 128),Z7121,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z926,Z4154,Z926,Z926⟩,⟨(R u93 Z1590 93),(R (R Z5068 u15 15) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2385 45),Z6360,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3046,(R (R Z7394 u64 64) u128 128),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,(R (R Z7768 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1161,Z4416,Z1161,Z1161⟩,⟨Z1931,(R (R Z5283 u15 15) u79 79),Z1931,Z1931⟩,⟨(R u113 Z2613 113),Z6680,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3675,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1354,Z4620,Z1354,Z1354⟩,⟨(R u100 Z2068 100),Z5676,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2779,Z6914,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z581 12),Z3882,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1476 29),(R Z4799 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u100 Z2285 100),Z6060,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z2952,(R Z7215 u24 24),Z2952,Z2952⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4201 u15 15) u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1654 u128 128),(R Z5158 u106 106),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u80 Z2470 80),(R Z6451 u24 24),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3074 u64 64),(R Z7568 u24 24),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R (R Z7836 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1195,Z4472,Z1195,Z1195⟩,⟨Z1964,(R (R Z5306 u15 15) u79 79),Z1964,Z1964⟩,⟨(R u84 Z2661 84),(R (R Z6747 u64 64) u128 128),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z366,Z3735,Z366,Z366⟩,⟨Z1388,Z4676,Z1388,Z1388⟩,⟨Z2157,Z5747,Z2157,Z2157⟩,⟨Z2815,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z696,(R Z4008 u72 72),Z696,Z696⟩,⟨(R u93 Z1498 93),(R Z4835 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z6180,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2994,(R (R Z7271 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u84 Z1033 84),(R (R (R Z4228 u15 15) u79 79) u106 106),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u100 Z1750 100),(R (R Z5216 u15 15) u79 79),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2510 113),Z6500,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7636 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3540,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1251 u72 72),Z4520,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2010 103),(R Z5493 u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2714 113),(R Z6794 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3795,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1411,Z4715,Z1411,Z1411⟩,⟨Z2218,(R Z5845 u106 106),Z2218,Z2218⟩,⟨Z2840,(R (R Z7021 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4048 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z4886 u72 72) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),Z6238,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3026,(R Z7332 u24 24),Z3026,Z3026⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4245 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1846 100),(R (R Z5234 u15 15) u79 79),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2526 49),Z6541,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3208 u128 128),(R Z7667 u24 24),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R (R Z7722 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1134,Z4358,Z1134,Z1134⟩,⟨(R u100 Z1868 100),(R (R Z5259 u15 15) u79 79),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2579 49),Z6620,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z250,Z3620,Z250,Z250⟩,⟨Z1333,Z4600,Z1333,Z1333⟩,⟨(R (R Z2051 u36 36) u39 39),Z5595,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨Z2764,(R (R Z6862 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3864,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1452,(R (R (R Z4770 u15 15) u72 72) u79 79),Z1452,Z1452⟩,⟨Z2245,Z5998,Z2245,Z2245⟩,⟨(R Z2891 u128 128),(R (R Z7166 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z958 u20 20),Z4171,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1606,(R (R Z5072 u15 15) u79 79),Z1606,Z1606⟩,⟨(R u109 Z2411 109),Z6408,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3050,(R Z7501 u24 24),Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3399,(R (R Z7795 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R Z1172 u24 24),Z4436,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,(R (R (R Z5294 u15 15) u79 79) u106 106),Z1943,Z1943⟩,⟨(R u113 Z2617 113),Z6696,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3690,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1358,(R Z4656 u106 106),Z1358,Z1358⟩,⟨(R u45 Z2084 45),Z5694,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2783,Z6925,Z2783,Z2783⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3886,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z4806 u72 72) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),Z6070,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2962,(R Z7227 u24 24),Z2962,Z2962⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4206 u15 15) u79 79),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5164,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2482 u128 128),(R Z6464 u24 24),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3080,(R Z7576 u24 24),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,(R (R Z7848 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1199,Z4494,Z1199,Z1199⟩,⟨Z1969,(R (R Z5310 u15 15) u79 79),Z1969,Z1969⟩,⟨Z2665,Z6756,Z2665,Z2665⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3759,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1394,Z4686,Z1394,Z1394⟩,⟨Z2161,(R Z5799 u106 106),Z2161,Z2161⟩,⟨Z2820,Z6985,Z2820,Z2820⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4024 u72 72) u106 106),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1503 29),(R Z4847 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),Z6189,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2998 u106 106),(R (R Z7286 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u84 Z1037 84),(R (R Z4233 u15 15) u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1765,(R (R Z5220 u15 15) u79 79),Z1765,Z1765⟩,⟨(R u113 Z2514 113),Z6512,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7640 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3568,Z141,Z141⟩,⟨(R u29 Z1261 29),Z4532,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2015 103),Z5527,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2734,Z6809,Z2734,Z2734⟩⟩,⟨⟨Z502,Z3823,Z502,Z502⟩,⟨(R u12 Z1416 12),Z4720,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2223,Z5861,Z2223,Z2223⟩,⟨Z2852,(R (R Z7033 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z883,Z4130,Z883,Z883⟩,⟨(R u93 Z1535 93),(R Z4900 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),Z6253,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3031,Z7345,Z3031,Z3031⟩⟩,⟨⟨Z1091,(R (R Z4250 u15 15) u79 79),Z1091,Z1091⟩,⟨(R u100 Z1851 100),(R (R (R Z5240 u15 15) u79 79) u106 106),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2530 49),Z6560,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3233 u64 64),(R Z7676 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3335,(R (R Z7732 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1140,Z4372,Z1140,Z1140⟩,⟨(R u45 Z1880 45),(R (R Z5265 u15 15) u79 79),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2589 49),Z6644,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z267,Z3637,Z267,Z267⟩,⟨Z1342,Z4606,Z1342,Z1342⟩,⟨(R Z2056 u36 36),(R Z5634 u106 106),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2771,(R (R Z6880 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u12 Z567 12),Z3874,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1468 29),(R (R (R Z4775 u15 15) u72 72) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2252 12),Z6012,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2927 113),Z7177,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z968 84),Z4182,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5101,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2435,Z6424,Z2435,Z2435⟩,⟨Z3055,(R (R Z7521 u64 64) u128 128),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,(R (R Z7807 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1182,Z4452,Z1182,Z1182⟩,⟨Z1948,(R (R Z5298 u15 15) u79 79),Z1948,Z1948⟩,⟨(R Z2649 u36 36),(R (R Z6712 u64 64) u128 128),(R Z2649 u36 36),(R Z2649 u36 36)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3708,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1364,(R Z4663 u106 106),Z1364,Z1364⟩,⟨(R u109 Z2122 109),Z5701,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,Z6946,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z3983 u15 15) u72 72) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),(R Z4812 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),Z6092,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2973,(R (R (R Z7237 u24 24) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4211 u15 15) u79 79),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5182,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2495 49),(R Z6476 u24 24),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3092,(R (R Z7604 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3527,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1231,Z4503,Z1231,Z1231⟩,⟨Z1974,Z5428,Z1974,Z1974⟩,⟨(R u100 (R u84 Z2670 84) 100),Z6766,(R u100 (R u84 Z2670 84) 100),(R u100 (R u84 Z2670 84) 100)⟩⟩,⟨⟨(R u65 Z446 65),Z3763,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z4696,Z1402,Z1402⟩,⟨Z2198,Z5806,Z2198,Z2198⟩,⟨(R u103 Z2827 103),(R (R Z7000 u64 64) u128 128),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4032 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1507 29),(R Z4857 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),Z6200,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3006,(R (R Z7292 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨(R u84 Z1041 84),(R (R Z4237 u15 15) u79 79),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1791 u39 39),(R (R Z5224 u15 15) u79 79),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2518 113),Z6524,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3180 u64 64),(R (R (R Z7651 u24 24) u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z3579,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u93 Z1292 93),Z4540,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2022 103),(R Z5567 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2743,(R Z6820 u24 24),Z2743,Z2743⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3830,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u12 Z1423 12),Z4730,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2230,Z5872,Z2230,Z2230⟩,⟨(R (R Z2866 u24 24) u64 64),Z7042,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4138,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1555 29),(R (R Z5058 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),Z6272,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3035,Z7351,Z3035,Z3035⟩⟩,⟨⟨(R Z1118 u24 24),Z4316,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u100 Z1855 100),(R (R Z5244 u15 15) u79 79),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2551 113),(R (R Z6567 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3255,(R (R (R Z7684 u24 24) u64 64) u128 128),Z3255,Z3255⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33835 ok33835)
