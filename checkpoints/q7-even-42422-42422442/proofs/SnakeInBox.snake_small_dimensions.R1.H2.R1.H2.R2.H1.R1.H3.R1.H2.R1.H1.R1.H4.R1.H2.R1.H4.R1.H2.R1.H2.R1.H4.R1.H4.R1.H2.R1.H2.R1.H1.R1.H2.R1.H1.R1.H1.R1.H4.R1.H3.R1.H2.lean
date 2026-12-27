import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s38176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 666609713886167052) (lf 57349)) (node (lf 4362313753) (lf 5829873772398985314328) (lf 127550328864816) (lf 4362313753)) (node (lf 4228243487) (lf 1080956277062484008) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 1071941932995690510) (lf 7852630117) (lf 7852630117))) (node (node (lf 10268778631) (lf 3244399) (lf 7305586271203111387150) (lf 10268778631)) (node (lf 128104447402149) (lf 8265060162915189489688) (lf 8781713156148537688168) (lf 128104447402149)) (node (lf 42336231399437) (lf 963865983540903982) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873101) (lf 891803996086911014) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 401417) (lf 107212853329948) (lf 9002947938064399990804) (lf 401417)) (node (lf 35737416622125) (lf 105563585773596) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112149942421) (lf 8855401031261475225664) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896691) (lf 1130531063778312272) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532423) (lf 819750800632234030) (lf 8781541981979301953572) (lf 118208171532423)) (node (lf 12953510069) (lf 8855301933377975222302) (lf 12953510069) (lf 12953510069)) (node (lf 1810525) (lf 882790748243132424) (lf 1810525) (lf 1810525)) (node (lf 141304224555201) (lf 8707502788712033533960) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 9002749775282748817420) (lf 7158066364012550996100)) (node (lf 1351717) (lf 7822131139562495524888) (lf 1108016358136594480) (lf 1351717)) (node (lf 1630403) (lf 7084333445201925619756) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 137998642118676) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1155085) (lf 3187075) (lf 1153012773601722382) (lf 1155085)) (node (lf 15771984011) (lf 131951596797976) (lf 15771984011) (lf 15771984011)) (node (lf 121509793800333) (lf 9297978767246163886132) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855504637150434525356) (lf 138001863180336) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801155093) (lf 810737553727979550) (lf 882787994900496406) (lf 46732801155093)) (node (lf 7583834161) (lf 8855401011470265925660) (lf 7583834161) (lf 7583834161)) (node (lf 103367511432038939215151126) (lf 116561923440716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 138004682096728) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1677893641) (lf 1080962877555081268) (lf 9076870031144286797860) (lf 1677893641)) (node (lf 499755) (lf 9298113863140357341214) (lf 499755) (lf 499755)) (node (lf 16980353237) (lf 1107970729612066824) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 7674584199774221926408) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3178833) (lf 140746883989516) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 7822194189957278826520) (lf 1098987168514900038) (lf 8412526040113556504708)) (node (lf 1630279) (lf 8855301941074556616748) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 891797948437413910) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828892453707914) (lf 774708756306296856) (lf 9002947934765865107470) (lf 918828892453707914)) (node (lf 130303739125901) (lf 7084306414808068325404) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412365) (lf 9298113875234985246772) (lf 53331750412365) (lf 53331750412365)) (node (lf 131407344877742) (lf 138005219033136) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108257235077) (lf 783718705078321192) (lf 1071939182068957206) (lf 117108257235077)) (node (lf 11363716796102272647188) (lf 6420241643651337650206) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510288983) (lf 8855401042256591503444) (lf 6510288983) (lf 6510288983)) (node (lf 1112522164304265398) (lf 1108015261108060268) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1286173) (lf 1080971125838446656) (lf 1153035864956862502) (lf 1286173)) (node (lf 2056383) (lf 8264916056523206393896) (lf 2056383) (lf 2056383)) (node (lf 6510321753) (lf 936833944040112140) (lf 6510321753) (lf 6510321753)) (node (lf 3244321) (lf 1071931485487235080) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 1098955282677694476) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 7896017195049270280216) (lf 9076861048134287851600) (lf 8486322024707295297670)) (node (lf 14027366537) (lf 123156845821996) (lf 14027366537) (lf 14027366537)) (node (lf 16040960235) (lf 1130512369127571492) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739465) (lf 10939990040) (lf 675621313871790100) (lf 1006739465)) (node (lf 91276186993368266130636814) (lf 7084360458003596869660) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1728595) (lf 116560447045686) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 140750642962500) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832447049751) (lf 878297596391964716) (lf 1153012775078117412) (lf 47832447049751)) (node (lf 11437512784544503578662) (lf 8855220868584682405918) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608356753915930) (lf 10402881584) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675347548) (lf 7305541231908302716936) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 122606218043535) (lf 1080980471888609364) (lf 1098986069003108400) (lf 122606218043535)) (node (lf 12953559221) (lf 8264961092519480180776) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 1130493675953225742) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 140746615881736) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 9076464693983683182604) (lf 1204357)) (node (lf 6510092317) (lf 7084252369413516525592) (lf 135247849783344) (lf 6510092317)) (node (lf 12819292335) (lf 8855392010868080934952) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 140747018821646) (lf 7852564517) (lf 7852564517))) (node (node (lf 11342520453) (lf 3408241) (lf 6125057700878335901710) (lf 11342520453)) (node (lf 11342749833) (lf 1008889885857792024) (lf 1153055660595642472) (lf 11342749833)) (node (lf 59928551661581) (lf 11677581358) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 91269867700262) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1543675923) (lf 1008913529384468508) (lf 9076861015148939018260) (lf 1543675923)) (node (lf 62125695688745) (lf 8855355975473992138780) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470204565) (lf 123158187999296) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 1071971070926241872) (lf 16577880243) (lf 16577880243))) (node (node (lf 7895918115861830975622) (lf 1008901984982138926) (lf 8707800041680603316260) (lf 7895918115861830975622)) (node (lf 12953510041) (lf 8265060166213724373022) (lf 12953510041) (lf 12953510041)) (node (lf 6510321693) (lf 936833943771676680) (lf 6510321693) (lf 6510321693)) (node (lf 141304157438144) (lf 1152999579059339272) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 747674509863337996) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 86871619387416) (lf 140753998102576) (lf 88255274378863047984037892)) (node (lf 11953940565911115702338) (lf 95669054717996) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047274567) (lf 1130533258775068692) (lf 7047274567) (lf 7047274567))) (node (node (lf 5167751181) (lf 3416479) (lf 1044913185855242254) (lf 5167751181)) (node (lf 59926403964965) (lf 6641539521041959993372) (lf 59926403964965) (lf 59926403964965)) (node (lf 8117504253868195217548) (lf 7822284277342989189172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 138002668585008) (lf 1957999) (lf 1957999))) (node (node (lf 83418980732527781374738436) (lf 918841536971112478) (lf 1098960780235505686) (lf 83418980732527781374738436)) (node (lf 12282405043) (lf 123155772080156) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068487) (lf 131955086458956) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041812513980596) (lf 17181925464) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84122774184073) (lf 12080930868) (lf 936839987327270950) (lf 84122774184073)) (node (lf 417835) (lf 117658348077086) (lf 417835) (lf 417835)) (node (lf 16980353181) (lf 698136016963354636) (lf 16980353181) (lf 16980353181)) (node (lf 3227913) (lf 1153011673687425032) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 7674737324360576057356) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 94568200896536) (lf 9076870049835984470086) (lf 88859811120682653817520134)) (node (lf 12027736550504384708614) (lf 8265060173910305767468) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 1130531059885998102) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154370575) (lf 864780748853870616) (lf 1107963581578280974) (lf 3154370575)) (node (lf 846771849111306380) (lf 8855193845887406506012) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223439) (lf 9298167918430513791028) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946225) (lf 891820488761327684) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136348821) (lf 878301994170105896) (lf 9076843001849941131286) (lf 117110136348821)) (node (lf 16443154611) (lf 8264916051025648255006) (lf 16443154611) (lf 16443154611)) (node (lf 53332287332377) (lf 123159530176596) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986913369) (lf 1108016358472204398) (lf 7986913369) (lf 7986913369))) (node (node (lf 121506572181645) (lf 112163272900684) (lf 140748629147686) (lf 121506572181645)) (node (lf 2056363) (lf 7084333443002902364200) (lf 2056363) (lf 2056363)) (node (lf 141302345474257) (lf 1044920335097200652) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326245) (lf 9076689871766028861448) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 9076842996352382992396) (lf 13355786375)) (node (lf 57727112241189) (lf 8855256894083166552088) (lf 1153056758496673872) (lf 57727112241189)) (node (lf 114362498449544) (lf 98967723868206) (lf 114362498449544) (lf 114362498449544)) (node (lf 16040943787) (lf 1130531060825522212) (lf 16040943787) (lf 16040943787))) (node (node (lf 122889) (lf 756694358065217564) (lf 9002749779680795328532) (lf 122889)) (node (lf 91277957943850287122137102) (lf 9297969746852769595420) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916691) (lf 138550679928886) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074449) (lf 1044943975603830854) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 100615582834835) (lf 918828892922937388) (lf 90165859450916) (lf 100615582834835)) (node (lf 16577388723) (lf 7896017198347805163550) (lf 16577388723) (lf 16577388723)) (node (lf 2056413) (lf 698136016694919176) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 8707493781512778776584) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 999903581552459918) (lf 1135024766928781398) (lf 108857557303344) (lf 999903581552459918)) (node (lf 12685058221) (lf 7822284270745919422504) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 137998239137806) (lf 1892515) (lf 1892515)) (node (lf 3178801) (lf 9076870015751124008968) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 9076473701182937939980) (lf 1204359)) (node (lf 794689) (lf 8264843990133075312664) (lf 1099005860212703280) (lf 794689)) (node (lf 4362575921) (lf 8855401018067335692328) (lf 4362575921) (lf 4362575921)) (node (lf 15638241477) (lf 747682760227078164) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3252619) (lf 8560027918612425900046) (lf 1006739467)) (node (lf 1044928033423917192) (lf 8265096191712208519192) (lf 9076897092324469669996) (lf 1044928033423917192)) (node (lf 114912724082829) (lf 8855401021365870575662) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091565) (lf 1062940781927301158) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161191059) (lf 1135014318951071772) (lf 738672805482364950) (lf 14161191059)) (node (lf 35737416605737) (lf 1080949679992717340) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098995421161226388) (lf 963882476215320652) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389566579) (lf 1130538760359821392) (lf 8389566579) (lf 8389566579))) (node (node (lf 7896026205551422750854) (lf 1135014320159031342) (lf 1044925280483475492) (lf 7896026205551422750854)) (node (lf 12148088985) (lf 963857187447881758) (lf 12148088985) (lf 12148088985)) (node (lf 8389369933) (lf 1044920334828765192) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 6124994647185017716744) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 891789696731316236) (lf 4630618117)) (node (lf 125905692598437) (lf 7895963151853741735960) (lf 9076843027138708570180) (lf 125905692598437)) (node (lf 14295867589) (lf 8264952087519248678956) (lf 14295867589) (lf 14295867589)) (node (lf 7986798663) (lf 738675561106538518) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835723) (lf 3539325) (lf 140747018207246) (lf 112711552835723)) (node (lf 59926403915789) (lf 7895918118056491204636) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 918833285265195060) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110620845065368920025317422) (lf 138004279394352) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108257235091) (lf 1008895937332641822) (lf 7674737329858134196246) (lf 117108257235091)) (node (lf 16308953267) (lf 6346436652957855711262) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 14227767374) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023543) (lf 1130537662458789992) (lf 2023543) (lf 2023543))) (node (node (lf 84122707067016) (lf 1080971125167358006) (lf 1071947978161651750) (lf 84122707067016)) (node (lf 1564861) (lf 9298239963929923944478) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 1130493675819008012) (lf 6376054863) (lf 6376054863)) (node (lf 3195157) (lf 8560036922513145774088) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1006706695) (lf 3178841) (lf 8560226075896518934540) (lf 1006706695)) (node (lf 100616656707719) (lf 783709903281045528) (lf 1107999865461997648) (lf 100616656707719)) (node (lf 1035945575395639430) (lf 8265096202707324796972) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960349040680) (lf 1130537656955863062) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 96217938911371) (lf 954870333587488792) (lf 1153051256509267982) (lf 96217938911371)) (node (lf 8707709974640019669132) (lf 8264916049926136627228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583965261) (lf 138550545711156) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695761) (lf 138001863344196) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230220957885309074) (lf 963877533915988008) (lf 1153052356557783062) (lf 7822230220957885309074)) (node (lf 12685058197) (lf 6641611579735509680158) (lf 12685058197) (lf 12685058197)) (node (lf 778333) (lf 8855446079352376918102) (lf 778333) (lf 778333)) (node (lf 206716105818200) (lf 1130538762775740532) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 990878240020267148) (lf 1080976071694614604) (lf 9076870032243798425638) (lf 990878240020267148)) (node (lf 4362575917) (lf 8855220874082240544808) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942032) (lf 1071941932861472780) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326247) (lf 8781587002582412951560) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 1153051256375050252) (lf 11208417415)) (node (lf 26940786647049) (lf 7822284261949826400280) (lf 1108013059601662040) (lf 26940786647049)) (node (lf 127557309071496) (lf 7822284274044454305838) (lf 127557309071496) (lf 127557309071496)) (node (lf 68726792478797) (lf 1130537657895387172) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 663567) (lf 783715955829489692) (lf 936830091722620948) (lf 663567)) (node (lf 131403384938639) (lf 8264961085922410414108) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 1008911876090347584) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347153) (lf 1071965573368102982) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 118208171548823) (lf 1008913530458210348) (lf 1098968476816900132) (lf 118208171548823)) (node (lf 12282290327) (lf 7084369466302363254814) (lf 12282290327) (lf 12282290327)) (node (lf 2056415) (lf 698140414741495816) (lf 2056415) (lf 2056415)) (node (lf 141304224653533) (lf 6051171642093026263048) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4362330141) (lf 15033720928) (lf 140750776483888) (lf 4362330141)) (node (lf 16980091053) (lf 105564391079976) (lf 16980091053) (lf 16980091053)) (node (lf 1990851) (lf 936833944174329870) (lf 1990851) (lf 1990851)) (node (lf 3473717) (lf 5534662810227242549260) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335435) (lf 3227973) (lf 7674584201973245181964) (lf 1335435)) (node (lf 1351843) (lf 6420178589958019465240) (lf 1099008059235991600) (lf 1351843)) (node (lf 140750441922748) (lf 123156577386536) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676901) (lf 882790749048438804) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3449251) (lf 7305658328797149446158) (lf 11476787339)) (node (lf 11611234443) (lf 117657945423896) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 123156980039726) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 1130537658029604902) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 878294296917508126) (lf 9076536757075279380502) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 8855392004271011168284) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426915254343) (lf 7896161338824648720460) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329169461) (lf 127553751547992) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48929945346069) (lf 954862087988478004) (lf 140748494929956) (lf 48929945346069)) (node (lf 100067639099544) (lf 10603839518) (lf 100067639099544) (lf 100067639099544)) (node (lf 15101305037) (lf 1071941932593037320) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 9076473698983914684424) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 1062926485121531916) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 6420241640352802766872) (lf 9076734941847163109446) (lf 6641602578041397330052)) (node (lf 14295801989) (lf 8264961094718503436332) (lf 14295801989) (lf 14295801989)) (node (lf 15638257863) (lf 82471626866710) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552966797) (lf 878287699444989976) (lf 936826793724870670) (lf 112711552966797)) (node (lf 90673421238059478307651596) (lf 86871887822876) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028197523471) (lf 112162266251316) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080995317913796782) (lf 138004682096688) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 86321931657349) (lf 1135014319085289502) (lf 936831191771381782) (lf 86321931657349)) (node (lf 64324987297813) (lf 7895963155152276619294) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 1080987063388209230) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 1071986464089030764) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1286299) (lf 954868685058244672) (lf 8560172046994641551398) (lf 1286299)) (node (lf 2056381) (lf 6641602578033813061672) (lf 2056381) (lf 2056381)) (node (lf 15101321375) (lf 882790748511567884) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 936823494652854280) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 9076734909961325903884) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 7084360455804573614104) (lf 9076843033735778336848) (lf 6715398561535624495238)) (node (lf 15638077639) (lf 8855401020266358947884) (lf 15638077639) (lf 15638077639)) (node (lf 15638241449) (lf 90170355744804) (lf 15638241449) (lf 15638241449))) (node (node (lf 95667109314694) (lf 1080953530968047640) (lf 9076897040647423164430) (lf 95667109314694)) (node (lf 61026184060967) (lf 8264925057125391384604) (lf 61026184060967) (lf 61026184060967)) (node (lf 16174948557) (lf 8265060179407863906358) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510992464) (lf 1130533261996294212) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1237015) (lf 1134999476013858856) (lf 747687701318516772) (lf 1237015)) (node (lf 134702322458773) (lf 783713201815928862) (lf 134702322458773) (lf 134702322458773)) (node (lf 778315) (lf 138552827412566) (lf 778315) (lf 778315)) (node (lf 2072827) (lf 5534653800828964536328) (lf 2072827) (lf 2072827))) (node (node (lf 1302559) (lf 131954482479182) (lf 1153056755678101542) (lf 1302559)) (node (lf 8389107765) (lf 7822230227550390878248) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 140747891376140) (lf 1892581) (lf 1892581)) (node (lf 3440941) (lf 1044909887320686600) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122313) (lf 3342697) (lf 1153056753933271052) (lf 1122313)) (node (lf 10920940888539839889416) (lf 9298023787849274884120) (lf 1108016358136594520) (lf 10920940888539839889416)) (node (lf 15772246155) (lf 105564793733166) (lf 15772246155) (lf 15772246155)) (node (lf 62129722466349) (lf 91269867372582) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5435924489) (lf 864780749122306076) (lf 1071938082557001748) (lf 5435924489)) (node (lf 1071961176664260750) (lf 7896071240443822080028) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610133) (lf 8265096213702441074752) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011731804368) (lf 140754334302278) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 100615985488019) (lf 1135014320024813612) (lf 8560172045895129923620) (lf 100615985488019)) (node (lf 135801968418967) (lf 7527136360068471586846) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728667) (lf 747682759421771784) (lf 1728667) (lf 1728667)) (node (lf 9445872513899808129212) (lf 7305550239107557474312) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 532511) (lf 16107462768) (lf 1071971067906097200) (lf 532511)) (node (lf 4362592303) (lf 8855355982071061905448) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 1044920335231418382) (lf 7315726437) (lf 7315726437)) (node (lf 3408183) (lf 7674485122781442850828) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 7674512144379207122956) (lf 77978150488493595035746308)) (node (lf 6509797401) (lf 6198808653873847435288) (lf 129749620555824) (lf 6509797401)) (node (lf 12953575607) (lf 11274928168) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 1071934784895041550) (lf 7315693637) (lf 7315693637))) (node (node (lf 11342520455) (lf 3285391) (lf 675618015336906766) (lf 11342520455)) (node (lf 11342766217) (lf 8855355973274968883224) (lf 9076861061328427384936) (lf 11342766217)) (node (lf 59928820162629) (lf 1008901980485697582) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 1130512369261789222) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 663561) (lf 954852741669879836) (lf 1098959680724205588) (lf 663561)) (node (lf 3288719405) (lf 7822338307344378200092) (lf 3288719405) (lf 3288719405)) (node (lf 134704470319253) (lf 117660629778496) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662547) (lf 1062963871671484496) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 864786796906020910) (lf 9076689887159191650340) (lf 118209782210711)) (node (lf 12282405033) (lf 9298023791147809767454) (lf 12282405033) (lf 12282405033)) (node (lf 6510321749) (lf 1130511267736879112) (lf 6510321749) (lf 6510321749)) (node (lf 141303419248833) (lf 8781289765007005958152) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1089541) (lf 3211591) (lf 9076536751577721241612) (lf 1089541)) (node (lf 29140078370853) (lf 8264852997332330070040) (lf 140753461166128) (lf 29140078370853)) (node (lf 1663171) (lf 7895990184446622285868) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1044920335634071572) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932939) (lf 3219847) (lf 891790796242944014) (lf 42333143932939)) (node (lf 8633859947400709554314) (lf 138548666662936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886822541) (lf 100067638165556) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368015970476) (lf 108862053597232) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 29139004465157) (lf 819744752982736926) (lf 891795194289455126) (lf 29139004465157)) (node (lf 91882494649641645491191848) (lf 117658213859356) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 135804116164807) (lf 117661435084876) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664330421) (lf 138005084799064) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5972893717) (lf 1080971125033140276) (lf 9076897052742051069988) (lf 5972893717)) (node (lf 499739) (lf 116558836432926) (lf 499739) (lf 499739)) (node (lf 14832803997) (lf 1130538755527983112) (lf 14832803997) (lf 14832803997)) (node (lf 3383707) (lf 738665111585325064) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 3244369) (lf 7674728317161321299980) (lf 11074117765)) (node (lf 1368103) (lf 7895981166252251250712) (lf 1107994367903858758) (lf 1368103)) (node (lf 12027736550504854511682) (lf 105564659515436) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 1130512368188047382) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980775231620) (lf 878296495538143256) (lf 9076734911060837531662) (lf 7527046286980775231620)) (node (lf 103915460010125) (lf 7527028272577902870556) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434573) (lf 116560312827956) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 17180262427) (lf 1974385) (lf 1974385))) (node (node (lf 117110136316053) (lf 878297596123529256) (lf 1098960780235833366) (lf 117110136316053)) (node (lf 11363716799950764670996) (lf 7084324430306089467934) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 53332287348761) (lf 9298122900026426048596) (lf 53332287348761) (lf 53332287348761)) (node (lf 135805122822326) (lf 1130538762238869612) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1946329101) (lf 1135012670153392192) (lf 1044926379995103270) (lf 1946329101)) (node (lf 1466539) (lf 8855211866882985787432) (lf 1466539) (lf 1466539)) (node (lf 6510288977) (lf 1130517865075179532) (lf 6510288977) (lf 6510288977)) (node (lf 3178789) (lf 1098953083654111240) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 1107962482066653196) (lf 9597689991)) (node (lf 1384489) (lf 8264952076524132401176) (lf 1153051260938453072) (lf 1384489)) (node (lf 15637979273) (lf 131952938975276) (lf 15637979273) (lf 15637979273)) (node (lf 15906726091) (lf 90170356072484) (lf 15906726091) (lf 15906726091))) (node (node (lf 122893) (lf 13087473688) (lf 1153003977911222292) (lf 122893)) (node (lf 91277957943850287122169894) (lf 7527082315773431414812) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839167571) (lf 9298167919530025418806) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363565) (lf 140754334285892) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 84023517438318590189256710) (lf 810742501865848876) (lf 882795691481890852) (lf 84023517438318590189256710)) (node (lf 11437512784544503578646) (lf 9297942726354516951070) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827037) (lf 129752774959212) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675347516) (lf 7674476113383164837896) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 855771350710796430) (lf 1135023665269669972) (lf 1107993268392067120) (lf 855771350710796430)) (node (lf 12953559213) (lf 100066832859176) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 747682759824424974) (lf 1925351) (lf 1925351)) (node (lf 3408175) (lf 1153049057083326472) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1153002877862707212) (lf 1335429)) (node (lf 532505) (lf 7526974227183351070744) (lf 17180590128) (lf 532505)) (node (lf 12819292319) (lf 9298113868637915480104) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 140754333843470) (lf 6778560549) (lf 6778560549))) (node (node (lf 11342651529) (lf 3457393) (lf 738668407435853838) (lf 11342651529)) (node (lf 15637749925) (lf 1080947480969461784) (lf 1153056760107286632) (lf 15637749925)) (node (lf 100344237589254090412032012) (lf 8265096203806836424750) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 137999850078246) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3422740499) (lf 1080953531236483100) (lf 1153051256911921172) (lf 3422740499)) (node (lf 4362477615) (lf 9298077833243826683932) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653364932) (lf 131954281152576) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16309182643) (lf 1071971068778758224) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026205551489900690) (lf 1080959579020197934) (lf 8781587017975575740452) (lf 7896026205551489900690)) (node (lf 12282306713) (lf 8855355976573503766558) (lf 12282306713) (lf 12282306713)) (node (lf 6241820749) (lf 1130517864806744072) (lf 6241820749) (lf 6241820749)) (node (lf 1157563658807279808) (lf 5534689829625983565832) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 8707610877302113878028) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 6641584554839210524696) (lf 1153035866970128452) (lf 88255274414891845003001860)) (node (lf 11953868503918561476612) (lf 7084360466799689891884) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274535) (lf 1130534358286712852) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 3441021) (lf 1071934784022118414) (lf 42334217805837)) (node (lf 26941055082509) (lf 7084261378811794538524) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 8265006135112823734324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856929839) (lf 10402594864) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 83418980840614172431630340) (lf 107212987547678) (lf 1107967979624464406) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 9298239962830412316700) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 138552156323916) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135041812513849524) (lf 1062977065811017832) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10268893333) (lf 13087703092) (lf 91265371078694) (lf 10268893333)) (node (lf 352283) (lf 8855446048566051340318) (lf 352283) (lf 352283)) (node (lf 1826911) (lf 698139315498287116) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 747672308155727880) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 891789697939456012) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 6641611576436974796824) (lf 9076897071433748742214) (lf 88859811120685952352403462)) (node (lf 15503909063) (lf 8855355984270085161004) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 1062934734277804054) (lf 1908841) (lf 1908841))) (node (node (lf 5301854223) (lf 878307490654584856) (lf 140747018534926) (lf 5301854223)) (node (lf 1062952877763674276) (lf 92369446043676) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7583965263) (lf 123157382692916) (lf 7583965263) (lf 7583965263)) (node (lf 62129856913489) (lf 1130512371275055172) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136283269) (lf 918841537642201128) (lf 1153049058022850582) (lf 117110136283269)) (node (lf 99517816152213) (lf 8855211861385427648542) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385241) (lf 9298239993616737894484) (lf 5973385241) (lf 5973385241)) (node (lf 7986815065) (lf 1130538762373087342) (lf 7986815065) (lf 7986815065))) (node (node (lf 121508719730837) (lf 954875284275494988) (lf 9003056034351061729318) (lf 121508719730837)) (node (lf 2056347) (lf 783718699374067752) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942032) (lf 1130531059214909452) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162407) (lf 1153030365385375752) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3490145) (lf 8781713105571002810380) (lf 10134610055)) (node (lf 26940786663433) (lf 100065759117336) (lf 1062977062656868440) (lf 26940786663433)) (node (lf 1044949476048404616) (lf 7084369475098456277038) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15772246187) (lf 1062939682415673380) (lf 15772246187) (lf 15772246187))) (node (node (lf 3288457225) (lf 878294296783290396) (lf 1153011674492731412) (lf 3288457225)) (node (lf 96218744414351) (lf 98966515908636) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309215443) (lf 918839882334961728) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363537) (lf 1130531063107223622) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118207768879251) (lf 918841537910636588) (lf 1044925280483147812) (lf 118207768879251)) (node (lf 12819292327) (lf 8264952079822667284510) (lf 12819292327) (lf 12819292327)) (node (lf 1810587) (lf 1130481580922486792) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 8781280757807751200776) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140077751713934) (lf 14362894422) (lf 1071965570347876400) (lf 8191210140077751713934)) (node (lf 12685058205) (lf 8265006128515753967656) (lf 12685058205) (lf 12685058205)) (node (lf 1990891) (lf 882790748645785614) (lf 1990891) (lf 1990891)) (node (lf 3375413) (lf 9076897037348888281096) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1153003977374351372) (lf 1335431)) (node (lf 10625756967207314882584) (lf 8855139800492854706200) (lf 1108013059601662000) (lf 10625756967207314882584)) (node (lf 1441187619047702576) (lf 117659019165736) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241445) (lf 1130494775867523092) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3375481) (lf 8781388847497343172622) (lf 9597722763)) (node (lf 3154485291) (lf 116558433779736) (lf 9076897093423981297774) (lf 3154485291)) (node (lf 130305886871749) (lf 117659421818926) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 1130533259983028262) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013723795) (lf 10940022812) (lf 7305649325995941199894) (lf 12013723795)) (node (lf 3288703017) (lf 10469621788) (lf 3288703017) (lf 3288703017)) (node (lf 9003002017000365523092) (lf 1008918473160114252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566549) (lf 140751447654427) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 11678277678) (lf 1062939679261392932) (lf 1253401)) (node (lf 12953395353) (lf 1008893184392675358) (lf 12953395353) (lf 12953395353)) (node (lf 6241755165) (lf 1130531058946473992) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 675614714117668872) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 936825693676109836) (lf 2483200005)) (node (lf 99517413499013) (lf 8264898033328603856920) (lf 9076861041537218084932) (lf 99517413499013)) (node (lf 15369609413) (lf 8855247897879028072492) (lf 15369609413) (lf 15369609413)) (node (lf 6912794663) (lf 747682760361295894) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049477) (lf 3383707) (lf 7674737325460087685134) (lf 95118293049477)) (node (lf 90671650296583557193433100) (lf 8264852999531353325596) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 61028331806791) (lf 8265060178308352278580) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192090799) (lf 129752774836272) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626131) (lf 1008913529518686238) (lf 8560181045397803286550) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 6420223629252828135454) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951382) (lf 1008923970718318670) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986896983) (lf 1108013062084804712) (lf 7986896983) (lf 7986896983))) (node (node (lf 1269787) (lf 12215148598) (lf 1098969576328527910) (lf 1269787)) (node (lf 1548467) (lf 131951999451166) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 747682759690207244) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 9002758780282980319240) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543577607) (lf 3211609) (lf 8707800028486463782924) (lf 1543577607)) (node (lf 127004935774343) (lf 8264925054926368129048) (lf 140751447720016) (lf 127004935774343)) (node (lf 14027382981) (lf 8855392013067104190508) (lf 14027382981) (lf 14027382981)) (node (lf 16175145191) (lf 140754333909014) (lf 16175145191) (lf 16175145191))) (node (node (lf 96217938911367) (lf 963877532842246168) (lf 9003083042754686468110) (lf 96217938911367)) (node (lf 1062952877763625100) (lf 8855211860285916020764) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7584096337) (lf 8265006136212335362102) (lf 7584096337) (lf 7584096337)) (node (lf 62129722695729) (lf 1044942876092203076) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7822230218758660702340) (lf 1008898686447255592) (lf 9076897045045469675542) (lf 7822230218758660702340)) (node (lf 12148056213) (lf 6715398556030482104350) (lf 12148056213) (lf 12148056213)) (node (lf 761931) (lf 9298167937122211463254) (lf 761931) (lf 761931)) (node (lf 206716105719896) (lf 140754334679156) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 990895282651873428) (lf 1080976073842098252) (lf 1153052357631524902) (lf 990895282651873428)) (node (lf 8389140541) (lf 95668786282536) (lf 8389140541) (lf 8389140541)) (node (lf 140752589668560) (lf 1130534357749841932) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408169) (lf 9002947931467330224136) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 9076870017950147264524) (lf 13355901063)) (node (lf 57727649128485) (lf 7896071238244798824472) (lf 140753058463832) (lf 57727649128485)) (node (lf 5302231115) (lf 7896071250339426730030) (lf 5302231115) (lf 5302231115)) (node (lf 62129722662957) (lf 1130538757407031332) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5436219407) (lf 878297595318222876) (lf 81369766428692) (lf 5436219407)) (node (lf 855780147877691534) (lf 100066027552796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 1080969471202017344) (lf 1744981) (lf 1744981)) (node (lf 141303419314385) (lf 1130534361642156102) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 100615582834823) (lf 1080958479508570156) (lf 1107975676205858852) (lf 100615582834823)) (node (lf 16577388711) (lf 8264961087021922041886) (lf 16577388711) (lf 16577388711)) (node (lf 1826971) (lf 1130485978969063432) (lf 1826971) (lf 1826971)) (node (lf 141304224653501) (lf 6124958618387998687240) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6509813789) (lf 15033983072) (lf 114355115524144) (lf 6509813789)) (node (lf 16980091037) (lf 918826688195428392) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 1130517865209397262) (lf 1990819) (lf 1990819)) (node (lf 3506485) (lf 6051171644292049518604) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597579) (lf 3260741) (lf 738667310608580620) (lf 1597579)) (node (lf 1368227) (lf 6641539518842936737816) (lf 1108015258624950320) (lf 1368227)) (node (lf 565315) (lf 9298239969427482083368) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1130512368053829652) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3473785) (lf 7674593210272011567118) (lf 13624270987)) (node (lf 15772000427) (lf 8855446045267516456984) (lf 15772000427) (lf 15772000427)) (node (lf 114912724033677) (lf 131953073193006) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127393965) (lf 1130538757541249062) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 774708756708950046) (lf 1153011674626949142) (lf 1220629)) (node (lf 7583703085) (lf 9298113862040845713436) (lf 7583703085) (lf 7583703085)) (node (lf 48934106488855) (lf 8265096220299510841420) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576213) (lf 138004279394392) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1677910025) (lf 954870335466537012) (lf 9003056033251550101540) (lf 1677910025)) (node (lf 105565331456152) (lf 7896161313535881281566) (lf 105565331456152) (lf 105565331456152)) (node (lf 16980386013) (lf 1130534357481406472) (lf 16980386013) (lf 16980386013)) (node (lf 3416479) (lf 1153003977105915912) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 1071933684510490636) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 6641602569237720039448) (lf 1153035867104346182) (lf 8412526040113757855906)) (node (lf 15369543813) (lf 100067101294636) (lf 15369543813) (lf 15369543813)) (node (lf 15638257831) (lf 137998776008726) (lf 15638257831) (lf 15638257831))) (node (node (lf 774704907278172292) (lf 734173610880778264) (lf 8560226076996030562318) (lf 774704907278172292)) (node (lf 90673421238059478307602444) (lf 6346436651858344083484) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929465358) (lf 1008905279020580916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317913796782) (lf 134150821412912) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339658901) (lf 10940039198) (lf 9076734915458884042774) (lf 99516339658901)) (node (lf 11363464594523139899412) (lf 8264898036627138740254) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 53332287348821) (lf 15033172046) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805928259798) (lf 1130534364192292972) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1302683) (lf 1008911880586788928) (lf 8781541983078813581350) (lf 1302683)) (node (lf 1564851) (lf 7084324435803647606824) (lf 1564851) (lf 1564851)) (node (lf 14967038111) (lf 1130511268005314572) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 74772696662024) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3440987) (lf 1153035863212032012) (lf 4764852231)) (node (lf 8486322024707362447522) (lf 7527082313574408159256) (lf 1153049061915164752) (lf 8486322024707362447522)) (node (lf 14027382921) (lf 117659287601196) (lf 14027382921) (lf 14027382921)) (node (lf 16175145129) (lf 137999715532836) (lf 16175145129) (lf 16175145129))) (node (node (lf 95668115988618) (lf 1080971123154092056) (lf 1153055654555844622) (lf 95668115988618)) (node (lf 61026184060943) (lf 8855220867485170778140) (lf 61026184060943) (lf 61026184060943)) (node (lf 132506252353741) (lf 112162400469046) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510795824) (lf 1130534361507938372) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 30238650343447) (lf 1135014319756378152) (lf 7674593222366639472676) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 7822203200455068467230) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778267) (lf 131956428636256) (lf 778267) (lf 778267)) (node (lf 2056435) (lf 6051162634893771505672) (lf 2056435) (lf 2056435))) (node (node (lf 2080563215) (lf 138551552344142) (lf 936856480001851440) (lf 2080563215)) (node (lf 4094009373) (lf 8264952085320225423400) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 698139315632504846) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 1071931485487562760) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2751668233) (lf 3244397) (lf 666610813397794830) (lf 2751668233)) (node (lf 10920940892388331913224) (lf 105563317338136) (lf 1108019656671527000) (lf 10920940892388331913224)) (node (lf 1053954476615417994) (lf 8265060175009817395246) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 137999849750566) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 401421) (lf 878307490923020316) (lf 1098959680723877908) (lf 401421)) (node (lf 1071961176664227982) (lf 8265006121918684200988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 9298113881832055013440) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011597586640) (lf 114359611883600) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 118208171532435) (lf 11544059948) (lf 9002893903664964468772) (lf 118208171532435)) (node (lf 135802505322663) (lf 864777995108745246) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056395) (lf 1130494775062216712) (lf 2056395) (lf 2056395)) (node (lf 9335178535360133824700) (lf 7674485120582419595272) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 794655) (lf 16107724912) (lf 1098992666072973360) (lf 794655)) (node (lf 4362592287) (lf 9298077839840896450600) (lf 4362592287) (lf 4362592287)) (node (lf 7852597349) (lf 1130531059349127182) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 639588118806249484) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 1106053) (lf 3506491) (lf 666609716570521612) (lf 1106053)) (node (lf 532509) (lf 6346382606463792283672) (lf 130849266401328) (lf 532509)) (node (lf 12953575599) (lf 7896161319033439420456) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 1130534357884059662) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001325701) (lf 3309935) (lf 9076473702282449567758) (lf 92919001325701)) (node (lf 15637749927) (lf 112160387203096) (lf 1153051262549065832) (lf 15637749927)) (node (lf 44535388872717) (lf 1080959575597367342) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 936839992360697894) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5436219401) (lf 963877533110681628) (lf 9003056024455457079316) (lf 5436219401)) (node (lf 62125695688749) (lf 7896125283639350624284) (lf 62125695688749) (lf 62125695688749)) (node (lf 134705007206597) (lf 8855446067257749012544) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662515) (lf 1130533262801600592) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782145159) (lf 918841538044854318) (lf 936838888352776228) (lf 118209782145159)) (node (lf 12282405017) (lf 105563719991326) (lf 12282405017) (lf 12282405017)) (node (lf 6510321741) (lf 891797947497889800) (lf 6510321741) (lf 6510321741)) (node (lf 141304157569248) (lf 9002650693891923230728) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 872488965) (lf 3227975) (lf 747674507178983436) (lf 872488965)) (node (lf 55528894341157) (lf 8855148807692109463576) (lf 1108019656671526960) (lf 55528894341157)) (node (lf 1728707) (lf 8264925065921484406828) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 1130531059751780372) (lf 7449944167) (lf 7449944167))) (node (node (lf 3020136461) (lf 3375485) (lf 936826793187737614) (lf 3020136461)) (node (lf 1417261) (lf 6346391615862070296604) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 7527136372163099492404) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298226494919463764140) (lf 138001997414448) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46732801187861) (lf 864780749256523806) (lf 936831191234248726) (lf 46732801187861)) (node (lf 1466419) (lf 8855446047466539712540) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 8855446073854818779212) (lf 118211661586583) (lf 118211661586583)) (node (lf 134705544077493) (lf 135248185573464) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48929945329673) (lf 1135006073083625524) (lf 1153055656032239652) (lf 48929945329673)) (node (lf 516147) (lf 8265105202209998159902) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 140747891343368) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 8560027915313891016712) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 882782498684698636) (lf 13221601413)) (node (lf 30239724216359) (lf 8264916047727113371672) (lf 9076843028238220197958) (lf 30239724216359)) (node (lf 12027664488512300269574) (lf 7822338316140471222316) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 137998776336406) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828892453707908) (lf 783715955561054232) (lf 1153035863346249742) (lf 918828892453707908)) (node (lf 130304812884133) (lf 7822176177757792567324) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465229) (lf 8855401024664405458996) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946281) (lf 17181138992) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339626117) (lf 810740302842593320) (lf 1107967979624792086) (lf 99516339626117)) (node (lf 12148170917) (lf 7527046288075924013086) (lf 12148170917) (lf 12148170917)) (node (lf 5973401625) (lf 117661971955796) (lf 5973401625) (lf 5973401625)) (node (lf 1112522164304265398) (lf 140754334613612) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85837127663780156267462668) (lf 12886237248) (lf 1098969576328855590) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 9297933724652820332584) (lf 2056371) (lf 2056371)) (node (lf 12986944728738600517712) (lf 85221547114508) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195173) (lf 1107960283043069960) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 140746884317196) (lf 10134560903)) (node (lf 26940786663461) (lf 98966247473176) (lf 9076870055333542608976) (lf 26940786663461)) (node (lf 15638077577) (lf 138550008840236) (lf 15638077577) (lf 15638077577)) (node (lf 15906726059) (lf 137999715860516) (lf 15906726059) (lf 15906726059))) (node (node (lf 3288457229) (lf 734173611149213724) (lf 738671705970737172) (lf 3288457229)) (node (lf 91277957880799342247591950) (lf 7822230220953321111580) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14430150867) (lf 123157516910646) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107217) (lf 1130517868967493702) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84023517546404981246148614) (lf 864785697394393132) (lf 891802890870849572) (lf 84023517546404981246148614)) (node (lf 12282388647) (lf 95668115193886) (lf 12282388647) (lf 12282388647)) (node (lf 1810643) (lf 698134917183275016) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675216444) (lf 630578720528236552) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 999886538786652302) (lf 1135023667417153620) (lf 140750642249776) (lf 999886538786652302)) (node (lf 12953559197) (lf 7527136365566029725736) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 1130494775464869902) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 9076861008551869251592) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 675616913140924428) (lf 1597573)) (node (lf 794649) (lf 7822122132363240767512) (lf 1062977062656868400) (lf 794649)) (node (lf 12819226783) (lf 116559507521576) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 698140415546802196) (lf 15906709733) (lf 15906709733))) (node (node (lf 756688309476966532) (lf 3482023) (lf 7305649321597894688782) (lf 756688309476966532)) (node (lf 128104447385737) (lf 10201186328) (lf 9076870070726705397868) (lf 128104447385737)) (node (lf 100344827939109294114947084) (lf 8855392014166615818286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 1044926383417786406) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 1080971123422527516) (lf 9076897043945958047764) (lf 10134659219)) (node (lf 62126769446959) (lf 112160655638556) (lf 62126769446959) (lf 62126769446959)) (node (lf 990909030104334484) (lf 138551351017536) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9224480056519836713138) (lf 1130534362313244752) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026202252887867526) (lf 1080971124630487086) (lf 9002947946860493013028) (lf 7896026202252887867526)) (node (lf 12953493673) (lf 9298077834343338311710) (lf 12953493673) (lf 12953493673)) (node (lf 8389369941) (lf 85221278679048) (lf 8389369941) (lf 8389369941)) (node (lf 141303352131776) (lf 666607517547266056) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 9076545758776975998988) (lf 1409392645)) (node (lf 99517413531813) (lf 7084306412609045069848) (lf 1107993268392230980) (lf 99517413531813)) (node (lf 11953940561512599404548) (lf 7527082324569524437036) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927751) (lf 1130537656821645332) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049483) (lf 3473789) (lf 1098956382188994574) (lf 95118293049483)) (node (lf 59926672416805) (lf 7526983236581629083676) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132620) (lf 9298023803242437673012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856897071) (lf 16845045808) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 86321931657363) (lf 954870333990141982) (lf 140747555078166) (lf 86321931657363)) (node (lf 16308936883) (lf 131951865233436) (lf 16308936883) (lf 16308936883)) (node (lf 135804116066455) (lf 963886874261880910) (lf 135804116066455) (lf 135804116066455)) (node (lf 1103514964915290292) (lf 1130533264412213352) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268893321) (lf 864791194952532022) (lf 1044926379994775590) (lf 10268893321)) (node (lf 1007659) (lf 9298167906335885885470) (lf 1007659) (lf 1007659)) (node (lf 6510338135) (lf 1130484879725854732) (lf 6510338135) (lf 6510338135)) (node (lf 3293449) (lf 7674593206973476683784) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7231862348606289805445) (lf 3408215) (lf 9076689873965052117004) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 6715398552731947221016) (lf 1071971067906162768) (lf 100617059377319)) (node (lf 14430036103) (lf 112161729380396) (lf 14430036103) (lf 14430036103)) (node (lf 7584161895) (lf 1071941933532561430) (lf 7584161895) (lf 7584161895))) (node (node (lf 5301985295) (lf 918841536568459288) (lf 8781695092272004923406) (lf 5301985295)) (node (lf 1062944631225090188) (lf 7527046286976412385308) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 9298239976024551850036) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 936856485035114564) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6641530511650192507012) (lf 107213658636328) (lf 9076861016248450646038) (lf 6641530511650192507012)) (node (lf 134702322573461) (lf 9297933719155262193694) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288921) (lf 131955623329876) (lf 6510288921) (lf 6510288921)) (node (lf 7852597337) (lf 1108019656671526939) (lf 7852597337) (lf 7852597337))) (node (node (lf 121508719730829) (lf 963882483530252364) (lf 1153049059096592422) (lf 121508719730829)) (node (lf 9224227824150015983770) (lf 7895990182247599030312) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709958095056) (lf 1062934733606715404) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211559) (lf 936823495189987336) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 9003074034455920082956) (lf 11208351879)) (node (lf 57727649128487) (lf 7527136356769936703512) (lf 1071984262045827160) (lf 57727649128487)) (node (lf 127556637982856) (lf 8264961095818015064110) (lf 127556637982856) (lf 127556637982856)) (node (lf 9224444023324234301610) (lf 1130533259848810532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435940873) (lf 774708756574732316) (lf 9002758786880050085908) (lf 5435940873)) (node (lf 131403384971407) (lf 7084369465202851627036) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 8265060184905422045248) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 1062958374113345606) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87421443301511) (lf 94568939372588) (lf 1062939679261065252) (lf 87421443301511)) (node (lf 12819292311) (lf 9297969747952281223198) (lf 12819292311) (lf 12819292311)) (node (lf 1827027) (lf 698139315229851656) (lf 1827027) (lf 1827027)) (node (lf 141304224719069) (lf 9002641686692668473352) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2080612377) (lf 1135030262339436640) (lf 1098987168514752560) (lf 2080612377)) (node (lf 16980091061) (lf 8855301938875533361192) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 1130511268139532302) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 1153055654153191432) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 6125057699778824273932) (lf 1597575)) (node (lf 303139) (lf 85772107743256) (lf 140753058463792) (lf 303139)) (node (lf 17248559295) (lf 8855446054063609479208) (lf 17248559295) (lf 17248559295)) (node (lf 16443613413) (lf 85222083657748) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3408249) (lf 1153011674090078222) (lf 11476770955)) (node (lf 7181033515) (lf 8265105198911463276568) (lf 1153056760509939822) (lf 7181033515)) (node (lf 112713566560397) (lf 8855446057362144362542) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 1071947981182058534) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161207443) (lf 13087506460) (lf 7674584207470803320854) (lf 14161207443)) (node (lf 62125695672361) (lf 7896161312436369653788) (lf 62125695672361) (lf 62125695672361)) (node (lf 1098999269653250196) (lf 1080976068271784012) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389566517) (lf 140751448268880) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910037) (lf 13087653934) (lf 1098968476817227812) (lf 1677910037)) (node (lf 105565331554472) (lf 1080950779504345118) (lf 105565331554472) (lf 105565331554472)) (node (lf 8389369885) (lf 1062934733338279944) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 675614716802023432) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3539277) (lf 76971719917580) (lf 4630683653)) (node (lf 125906229502117) (lf 8855193843688383250456) (lf 9076870048736472842308) (lf 125906229502117)) (node (lf 13758931077) (lf 9297969755648862617644) (lf 13758931077) (lf 13758931077)) (node (lf 16040927463) (lf 82466593529878) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093893) (lf 116561319460899) (lf 891790797451083790) (lf 112710479093893)) (node (lf 90673421238059478307651620) (lf 8855148809891132719132) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 8855355988668131672116) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192058031) (lf 138004547862576) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670547) (lf 1080971123556745246) (lf 9002902903167637831702) (lf 117108525670547)) (node (lf 1482805) (lf 7084306415907579953182) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 1080981565829988430) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986798679) (lf 1130538761970434152) (lf 7986798679) (lf 7986798679))) (node (node (lf 237595) (lf 13087719478) (lf 1107976775717486630) (lf 237595)) (node (lf 1548459) (lf 138549069316126) (lf 1548459) (lf 1548459)) (node (lf 6375989279) (lf 85221546786828) (lf 6375989279) (lf 6375989279)) (node (lf 3162391) (lf 1153012773199069192) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 8781587004781436207116) (lf 2617319431)) (node (lf 100617059360903) (lf 9297942723055982067736) (lf 8707908152260916215888) (lf 100617059360903)) (node (lf 15637995717) (lf 116559775957036) (lf 15637995717) (lf 15637995717)) (node (lf 15638257833) (lf 747687708499165220) (lf 15638257833) (lf 15638257833))) (node (node (lf 783713206178758790) (lf 1008895936929988632) (lf 9076870019049658892302) (lf 783713206178758790)) (node (lf 1433647) (lf 94568469331996) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078771788) (lf 9298023804341949300790) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129722499121) (lf 1130531062973005892) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822230220957683957892) (lf 1080956280485314600) (lf 1153055655092715542) (lf 7822230220957683957892)) (node (lf 16443154597) (lf 7084333437505344225310) (lf 16443154597) (lf 16443154597)) (node (lf 761883) (lf 123159664394326) (lf 761883) (lf 761883)) (node (lf 206715971502168) (lf 140754334695542) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 990895282651873420) (lf 1135019267223158860) (lf 9076897053841562697766) (lf 990895282651873420)) (node (lf 4094074925) (lf 7527082322370501181480) (lf 4094074925) (lf 4094074925)) (node (lf 140752589652176) (lf 1130537656284774412) (lf 140752589652176) (lf 140752589652176)) (node (lf 3457321) (lf 9076734907762302648328) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13356032135) (lf 3228009) (lf 9076897039547911536652) (lf 13356032135)) (node (lf 57727112224777) (lf 8265006119719660945432) (lf 1071986461069115480) (lf 57727112224777)) (node (lf 15772262603) (lf 8265006131814288850990) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 140748495478820) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 106505) (lf 810737553593761820) (lf 1044916484390125588) (lf 106505)) (node (lf 1071961176664260774) (lf 7527136358968959959068) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610181) (lf 1135012667535769664) (lf 64327403610181) (lf 64327403610181)) (node (lf 1085498367919587536) (lf 1130537660177088582) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118207768879239) (lf 1080971124496269356) (lf 140748494602276) (lf 118207768879239)) (node (lf 16577388695) (lf 8855256897381701435422) (lf 16577388695) (lf 16577388695)) (node (lf 1728715) (lf 738675560167014408) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131196) (lf 639585917098639368) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 253977) (lf 1135039058432458864) (lf 1044949469739221040) (lf 253977)) (node (lf 1564735) (lf 7822338313941447966760) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 85221681332238) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522869) (lf 639588116121894924) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335443) (lf 3293509) (lf 8560027917512914272268) (lf 1335443)) (node (lf 1400995) (lf 7084261376612771282968) (lf 140753326932016) (lf 1400995)) (node (lf 581699) (lf 131952670539816) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 936833944576983060) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 3506553) (lf 8560036925811680657422) (lf 13624500363)) (node (lf 11745452171) (lf 9298167903037351002136) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 138550143057966) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368016167116) (lf 140754334040102) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 29139004497941) (lf 878296495940796446) (lf 747680004737122326) (lf 29139004497941)) (node (lf 4362477609) (lf 116558702215196) (lf 4362477609) (lf 4362477609)) (node (lf 65426915254295) (lf 8855392030659290234956) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576181) (lf 129752774836312) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5972893719) (lf 963877534721294388) (lf 1153049058962374692) (lf 5972893719)) (node (lf 105565197238424) (lf 8265096195010743402526) (lf 105565197238424) (lf 105565197238424)) (node (lf 15101304989) (lf 1098963530357309448) (lf 15101304989) (lf 15101304989)) (node (lf 3449251) (lf 6125057697579801018376) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 3490127) (lf 1098955282677366796) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 6715389545532692463640) (lf 1044943972181147718) (lf 8412490009117514285188)) (node (lf 117111747289221) (lf 7896071249239915102252) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 882790749182656534) (lf 16577847527) (lf 16577847527))) (node (node (lf 918820095354028164) (lf 878288798956634136) (lf 8707800029585975410702) (lf 918820095354028164)) (node (lf 95119232770189) (lf 6420223628153316507676) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929432590) (lf 12080234548) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131957436268718) (lf 138005084799024) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 117108525703317) (lf 13087522846) (lf 1153035863883120662) (lf 117108525703317)) (node (lf 11363716799950764785700) (lf 9297915704756752678942) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 5973401685) (lf 16107044942) (lf 5973401685) (lf 5973401685)) (node (lf 135805928259766) (lf 1099008061853302892) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1269907) (lf 1008913531800387648) (lf 8560226090190170095654) (lf 1269907)) (node (lf 1564843) (lf 7527046293573482151976) (lf 1564843) (lf 1564843)) (node (lf 123160269340830) (lf 891797947766325260) (lf 123160269340830) (lf 123160269340830)) (node (lf 3440927) (lf 1044909887320358920) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617434119) (lf 3473755) (lf 1044912086343942156) (lf 2617434119)) (node (lf 8486285992611741450374) (lf 810731501045317656) (lf 8781713142954398154832) (lf 8486285992611741450374)) (node (lf 15637995657) (lf 8855446056262632734764) (lf 15637995657) (lf 15637995657)) (node (lf 1080992019110461608) (lf 882795697320525860) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 95668115988614) (lf 1134996726496591896) (lf 1153056754067488782) (lf 95668115988614)) (node (lf 61026049810471) (lf 95667980976156) (lf 61026049810471) (lf 61026049810471)) (node (lf 16175079633) (lf 963870381587415094) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488242360368) (lf 1130537660042870852) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 47830836387863) (lf 11275624488) (lf 747687704002871332) (lf 47830836387863)) (node (lf 1499191) (lf 7895990176750040891422) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 138553498501216) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 6124949611188743929864) (lf 2056427) (lf 2056427))) (node (node (lf 86441664369572064459407374) (lf 1597518) (lf 1044942872669356080) (lf 86441664369572064459407374)) (node (lf 8389107757) (lf 9297969753449839362088) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 698140415144149006) (lf 1990885) (lf 1990885)) (node (lf 3506477) (lf 1098953083654438920) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9740061028098481635332) (lf 3309933) (lf 7674512145478718750734) (lf 9740061028098481635332)) (node (lf 11342766245) (lf 918817892102406168) (lf 140753863868504) (lf 11342766245)) (node (lf 1679437) (lf 8855355985369596788782) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 882796796832153638) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 663565) (lf 918823944650850332) (lf 140747420860436) (lf 663565)) (node (lf 8781505959233624260750) (lf 8855301932278463594524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632900) (lf 116561118134336) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 138002668650576) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145171) (lf 13087637548) (lf 7674737337554715590692) (lf 118209782145171)) (node (lf 135801968320663) (lf 7822284265248361283614) (lf 135801968320663) (lf 135801968320663)) (node (lf 1663131) (lf 85221278351368) (lf 1663131) (lf 1663131)) (node (lf 141304224686305) (lf 639585919782993928) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6510092319) (lf 16912769148) (lf 1107999865461932080) (lf 6510092319)) (node (lf 4228309039) (lf 112161460944936) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 1062934733740933134) (lf 7047258181) (lf 7047258181)) (node (lf 3522871) (lf 8781289767206029213708) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 1138821) (lf 3350935) (lf 9002677717688710758412) (lf 1138821)) (node (lf 794653) (lf 6420169582758764707864) (lf 134148203937840) (lf 794653)) (node (lf 12953575583) (lf 8265096200508301541416) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 1130538755930636302) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268778629) (lf 3375473) (lf 1153003977508569102) (lf 10268778629)) (node (lf 128104447402121) (lf 963853888912998424) (lf 1153052362060709992) (lf 128104447402121)) (node (lf 59928820162573) (lf 1135002771931119662) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 1130517866820010022) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 663601) (lf 1008895937198424092) (lf 9076843000750429503508) (lf 663601)) (node (lf 3288719401) (lf 8265060165114212745244) (lf 3288719401) (lf 3288719401)) (node (lf 121510330671253) (lf 9298167925027583557696) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880275) (lf 1071971067906097179) (lf 16577880275) (lf 16577880275))) (node (node (lf 6715326495144419672198) (lf 107214061289518) (lf 8560226089090658467876) (lf 6715326495144419672198)) (node (lf 12953510057) (lf 7896125284738862252062) (lf 12953510057) (lf 12953510057)) (node (lf 8389402717) (lf 1130512367248523272) (lf 8389402717) (lf 8389402717)) (node (lf 141304157569216) (lf 9076437670186895654920) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 1409359877) (lf 3260743) (lf 7674593209172499939340) (lf 1409359877)) (node (lf 88255274414894044227608610) (lf 9297870665461944008728) (lf 140753863868464) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 8855220876281263800364) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 1062934734143586324) (lf 7986815079) (lf 7986815079))) (node (node (lf 5167620109) (lf 3391869) (lf 78071231545358) (lf 5167620109)) (node (lf 26941055131685) (lf 6420178592157042720796) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 864790089736650804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007367613317292) (lf 114359611818032) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46732801122309) (lf 878307491057238046) (lf 82469278056470) (lf 46732801122309)) (node (lf 3691421747) (lf 9298167905236374257692) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164759) (lf 123158993305676) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041812513980628) (lf 138005219033176) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5972893705) (lf 1135014320561684532) (lf 891803990382477350) (lf 5972893705)) (node (lf 516139) (lf 8855401012569777553438) (lf 516139) (lf 516139)) (node (lf 14832738461) (lf 140754333794312) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 9002749773083725561864) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 8707745985290935238668) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 8855211858086892765208) (lf 9076861042636729712710) (lf 88859811084653856798556166)) (node (lf 12027736546106338197510) (lf 7896125292435443646508) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 1044920335768289302) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 810737553325326360) (lf 1071934784022446094) (lf 1171471)) (node (lf 130303739076749) (lf 8264898035527627112476) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 117659824472116) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 17181925424) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108525670533) (lf 878300894658461736) (lf 140747555405846) (lf 117108525670533)) (node (lf 12148170901) (lf 7895981169550786134046) (lf 12148170901) (lf 12148170901)) (node (lf 6510288981) (lf 9298167936022699835476) (lf 6510288981) (lf 6510288981)) (node (lf 7986913385) (lf 1130537662861443182) (lf 7986913385) (lf 7986913385))) (node (node (lf 103914386137229) (lf 13087801408) (lf 1107976775717814310) (lf 103914386137229)) (node (lf 1400987) (lf 94569274638376) (lf 1400987) (lf 1400987)) (node (lf 141302345490641) (lf 137998105247756) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309861) (lf 140746615554056) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 8707908114877520871436) (lf 11208302727)) (node (lf 22542605918217) (lf 8264961083723387158552) (lf 9076897076931306881104) (lf 22542605918217)) (node (lf 127557309087940) (lf 8264952088618760306734) (lf 127557309087940) (lf 127557309087940)) (node (lf 16040943819) (lf 1044925283906158628) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435940877) (lf 878288799225069596) (lf 7674584206371291693076) (lf 5435940877)) (node (lf 91277957943850287122169870) (lf 8264952078723155656732) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309199059) (lf 131953610063926) (lf 16309199059) (lf 16309199059)) (node (lf 141303419363561) (lf 138001997561926) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 87421443301523) (lf 878307491996762156) (lf 936838887815643172) (lf 87421443301523)) (node (lf 12282388631) (lf 7822230222052832739358) (lf 12282388631) (lf 12282388631)) (node (lf 1810635) (lf 1130480481410842632) (lf 1810635) (lf 1810635)) (node (lf 14020088513050138345532) (lf 8559919828922833928200) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 999903581552459926) (lf 1080981571400237142) (lf 936857579513495600) (lf 999903581552459926)) (node (lf 16980123837) (lf 864783492666884136) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 85221681004558) (lf 1892547) (lf 1892547)) (node (lf 3522863) (lf 1153051256106614792) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 7674521151578461880332) (lf 1138823)) (node (lf 6510092313) (lf 7895909108658213191704) (lf 1071984262045827120) (lf 6510092313)) (node (lf 1581121) (lf 8265105207707556298792) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 738675560972320788) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3506545) (lf 7674584203072756809742) (lf 1138699)) (node (lf 15637749897) (lf 7896161310237346398232) (lf 1153052362329145452) (lf 15637749897)) (node (lf 114912724082885) (lf 116559910174766) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091597) (lf 1130531060959739942) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12013707411) (lf 1134996726765027356) (lf 1153055654958497812) (lf 12013707411)) (node (lf 7583703087) (lf 1008892084881047580) (lf 7583703087) (lf 7583703087)) (node (lf 1098999269653364884) (lf 954875276826361932) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007157) (lf 1130537660848177232) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551489900678) (lf 1135002774548742190) (lf 9076734923155465437220) (lf 7896026205551489900678)) (node (lf 12953493657) (lf 112160789856286) (lf 12953493657) (lf 12953493657)) (node (lf 6241820701) (lf 137997836812296) (lf 6241820701) (lf 6241820701)) (node (lf 1157563658807279808) (lf 9002677715489687502856) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 882782497342357516) (lf 2483134469)) (node (lf 95119098552453) (lf 7822176175558769311768) (lf 9003056050843736145988) (lf 95119098552453)) (node (lf 11953940565910645915652) (lf 7822230229749414133804) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927719) (lf 1130538756333289492) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093899) (lf 3506557) (lf 1107963581577953294) (lf 112710479093899)) (node (lf 59926672416781) (lf 711654508266242076) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854107422429315212) (lf 105565196386356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856700463) (lf 127553751547952) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516071190675) (lf 963877533244899358) (lf 1153029266813255702) (lf 99516071190675)) (node (lf 12282388627) (lf 138548935098396) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 1080980466318344270) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1135041811574325428) (lf 1130534363923857512) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10268876937) (lf 963870386754863158) (lf 1062940778772693030) (lf 10268876937)) (node (lf 94905178124558540946620442) (lf 123155906297886) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338127) (lf 738675560435449868) (lf 6510338127) (lf 6510338127)) (node (lf 3326217) (lf 747672310840082440) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3424599) (lf 936825694213242892) (lf 1105927)) (node (lf 127005338443943) (lf 7084333434206809341976) (lf 1098992666073038928) (lf 127005338443943)) (node (lf 15503777927) (lf 1008900880974069804) (lf 15503777927) (lf 15503777927)) (node (lf 7584161833) (lf 1098963531296833558) (lf 7584161833) (lf 7584161833))) (node (node (lf 43433863667727) (lf 954852741401444376) (lf 9076861011850404134926) (lf 43433863667727)) (node (lf 1062952877763674252) (lf 7895981168451274506268) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223437) (lf 131953475846196) (lf 6510223437) (lf 6510223437)) (node (lf 62129856716849) (lf 1130517868833275972) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822122132367603810436) (lf 954870334661230632) (lf 1153051257046138902) (lf 7822122132367603810436)) (node (lf 12685058213) (lf 94568603549726) (lf 12685058213) (lf 12685058213)) (node (lf 12691792317210438565912) (lf 138552693194836) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 206716105818216) (lf 1108019657007087732) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 846763051944411276) (lf 1008918479804039244) (lf 9076861025044543668262) (lf 846763051944411276)) (node (lf 4362575925) (lf 8264925063722461151272) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668572) (lf 1130533258238197772) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309863) (lf 8560226073697495678984) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 9076861010750892507148) (lf 13355835527)) (node (lf 57727112241161) (lf 864774696573861912) (lf 1099005860212703320) (lf 57727112241161)) (node (lf 127557309087880) (lf 100067235512366) (lf 127557309087880) (lf 127557309087880)) (node (lf 1941613) (lf 1098968479434702884) (lf 1941613) (lf 1941613))) (node (node (lf 401423) (lf 878296495806578716) (lf 891794094777827348) (lf 401423)) (node (lf 131404458746023) (lf 7896026204447548293148) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309182611) (lf 112163071557696) (lf 16309182611) (lf 16309182611)) (node (lf 132507057856721) (lf 1130533262130511942) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 100615985504407) (lf 107213927071788) (lf 1071946878650023972) (lf 100615985504407)) (node (lf 16577454263) (lf 98966650126366) (lf 16577454263) (lf 16577454263)) (node (lf 1827019) (lf 1130484879457419272) (lf 1827019) (lf 1827019)) (node (lf 141304224719037) (lf 9076428662987640897544) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 253981) (lf 1135030264486920288) (lf 1107994367903711280) (lf 253981)) (node (lf 12684992669) (lf 9298023796645367906344) (lf 12684992669) (lf 12684992669)) (node (lf 1925283) (lf 1130512367651176462) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 1153056753664835592) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 738667307924226060) (lf 1204363)) (node (lf 319523) (lf 6198817661073102192664) (lf 1071986461069115440) (lf 319523)) (node (lf 17248559293) (lf 9298167911833444024360) (lf 17248559293) (lf 17248559293)) (node (lf 15906676933) (lf 137998641790996) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 3424633) (lf 747675606690611214) (lf 13624254603)) (node (lf 11745468587) (lf 8855401009271242670104) (lf 1153056760912593012) (lf 11745468587)) (node (lf 130305886871693) (lf 9298167915131978907694) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 1130534359494672422) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161436819) (lf 756694358199435294) (lf 738672808166719510) (lf 14161436819)) (node (lf 4362477613) (lf 8265096193911231774748) (lf 4362477613) (lf 4362477613)) (node (lf 1761367) (lf 13690847308) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 140754334384208) (lf 7852433461) (lf 7852433461))) (node (node (lf 13745439023113) (lf 864790095440904244) (lf 1107975676206186532) (lf 13745439023113)) (node (lf 105565331554456) (lf 1134993975838097438) (lf 105565331554456) (lf 105565331554456)) (node (lf 15101305045) (lf 1130533257969762312) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 8781325793804024987656) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 1044912086343614476) (lf 4630814725)) (node (lf 125905692565637) (lf 92369177608216) (lf 936857580050448454) (lf 125905692565637)) (node (lf 15369674949) (lf 98967589650476) (lf 15369674949) (lf 15369674949)) (node (lf 16577798375) (lf 85222217875478) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835717) (lf 734172511369134104) (lf 9076689875064563744782) (lf 112711552835717)) (node (lf 90673421184014633310388236) (lf 9297870667660967264284) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 61028331806735) (lf 9298077846437966217268) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957436268774) (lf 130852286480432) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117110136283283) (lf 1134996726899245086) (lf 1153030366324899862) (lf 117110136283283)) (node (lf 29140480991253) (lf 756691604051656734) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553853078) (lf 14362001486) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986667575) (lf 140754334580840) (lf 7986667575) (lf 7986667575))) (node (node (lf 253979) (lf 918839888039215168) (lf 140748628820006) (lf 253979)) (node (lf 1548443) (lf 6420241649148895789096) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 137998104920076) (lf 15101321431) (lf 15101321431)) (node (lf 3277079) (lf 891787497708060680) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 9002947933666353479692) (lf 4764803079)) (node (lf 127005875364007) (lf 95667712540696) (lf 8781695128555888640080) (lf 127005875364007)) (node (lf 13356277897) (lf 8265105209906579554348) (lf 13356277897) (lf 13356277897)) (node (lf 16175145189) (lf 1130494776941264932) (lf 16175145189) (lf 16175145189))) (node (node (lf 86871016292486) (lf 1008913529116033048) (lf 1153052356020912142) (lf 86871016292486)) (node (lf 26941189316623) (lf 7084333436405832597532) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206733) (lf 105565330604086) (lf 15101206733) (lf 15101206733)) (node (lf 62129454063665) (lf 1062957274601717828) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822230220957885309060) (lf 1080971124227833896) (lf 1153056754604359702) (lf 7822230220957885309060)) (node (lf 16443154581) (lf 7527055295275178770462) (lf 16443154581) (lf 16443154581)) (node (lf 778323) (lf 131955757547606) (lf 778323) (lf 778323)) (node (lf 1024123) (lf 5239505895649074839560) (lf 1024123) (lf 1024123))) (node (node (lf 8117414155484147122316) (lf 13691805772) (lf 1153055656166457382) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 810740297138339880) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 1130538755796418572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391789) (lf 1153035862943596552) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 1153055654421626892) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 8855301930079440338968) (lf 1108015258624950360) (lf 57727649128457)) (node (lf 13758980235) (lf 8855301942174068244526) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 140754334023716) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3288440841) (lf 878301993364799516) (lf 1062930883168043028) (lf 3288440841)) (node (lf 1071952929991475342) (lf 7822284264148849655836) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972254741) (lf 12885540928) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153054011731837136) (lf 1130538759688732742) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 118209782161559) (lf 1135001675037114412) (lf 7674728330355460833316) (lf 118209782161559)) (node (lf 135801968418983) (lf 100066161770526) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056403) (lf 1130493675550572552) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345000124) (lf 7231763262812585050120) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6509813785) (lf 1135039060579942512) (lf 1062963868517138480) (lf 6509813785)) (node (lf 4362592311) (lf 8265060171711282511912) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 137998239465486) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 7305550241306580729868) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597587) (lf 3342661) (lf 8707601870102859120652) (lf 1597587)) (node (lf 1466531) (lf 711652309242986520) (lf 1099009158747635760) (lf 1466531)) (node (lf 1614019) (lf 138549740404776) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1130517865612050452) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 8781397854696597929998) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 123155503644696) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629957) (lf 8264961099116549947444) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167084) (lf 107762541953072) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46731190542357) (lf 783715955963707422) (lf 1153012774138593302) (lf 46731190542357)) (node (lf 7583703081) (lf 8265105201110486532124) (lf 7583703081) (lf 7583703081)) (node (lf 65426780905495) (lf 9298113888429124780108) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706483601589) (lf 138004547862616) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 48929945346057) (lf 1008905283517022260) (lf 9076861023945032040484) (lf 48929945346057)) (node (lf 516157) (lf 8855392005370522796062) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 1130537656016338952) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 738665108900970504) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 1107962482066325516) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 7084324427007554584600) (lf 1071965570348023878) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 8265006130714777223212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 1130511268676403222) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891447050372) (lf 756694357796782104) (lf 8781587005880947834894) (lf 918828891447050372)) (node (lf 130303739125925) (lf 6641584557038233780252) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 8265096207105371308084) (lf 1712209) (lf 1712209)) (node (lf 131957436235950) (lf 135250333057072) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 99516071190661) (lf 774711505823563816) (lf 1044917583902081046) (lf 99516071190661)) (node (lf 11363716799950764785684) (lf 92369580261406) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 48934106603545) (lf 16912449614) (lf 48934106603545) (lf 48934106603545)) (node (lf 135805928128694) (lf 1130537662727225452) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1269899) (lf 1080969474624847936) (lf 8781587019075087368230) (lf 1269899)) (node (lf 1564827) (lf 7895981175048344272936) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 1130512367516958732) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 1062924286098276360) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4764917767) (lf 3490139) (lf 1062926485121859596) (lf 4764917767)) (node (lf 8486322021408760414342) (lf 7822230218754297856024) (lf 9003074071839315427408) (lf 8486322021408760414342)) (node (lf 15638077637) (lf 9298167914032467279916) (lf 15638077637) (lf 15638077637)) (node (lf 7449976939) (lf 891802896575283236) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206178758790) (lf 1135014318682636312) (lf 675621311187435540) (lf 783713206178758790)) (node (lf 61026049777679) (lf 6715425576528734748700) (lf 61026049777679) (lf 61026049777679)) (node (lf 131956429430988) (lf 12214452278) (lf 131956429430988) (lf 131956429430988)) (node (lf 13577312604388730732592) (lf 1130538759554515012) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 47832447000599) (lf 783720904101576748) (lf 9002758795676143108132) (lf 47832447000599)) (node (lf 65424633159703) (lf 8264925058224903012382) (lf 65424633159703) (lf 65424633159703)) (node (lf 614427) (lf 138554572243056) (lf 614427) (lf 614427)) (node (lf 2072701) (lf 630578717843881992) (lf 2072701) (lf 2072701))) (node (node (lf 105014031999119) (lf 963886881576763476) (lf 1062957271447273520) (lf 105014031999119)) (node (lf 8389107741) (lf 98967321215016) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 738675560569667598) (lf 1876163) (lf 1876163)) (node (lf 3522861) (lf 1107960283043397640) (lf 3522861) (lf 3522861)))) (node (node (node (lf 92919001325703) (lf 3342701) (lf 675618012652552206) (lf 92919001325703)) (node (lf 92919941079177) (lf 7822338305145354944536) (lf 140753998102616) (lf 92919941079177)) (node (lf 59928551710789) (lf 954858784151945262) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824868412175078228012) (lf 1130511269750145062) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5436219405) (lf 918841536836894748) (lf 9002893894868871446548) (lf 5436219405)) (node (lf 26941189365801) (lf 9298023790048298139676) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762974726248130400632852) (lf 8265105220901695832128) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913395) (lf 1044949473161969744) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488007) (lf 810743601377476654) (lf 891802892078989348) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 8265006123018195828766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 137997836484616) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224686273) (lf 8559928836122088685576) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 237593) (lf 16913031292) (lf 140751447654448) (lf 237593)) (node (lf 4228309023) (lf 1008898681950814248) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 1130533258372415502) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 9076437672385918910476) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p38176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bc0719032a71b024c05e52b9837e06e405e525989ce1c323b9c6e30c2e115c2318461083e020c044808b257249649c6843f0d3a1dc43b9828305121adc2f4863d27761e042e6856d0b7216dc06e850f052e0b249ea82f308120e5c0c78149273e4f74078810709a2132c83f90af2146147c68853dda7624f6607790bb21721d3486053d58126035a9ddc7730ee21b8c9ea93bb27b14ec69d891f4a7b703c407e81071fe94f663ac82c9079a4f2c05e809305e603729e5c0ad253a043c0105399843a0a64010538da4b206e40de81bf271a00fc04180bd269a4f2a9c6d39927194f5e1c6839302994f5620a878ca7a718d435b53d1802617d29e7c633088f107422353cd8c7e1ada9e0c41d00c211229dfc3290799496692c84a325724f049df8463279a4e6c7e153cd8e9247cc07e9034a77f4f049df91f5094603f481b53cb876e0f1c16453c7843619042fa53c189464efc9e0939ca75f1af43d25259a77e1b8c9e392f1275e18d40839258a793228c3d353c78dc64bc49df9213278318d49d753bf89464ae437192f127824efc912874d24114efe9e093bf0e9a494407f9062a78b194412393c38d7a21c29e0c747277d1fa645087e8a77f4efc9d880fd20794efe08380fb20ad21069d38840a77b208445087a4a7770a5c06e53b98022005c06b53b78e8e3c429dac29705e54ece45588479132211a5cfcb1903de2e7a9d8d1fb0e8e47f29d7c6e30d6d4eb62fa875b0e0e15fa9cfd39f26ed4eae31a865ca7530fe4209489791561d443cec79d112d10b620d842c8887107422153a7914220829d2c207041a281a9d1c56b0afa12a29d0c21504514e7e10281ff14ed1d8e3ab8762a73b03ec0839050a73703d4081810120651d863ab8760a733040c0808ea6a71b4e346c453979c4606840ca8d9100ca391a9cad3951ae206546b653958342066c70653938eae0f643b1538d820e040c6be538b8eb64e2a95cc6e30c2a1dac34f869d0f0e1e141f18599271a173416085710ae6037497592b90e520d241e65391883617f4216538f834613dc548538d8f0e0f8c06e92eb052e1ca41aa82c8a7171c0c2bf5389852e026406a53878e461dda9c2c10d029d4e0e9be840d01b903060608007018920462058810a703167c21884a8a6ff0f7433d8766a6fb06ec0f3537b8b224abe33a92aea6f34c243de5377942607d455a5375942a4dce0fa8ab8a6e308349b7c20703f628029b6d36d1422081453a536d83fe082c57d536b8b4a1de20abc7590eee1de438086150be905460a8800902ad4da610c803d0c3a0d54144823ea6cf005c00885bb01ad1e5600187950f254d96333847aa6c7025c24880bea6c3005c04b818d0a4e15fa228c07308a14d7e0c6809303c51146210852d0c8611429aec21b06e20a1412f46278c4a189c86a535b8bfe08a29acc60f0cb94d5e32193558e024d4e1ba8740a6a30cc41e6534f821a06329a6c41f0432012c010534b8c2e127c21f4e019c0a38042bf481d90c220729a4c8a30f894d1e38087408f93043c1e647998f321f2204fc1bf013d21564418854a68b026c06b53438c7e191c17a533d84364cf29a0d2fd1bcd4cfe1178020a67b097c31d864708d94cee33086b6a673191412f53378436098299ac10d030d4cce26b85cca5471674951533187de074a41bc8371166218a0a3c147265f04d4010532d82620504010532b8bd61ca2994c29705f1074e2d181d2a64f167c28653258c864c8e2108450a64310843238450a63f06e4983531d8436191c130531b87ca106298cc59909ae12a298bc3e708314c160dc9304a62b22cc41b47b391061eca43dc89110f54c4e38087268feb166425447a18f421fd2988c7590ef14c3e45188169097191c12f483b9166212a3cfc79f10751f5e45487d6a61b4aac432530b909622cc45253098f3a213a97cc1b925f14c1e2d3930587ca0752981c81d10c21f1a980c3e325c1214e40b88a310a54a962d392a4a5f316a497c52ff902e228c43952fd837606fc06b52fb8c9e483a97cc3f303a94bde38a83d90ec94bd6327822322d54bce3f7889911554bc631e86b6a5df0a5c17a52ed8bb21cf2975c5e50bd61ada974c5d90bb61ada973c63d0e79222e3cf888aa5af0f5c96b52e5816a0752971c21d043e0f32970c297059d4b7e23b857ea5bb1d641f8869b0ef54b6e32786dc90df1d5c43752d980d6035a96bc7570b2a1c543b247a38f46104a96ac49d05954b4e11683e905914b4606981e8a59f04540f352cd90161fb645487eca597108c212857ea59314f427184fea58f4ab436f52c58cee0ae2961c32925830a5c1f483cc914f1d5c38a84130ec61e8e955880a8f371d5c1ee86770db6221c44487a30f3620dc45387670aa2154a95fc3eb02764a7295ec1d503a20fac0a952bb864e0d8a437c5950ec920460dd816f03cd1afe3e186bd91421f2a06ec6bd0bc61afa06dc0db001e03723f3c7a110211e463d087e68baf1e4443785d68fcb22343f252b9880a1e1a95bc2e7110e1f8645987e0a56b043401052b3837607a2958c4e50a1d4abe36d8767255b2224955c8a9114d4aa603180d68aa7154c25d52a787d20b2a952c1b901724a8e1f781d4a543414c81986c920a94a7e2f585db07e616a494e81d30ef604ec39641d3837204f40e9529d8372074a94dc30d0d5e1b7294cc475094d) (ReplayFast.packedGroup 6 0x4d42f985e925c61cf4a0b53eba6ea17541f1849f08c6118420f80830112022c28292a5282650a4056942527d62eac37a8617087e4f742d1929d026a00842f985e928570e1c39e4bab97562a6c0fd8a24975707d41068baaa8534a940dc841f039e0754283934b087e187c1695425811217541f1808b26ea14149529413093e118c23080ad284e4fae041938927d60352130c64504c14dd62ea849f08c6118404180890116174c3c0878326ea10c495284330b324f7c9f19377284a509e85d941ea84b020c06d938927d7101414182f4a6ef4ddc0ff8a1303de28929bac5d30f060f8c9f585cd27be15cc2db93752546504c9ea941f284a42ec5505329880a4ca2a12c1f521762e2c5ca8ba7098a1514a1180ef217142eea10942301de1b3485d5423a3f647d43a691f2a8431b3c07886cb2151507ea0f80f1020e42aaa0fd1f901de42fa9bad41503fe4dd2a0ad375281307bc51453eb883e16742cb87732696187ca0145d5811611842ea93eb0b724fd69fa8a7b280b07d45c253f584164fc60fc8a28a7d717342ce93eb04164fbe1028a14a7d729ec9f4c1ff1601175620f80830112022c9b693fd03724a941f785d50ac64fa49a5843f0c3e4fac16893ef077a07a29f5c089083e022c9b692a5010617549f4843f0c3e4d2c2b183ef03724ff405682cb077a0a5c9fc532f84224abe1068a7a8bab4db41f792a50372235420f81d5253a17540568021026a10fc30b936d07de4a7446a81b903aa02b4010810d27fa4abc1de829728414abe9b68d0587de0b2a24fc461083e020c044808b093e17bc2ed8d05255e4db40dc92a507de10fc2d181d5253a02b499752af883e1dcc2e693e10ae64a941f792a3015a4a74997843e8ee7107c3b94d05893e198433483e328111dce2cb8599087d17560569404893f118c230841f0106022404587730ba6127c31e8d0507c6175420c8289070e101c16582c90e7a141425180ad0be61c04a0a80209a0b174c354841f26da4ff446a81b9254a0fbca0993eb07860ef414c9399052e508ca0285630b024fa42d481e7269604341ad86fb255e34141058a9b15022a74268867524c5341653a8cab18ea341467c93f3283d4abe108820d14da29e49fa8a4f14b229dc3ab83d9061e4aba9f5c3ef254a107c9f593e9269610fc30f82caa7d718f420f93cb081a1b0224fc4610ee6174c20f80830112022c24f942327d64fc49b693fd08164f2c46ac8d50422083446448d59376082c46a5423877a0ed41e3829927320a5c2ea936d27fa4a74086942181b2078a9f8c4610ba6115c20f80830112022c9f5936d03724a941f781d5253a02b4a0993fd27e24f2c00e92e30aee505e2b8852f031a079a9e5c1b907de0754056929d00424f2c086940f879a15c40f353f187821ddc9f8940b841a501e1058d08a7e34ff49b68a7b0422235401081350266508ca0b53eb88c2174c23180830112022c1f184190512101420382cb0592128c28280ad282603549ee4505a6e2501a24fc4610ee6174c23180830112022c9f8849f083e4db49f493eb28160fbc9a5843f015a187c168449f88c2118c20f808907c60a2416582c92696127c2d18505017a024c9ee540b883e4db49f483ef280a4d2c16553f1883e0a5c2ea93e927d64d2c21f85d90df61ae22eac3b5077a10622e9c5d50ac6174a3b9c46308c2107c041808901161dcc9f883e328160a649cc8297071a0a241c3940f254a504ca0a92e72841508e27685bb0a5d1fee44c87faa84303649ee541f861e048487d54198a821cdca0c541d8e6e29aaa0dc54528321cdc6725419a4a2041c9045417952a2a445338a9d14c614f438c873724f5505620f85dd09de10fc2d181350a1d504e20f861b087e168c284929ca81f0f8c169841f273208741e483c7077a500c218849508661284a07857f022a13bc0f385f50e5a4e2431e93dca81f054414b83c7078615b408c940f03c20374360877f0bca18f4a08c72927b9503e14b93890d82179431e940d8e5a4f72a05d3f107c61dcca04c2890595501ea038a1103de288aa03c1f503fe2acaa02c61f083e4a9421f94052803168c94e53f18ee61184041808901164fc49f081b9254a0fbc94e81d5015a50041659405883e187c9a68135087d50069f083ef253a4a9420f9399052e04d421f85d90d814ff69fe9401143b08440fd8a1ca8034ff451181f914e94ff60fa820d04162dfa9f8c77308ae118c230841f0106022404585650ac615ac9f493eb087e17742ec861b0bc2187c9f8940307d24ff4a00540385960b4c14c80bca8034eec1cb840b27ba079c0bc80212732024c16653ff8e7a1cec1be8530a7fb0e5c39d93fb86ea14c29f8c089083e022c9f493eb087e187c30d85d90bba15ac2b2846308c2020c1f782cb05a60f0c9cc81c906b604649f883750e794fc61e193f102314fe606c81e894e729cc1088a94a7ef4fcc9fa8211153a298c38c8a90a7eb29b42678a74a7e708341058cf919561c6468353f1872e05e49c493dda7ba03c408390ad21521d1c85753ef8ad6158c16883bd27324e240f3810d039d4fb650584d114254fae952859926d94fa62d1859726d94f9e9f093e5837207529f1c38d0e5d4f869dd93df26db4db4108820d040e28229efc5b90b994eee9dd820b03f2081450053bba77628240f78a1ca77707d40ff8aaaa73f)) (q (ReplayFast.packedGroup 6 0x31430d8c5703ea07fc5568aa50cf21344054905298af4ddca0493ed140a0c6ca114b258ba61e0c3c084150ac615c42b985b725c61cfc5928c5701ae005c04c83cd05ea4bac1994c578e7e0bec97492eb28212c962e987830f02036c06e85bd164a28f49bb929d27ba186c284872e944b315c53b81f9144922ee68988c903f222ea689c1f50416249262bc1f504162e025d5c10d0311284e2658a12964b185c25186a6952b146c0ce8a728ef34cbc3bc4a67842208342678a6c9427033435790be8f8b132c26984d11a2508a610a802f056208a20f3c45708c6118420f80890116098c0f38a950376299c50981cf03aa168c2d3934b282610fc2fb861f2846089e07d939d2032413c82490530c52085420e86d3055a19444398871114622843e288210452089c00083350892054c28d810d201d284e9b6840708320e341c38b2501f64e74827874d0e96415c82c861b0e021ca4973876b0efe4a845094b25a6da47d48f994230e96186c8fe87010e524b9c3b5877f0baa284a533c0fd020e40dc81a8a6726da101c20c838d070e1d343a5903d207e186c380872925ce1dac81d90390d8a2c92533c1bb03aa169c5334b25a06e4db450986f5070e1d343a5903d207e2b6638092e694cf03f40839035206e504c5334a97821a054a54ad3fd0a0a06e4983941314a7294c07e810714d340dc81a8a678e9a40f2529d42301f6290e9ce904f0e9a415a2ded3db273e3fe407d90a483cf127c23184610106022404585bd03cd28f6a0f94210baa03bc36490bc8ef334241058a9e8b7b0f041df85bd26da4ff446a840b081a1de4513c09301b11de620f8779253a289c9ee873f0b76079408693610041289e20f9413015e008409983968b7b100c20284070a0a1d0c3bc85bd003217cc2f085e9017e1cf4218838d28191de620f85a3094210fca0985dd0bb21cf49ee4743812603522dec4070a0a4a741e0841f0b7a02fc01084310866128c09987430e5e10543bc4743880e101420a86fb17560374a1345bd880e141494e840508060f0400b80af28264f742de8437082a1ddc51385e30c7a1a9437a8742944f4f7439e85eb0d4a1b0437d8743a83e42ec5d545bd871a054a0f3c49f08ae118c230841f0106022404585bd0c2e128c21f80bf018a4ae4a0985a30032024c04a929d0292079c1c387431485079e9fe81e7144d283604980be83cf06e40f345bd883e16f420c936d27fa23540dc8a0d03cf15a42b8929d03ce07a408680930041283620c936d03724ff437d8a0d015e024c04a9413144f078c0f493dd079a16ec1bc873e941b106446a93fd083e02fc0108431092a128496785bb265e501c5398a9b14ea2914548853d0632482a2dec41f0b7a4db49fe88d50372283451380bf0042128494e810f021a1e341e681e30dea0bb406c4a27941a06e40578093282607a42b1877b0f1128363ac87888b7b0e341c385bd0e8628345138a3d017e504c0498a438e7e4f7251ec1b9070e0e34218843309424a740a9810f079a1d6439f8a42944f06e451180bf0862128494e8153021a043ca074a23802e4d7a506c0bb0a0a005c0df935e8e871d0c05d8505037e024c2dd81e88e8706e43a18a0d1446054c94e85650ad214bc97183cd0e120cca511c43109ca02fc298809303d2061a506c1b90ada158c2b885bb253a4b8c1e6933506661c2429a47438372005c27680bf09424a74086810f0a6215c41e645bd870e0e3420f83c70792087404a8021017e02ec09a8433092a128494e810d022215fc3a185bd0b764d9c5d5877f27c6283410681fb143e289c5108a1b09921c542a3924e941b2ebc0fa8a8914c62a4406587172182041c85645bd878e16f40f180d905da1bd439f8a0d1536506c6a84a0d841a29a4a0c8a968e874a74088810d026a02541e48387071a1b0c51e87430f0a1dec975872c8e871d0c29a9367283e42ec380872c8e87283439fc73f0bca1d0a506ca0d1445290e9f193d527b928361068a0c9447290c18d8a531446299c5488a9502c214f48934a5383ea506c5d24a43948a07d45a44a3d8d864a74086813507920f1c0f185bb2802036439682ed0e0228f41068a430996175418d941b18ad290e106941b1a6528f654f8a0d89a6175418d8a43283228f22ead1f723f21b148fa449f88ae118c23080830112022c24f85d507c64dd49f5840708320e341448387164a1b0c5069429015a4f2c16583c9052e4fe4a124a0d95b2294c10384d328664f2ca0b82cb08620a5c50693a50a8e0c3c8f9543389a61b0c16482d30cca0a5c30b93a5286e0c3c34e876b2845294e361943505920b4c33282970c2e294c18794370d3a50cc540543594c628449e59417059610c414b81511522294c092830f21e2132c5444ad983fe083457394352796505c1658431052e054458b8ad90a96048418790f2a86b1b0c16482d30cca0a5c30b8ad9061e50d4a1bc69b0f0950d6361869d160e50ce3b584d128452c961f1840708322c949e59429285f50bca18c1ff041a2ca2a17ca9f285b081c50a4b258dea0b2c1e48299052e4fe4a128a13964a2a6c1038a12964b07fc1068b24a59f06ec967857ea84b4a94a099400a7f306ec2b193f8a8031dec3c24135826a50029e5c41f0c2e128c160843f2796505e0dd80bd271a005c0f181e90b7606329e5c1bb083e168c94e93cb0a02) (q (ReplayFast.packedGroup 6 0x2206448888091470abc3018489283d1ffe45987ff075d028e051882100c6423c0779166825704240cc84f7006a04aa450c3e906b5220e10b826b26e9208683e8fa0902f183433086e10d411ede31684b9088d028e8c3907d1f42117483e8fa1230e0a3c28a918720fa3e840c981ad08c6028c8bb45158a2a02323d8c35d0f271c0439e45158072406407d91668a23086c425425f80760232094c5110aca1452085c3e30591028e8c2918720fa3e84147917d083a445402f851b0216085c31984491046228c40b87930f62097c0468023007600e48739019021213dc0018129014610aa12fc51b083a017c22488211142214441188a30f6206bc85d90e7021200d427b812903e6153a085d17d230a445428d805f230e41f47d0828f083a456c085821b0c76097c0d7835d06e6439c8c7810915110d0630782798dce4eaa085d17d230a445428d805f230e41f47d0828f083a456c10d863b04be0d741b9918f0a6a33ec518882704f21d2444187d5231a1edc44681650fe2042c084834121ce0d5c53054338b460742a14c60f284f18dc32e47e987860bca3e5c7e90f9550961da82f28f6b22843da542386ea0632a10c351068e0f32a0fc65f0cf9506e2f385e9004150661b383cca82f0b5406c5413883a0d7c67d939f217b42f44145411894212542bf540f8a4615faa06c633083a0d741ba939f222a1f4428d880710561122a03c05726950dee38283cc86ef0ddc1bd83cca8034cec8c553f98dc2290a9fbc21b04bd4fce41486b110c222129f6c50906ae1cb29f5c2d90d614f9e1b9825ea7c7106c015842ea69f06ac9a753e18dc218d435d53dd8dc24cea9edd04f0d394f66380876b0e4d4f2e14f83cca7934f2440b53b1805614da9d2c7010e754e7e10b863304914d7631d935ca73b1074983d30708914dd616b8246a6cf107410b8633049211241ae85170e814d8616a80dea6bf20a485e8246a6971074318851908914c1e28b873ea5434c3c41151f386ae054a85ec8610f9d42ee0c981af230a439c28d810902c542ce2b784a6a0fb04048b3507b85b2091a827c5eb0e4d14de20d860709ea10ba29ac5350ada14da818c4e50a65403e27b842e951333ec544816482c71074224816315132a244134cfb8c62147c22447ad90c21eb262bc039141930be10b8a94964b00240028186952b18ac02e82489513220c3db4a818b2e29ce2db85cc909701d44254a6782e216ec2994a5f827a168c2874a5389ae1cba0c7c039011a003c05f418b831e00440c54a418432010c11c4a23821a0532397c5970b991cae39785dd0e551a9e00b80af25791a8e35385db0d451f7e2cd84dd0efa17423edc7570b2202a49bf867b0572127e4568227911a1f6a0f4c7150e2e33ea0eac1d51516131454141d589a2132c53e41cd8f0e174a0e5c8130fbd071e106942c818b0a4c173408383aa127c22b846308c2107c04180890116098c0628a5326da4ff41f983eb039616ec0e681e1144616f40e381e9015e089a0e6d3fd0b7623549b683b70762078c0e68a41020e03ec807904f152a4122520ca4101fa47cc8f38a95224929068069031152a40d20e6c3b70766071c0e64a238112127c062808b0106118423181d514a64db41f593fd04c6115c0e585bb07e60edc1d881e106ea16f451181c703d10ce630f8240844f0ce411380f114ce429c83d81a31502131454441e9811623542308089017e10c421984a304821cbc0f44227a1e247cc8f3822723f90ce608380ef217242cc861907d044f068c28c8a7283d307a408380ef2172430485e908f148241f20f4c1e921e247cc8fd916709f2068c19c8a5e83d303c4856908b214e41ec9f983390b86298a0e6c56d03c2024c08c802083974db41f583f311aa4ff41dc83b70762107c9be81e90396089c0e68093004202fc24a92ce844f4db420f81d10b46169c9a5843f0bee186c30f8227164a03f49fb903c964b40cc87891f323f647dc8b384f906720ac461741cb883e04340e5809b0041089e07d822683970fac1dc83b70396054c280c5010afd294e1f2942e8f37132c18d879a9487198435c4a25812602ea3b7c7010e5103160ea84610ba6105c06241e78e02186c39440c583aa0edc24f845708c6118404180890116098c141828903ce03149ef876e818b16742cc80c48edf16f49dd859d03a2035c00b92bd0a12294a0f3c3b50762315c17981e70ede4eec51283f307d62c9430d87290e5e17942f584310d4a28f636086f48edf0edc1d885b903d1079e3618b250ba61dbc3c341d5893e115c231846101060224045826303ce0a0c1448a4303aa1b0c85d861b0ee64f9c9f08c57253a504c284835709461cb49758a3ca1771b0c2e98b2518ae4f9c689c59b0f0d315e04980bf0b324f7c9ea41d58ba6107c0ea8431086616649ef93e727c24f5445d8a25253a02bc3be802102661cbc592cb25020e4f62592d42301e242b4854874d214d075606281b90b3a0754a0985cd27be02fc9ea85710b6e02549ee873f14d30dbc1b483cc818b107c9f080c50b2e1dcc9a585f70c3629a407e80fb284529a65348227820e089c827901920a6400c82b8a41855a068c27c8a4094870e1c1c68b2527be16742cc8773018a17742ec861b0e7a315c53481071485315e07e80fb27612c962e98783083e2c942e6859d0b2e16643b9934b26ee) (ReplayFast.packedGroup 6 0xe01a841b0212000c09554a9a69208aaa53c13b07d652962d3929ca94700dc2ff865110e64c3c9a4842d274211f41528c56a93f116ca4f9260a94318aca50808d2946527c97b54a390e64c3c93b9451035e4422a50c03920de4daca4fc6d724355276930923324ee5274867921b26cf18ac9b3549d84d2526e8cf93690e9a4a42a4cc62b04de091aa4bc7a70f4a4d2435e822b2742091c12483d5066e0a4c1fe87970ff31fe41b144b180aa09bc9f644ab8956159c25854618d7a525492c801728c1424e319806105b212cc84954958c66018435e9417a82e091aa49c6930de952461788641266d446617892e4a22f445c28d9118a6d74dac8c044ef89de1c2408c548f8c5221cc438930f274e4e442628446a91b017c9f34665879a0b043329182a9171b5c365916ea913191412e5487a61e10b2a42c29f0be9520e284843ea903178c34e5183812a0a8a889d183222551fe96880a2a8fb101c20c547b8e9a45c2a3cc5970e5e51de2b6850ca8eb4ba49d554738c6a1834370865ca8e3169ca19546f89064e42a36c60d0cb951ae1b3818ca8d30d5c28554678c7e4c8aa32c5970a194c1e02c9306a6cf4d7436b9366a8c71664253546186ba063209bc137023146060189180a8bf1c0483e545d8c0e10baa2dd1690a3a45caa2cc5fd1151515e16b8246a8ab0ec41bf543387ca4a72a09c40703c5503e01a8536a233147c8cb5117a22e146488c5401865604629ffc4f726c94f3e31b93a4a78b169c0e853c38a1a15d4254539f8ade17328c1c51b0a3a460a9c3c5b903c94dfe23b809e9cc3397c730857ea6f71214216536ba5fe4bda9b3d3c325ed4d9697b85fd006a21cc987842ea6bf18a4223535d80b20b5c3158246a5ef17f432850bda17a49628c0c4852721424e97b918ea11b424c84684b723014c1e983863305ae4bda9add2eb20f94d5e20593398b724aca990c63526754c762ce81d0a12712d42599092a5ef20aca268246a5cb190412e40038f66000a968c0f1020e422a962c06126cd4af69659320a53f19149ff416380be058a67dc75726f522ce0dc92bc915318ac9e248a38c5a4d7a3edc3dd0fb522663ae929e91230f74962488d8d92228a441c055110521b6030941290d7107467d4215842a4d6a430c75726fd217e3ac938690bb169c97247698eae1da2115c215045507160da81c48853106c214442b883610aa0eec1b703b9092e10b824a889310742244247842e091a42dc40d25a1204e3ab92f68ecb1d5c3b24445883a11123b3c7570ecd1ff640987fc8f73204c3dc480390da200a41ec86d10d520ce436883c900f21b441947af900e1eba414c861105120c644688308fab22343ea47ef91321fba400c8a910011e5e4548796905f22a441748579166215a3fbc8b30fed210e44888428f8322443e0456190b6158242cc85d0ac1215e42b85609007217c2b0480190b215821d7c803075d1e5e40083ae80071e5c00153078c66018425a8446a5bb06e4a1947b780b61eda951c59d27bd4966030939e8673086419c51f38eb64962114c6050451463e03093cea31b108c9b2518b8eb24daa8bec1b9254504660de81188e1b1d6c38642a3843a0a8a12ec21b04b9096e10d825a88f7108c23d41cf8372073a0e8c1b903a1075e0dc81d684830864120423f843208fa11dc219047508f610c823c84b3086c12c443f883e10fa336c75d0cd91dde3ac87768eeb1d643ba4333843e0cca278c42509e108e610c823883cb06ec0f241eb837607aa0f1c1bb03c51dee3ac877a90df0f7c437516780e24ce28adc07126b91f4603a931c8a2b169496e40a390421f4403280a322ce1452051c0a322fa4c1c030915b050620828c2c2f101b945de272852ea2cf1f440d68820a22b059c01040a38146461254ac28326e9028e3e880a30e961d348c7918d10f314b49ab42d3821a47ca166c2cd076a0b4a3e8d18510421f44a2794008fa344548ad805d260e028c31582171042115c8bb85fd281e459c13693c5152a462c3e8863f100e21e2a07d11522b60174983918506ba0d7c8c78643281d514e0349322900b15841d7880510bd514601a900ea88f053400b80baa78b09b49e2540d8cc21a72961c409258520164368804a60f45f441080a3230a1d2c3a6918f231a513c380915b260e511ca06544f80ce0a0c847544d900e1f42a25c5650a5d51261b283cca60f028c973918b22ce085c314841d04da0b6412387d1100e20ac983507d8c7a1cea43cc87920f94f1610b93c4a88f09b48b353c585b21b349e25445a7861942a21c08d000e036299cc21b06fa4ce23cac795104541f683e8650a883086c1b9864504b51a9e2d386a6a11f086c847543f90ca21164548844a01f106c2fe900ea7cf10749f3543d8c8a0dcc9a35321a71615fc08a84f08a0f01d499045018a0e1402217c41b085d092610b8248a8770dd439f535f842e1edc16f935ea8731b0c3c354358c7a290a130c07104360df413053d98c2a4f62a00d4010145503e051874d0f2646329bac21b26e950063a5918ea7db009c0d2807ca7cf146c224507b842e41ea425c21b06e6212a427c561109e226442d537586e2212a8c4c06f2645461e2fe86250d9a1942873c7012177186c9f6508f8c8a4f9a83ec0a30d861b4c366940123114066331857e9f431dac34e4a89a79201f2530c529281d)))) (q (q (ReplayFast.packedGroup 6 0x1fae3fb87eaab03166cac05591880a0bd2ac7c64504b51f6e14983030fb5563609684ed0231562e1f39310ab1301b412c55878e26138caabd557115543d681b81c321e91e863d0875486870f541118342ab0b04ec0e754f98c3208f23dcc0cf0f230b9c3c884ba87b70f6ca7c87190f7222c4ab555838f021ddc98894d18c2a534435055818f024c42abfc5910ecd4bd618a92f4aafb0dc40389334aabf01c412c433b87aa0c9c111833b2abe0aeaabdd175243a55e630c823aa5e74bcc19e55778b2e53ea2acc48d0ab2171215ac31504460ad4abac3a9067955ce2c185470b8955c611d956f8c3a18643bd556d85260c1415c556b8cf616443b4556987e64c42ab3c59110c1559634493632a1d558e1f981d2aab30f44aac880b08260e9c1d2956185720cfcaafc7ef0fb155663eb87ed2ab10a9e1d482a706795576239848caab716dc2e8555985720ea419f47a18f42227aaabc84709fd224e34686830be91d4e4498752aaab1c54a9a55538ea21714aa8c83d1139553e32786deaa770fc4a9d554d8ade12b2401c803115d552e3d18764aa931c643fd55478c9e1d4aaa2c59d22fa4a7402080ad025a0082a9ac3270ff70f64a9a47bd87fe16cc0b0873703ba0d8c3fd87bcaa77166ca9d554381b642b294dc4c3253555062748118aa7f099c8d648498f722122a9ec7e7113d54ee3be951caa730b24a9bc619047d54d619f87ef11561d92a99c64f063e1b7aa98d2c70ec154be1f19502aa5b1394298552b8e2e1d42a94c24506c1549e23984baaa4b4e7c256552380da0082a73c5dd29cd54860808f88aa3f134467d551d8d224c42a8dc8af107a1712a8cc58d1025545e1ab872aaa2b01cc99a55139b3e066c72855118b722042a87d38b0e595436979833eaa170274a84c66b08f5541e2c687130ec921be389886eaa0b052494e4b2b8cf62caaa81c4050831540620282f8a9ff1674a1954fd8ada142aa7dc5b70b9d53e61ea858b0156071609281c4a9ef165c2e7483f8c76096a3c8c791107d53d63ce88aaa9e7201c45754f18c3a08eaa77c8ab0f3a1d52a76c47b0afd53ae164829b0d3953a630a872929cf17ac34e54e5808e08e2a71c24d05e55386309823aa9bf167498254dd8b3a4f9217ec40928920bf29dec0550c6601f49de8448a9b7184ca6cc03d047907260208155037207242bf52b580d64ad2a6bc633048d524608783328fcb01b4a4843af85ce1f941d752a18996134495054d5951214daa69c02727da4f24807545d89f6517242cc79f10b144660369118a9a317ac39654cf804e433a950c42d2542463aa50c047294153362dd92b2a997183c14293aaa9930a0411f54c78e0a0ccaa62c041083e1424010843f015e0552a58c61f009652c2a61c07106e24fdaa60c0470c3a0d6411f54bf8a7a10baa5ec61f009610fa8c6c09723190a8e33482a2a97700ac03e54b78bd6176c39654b384fa4dd290dc2bd07993f962fe94b285a70b4c7f28101243552d630590cea96710bc216858b09c6528e246883110b141ee317907aa9430a2c309949f86a608fa9bdc60b26f5527623a866ca93713dca5c5417866a0e52948c64704b94a36033808ca50710b497f8650a4ef018c0499494a4c313fc4238560a48f187411f52338ac614ca8e7c3e925c1467e0a192b0a29b05ac08c51098c2608f2837d34910e619427a1c56d0b990b4e93b921b1e864a34a0b919f05a6008c01f803b007248cc884906f09ee0aaca5c42d3a4ee3d0c8a69247282e0b4c9418065035a0a3c04650cf89ee10ba169d19f05a6486c011803f007600e4919910920de13dc155940e85a706b42ff8629251a019490d94ad0506473c030874d25220b4c919846124c21b5c98390cf0ca10b4ea3084f309ee0b4c8845461806e17fca07842f102a4c3c35e8873048e0c1432854179e8600f414494aca19f433c43893a728c2145c224528da436098c946919f007a52b2946c27304ca4a0c8ad91cea29b49dc90d914d004600fc01e803b007248cc8cf910920de13dc155928ca81f09cca5c528da4361174a5c8273250545367a19277229a433c946826329594a36210806524362a548e7845708ba116c919928324c217f431586d70ca24dac439906f261e024ca519451233e442410c92b4a29b3d0c063845d2506527454a91ce9e873d0ca5a90ce9e8752dc8378039229a49dc90d8063282e02340c98f43239e017494692470a3618cc224882310564c3ca2681af221204240b181d90e860b5412382652936467c941936908c64a44a079232a51b018c90d845708ba116c919928324c209b4a504f43a4363d0c923845b020e49827a1c063282e446494694b720de00e4049914d24ee3d0c7a0844100be146c31684490a6a208c414930f10ee527c9418463296618ec919919f04ba182c01b842d05d611f405f8d052719527e946921b0c961b34a4d8c1125ee1bd42309232a82f52dc837914d24ee505c14191cea82f0a248cf8263282e491c22b845d24664a0ca4f862b2945505e02e82630126018c28d8633089220aca269416a973182c9d09303085d526e90d8273293552de07d921aa96b03bc90d54b38c76184ca58d3f704ba08fc961823ca95f187c11f4795877a0b3a048c61f047900b60848091005a1e52a56c065035a0232a4ec45708b652723cac41d0f2a5232a55c03d0471) (ReplayFast.packedGroup 6 0x8543e3881d201e37124b0c0f72bb5257e0df81bb05e2037a0cbc1bd0376064c0cb8e3106e2061a48ec4890859223631d825c8f6f223443e8229903a10b2110c3b7078e0b3c2be81bd077e15ac0df82290f6e0864110934d090225ac01084af123a257c15795e11ba236ccaef82f50d920b646e4865b1319257e2b5857d095e0f1c0dc83bf1b9a3ce483782f51d220b644c280ab11e524761db83c7059e1edc0df81bd043200842ef8241090206e40dd891d11de0e340f889668f6f08a41db83c7059e06f41df81bf12c2264474a95eb12be0bd410d8021083e25bcaf493611ba21b244ba87b71b921bcc6ec53618372578a4b7ce95037223bc0538dcc92bf3a540df81bb12be25bc79c82db01aa37f24b7c95f037e06ec06f81bd037e36f410d8021083e25ba74ace952bba37324c8c96104520edc1e382cf0afa06f41df856b037e12bc20f802104360bd44b68dbd12be3a544c88dcc9d2b0aac1578e6a9b7b36f416d82d71d2936f62be85730ad615e46f182d91c0125b60df81bb01bd258611483b7078e0b3c2be81bd077e15ac0df81bb1d6636d475b8e591b7a0ac4257841f0042086c17a8e7912be0b7c13cc0df1bcd08a61db83c7059e15f40de856b037e06ec13c8eb31b6a25ac72c82b11b7a12b4257841f0042086c48d8e7926c2098c4b082291d461f0c31980610d7a091c16a80df12da033c6f35361843639e449f826908be3aba6dece59056206f40df95eb090e12247538e9f083e008410d8e7908c2117c6be829104ce24fa4b5cdb51d660edc1e382cf0afa06f40dc856b037e08649a68021095e3a7c244896b014a23fa4c8cdb31b5236bc16b82ad12bd12060de81bf2bcd09e624083b7078e0b3c13c857d037a15ac0df9361055a0abc6d78219269a008425784211b7a2644af48dc1139212d4aec4991855e06fc0de82ad1b5e4d342b5857d095e36cc1e383bf25fa0bcc6d4899105ae19ec4c249918bda179c6d983c7076e0efc2b582f31b521aec16b86eb26222642af3c23d0432177c0105361876e0f1c167827909024d842b5857d095e4bf4af355eb837a06fc4b4896b004157a6af48487090636e2af4cdc109123b32af3c3c7037a0efc0df81bb05e6257c4b7802112da246caf3896892df06ec4b7896b123a579e0678deb091236a29b0c3b7078e0b3c13c857d037a06e42b581bf083e4d34010896d11da4d842568969098a029c6e055e59072118ca65d4cb04ca09c46bc54cb9caa09ac6ba536188be1184148893f107320e4139826d1ca920e673382651d1912061db83c7059e09e40de81bf1b9a3a442408021043239ac1558265127e20e476b82191b9a0edc1e382cf0afa15ac9b08969095a117c2308290a6c306e405388ec92c3115c22a829090730edc1e382cf043239ac6e682ab037223b42be856b084e12bc053896889030edc1e382cf04f23a446e686a9037e06ec20f84211dae3bb4018863300c2120473582ab0c1609949d088390f8512062ef823d09023cac146897890731af4a2b86048903098c74884211dda0184319841f1dae00c46b183c7036606e41df85fd26c22074414842f085a460422384490b16120427185b1100220e425d80c705ae0bcc47980ab12c14d860308633037e06ec3e7935d0c0b091c9b08dfc84f315f40de856b037e086c010841f0bbe12bc13c8dcd0c0a39ac11e906f84fe25e607b8d948c0b06e415595e484f315ac2be841f095e1084af082ad0c0a25ac13c8db91b7a00dc4bc8dc90da618a4770c27320de08524bcc56b0afa107c25782ad12d609e46dc84831b820edc37489750cea25e4a65877a84f3177c20f8489090e3b34af38ed31dc209e414380f71b01579e156841f0da625d43758ee0abc3177c0dc95e1055e57964b595e3814e23baaf0cdaf04fa08f23dbc3b7078e0b3c6e68db5037a06fc6e895df04361edc010826304e6177c11e8daeabbf37446e685f9076e0f1c1678db5037a0efc0df8db305ea0b644af82ad1b5e086401084211b7a0184454495f837a06fc4b0895f00411ede31285f90d8606f40df821b0042194443893a70f6d57761568daeabb706fc0dd80eb01ae36a23dbc4211b7a1edcaecd2fd1b51217e2d083ed10bd52c6323807529612aae1088aaaabaf1a0434585f4abab10942108530aba7185c30a850aaba3087410d82f2ab9f4be4020959c830305ec0c08020ab9b1394286559f86b2567aae5c29d05f11c862c2955c8e3b1c7439085f4ab93102c2dd818326f9571e2f285d90e59571623884690c724c8aae1c40b02de078aae0c5bb02e20792adfc5bb02e24df2adec40b02fe078aaddc6532b73112c23342bb816a075a15bc2bb07420ada555c20703f62aaaadbc4070f1956d610388f8ab4b1d5cad255af8b1a1c643b493b32b5d56ce331847aab630fcc3bb55af89c614fc27f55698b5255a2acec5a92b3956a61e883012b5156b645587ef0685567e30e824085f716a4acf42f785f60ef417b55ab827a4b72ac2c3eb2b0921862c2951b10c156a614982b8aa9f0c54aa7480388e6200aad3c4e310ad56964018766ab4704f428655a18b3a4afaacfc13b2b3b0fcc94e559b87e64be424e918a856b1c541ee86770ec622ac45687ef044e0ad2accc0a10919565e3c385ceab2b0c9c06587bc854f1c5433d956b114e229445587ff0fde0a9aac9c3270f79)) (q (ReplayFast.packedGroup 6 0x4a44aef8dfd01e63acaaefceb300c604146ca5291a69a129c95c4db39b6603e46ca4db381ce37f40508db29b9306f40df95e29b8b00141104db99d2209bc7954db380c608826d7c4b7096a3bc26d5c075252136a684785329acb359473c82771d193596135826f1d5d2cc60cf851b277922fe13c88bf1b6a03d40718d7d00c6379a45fc10101f603bc6b280631b5109e64b388bf08c209e414488bf12ce118413c808b037206ec9dd8967117e118413c808b037206ec59884d70a092cc611088bf076e0efc20c86f112ce118413c838d0af215ac0458089274614341e382c9037206ec35195830a0909e6af58279078e0edc598821904360b2441c893f1b560aac97e821b1b660efcae88da905ae25026d5c1b911d208640528dae9663259c13c95ed007a2cc407d8dae9663259caf683b7078e00f41648dc9166200ec13c8db9055636aa6dccdc9076e0f1c4b395ed007a0b2401d82790372577c0438db90ad615e42868dc5034613dc5174b31837206ec59881ef1575577e15595de9b93259caf6803d1b9209e413995e11b5d57b6af5896704f206f40dc81bf037600842ef95ed011a0c74af788fb03de249aaf7c961071e0e2411f93f7107157b60dd8919037207bc4754dc9abd6372413c92fd01ca37e2af5c8bf08ca259aaf4c60b045308a49d055e7814e2ef2240c03d090156be376865c9b830484ad748bfa5fa37020f6c1b90376245c45f81ed11d14f8633093e0abb706f40df841f007e00826e0cdc104f2576c0798da8abb7576c6e0496d878e0efc4b6536b84da4daa499c8d7121207b449955e3843200f40104dc19b82578607d8278923706e40dd891b11da07b446055df83862aeaaeec63527b9576e07f82789b3b36943b58d9cabb318ec32e496d85ea25b2acfc63b2b3d4cae995869eab3f0a1432e52c5808e567a521c6e51485403e37293209d770a0432e4dd980a237d24b3c967020209e24b3c27912ce35924c2c057089125be1ac8154920b19849e342799d5609e47578db5037a06e40df8ebb201e4b1475f896f1c6e26146ec944f035e022c73c8e15038657640108421120a146c75155d983720864474946984d23962a0dc41f084211b24c2cdb51d76403c4b781bd0ae615e40df95d50a62008413c8eaf043639e431582191cb209a41db83c7059217bc2f082211bb2115c22d8984a58b1d2c757496f835a25ba75dceab04f23abc0de81bb1d76061c1ba92c49d773aac71b900f1d7606f42b58579037e3a7c9d18e150a1a13dc0cc88d1119e00829d1c1bd037215ac2bc814f28d2053275dce3704f23abc755900f1b6a0f1c0de83b7037206fc20f934d00420b243a58ebf26f6066470a90e70e9a3aea9bdc8c1014a22da807ceab04f23abc6da822126f639e49d1862b132236d41e383b70ad615e43a58ebf201e1944361874d1d763b1430a87010ed64f64394814b06aa1434164843d0d45403e439930f201e25ba9d1c26904de396401e8d7ca6f73abc4b7944f258b1d2c75f506f86e61cf2807c03f00763a7ca288e14932317f42ff8e9f009639624c2cea71b6a15f42b58e9f09524dac36186a084f336d4110857d037a15ac0df8279130a008420f8e9f13223a9c25484851d56107c74f85ed0c1a15ac2bc8ec50dda1a743b58ebb0a1613d44e549919b6a06fc0de8279130a008420f8e9f0062108475185ed0be22584110860d078e0edc3778eab13220b2472c86a10c1611f421688150d7a4e9c2328d7d280e3afc32e8263050a4b1473c4991851619724c2ceab1b6a086472c802f076e0f1c16485ef044218344c2865b0d4211f48078ea72746118c4c8500f8432396422f84591d3e3a8c305900f102a10b24c2c9851afa41bc22e8ea2a6c324c40f889baa0df26146be8db504323964017900f102a118c74f937b08ca3a9a807c21b1cf2018431981bd03764e9ca46934b089238dc75f851706ea06424c2cdb50432396410d8e79076e0f1c16481b904ce25e649f80a511d125860de81bf283509e61108db5130a098c4b08d7d12f21bbc306865d078e0efc31a863b04f125e64c28263044225e479cc60d1107220c32e497992c225e474ac63908d125864bc89611d5537462f186a492c33a7c01e803b1c2a0edc1e382c91b6a06e42b5857909ee14342328ea7274612144b080a5160526164bc82210c1a15f41e383b70ad6261437086611ba235f401e82c90d4211942544985930a37666be8dd181ea36d213cc2f504f1261623289791d3e3aac01d8e1509ee15e42b5850d1b6a3a9c9d18485130a2fd24c8c0f91af926161e383bf037e06ec14382f501aa039c6f3497992f236d213cc1bf0376038413c4979807e35f422f898491071bb476242218442220c6da89791d3e00fc4b74979910636d4759822112f20ac472c803d12dd261607c8ea692f315ac2be8427095e220c6da8eb3091208841db83c7059e25844b7c0f51af908a611487c692c306e4566803b03863852441c221004625846e6896f1dae220c6ca803d00763a547358e2701fe3c0c2328f2b1e3a13dca07488392c203dc6e64605837e06ec31988830c0925be6e6803f12f125ae97e8dda92cf4bf40728d6892c30edc1e382cf0442258407d80230afa15ac6b2803f007a00ec2578db91d2a36bc6d589671b921194af48dab1b7215ac2bc8dc50a1a13dc622496784e6) (q (ReplayFast.packedGroup 6 0x128c15282c71d3e4e4472c881f0f3208520d9c6291ac2028401681b30372011402189911d3e39646fe80c1054a08543e187c7274e20742238449085a11cc2d884c51fc937f60228e9f132218a4016822108fa12742168ea7102a523c9d392f70996111a6fcc00525f9377624e84a31d993726011802b00523a7c72c84a3058e030a6e2c47d272136ce33086e30d71220e317907b048e0b7c6f346bb8cc218fc37286ba805b08841318883005a371441c82791aca01b46d94dc59b8a3abc13a8e589b8b09dc1388e66805b220c0168263117e35f46c8883904e635d26d9c8831b6609dc0758df89b67220c1318eaf04ea36cc72c48839106098c6d9c8bf1073010c41c4883805a098c6ca863b110636bc6d24883805a365413188830c7639d46d7c60d2b5d220e31d860d04c609c44414d95a99639e472c82671af91426284874d1cdd358e6ca8d631b2136566ca8e8d04ce399a6cac26f04ea39526b1cd7904d235d24c2c1a9011920e630c82c70479058e0dc81bb107100b6131802d1bba058c10d81bd037206fc0dd808712c200849fb8389107320e4493820511cd20e60f781f911f5120624e92b882c7058c22e8ddd02c610846e4883882c7377497e8ddd005a098c0b1808712c218340dc81bf1bfa09e20b1cddd005a06b40d7819304c626142308163090209e20b1c57d0ae615ac2bc8d631c62377c7338e611c1e398c72a810903b6146c31581629ac715e42b5850d0ae614c46e28daf1ac63a347198e811c2218a408481db0a36058a6b1c1bb1b66358c1348d951c8e13dc0ed851b173526160de81bf08ce4d344c24ddd810200b613183c7077e15ac2bc802d1c4e018c033806900ca0bcc7198e371bba3904136826505ae391c718947329424da472684631c1a393c28984b91c7a392e27d8c7e9c4f098c13c8dcd80720232240c2c7090100b60168db9800a00e413c49859b7226140788dc59bf209a46f14db9814603c46ef4daf9e3209a474449859d0a09a477f402d9b7200b41318dc51b9a018c0338069107236bc9d1898504ca51fa6d7d4730c1a01a40338063037206fc45f8daf0c6e37f632e92b90d2602ea6e6c263011937166dc8dc52bb6086c6e64dc580ce37326d7c57302b215e429c83bf078e0bcc7538de71d4639e475b8ebf1b5e0b7c28f8c80907320e46e24dcd88c657946e2ceaf28d239e26dcc2630c3208f416388be8c0b3a9c742826d1dfd00b6230815904c615cc2b58579011a119422d804f00c6019c29893a30a1a26146dc8619047a0b1c0168ed31c463ba43028f18805b085c315826d1bce36d47558ea3005a38526dcc5790ad614342b981590a62358c6ca8db30c0a398c1348f189b673ba41348e5e9b2b39741348ed29ac7388c1348e0e930b15e42b5850d0ae605642988e891d0239f470886058a3613dc0cc8a8e844336cc78182211b2a116c77684651e5618a478e81bd0376181440a93a7291a1d2c7258f4100ca0dd40d681868c0b08846ca8f1d130a3b5c3028e6b0c1600dc0de81b9085e433c2798e27007606bc0a742219e3a08847768057130a3b5c3028e6b006e15cc2bc8d631c9614c40cf8db900fa09c47594db980f208844c2846d1dda3b5c3d387a5261e4e9c9d894071e7a4f3c7a04d63abc637f403592fc92df4f249f64221930a3b5c3028e6b006e36cc78184591e3a3cac13a822112de069c03e496f92de389c3028e6b1b663c0c22c8f2b04ea261476b860b006e0f2c2be81bd037215cc2bc87a7261e4d24217822b09e60cd40aa81c91b8908864b78e270842013c02a8e9125220104110496f8c0a39ac6d98f0308b23cac13a8f1d130a3b5ca69804f00a24bf46fe46058c0a001402182208c0b25bc79594a11b663c0c4b78f2b08ca365422c8eed00ae261476b802b1e3a389c6b1826305024fb47598e910f4a57ac35e86049ac725bc7958d630c260d5411f4d639b663c0c4b78f2b08ca365422c8eed00ae261476b8f1d0c2606e40df8f3d2762205440f93a70f5e501c7a086372942389c9f682630cba136405e88be92df3c74a4b896f26d236524b7c9851dae17f43258219037a06e40df802b1ac63bb4210929100423c746dc804f00e6534c7258e27033e01f43d3930f085e4ec4279896f1e79358e6b18629130a3b5c2fe80f500ae261476b802b037206fc0dd8dcd2bc637f405e92fd08fa01b421680db1d22205416a95ecabc703ac75949859b663c0c4c295e31b9926166d98f0308c2365422f8f2b130a358e13b8eb2930b36cc78184611b2a3c746b18e27034a261473581bf037a4d3401284531dda015c22f8f2b0c5201f43d286bd274e5234725806b00e237f4748935d1d65358e4c28e6b009636cc7818f1d08be3cac0de81b90e9a3cf4284896e930b36cc78184611b2a00944c28e27009236cc78184611b2a009422f8f2b1e3a358ca4bc74d1e79358e4c28e27037a06e4284835702a926166d98f0308c2365422f8f2b04ea17fc2298eed00ae18a478e8d6303664fb43d2874d0e964e9c79e8f41130a523428b9497287a3a42af6c6bd048d57ae1358b311c9601ac0758dfcabc7011424d92b8abc30f1c1db81b9037e02f4060804305954a460de81bf043601d40104db3a52236cc6e684bf078e0edcaefc2cb0afa06e42b581bf018202ec02284a6a52336cc6e684bf0afa06f42b581bf0086) (ReplayFast.packedGroup 6 0x217242dc1bb10b536861f281d28f8f18643e34799869a1e62240c61b0901367621092908123012c0484d9987ce56026c6c5a92b610a3614694da8673012c19c4d89880e56fa6c2d575056536062dc85ce9aeb4f94ae780be9ae34a749f28093028d09461288063052135861f795449487018c17b4991849e1ad49774987877a0ec4165496d87d6074a4b5c30d2751257e3bf9316914716e43c185d091071024a71487785ea0be4049952290430f4ca8348178a32420a3e7c69b23151f1e02182c704811e6608794c68d770154a4c44818092520a1dfc065021a06a40c6428185020efc13b826f212d0efe854826b21390a067b98f7504da3dfa12ecf7304ca3dc210ad08b212e099c7ba4197837a06fc0cb419f8c2a4f6a028d445048d00b6028819f005a36246be821501e635a2121c04508e100b610a8051033e363445f802d04420f1c0dc83bf093a090c179825d1b0a10849488453004601040218d811ada35d406084f7054a52e212ec19f050208541df82432ba2097445f84410f3206f40df941b00410a061108215078e0efc12182f90dca19841798051033e22fc24e8d8d005a1834140845f102e1a746ba8d81054a00dca5c84f51b39090e12e84810d7618ec12146bb8902086c12e8051033e08546b48d8d1afa22fc0168d910d76366416d86cd0c4a1f1c6c284212522114c0208d8127fe35b23e3c1bd037e110425c898700421e66022846c8d77120411086411485120612e8051033e08546b48d8d1afa00b41108d7905ae01642408d8529ae1f3c41488a3269636646d086e5286912066bc8d7d08a61aec6c08d9928b211646c8425d917e08840028480842b22fc11092fd000a1204028819f25fa01bc6c28d8d00d635c40368d790c66013c6be802d0442362484993e710da36644158da1289a18f4a6b82d51b6636920cfc21504f206ec9ea821504f236e4110819f2572128c12e81bf037202ec152847d090200b43e382290f3108566dc822100d2019c03188bf042a4ae40cf84a328fe06fc0dc80bb054a4ae423e8221033e00b412e88210453182c11448219d923b3473e93071bd508a601b822884bb396474f803704b91f1e76680f31bd51e6605180f31bbd06ce01b860b2741069634980bc833f06e40df82c7017501460d28221117e120402888bf033e1e640d981bb0f5b01b49ea4281850220e23ccc3c7077e06ec17a80db036704146f8405180a218d40d94509802a4f4212ec02d044206e40df80bd017611f415282c72bd239620cfc25d1d4e06940cf8ea300a200b43cc86370a1225823ccc051078e0efc0dd87990f5a379c03681b305ea036a3d6c25d01da3a9a3ccc8bf04ba3a9c0dd87c68a133afc0768de700da01ac73c886d1c6d097611081a5042b120445f419f9d5609740378de7033e03846da419f84ba01cc71b819f077e10840d29291078e01bc1798e7900aa014431c8221005a1e6403e87a50d7a220c9fc8eb6834b069410a8ea3000a097602884590a123a9a10ac005034a0884028802d00ae0854aee8e791d6e25b44518de6842b18ec1428f38834b001402883c7077e069431d82151bf20be4121c28504b9085602881a50c7606ce9ee8220834b069411080512bba00144b680eb1bc506960d9800500a200b4110824300aa0854807896d1b7a06943d286bd20f6091c3198ef0834b001413c8041004601f40758ddb034a37d210ac00504f201140d9807908d106ce002827900a206cc22c8041008a08543d681051c391eb602a8043004600b43d687a7261e041405194b51df51eb69f681051df508560828ecc8367014422c81b300a218e41108105050a36bc78a41b380a211640828e84832f0864021802080a301440808eae80a322fc03c8221037206fc0d9821500a2008c0158029004e37744c880c308a60b1c4104051842a06cc45f80510f5a065c43b87ad08424a444af804512d5065e45f81b3042a01443d68421032e4a440228d60832f22fc0d9821500a21eb40de81bf1ac24d3422980a31e123a9c74285ff032d358697e896b9d3e03ac6f547ad8442377400292b880a308540d988bf04420144002806f090237f2028c051042a06cc3d6887790ee25ac97e8df092d7088435dc3c7077e1aea43bc221078e0efc75386bb8d764bf417947ad80a217f410a88bf005a1eb473c8ea700aa21dc0208e011c2921de24082208f5b4bf40758de31ac2065e02a88a880a308540d98421117e01d49488041032e03ac028896a832f01d497e80e91bcd014602884212522010c03a85fd005a03ac6b08dc90c4a1b34439887726ca4d243d684f7032e01f497e8dd880a310849488043008201d44af8ddb00a237f67538df181d637c2028c02d044206e424e80c1054a37f402880eb1c03534c7554dfd9bbe526c6fa4ddb9c2a03ac6ed4dc9a5fa35848c38de69ac315f42b9856b0af24bf47004197832e048411547c781da4f546f34215842a0014082850981da4d0210ac509117e358411081b9037e041405d821526061f1a6b0d2b9117d142645f8221037206fc011802b0052009c4c88617094610fc06182c71cc6142470749919cba386430c82c706a609020d9c8bf020206cc75147c788fa128c9c88e9e842b00b411082a5058e085472c4799837206fc6e441b380ae08840dc81bf1b9200b411081b9037e06cc05e80bb08fa))))) (q (q (q (ReplayFast.packedGroup 6 0x59ce38584ed066559c61f8869b2c5e1452b37c6912c5e1dd219ec327067959b6126966b88124bbab34c40d0bd217bc35b8890accf43148ff80eb1fad59962f485ef0d6d598e00b80090179598600b80bcacbf1c642c681210ff559763c2952e962f048458b565b87b238cab2cc473098a12eab24d6491931595e11780b70599595601c80bcaca7101cb28c3e30831593e1fb8ce4ac9b19bc387877aac9718e42fa5649a8b2356aa95c53d2a55591e38095c70e7955fe203895ea88f55fc64c4337866e0aca176c041288d0a8e17682a2a657185499552d78592186496b4f2b9e5622b2b22c29725c2590e1659641808658fe309823ea5af00f411f42e9a5ae332a172c2e9074e0b92b1ec60f0cba1794394563b8c763acaaa4c595024a5522b1cc03b029958de2ec8728ac6b4e3416454af809652bab19c60f0e5158c60048011011958be16782cb248f010c9234c9588b614c260acc15192a2f3ab16c019001602f2b15d5e30f1958a6212841f0a15589e67296258e6e3552b11c31718c15886202895eac3f06440d8561d8e6e4822a1ad617286a02fab0dc3d105715866002814e8f5b0be43d682f4ac2f003c00280beac2b576417a561387da1c8c2d0877aac1f1034b0756118b3e12bc2ba8512ac1f5274069806503c558362f2865cac17112c2375609853a02bc9bf42a985521d8ab01d603187d581ea2782f505ee0a74954560589ca33c62189326913f33c48418cec8ffb1ff444f560386262faab00c07105ed224610e821b05e9127e1ee831b0cee224424f8762aba3035cae855ff8c321a7a9e5c75d279557f6272859f0862142aafdc5e30d3d55d6aba82f6abf305fc0bc8020abef57d403882f29d471d6c75155f585f20bccaf9c64127ed57c600280d8abdf339460c824519315536003808ca92f55346c642a381320a8aa49c4071e790386a49949701c203b481947118e22175a15dc5a707d60aeaaf6c70125da1c9a984c4ed0afd14869848520abcb01cc0c6455d905e2114245855d09f939061948e409d9b3b34af28c74abd70f74a8355e98076053aaf1c5a52bc557961858303187d578e347877aabbb01ac0c355db80c60232ad8c407256556be2cf84a6ab1f0f746e4849f1c4d5606321873caaff0ff4672557d8e6e138c29e81610a4155d6322873caad715dc2b4850caa9b0d5cace553f8b5256741ab877a9f573eac8b5953f1f793eae7d5826f04ea4562aa2c6530de9548e031806705e539f673e8beb060e31d2a82c2c703ad538e3279214a9b73f1c8db826722e90afe1f48345057d3eae7cf82691f55535e21f94bd008a0b22a69c3e904664f9aa65c5e70bda1adaa29c3e90466514aa2ec63728ba1cf264ac307063e3252a64c56f015a027a7f1cfe304e63ea27dacfb51f8e09b47f1448d89a21232a62c6e908d10afe15f83cc834b069416454b9a6fa01ac95954b587d2051405981cea93b02346e6803b039d526e51381e2a9334ecc3b054979eea3fd407c90a4a9273dd47af80e71f71305618783071829523e0328186a9130f0c16453dba7b63ed2a42c063144d520e5928065011951ae278857ea8d318dc3a0945d8bba1972a2cc6af1a75510e0319442a8af01940c6545380720b229c4c06b271150d6004818ca837095c17a540f80ce52229fcc06727ed4fb690292010d8a480a960c40d258138363468e0ca7cf02cc16453ddab1e1f4412c80710a694f6e7d482691fc54f461e98764a79318f43a246ab8cde0ae214ac2950d560b9a8c5c68f23154e8e34982caa7431594298535d80c601ac0d8534182ea113429a5303843e3bea963c5632a994a463ae829b079944560b691149de302e4778436182ce550216ec3a905ba0d82867c1bd06564b0278ac0d31e29420eab394f31ca90aee0a282baa01f54a43fe88b09fcb1364a494f4184664e3279ed2b301263a4279cc133028a0082795c0a71062393a72ac5910cf6395278ec18126f93c6633082ca9daf0f0c1da83c71dad3c5606880209e1304bc0104f03a6fa4b3c0c64eff865a1c3277dc32b004133e671e8cf89487019c5214ef18b4e075a6dec5a707d636f442e929d10b61a9c09980209ddb0c7418b8bc09dd30bd475982f89d574a7475593e49daf4b8ca4283cc9da70fec1fb8b729d9b0c2c18b8c249d93010c5124eb780de11b2759c06d27ed3aae02080be9d4f4f9494e804114193a8e19683cc9d3f17742ec87409cbf0fa472f4e91a6fa4acc744c06b01b13a16022843e9d03005c0c64e7d863a0c2c5e74e798e0e17d273ac49d09bd39be238945308cd39ae03382589ccf137c3e291fe85c70ea41714e638862129a730c4310251397e1658e5d868a0f326b8c5a31ae139560548e4f898a5572713c67b1c4d393614d949c9c8f0fbc05c82ce9c83102c1e64e3d87d636f271bc67509a24b1c719c6752afd38c6048823d007a11c2713c0a90571387624687dd900e1f7270cc13b07d6075a707c3eb253938361f482351c030a5c1654dfd8d661ad42fa4df58c3653126f8c037281d1a9e00386a69b830f646e04deb89ca568a390c4c10e41379e01b94b89bc700d48674ddf822651aa6eec05928ad376e01a945c9bb306acabe4dc987ba55aa6dec5a32a0936e630994c89b6b09b49ae486b80be21aa6d9c4072671229e1e988a69b4b12e4364862d05b6197c358485d8372) (ReplayFast.packedGroup 6 0xe8e2a387130b221d5c27185ad2ae6218c4328845255613f43b28761074611fc42b57278632104ab92c3e70efe462aaabd5190e32555ab91c06d111954160dc82bf0ad25412abec5b32af9568e2d195a2a6cf09b49b346a783721a9a0eec3ff03b90d860988360ae43165c6c0559f8c1e567ab8fc3c7005a19bc1db82ce854f0f7415355838b36560aa30c62b28c121de44888769b0b0f546c251bd84e609948de4faf9f5e5b8ab8ed71d11ce080c45e571d83e607dc45c56df87ba1d92b62d6c52dbd4536097914cae373ee413391a8ae33040c0788f86a1873f5407490c2ae2f038407580e501e63d8ab8ac10501fe3d5ab89c00f000a02eab88c6470be93a162518e84ae1f459c297570d84ea099c8de42a1854219b2a82c3e906a65412b85c303188530a6185831718515c2600b8009017d5c1e13282711f595be610c96f89e830fa41658f41059d5c162d4877aae0709bc73d570181320f32b7fc3c306523ba209bc4e9026d1c7e196871e9c8306ec72056fd884a17c42f3873d0a5d5bee79c929cadf3087416556f78c321a92b7ac66f00595bce97b92ff27214536276914cade316a497c80931ae9413e30a904f0d4954fe1f6953eaddf0d5caf156ed871a1e22b75cb01014e33bab74c73722895b9e2c485850b062c0ab72c5410a8e2e6aaa6c5410a8e351238ec3ed0e3a1dea0a2c3eb028a01140e7539baa9a4e6c07e81071ebd5b8e8b491ab04ce3eea7e6c10702023f327d7d6e31f5e09947d156e384e209ac8ae4aa58b4e129a195c0a7154904de1958136a3e717842f786a4a29b0cac8a64dd18bb2374238fc71f23e55b86003800501a95b7e49281f311f15b160fe820911c92fbe5f796c49e1301047844e858c2e3a12b6ec03b06b52a3e2a68a8eadb71f4414856d9815202945564a8f8a82151c5474e5d869e3972b6bc35303615b5630d8726ada714b49be56d1865604bc08c56cd860631ca5dbcbb72d995b3e1f581b91df74b8c77d83ccad9b5b34183830317755b36610831317915b2e18b830b16815b2681a82b122d15b1e10881fb1669347e2c385850b06347a5dbc31706160c745db4e81801e3a025f7cbef07ba2eeab62cbe92a0e2fbab61c011000a05520eec5b302c20772b60c5f10bbe1cb2b5fc3fb175d1fae3f5833ead7b088c18a90e4ad77100c20c56b183f22daa5f5cbeb2cf307e459d564f8e5657749135625948253940e74365879a0d9417953af83a61cb2258c6bb275e12c2af8c61d0e515776aee96791991577638a96b09bd7168c6f555a58b464f92abdc387071a0ccaaacce792bb94f9e11793e68f9f02cc09c81ce86f30de43e7554da7363d8c07d8fb89f1f1c640928f8eaa3f018caa680d6a88f001caf85317835a4df28d6c007000a035a807d63128ad3c4e01e808c9cf3005c00880d49ccf4b2c73c857e982b0ccc1e64b2795ce081465547cf82260ba2384cb27040a341a174c7090665096e6ad82e9262e1f3c12d8e671a11096e78982e907e64c5c8078a9f03a60becab48d8d0c2a356c1c4952f0726339464c8c151832571c122864f04b619748d6500f841607d48078d08a62f0ba47898d5b18c20c6c98b8a9f288e342463082fb199656746c692f90142046cab4866f0e1e5562a23cc6105d23c4c6ad831b262e2a7c17d8ccb25f20284ace811b2ad219bc1c48ce506760e4c60c5317841607d4684968d175d3c4e1748b2903de08145d78d09080e4c5a174cd5b1aba0ba46848205041607e41e9832116522a7c5d79447254a4cc46938d4909a2164433a951f28b2326420695bf1a76137c6aa84730b623c4c27195a4a88f0ba4684820b153e08145948d5b0642357463086771a76420c69394a7199655ec1c5964f114d0ba66ae8d5b05d25aec9528d2709a2164433a94472c4a0e4c60c8761255a54cab5dcd5d1ab63184a238393071e306415a8ccaac4b36843898d48a88f0ba454f81f5201f5a5c5d742e99aba2ca40f781ff175e2a7c6c4838f19965aeca9783930712326460c8ce5288e0c9c1749625201d5aee59481ff153e0e3c6658c611ab635741c982b51831399e1908e6687af168498841c587ae0712b50d59d025a5a84ae1552984462faa0e2c58f03890b8e12282e32a515ae626f905a8ff71c6408d87faad4b169c09c96a495f72bec10281f915652bee57d81ef16fd3c762dd8f1c9de30fbc77856b78c9e38daabdcccb183231841118d5b2af63572b5ac26f236d5ace1348fce962f047458b5611a9e255e4520833929ca5842b58c713197d5abea7895790ee955ee33b957aad2b19dcb4a56ad85be46dab55c3cf067d5aa633b88a6ad4f011c16456a5816a0742b51c3cf07a230c2b50d5cf1e295a7e97c95cf1aea2834ae5569d808a2832b4dc7930e0258dab4cc4eb0afd4eb632193ac8f2f0a4c1ea8796ad2f0f94a3e56958e2a1d8a723c6931c8d1da61ec8768ad271fb419f5691800e005c0a9568fab3a573c0a9568d87e651f2b45d2e928191f3e1f887ceaba3006400995d0ad130fc41e6568784620b32b42c61b0e595a0e16486612d03186434e46ad8032004c06a464d8d5a193436e47518e6e14f43a8567f802e004406c487fa89a21fa993c07903611f8ea798e4e8f234c9c0f3850e8ab70b9c3c887e30ab61e5ab3ec5db0e5159ee2738740acf31c5c6a356778e0a1ca2b3ac0410299)) (q (ReplayFast.packedGroup 6 0x18d435b86e71dc51ece2fd8ea12e9a09dc1368d831cfe019c84787b28bf704ac2fd8ecf020e3a823d9d76b1dbd17ee095976f2e9a1ecc5fe886b0c261ecc2fd811b02565dbcba68219129e55acba2494f82361d743ad85690eb215dc2898f0f09f6350c605894f0cea17d43298c0890d71ecc2fd8035023604acbb7974d0ad21d642bb886b0c3a144c5f986291b5a3c3c27d8c0b17ea19d49b24dada8de4bfc6f14bf39e023cc424184fb17e921ae3d9812b2ede5d344358bfd1e0121ae43587b302565dbcba68bf309061b445fc4bf38c521ecc2fd812b0eb61d6475486d31b5921ae3d986030bf600d4095875b0eb21b0c5f986290ca24d9443984f309f64c3ca37886a97e71b0c3d986030cde17ec01a812b2ede1104ba6875d07921d6c1dc8f010906252c216846b102a206401e887b047a0a94a0f8f2f278e0b3c98392771d1d1ece2fd812b2ede1d743ad87590f663c1430c869d0d862fcc78086291b5b4d9427984fb10d71c9c78747b3aee604ac22087b30c96119a3d9c5fb023655ac095976f08825d343d98dad09f6253c233886b2e9a1d743ad8759043220e430c8dcb0bea194c34e47b3ae9a12145fa84fb1e7e1ecca398f309bc718a436892f69b5b5d3479f88391ba92ff62418bfc8bf75d342fd94c10aee15a428585fb1b5a378a724c75d0eb22fcc34e4de382565284220846a9b5b4a7c2fd4d4397f61c4c5fa491d806224725f9c6ed1e2d21ae309974d0eba1d6c10c8f3f1d6a21ac2fa863b0c6a3a4c8498f3a90d7253c27a8f1e8f673d1c2598bf28bf704ac70f85fb2ede5d345fe45fbae9a120c2428e29107236b2095c86b088204ac236424b9b2e09dc75a412baee6092c43585690aee142c2fd8ed51e6213d430384410ae21d642bb929f1c4a378c40d87b31ca214c4724851b02561c546a14e51807a5d34a5645fb849615dc2b4850b007a5d3431485fb20de3b749fd948d295a39429fdc823261e378c716929fae9a5df2837c74d04953d5628c8e9a9da31d6c322906e84973d5443584412e9a1d6c2b885690aee3c6c7688f270c5257c42858f232efe092c710949f0bb21cec9fd873c849711043ad85770ae24a7c74580611bb613ec40a86bd274e463cb98851726b61cfc790835d04961abc6a6577f8d863b4478d974d0ad215dc2369369289e142c7918e8b2efa388427d936504da3ab2bbec03d06a606bcbbdd63102a53d5643584411e363d5423657738c3a5dcaaeac7472ba95d263ac87849eab4da47aa549f808e527aaead5f11e45491e3a397731e453d563a38f2290d75d24309974d0ad215dc7aa97730a165dec9238ed11e4621aca508e2090d713ec6ed8815274e21ac72295d51819491e7aa87492e923d5439886132ee6501c411930f1dba491ca5084f71c59491e015924708565df423e9770aef73ab43a48ebcabab09ac8ad8e8aa17b279c18f89509eab5d24309974d043242f47aa95d51d820b4c41c80f71bad57563ae875b0ae2575285ec4410eb615c42bb8ea11dbe18dc94f90bd1cfd3d56309875d0eb615c410c8f552bab18dc39e873b0bea0dd4aea50bd84d642f27aac66f0aee15a430997730a165d24ba68ec11e4e3d4427a8f550c6a5dfc364977a9eab19743798f54aeff194c31d8c0904d63a6a388c71110295df679f8f1f0e920b4abbdd74d1db63c8479d8f4b0056180ca038823261e14dc6f197799e8e530471557779c52530479f57759d3a09ac763574988ca184cba697492eea367c32e86371b1e1d246d157758c265dceba6875b0eb25304ab58726aee31d743ac86ef0d395dbeba6857b0ad212a441c84a6aedb0b6c6424bd185b22f42bb5c7472be23b72bb4c7471e8d19f632f86c50cf95d9e3a38d9eac970864309964aaecb4c3c9d88f1aae231d743ad84212e215d8e3ae87592bfe1a74163847d1ace00c49c857618dd63cdabafc6d70d963ae2ba9ce8b08421d742bd83cb0ae215a410c874b1d364eb430e874d1d3156063ad9580ae9b0a24ba9974d2be25d766cf975b8e9a363abaccedd0e9a3b429f1c5fd27c55d5e77a874d1dcd5d5677a87471ded5d4eba681012ea15d3eba78ebcabe31d6c3ac95f0aea31d6c3ac974f2be23af2ba7c74d1d5957c61aa95f0ae9b0a2c1448d9302023ac2983ce8f1d621d741e483c105e637ec36093070c7e3baaba5c0f71d6142f63ad873b0e7a145c1ae90bd2e615d263798da6ac971d743ad84212c955d1e3ae857b079615c42b48edf1d9610849d64a8995124f8aba2c75b0eb21c9a012c0250bf2247257dc5310e7d2aae5558afaae871d743ad8219083e187c2fa46018c0213d42418428ae830b54360573f9e76461c76c573d8c5218ac7414db59d163ab46da8df68bf717f42fd8edc9bbb135ca5e46bf8c6609946ee86bf0365574e1f395d2ae7709b40308050ae57165cb95405980b209b416b8050ae730ab480d573787ca073ab9ac6350c820a421a5c34b292101463158050ad8f16e4203937ca48f00ac301842e97d75b1c5f547cb86aa491a191c06105b241ec3e58322ae6711d425657318c664f023dbc48900621edab97c62d0bad314e629867b1a395cb62db952cac330044b0c4bc58cf22f12b95c50b0ada173ab94c3e70ee93c762038f1caba71e043bb53d18b2e4ac280cd5d30d3a1d7480c489787ce1e0420c48578c9e1d523b2c89727a1) (q (ReplayFast.packedGroup 6 0xabc625424b80461b1c354866f097e5dbc75086f5090634a2095c05b04321ccc01e974d047a0a942b88421043215a43ae857b07964eb42fc8023090619f443e881d2302375c3a592468063008c363866f1daa120c7588ed50d52008c25f976f0ad215dc37a8f1b00621874798850b09ea3472018c023097e5dbc354974d07820864b888e311d1e4bbc16c8c7c8047016c095803100460dcc1258eea86e7592c2328d86804700c4095802300b65d341b98ecb1dd6106c3018613294257c470d8ef51bb6205429b8ef90de6197229bc6230c6a18dc31d8ef31dee3a0c32f86ff042e175a1b9c03113b6592c75885371e5e3b54af883731e623a3c02a907b2eca1f324edd64b1d6209ac1b98e8e8a6f00c4b25812b0eba18fcbb086b6806300c4095853713b52616032898493b71d744ed845b1b3618fc35b86eb1b4d276eaf8805b2ead14de29b8079123b192c2364537806204ac01185f92be214dc7a3874d1e4108de13782368a6f1d7431f86c10d6e0b5436183730a6e22d613b97028a6f5d4c11bc05500a100c6ba8812b0062116c09580310c4a008c36285f9043208dc6c182770ca221c435e85371cfe5c44388c61d2eb114de16c86ba86e75d342b885770c8e144403a94b306e614cc9914237825600c401185f92e9a1edc0808d670f96367c29b930f10e6461c11b87471da2368a29bd74d1b1e14dc3a380011b4622a44258d7a8bf70b5416c8dab1af500c602d8ecb0062461c439930f0bf604046c345fb80b63b2c2b4857726d23bd46ed8e1b0a164a7a018c05b04da09dc74188811b0d008e02d80231d963bbc75285fb1dd61c446c3803104da3a0c440d44f26d25d52018d74d107236fc01885fb1dd63a944408ef3230e21cc987939108fa1ac43788ef891031d6437286b109ae1e1477c4711ae9a20e46df80f71d4917ee752974d107236fc23280f71b0d008eba6964b00463cb441c8dcb1d6203dc125c45b1b25008e210875d0eb60864011863f0bea1adc30c86eb1e89008e10c80230bf65c4430c845b049517ee11b8e7b04de116c6bf423784da09dc22d8d7a8047220411b87110eba1d640118f3b2bfe13642234023a30e21cc98785fb2e9a53e422380231b89220602d82191db21864399d76b2e8d08de210875d0af60f2c2b88569043208dc388973f230e18649d68f4b2be25da2388c4210eba15ec1e585710ad2086475a8619275a3b043a595d4846f5d34439930f046e3ad441c8db700624e4423e86b10de23b1a11bc873261e5d3411b8f3b1072374c0188f2128a214dcbbc423790e64c3c2fe823708b617ec30c86b12ec611f4015842c8bf75d3478f94510e9a5dda11bc4210eba15ec3ad83cb0ae215a410c82370c864eb4449861d1e7e1d3478f423790e21af42fd84212e9a0f243ad83b90ae20f042bb82191b56191c28880752e22224c11b9323059e21dc0be85328bf717ec3788e9308b60b6435d8d968bf73a7416c86bb08b6369a095c05b1dca592c78095f10255111e3ae87592ded04ae787874d1df9016e223812b0bf6016c78087111e1e3aa413b826d1b163a1ca2793b68e233aa413b93691b15016e09584472ede184c7248613088e016c2fd812b2ede5d343ae83c90eb60f042b4857704323c144408f0d0c5a197c38885f50c6e18ec7888e870e66370cb208ea905ea0b641358d8b10524da4a508df31e1e387c28984b91c951cce10b8603083a247440a93a70bae1cccb984711ae9a0034884844702563c144408f0d0cbe18b402d8603083a0f241dc85690eb215dc16794a10f96387c2898f0f09f6376c4f288b50e212206223812b11021b9c78b48818eba4f4a223c5fb02565dbcba6875d0eb6086422388810c2618d428485f5001a442411f894f0d6e00341e483b90ad21b9c1678ec701e6382c88c97751b4e373495f938c929f1d743ac86e10d3922163ae83c907821adc06e864105e52206095844108cd1ece6fd8de904da3792223d74d088e1ecc79d88391ba603fc75c47b3888e1ecc6cd81051d711ece02d84830cde1ecc223812b2ede1bd401e86c32e9a1d741e4875b07720864309828d2c7e21ac25a8e05059e20a6031803d2e9a15a49c692bf1e251ece223812b00b65dbc3588f3b09063ae436a8d28888f04acbb7805b0882111c23346b18eba1d64b4046719b9603fc758444789661d743ad82190c26111c4ee85f4888f184c259875d0eb218ec329869d0ce20f241e082f5088d19c624186c71a29111e7498eb50d9e0b64642405b82565dbc3ae87590f663b54309805b1db21a743768ee280b71ecc76a812b1d9e1d7402d86c30d8e4f4c76d405b82563b3c3588edb09661ac476d862d0256016c3d98ed50c263b3cbb7974d0eba1d6c10c886b0ce2121c4428dbb1052024c8c784471cfe013c02b805f0c763acc6c18e3f1e2605bc06b46b180b619bcba687b31daa184c10c875b0eba18d42fa800d047e08f488c8e7f0a1217ec095976f079215a4750826b1b063c4c95f8f408ce31ecc76a861302565dbcba6875d0eb608644358ea10ce2188c31a863b1db639fc32f93ea8ce31d743ad87590bea14244ed89d90ce23b8c3738edb0c5a1ac416a82d9111a39fa435cd151392194c2fa405b8f663b540958ecf1bda12d402d882510d63a8202dc05b0eb6111c22286230c62145c39d8ede90d71d744408da51db6) (ReplayFast.packedGroup 6 0x1d7420f875b278e3f94baf804b0256092c6a083731e424da4a4f8f4709f238aa1b9c00100b2115cba180310c8a03e409584b31dce1d2c77b424b849612cc7738ef70a3a52b4721424b9de63d2c28c8f20825703e4000861f297a00c43ae841f0eb64f1cbaf974d0122192c7f28d3c81ff3a9476085191d5900c600094bd0c3e016422b80f90c965d3404880312ebe3f9460e80ff1d4a3ae475684b31a5e4da4a4f8ebd09f2385a07fd74d0002024407c864b297a00c47f2975f0c3e016422b826d1d063a2c74b9369293e12cc74c84871c2500c600094bd01f200c4ba6809101fe3c7c7568e8b0d261b5c1368c1c81ff15c4000861f00b2115c2bb97430c7a14bca5e80f900625d3404880ff0496527c09540ff8ae2000430f805908ae15dcba1863d0a5e52f407c80312e9a02443ad87590e4e03fa125c5710002187c02c84570aee14bca5e80f900625d34048875b0eb213e4393824a8257386c70b8e291c5e04ac709424b9dea3cfc75e8f511d3204ae34986d70a3209b460840ff8e9a3cfc75e86930dae30246a0826d1eaa3a0a07cc05900620004ba1974d295e187c048841f0ae20f042b485770a6e118c7968eeb1e3620e46e59369293e5414798850f1c4a52f427c869301f203fc31e8f350a5e14640e18b1481ff3a3c75883c907820bd479786cf05b2323207ccf1b1dd61d743ad85710aee4f1c3228f2f1e6a14bc25985191a59016602c80312e9a365c6bf883901fe359a02cd74d0062041475a883901f236da018c4bf00025d0c30f974d043219bc081812b0062364c368824b00b2361a125cd7f1b260f241e097110c7e35ec37a8d9b05ea09b45e84059ae9a0004048866f07920ee4167841f0c3e5d0c081812b0062364c36885f900b2024c6bf862308820dcc6bd824b04da5cec31e82d51b4621b47448d7286e704ac08180311b265d3400080910cde0f241dc82cf2e8619146d187cb2ecd01666bf8d93097e1d741e4875b078235ac02c8d7b0c8e4f1c6c386f51b360be41b9976c806304acba68001012219bc1e483b9059e5d0c29b80310c82106c44286c3088e37bc7758ea51d0617e402c444780625d3400080910cde0f241dc82cf0836221436197430c7a19040958623088e12d46f28e071bf61ecc03085f90ca221c435e93a7269636d2223c0012e8600c431e86412e9a14dc02585710aee14bca56810707820f141bf8ead1cf63b0471d851906be3372018d74d0002024433783c907720b3c09584bf078200c437a844708360be41b98c8518020c1c0788de888375d3400094af0096107c1e285770432106a223c537088e3bca29bc4570001111e09584bf0cde1bd4018974d000202441e483b9059e187c2b4857708ae3b9c2239369293e3bd470d850f090f13e469744478002115cba694af0096107c1e28577043212dc6f7841b80c6024c9ea808d269a445478481188257000408197430c46192cb2586350c7604ac231824a86e712d42598e048497361c6bf8d9b1af6197c25982d927e6463a095c6d50d8e3ac431a8eb880b7527c28740318da21b1c797402380d64f52000c0312c96000403c8023097e11c2018c00100f2008c25f846b0002016c765802b004612fcbb7974d0432184c0958eef0c06120c216881910f600c415283731de6092c36193aa86e71b1ca0f403180b63b2c011812b1dde120c000802b0c0610b440a861308365d343ae875b04325384884800d0bea14dc1aa8ef48003008c25f976f00b65d343ae83c90eb60ee410c80010c26592c7658d87007a0a34b1f803102563bbc167848304963bcc435882906e5092e3ae875b0c6a17d44e986e71df104ae02d964b004612fcbb786b10dda3be2018c05b0002592c7528023097e5dbc36186d50d623bba000c05b0002361c011805b1d963bac0958eef090600f425f976f2e9a0ee42b482191d4a00c46df824b1d0609b49b3894b1bde018c2434373896e37ba125c05b1dd6016c44040318da217f43db80e500623bcc88c8dee8257016c7658023097e5dbcba688390d6236fc75286c3110200c6741973d26d5000600080310842008c25f976f0eb60864bb9812b0e9a1d2c79f8f510d62111c3218892825710843ae857b079615c42b482191e3e3c8c30c8747275a3c9a018c00100465d3479688390ce100062108023097e5dbc3ae875b0ad215dc10c80310256000476a8f2f090618fc2fa861d1e623c6c28584f51e3612fc2b885690b9a170c68d400180023b6c10c875b0eba108431f87110be9000600080690c8e4c8cba685710aee52cc6d440018046120c368866f084212fcbb7974d0eba1d6c10c824b0c7e17d430e80011d321d347454001800209b4ba740018c5618fc36885f90eba1944439930f28de0004ba0805084973a5c75c86f504da2fe2095c03108421d743ad82191b26366c31f85f50c3a5d72018c0311afe008c0188d830906364c36386a90cde12fcbb7974d07920f042fd86f518fa175c17a806f211e57c4bb38da28063008c36386a90cde108425f976f2e9a0ee42b48219007a01a401885f904961bd41b984830f6e175c243812b1b8e18743a68dd48baf2fe435483c907820be46d58c7d05b61eca1b9c5f900d21b1c354842107920ee41e0856906e6121c17c8ded1b56016473f448781264e340468021025a4a721b9c66f07920ee41678dbb090e)))) (q (q (ReplayFast.packedGroup 6 0x4f5c055812911a121b62df801f001a100c4af841907ca053443680ab2b92234a4bed4cb0dca1ba4375882912fa5ca4ac585a12d8126568ba919d04da45824bec5df0be21ca41c4897113fe1c544d549718bce17c439e893da5124a5c3a5927c905308444e34775938e2454b4b893c88470c4c111901684ff20a423e94cb0d8617b42f384210846107c4b887750b4e25f455284a90dc648ac91d91ff24b618a42fe8975014620e4131928300563f5c13f86c123820b54b9d497d89b2532a4bac5fd006e09cc9414971840e24524b3c0c9060641fa414c4c913b9030e061882892a3007c2f88389071e0cca49cc1fb127125364da873713d5252600082ca925f00041e483b9059524ae0fd893c91cf081c0fd88e68eeb108c20f86e90dc22a921ebc3f10eea1a441eb96c091a315342a388d0924f1a3cab44919a34a489c13291d68a27167c28948d38a9a150446948df8efe55a434897250b520fcc46f49118bbe17c43948e3d0e4d242638984df24bd24062c788ff8e2e4b22477c5a907e655a48c588ee8eeb0fc4348877491f70fc4a8e48ef8d2235d246fc01b1ae9236e261955c91af177c2f887290e5a1684466c77f0d22562a465c3f303ad230e3898818917b1e3412d48b9a2e2457c1358fa690330f4caa547a387b21e8ca8c47cd8a3e450a352c1290e52107c21285a10a1908063ac81b90b524b2a061c7130f9902ae2f685df001a006c45e80ab1032070c10080c30d4a41c445c8203118619ec46f48b993de19ec4b848199212244445c88ef1032240440ec4c110c102ae45e85ed0bbe02ac48888b90d4a23bc33d910a815722f4006801b040202ac0618203103a402a45ec9cf11fe080c46648b990da0804b2988b9117a2422100c86d1196235c10096531379232e10482032ca6232a055c971001a006c4e780c30156402a45ec20f11f5207605588c28f9b1c544cd45fb8d86137a110c8650b89058e11084dd0ba61e0c0b1859d138e081448a4163844213742e985cd0ae21e0c0b1422191b608843ac85fb08ca135c45e87cd0442166c2e785b9126a20740fc83f31232270245ec2210eb2236c26b87cd0b36003400d85cf0b7224ac05f80bd07e2363448c8927117a4afc99896c0924f07d41058926917b22f40fc88ca923308846c6859b0b9e16e42db85df003e00542f884190806525c0c8872d1b422462495c01b002a035c2f685e70d6e166c3ac85df25f2038c495892f0d4236640b1492b92562402071c0e31ed603a47fe40e381ea038c7c147cd802a00343e692b912cd12e64a484b90966426a4a4d1bf096a427a499c93301ea040481c49339f7e03ec7b4422193f627fc4ee85ed0bbe24cc34e88db0bf6005400d894d1292035c4eb893d0cea032c11090d11bfe1f324a6c5c90b3a192c4eb891508ca19d41ef8fe7020238da4a4c5b9037617b42ef89330d3a236c2fd8423084a15fc4eb84650cea365c0808eb49267135c46d492b83de24aa497c6af02c64ca44ca490d81ae16f246dc421083e11a42fd85df0bce0a3c32e47fb8b6e14ba2fdc92f0bf6108420f846709ae24cc3fd89c709ae12fc4ff89d713ba0f4c2c8867508e638cc8418205115a25f448a88312b3245f23fdc9c113b2274c4fb8591083e10948418975041607e410288db126a2434a8895a32b4216741f789b113c2268c94e83270ff524ce2cd87590bf6058e4e38423084a058c0fc857f0b7224f2497c421083e1374233481d926a07bc48645fb8842107c2338421003e0054006841f08da137426b881d011a0e1c48c85fb0b6e5bf248cc01500365b1c4f380d70e7e246446981f5125d24664da87371232057c0b088bc923344ac0779084903b0e4c1c78389035a06bcb6389332d82016c4f3873f103a24644a4894d12a256544a3481dad8200542f393f70bbe003411f84211396207429e8711133a445c8bf499d84e609948e147118e2247a240ec5ed0bbe1a744ce90bd103a1c5c90c49e7884210944f2c5b70a61272e2f685df0d3a272c4f089e5063e193c33a920c93bf101ca6649db819a42aa4e6c405276927261c49336934f16e44a5c59d0b9d24ce20f842528c922162cd955a91030ab40d946bf855a1afa43ec40d2b7d21ee2b1929c90db5c74499486b8556417a414c9e50e2e269a40ec9cd13ce19d44f448198b5e24023e6c423084a171c2e4857e8db3222c36c47b7881a4df23d9c30f25b51d9e2a089de8e671ccc4e484cd13b11cce26084c713a5142628480d8848700e41214711a412147c893436b86d6512237fc5d90bc61a82358c121023a2b1233ecbd9157e047c5154671a98a4eaa311d33d081222322fdc1ad28ad175e7ec8fa304e63eea29bc3e52a05111e2238487820203bc7be4447a14e03a47dd441b87ba19dc2c3876686e70f946b8424b8c2a1dac3b7412b806e10ba02dc59b2ba500c602580011b3a52c2000c03100b63bf400097432e9a52bc1aa8f0f0e9a1d2478886371e01016eba6805b000203e61aa94ae80b75d34000861f0ad21d642bb949f0a1e3774a5e84d900b61e14794405bae9a000430f949f0ad215dc2878ddd08c2117ca5e849b09b2016c3ac874d0f0a3d4a02dcd932e96372a02ccda31b1e14646c3403180620164000861f2e9a15a42bb936900b500c62b880010c3e016422b85772e8600c4322852f2e9a024407c864b297a) (q (ReplayFast.packedGroup 6 0xc844b948e5840a2392607c90f0cee23b2604c11f024223d25fcc1b70b6a2fe2603c00b003254ec8c580be980b135c2e54c01a22e444c8bf4bfd83f207bc47c4bf988e6528a5fac4d70ba52fce0dc875907e64b8a5e8c00b003202eca5280be92c7258c38a897691bb231c38a88dc95f7258c460811d11d92a960dc8aa4928b251438a895893c7004c00c80d8934b269438b89e2958b1c4c4cc4aa588060f949714a3382de1cec1bf40c388120a5c17c81b907de0f341978331018602b405980209463130ca9349ff8e46467a07bc6392311038607097172e2a3dec07b8ff893f702a40538ad493ef134c2648b9491230be4448893893e700041e48775059227be371887693d7003c00280bc93d3101c44b43ff82c21cdc1ff92ba93cf103499c49e1a1e6437c28d90ee93bb10344e349d986024ea24ebc60f2625274e1f2859d29ba272494e49cfa56652e449649cb89da05ec29949c9ad8e26f46d940c3852e0bcc97080c30591216e2dc885a938f16e499c800d26f9270604380810041210626a884126bd26f60498041001926c62cd85b907e64a74a6e95cf26724df4049800c806700cc328936510e60484a54412b8c1613dc09549abae32430a4d1c4ab0672028a4cdc5b722ed26360228e85087e186c3bd46638cc6025c23d400d801a4ad21b9c00d06e525f60068f1c92e30034b7d471d801a1c724b7c00d2605256e0068efa92af0034b674951801a3ce24a6c00d2bf125260069114928f0034b504943801a36f249cc00d1e2924d60068ed6925b00346b84877801a21da495c00d1ac1224e0068892925300346fe4181801a0602488c00d2659242600695d6828f00340a34905801a4e6247bc00d278d055e00681568beb00342fa4021801a008220ec41d2e5d23ce47990c7096a48fa479c4b3096e42d2475c78504b5239e4b794ce91bf138c46bc58d2aad234e2b885772b022bea468c75b0ad21d642bb87290e56186c28648a99152234461686751865234633d8677196922a665b8c350cf23332414c75d0eb2183434e47678c1a1d9a2f6c0010bda396c6db82b11d690a1e31d828727f11d9e376869e8e670004139826d1cad1ac6000827304ee35da352c0011cb519f613982651d1d17c64148f048bdb00042f885ed1cd917c615682ab1b9d00de3698603006e0ab477045ed855e36c22f3c0011af635dc6cd8d9705b21b241568c268bbf09941388d7a8a93000473d8e5b04ce35fa2a1cd3719261abc6ab442189ca142a191c00d059e0b2c049933e84031ac433e41979d0a5a143bd416382c6065c60385431809065e2a4853f181d058e5178a330a7628c2061c00d0c32241200fc00d032e09e2006c16313e6084400689c6803715a42b885d0802b158c748400d82c627cc00688d303f6368400a8563257e5b04982857100360f8c0b189f3003e1dec1608951080e24aa00fc16306465b042f385df01861e141c483930cba25c200ac01b254a3684191816313e60804488801f1b12005421087670f0a49fa00fc3230bda177c34e816313e61ccc49c892d125224d433a8908801b058c4f988d1001a25f400acd8907122532006c00d0036007c2f38015080a0a5c1c983891dd100562f38015139100360b189f3001a239c210c5e70be2362439d441fa1625ab491143d7880a4bba16fc2df215d00360b189f312920c8c00d816313e6007c2f385df001a0e3c9778393047e197420f83d7131a0c7c4a1441fa36a45cc9098269083d0f5e187830712ad0c8e00d816313e6179c2ef8015001a17c446983d70842237c39e9337134636241c9838f129a235c11f832301861a9499888a9060e46d4103824511ed0b7e8da82df2441237e1c488d28843234c00d801f0bce005420292ef13560e4c469432380361b0c152840f003e1084925929323aa468c9128265064522a610388f287af006c00688df0d225c943bf972907ae0f8c1aa94028e8b15342e246a5928e1c544ad4425a7b6099c13a91cc8037234c1c989b10712006a20fc20711d5006e4d18d89129a179c2f88745001a177c1c9823d003e108400a801b071e109406c899b083e5b0493c9197238e490c93d860900c2030cb10865d24e222a4904441f871e13cc2108015083e006c8cb91c7248648b4352860b035e04ac7ef881504ce52524cdc38f1b12101c0b189f30bce177c21085f1083e1d9c35281ab26fa158cb1487292c4219744cd46a58bbe17c420f86a4884b3624203816313e6003420f842528264acca5681ab0ac614344da87678a8e1d9a4dacfdf01d243224d8c5e7002a26ae1c493f69347058c49589f2933706bc236495183720f944a883cc92fb058c47389f29293101c473491590261504a8d48e3835a14d2469c16313e6083447148d191c6080c48a486d85d60daa414c00101460ab475447758792252213fc0a32e0e5c6a107c58d09c60484aab40e584e209941398fb081570004164401f803e058c4f9401fa99602ac20f801f08421b9c23340ab84fe275c055821104fe007c006801b01ca416c05e81c103f61dd2072c01f23fe08444e3827f13ae005400d80e5014e431448a969701ad02ae26089dc803f20a400f83e10155007e4be801f11c6083c4e3401f92fa532c375827f0bbe17c4436839901560f9c394801e8157532c37585ed0bce540c360401f8b7e007c006841f07ca) (ReplayFast.packedGroup 6 0x10241bf4913927e24ec0f78912927f246c498c1bb0eb2346a48dc8e91389243e3be8c06920723f44928211126123f60fd81f913750ac6b7c8daf0561228610f8219114123b6052894491d3081448948cf89ba4f7a465c2691af52306132827323951d962c687130a7a1d9216dc21b236e17a4009801d0be655dc0c68741225a48a4991835f05b647c245bc72f0b2e53f23b3c3272cbd17c62db85328af711a414784668943128445b88ce894330244818998883f16a446542ff986a26fc18d896485b7147c4d7402f85fe0b6c01784050806101c009801d12f624ec4c98303083e0e3c0c3441f84360e341c7895d11c209140ad911c85ff00bc20189b285b700bc203893b005e101420189a912f626cc4c982db05fe0e4c4ae42ff8436086417f82450446456216dc02f080a25ec20189b3080e004c00e818711c2056c4c98013003203544b342ab8d52107c16d82d9214100be017875913fa00bc25085e10be61d64394897b077210642bd87850d860aac38a89a8855b136473142ab8eb217bc10d82191ce23a6475e82ab055a375479f91f30ece11f42518f311dba18ac4ba457b805e0ee420c897b094217842f9802f0eb21ca42bd85690bde1e0c34f88e912a6230426b89f5094e17c421886d5121a3af2474c5e10be61d643948f3f1d6a0c6c4d048c18bc217cc3ac8729043219dc4d08e71055a3af2250c38d071e2574017897b0626086c48785488563086c10c82b11d62396c1348e7a8563086c10c87330cfa39a20f6c95312ee25cc33a8968805f087410f802f07ce23b2017c5e10be600bc0f688c112360f841f2841705621ca40058219003223a44bc866f11ba24342508677134223f437d893788c204a2487c00b0026023247ec463025112860ff890e856307b448d83e507c225e420b88c1005e19bc2f085f30e521284486812908c60ac423085d30df6096c47e8207121d12862f085f30e52002c10c801911d10ac648d83e1082e07b41f288c1005e118423185e10be61ca433782190df6174c49b84a1056226844f68207181d24de2f085f30e5219bc10c893f056212b44d089ed0ade303c33b81f3262e24da49fc00b003202ea48dc21d043e23b2460c21d043e23041c783e112360f32460c21d043e2304476cd2d079923062f085f307ca105c476872912c6246449f839303fe23024bcc00b003a06bc0a649198436086448c49598bd2178432e495391fa27d433c89d491fb19ec33b89d091d302ec158c8e905620abc8b848e9a0420ab481e41ed805e07b447488fc928b086c10c8917a04a3d7c133901691d30f941f088e9122e178410d85f304321ca445c893f244e0ab48d24917843608644b1894529b60ab47d4826b22c123a62f0800b003a17cc10c839327ae1ca4474896311ba245c87582ad21f9245e48b82ad03423ea248bc1a11f8d23a610c9227234a23a488748fd83da1062474c2ad15f507b6017821d043e105c1e68219043636540dc81bb0bc217cc4a981ed122e23a44ac893f071e07cc33b872911fa1e0c4aa4953837206ec0058013003a0e4c1c393d7030e4e54470490d934a1c5456248c784da3e9245cc8b9118e46cc1338fc291fb086c10c899f13da254c11188b891eb43b487d826d220917fe8ae826d2321142610d8219132901468cd826d22bd00be01692e307ca002c00c80bb07c2086c00e82190bfe00bc499903922da46bc07e91f708c2477c3058465241a18ac134897907264f5c9bd90f711ea00ca017d2e307ca002c00c80bb0bde178410d82190d3e47cc47e80fd09b24e6c05191a9005e476c23191f504d2020c4bc402f8016006405d85bd23e611f42f785e10d3e1b0c028845d0432028c305802f043646a48fa862b04d24a0a028c5ef0bd217842f9801923ce142410d91a900c20864051860b0d86087416a82f50dc247d4134805091fb13642f785e90bc2086c10e85f3003216f447e82f50a1123f637190408bff00b497183e107ca23f40058019017617bc2f080fb020e243434f91f30d8611f426c85bd273634bc370905113c60b5410d90270c56086405185ff12ea5cec8218457209134be083821b01f6409c10e82f51a5e4152486c10701f6086c10c8933203e40ac82982651a86243426f847d08ca118483390470c5608a418d89749a87086c07d902b043a0bd48358d2f85b2262410388f0921b1bac83848fd8016006405d85e10be61ca447a890d11fa03ec083906d20a613744d0490d8bde178400980190d3e47cc2cc84db1146243247ec8f50bc217cc394800b003202ec81c921901fa26844b191f70152029426d88fc91eb17842f987290016006405d85ef0d861a7c69790392432258c05288f50e2a243a697c5ef0bc21b0c34f85f30e5203ec18d896320d934b60058013003206e405d82789a3b087410f83e32df25bd41e649a193421c544fa49ed933e1c544f64d1b880e0f9c9714907ad8a4d8448348c784e209947d948b7918e049445b41959a3606540cd81a121c1065668d8f8d032a3e5268dc1a3034e06747c54d1587c60696005821d043200640d296f89207047448143a7915a22c411387e72c360e9c2094cdd87724a7265bc5b9002600649c3937d081a0362646ccb5191a232265ac20b03fe23e2646c205116d23965fe88e5124931f62cc9524989717bc2f092a507de1a74b7c4c35862e))) (q (ReplayFast.packedGroup 6 0x1ca410f810b04c617a410e82191386265c2848daf072a12848b8822312ca34144924509843e23844e185e10be61ca4250810b043608648b891b304d24842114c01d082a244a10fc01d0216098c2f485e1043617cc10c840f043e3eac4ac8daf072a08a428487291172243409e88e88a1300742f085f30efa26c4483813d0e5a2602156c2ad0aea33c2114c2190436087c085801d04c63eac4ac86f304fe17842f988e92b3a1ca445c890d0b46297c114856d0b8617344f643118ac64df210fc8e1081e00740858263072a1e1c0d681af081e00742f4821b0be6087c3c488e90b3a4a741d8837f0e76097626e8a728453042c10d82192dc5069612e826b04e2422200ec229005e0a9408582630436002c0098219034a536c4c2801c845308a417fc10b034a0c444e242298216098c10d821d0432007417f8229073a0e6c1a88ec51d8e1424a6d8a69284211741b6853485ff007408582630bd217cc114839d06ae246439d92290e92482a114c01d0216086c10c81af29b507b626e85d28257076c894401da1fa042c10d821929b614248db917500260074231845d23ca482c8f8812b00c218cc40a93a7291a11249a5912d0a2e48a40d694228217042c10881ec821725740858229138907b64ae810b045207b417f89b313750bfe4ae810b045217bc26e897305fd07b647088c912ba042c46a81ed0d3f137495145ef82164a8c46441ed92ba042c46488e1045225cc2dc859d0f0e17842f7869f0ba2487426b81ec91ab08a42f085f311aa0e443c4872913da489a46ac22911a923264ae88c90215237632d8290919308a449d81f91389128638a899685b7167453942298bc200bc47085f312e60e34394838707260a940d284a1244e237448682db045112862f085f30e5200bc3c18415134a3af446e8229841a27b2085c8e111d225742f0800b043a00742f98219119200bc08583e3054a0b2cb16847d09460e4c1c6814d0e5204a42f085f30e52002c00e814d0432128448690e9045243fa464d5b5137624944d68cb5119223944e188f90bc2002c00e85f30722265c3948715064e26dc4df828f139626e40aa8f8f024a040487d49cb8b725c84379872e937f086c10c8291035a32da4dbc9c30722265caa489b90f0e5c82492cbfd2b6a24944dd9511191926ce18b81a48217087410c810b005d26c62f4821b0be6087c20595bf146526be287843e935347248cc82671fc1109621293db22c209bc8ce49a583720fbc97149a18b0e546ca8c48a18bc217cc4cc813b0e4e22824cfc3d3114e4e4c1d2950c93330fac09d8bd12b0926562068962846308c470049938a225c3a4b7c23312dd263e31c8073264521ee43d937c9317152c6f8419f8ed6067a4c4c5eb0d41077e03581df2ab126160d7808c8c3f187ca4f41df81b2077cb80498389ae56ba4c0c3f32e0925fe1c4873e92f700ac5444979805653524bbc009000a0632156c59f055925ce4708c4a92030494480497183764b024b4c03b1309259e2dd89ca92ab2fcc4d844218b2e10824a7c60d2ee1182e1de860a8cc7125c33149458d0e39324a1c0011cad25060008d76926b0004734492380023992490c0011ce5247e0008de0923752e478142a78eae0a9a1b2c40906c90b8e1fe82e2921f529c4a1490b87ce560a481c26d28c123f6740943491e30fac4b848d987765bfa462c3d52d290c6618c96a8857f000415f476387ba389a16ec3fd05b91b960008e5c8c170f2449a44118806257a16bc4e90a190aae14b8e46834b2384155897b05ae06941f183ef123506960d2890f132506960d296f90cde182c4c7898303f2082c108891f118a2624a88859d2b42260494e897f02361c54208460b834a17842f9860b11aa1674372872911b2270c4cb88bb0e2a1d8a46cc5e10be61ca410588bb11ba1d8e20688d88dcb2354b7c866f005a002c00e821f117610342dc92c113e6173a305c21d04320694b7c866f005a1a4c36185e90bc2086c0058013003a4cc421f86e512061034adf92e305ea4c8c4f98e771d3a3b8c4a78ef90c165cec79b46e5adf219bc34981a526621b942f085f30b3a568494e8729121a046c4fe88d9081210344918921124a1046208876311561fbc49848d9adf219bc016800b003a4b8c4f98f528dcb076447e95d10b3a5684204929d121a046c37281f913851b960fc89b7132e26b4356c5912a690b5e155897b18960b5c356898b11e20c7c0ff894107262312356cc4b12890b5e16b966911c90b5e4748982855725ec18589c507c65be416b82d50436041c07788d9080e1ab420a82ab0dca431246cc21b1226106437186f11e1a0b6474342d791c2312c485830f060e07fc4aa839311b10aae15590d705ae474a485cd15061e242a4b1c7592d11243e487892f04360f5c68a86e30a6d251610d83d71a2a5992284c21b0a1225148db82692429251613282732399244e68e802e91c3238448989c491c3238410889f092630c9cb55491391c224c44f881fb1275243e2028d1c91c3244c470820b121d244e489959d128a06ac65b4953a442487c3a49204928b243c0fc893a921f243c3c089c4921f244c6c68bf307e61d642f085f3128a243c4e28aa529fe10144a9949721760e64396826309e6258c4fc830f1325258e01782a5043245d46f391e492a717842f995a1275d251697c8912927f) (q (ReplayFast.packedGroup 6 0x2c8c03f8cfb168e3684ad0872b2b4236846b080db188e436c3c180dd0a86434a5b4c5f516452d1e68182051a0633ec03f8cb7168e360c2dc840d25664df406884a12d4a2c8a5a3cb871a5a2c8cad08b47266234645b44b87973622ec5914b4783f22e445c39083168d16561ef85950cea3cac7194cb79a060814681807f19f62c8c65b8d8383f22ea25b4c1f916d132dead08cb70b7235ec6c1858d1a89360e6b088189af7074cad58d7787623cf268cc58d0b22346269bc20516452ce681e80f51f8501fe6aa8207164607ec5d48d71081e01fc67d855f180e0f941c98da1080a35dc29b8389071e34dc3958d6123f62ce43e78c809aef33ec6b8840f00fe157cb2e8b9a9ae335546b5c2111a05358666387191a891f3e1f787ce96d32a945b44bd187ca35ea5cdcd371673316c8418d2280ff340c6aa820700fe2c8a2abc64f2a6101fe0fd8cfb1b4235c45e88b5d168e2e6cb7283dd05261c4ca838d61115a22bc2d3931f294e089c41e943301422da439582b3023604b446b8223016a155c59c957300fe040c7e14bd183f635c467d8da1080e35dc98f94a71e7a16ac5e88d6a9af7204458295c29aef316c69187db192535d605a931e9ae32ea467d8d679b42359c69b84c90b5e35ae663954d134235126b3cd432b0a04ec4cbc0ad132d320614b86eb0de23ba416585d9047d157e2d3931f2d4a50cc057812d094225f21d7c55f075d311e6408b5d019a2e42582c5631d4d2b3e58280a9014e2b3a582cc47014a2c126b0cb5d170e1f6c5a34d43827202ccb9b4cfb99f62a6269ac4dd0e5d34be3ad93509a5b0fec5d448bb8b3a22ea67dc20b19f534161f789f8873f0334357839e99f72a646828cfa9a3b10141f18297283133ee0ff8b228d0719bc016860d07c60a5c99483d70d060a1431d8eb3005e1d6c1b5448d8cea12321cfc67509a20c3c67d86db07420e7c95b4891881a06ec34983e9052e38348e78ea3125e02dc10e90cf112134166828d149a37117c2854d1583ea2ea2640c0c901963202682cd0517f934461f589f89a0b17d4681479b8d5e03343cd4cb787f2324a646c29707de10340dd8e0d1d46534c10e82f91122034c0688c8d219d32d61589608991b15a42f74c858616324a625c20716452ff65fe8d54986b16bc5434c0f80f60c7c7e34c0981a608a2603c4c9099e3442602d31f10ba04d4057850912f92ff61068a9895f7132457d4bf3860e304a5e8c4c91a6d2e562d78d3696e30c5cb664afb89a634d2562cac518460c4c5e64ac586060c1c5df4aa58e2a2062544d58904b201c4a0947a18c9e1e841a14a338b721f7a4fec40d13ce4df40b382b093f31674a6e929d0082102c4768093267127d6ace800b25f127cea79872093e3087c48449ed8b522332451c59909b6228a4eec11313b9278eace812d25f2573c4be80af09412776038818c93ab08743d649d38f0614da4e8c7812a5d273e1e9830d19f5272e21a95c49393195c37d49c7853a14224e2c4eb1dfd26b620385bb135a277a4c2d6a5015e02d42508984938716ec0c081ea93834b3449849bf8c6e26ec32e49bd8936256205ac0af016a00824ddc60f0c1a26024dcc1d3076256fa156c4d9055926de04981b126ba00e401049b38b464ac24d8c5bb13be101c97c959d135b002c9be481d8b5e20724d2cf3d263d2676276817b026650024ccc4c70b8908864178220932f12844a84985a6ba078a4bec40d0562078a4b9c14725b925963c5825a92bb0f94203871c92b30fcc2d4898d083e0124240843f0c2e26024abc509077d2546203831128652536a1f85c4929316dc3c184db0ba1251e2cc84db0b9924ee2cd87810b9d24e62db903091770fbc8be80ad253a02cc45d492d94e6344c2e9492b86164ea2494c7832ca124962dc859d0ba124662cc8c0492271664999491187c24efa487c90f019a03245ca490f990a032c5b045ff933a17fa486c2b103d5242614b83b3065e0b2c970804300410b861fe8245060e0b82156c4310b3e04f4ad182ad278613a42738219015e23243298470920f0fcc2d4969e91f32dc40fd8cd291e3166c3bd414f808259840a748ed8b7214249be48e987a25c9a3eec3f32de11d8e18182931caa1f743b148e5a47e147c8a048e1804205340a980ad2b4923561f793e48db31b64456400b801626f2464c00b138122ee00589dc9143002c4e3489380162722061c00b01851c7600589ce8beb002c4e9432380160c8a006c00b00190dce00583728be7002c4be45ef801623c22f4c00b0e3917860058e668b87002c4a8450980162532250c00b12910dee005894685ff002c48742b1801624e2114c00b1259087e0058892843b002c49441818016060210dc00b122108660058908828f002c0a341f1801624aa0abc00b1be9042e0058156805f002c2fa40218016008200ec37b0eed00665cc8b1303e233da009c30b040a281a005c01900260874005821b0216098c10f802f05620bfc0468549073a22ec20589570bd2042c131801d04320bfc10d821f0016004c0468fab1b5e0874017839d254e23a411442ff805e0bfa158c02f043e042c131839a8453002c00c80bb0216259447c831311d9087e10f822911d20ac417d933111410ac64cc88e8845300bc4e2421f805e0bfc10f402f803a042c13185e9005e0f8c1588228843f00742f085f311c2) (ReplayFast.packedGroup 6 0x13246cd490d881a24326dac0b3030136c614b8db08e1b13ac3864db187de4f9a6d6c0ad1b1705d46c542b7815a0ada2a6c5470a9a2a4a6d4c1750a6201a40d849f78b0627da6d3c32f12c536962c385851a5523561f7856509da235494e80b302a5366e2678d169ad711ec2f585e30e7929f62678a7c9ac336344c086910f1935461de94b9120933ae2dd840d25664df40bd82b0967b13242678cea93ef1614690461d840e27dc30e81fb157127de30e8d871ac20fbc0e98d6b254a18740fd8d51071e0e4c4fb8d9b167a2e826cdc389071e10143e782970372567497c89631a8304b46a04b3d8b7e2ec43958b3d16da134c18f871709be47ea4fbc40503f60a5c2df875f0e5627dc26f8d9b0e261c545b34d9ba3f603bc07d81012182415c7e9952327a9358630e81fb1aa20e3c4f68bb503f64a946b08b8e9b1705ac0104d6b9aa2187410681fb1ad60e3c5144d87841a360e0fd8a289ad707ec106861d145207ec6a892a50c3a35ac4f68b8f1b4207ec5d181fb176607ec5b281fb11c22e626b8c905079935ae0fd861d176a07ec952861d171e354430e8d619b4207ec5b78ba30a8e35845cc4d678b5e1304ab94d618b5e13044d04d55889a14c26a8c61d179b07ec4dbc2111709238626785af16e220dcab9461d8b762f341f7861d081a0a5c959937d01a2060405996a7039d18765e6861d0b76101c9be817b13be36244db840729720fbc06c8f3d000e2384b9b4d338d5e2a324dbc5bb080e4df40bd94b9037652d44828f3d260a5cdc2b494208d2f02b404f856711a91876108861d255d198e03780208c3b56fc1de8bcd137216ec30e95c102e2572434b461d8b7e0e4433187890c3a1e32331c3910cc61cac1088d0d19fa32bc38a854724f91a5e1ca899d027626dcac2461da54a0fbc0dd86910b524be44c08899059602b430e847b2a1d198e0dd85a925f255a46c686630d2e543a110c2210e412f365e68c238422081c5804bcd9b12071a57dc07f15f21e046aa8c4b158b01fc57c85a915f6308c6a88bcd2c425c9446683930fba2b1462390b0979b01fc6a88d8d15f216a4ac58c231b424afc57d8d33179a331667d94d0979b2be457d8c231aa20e4ca978bcd198935667558095079a1e663cc9491130226262ee89889aa301fc57c878115f634ca6a0c8771a6f4baca484d3398e63552696d6bb0731308e57d8ba903ea2a625f9c011000a054a5d2c03b2ef52bee03f85a915f20f9c2fa840728664c14ae78ba517e6074c43d8afb13c62e6c4be961709be25640d495c495f72fcc5d28af90bea01fc2d4840728662bec982854301ba308c0078093015e526c26f81a91a59308e03f85a915f2573c5f992bf1a662e94611840701ba150c1f3887b09420084a09806f00da018c0c983932c4a45bc8d88fc123d600a413393bc9a672be45d280dd0a862fcc2fa8afb254a0e4c26f8bcd23f134b685f80e91fa133fe5478d5497e72be42fa8bfc974b01fc2d48af9260a50cc20381b907ce1d64b92877f119a23bc3ee9617012a504c1e68367269d2bee57d8bf31aa12be65d28af919fd2e1e3be88ee95f32be460a8d7095f301fc6b88b87190a2be41f989f92b3a28cc3ee854301ba4e1c85583bf1a0303a47e04b87970e33fe69b8d02970f01fc6b8953b07e24a9497c8c8513f202b45c38d030416150c06e8cff244656742dc81bb0b361d643b58a99113204b423d938b0afe558c2784cff8e7e254a37bc21d0ded13ee82b904309f6400a49fc257127d33eeacd85d29927135c2188468990b10344aa49dd93ba0bca483cd8d13021b8c4834c3d865e0dfa19bc7d7079e0fe414983370f2d0ade0598020844b19cc11282b69823193ca99964d0e9d2fce2658d32857302a433c82b8818b1abc0624b918d2e1a140174b718b5e0334494c6af146101fe6ac807f19f624a46088c8518b52be65b88c3c92532be403f8cfb17222fcc20283931252355c18f8c1298b34bac1994bf380fe33ec5c8839317e52e466818d3717222be445d8ba59b06340a57cccfb00fe2be45d28c118726316c1898c12977f31645df831b1821316618f831318b1324620287852635308e6498c910636308a649c30f060631625d2cd55174a312a5f9cbf319252f3667f8bcd063e324267fc30f060e30425d2cd55174a31ce0fd8ba8974b33ec6b38af8963f041c9334af995f2340c6b581f917492be66398af90422081458f4c3d98460c2c61e4af995f2081c67f4c7380fe31cc642c3171a0531ce67d8b9118b62e6e206829707de1f3c43d897d05621284a6492b290f7059c096887a972301fc6428d02970f2e1c639832119212e1e185830f1a012da696696aa80ff356403f8b8716d12d1e4f593d480ff2d1c03f8b9111462e6a5c8c07f182a2e446ab4d19a9d258ba662c0db01ba32de6238543215530562dc8912973701fc5a3878316d2070467d96532e420e3c0608acf1ac21cac83b4b91968e33ec5b483df0726348cb5b8c12970f07bc5d44b6980fe33ec5a38b8716d22c8c6d095a129fe274c9528d610726046c5c88cc51a82316460883d92b5a541a5c8ccc718b60ad46094b69964601fc5a38b8719f62da420281b91b421674ad083e529be53fc4e98d610e5604b45c893d51d4e01b414b838907ae3af49758c14972336846b08da10e5642b40d780e91f852e1e03f8b4716d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d7c5284eb1945216d60fc8a7a8803100454644c38b763ac2200c4c30b6a1002777c7832ca53bae2c8955487b729245518a65142a0f6c5494ee78b2e143a772c3b5053a3aaa519ca3315453b8e99487ad235a38fa770c5310a6a13ac97395749db70fc43bd96132c5d278638889e109ee448428e91e29b4f0c845164a71852e10246d34a599a66295a504ca0914e2049452c4e959d2a11c276cd0831519281605480a714093b5e2fa8a289a1f13246874ed58efe5a326f0c29d0041242620583ef03760a5c4844c5387d239025d8cc531a9527c613e953692e30f441e78c3681570fa414b80ab12e1271e4e38e4092132424697868d043e0874a0d4909852e102c1f781b925c20b2c49780ad13e20f3417980d312112e566378b7119bd2d4e39b8be2906320c44344b51ab9e2a5cace4a798e6e2dda537c15f02ba2dda52ac5ad17291ee63dc82039b0e08341018a5519d629bc1039083142a573c5514a6f841a2a3252ac61d14912946537908314f1293633c84df24c5292e2d78cf6947308345144a198b7e5972503cb4b0cf62ec2335c6b50cd5244600089f09063222caa74807a9de204a3f8d69310c9080e10187b9841a2a12101c2030f3f083452b47459bc20082101d32f040608346c389b11546187476a4401860a0a4c20084730d5e1ee22acc585107a201c2ac433fab3a1d641f281b9080624443e4968e84070cfc997942d040607dc55c89df018e2c4c59685af0d5e28c43cf8869162613042d785850e890cfe9978ed714a21dfc50395691b1a27b4ace92f90cde1c3c08d80a1143228e498d8403292e293452583d5064e0cfc3f888311db1286650392f90142567408d877f1b1a1c3cab4866f13da26c40fb8b412636100ca4b8b5316a20f54193833f0fe220c43908b58940f295450381f32afe286252ac20303ee55fc5534a519dae18741068a551472420c5284ed98e42294276bd32f1dae55fc6c34ed78c3a083452487db15453b563ed8a488067412c802901b20524174822863304d200ca595c67916553b3e1118a369d9719ec6af4c298b122c32195c0a906551236246847a969b19d433c8b4c9457280c517812514550986130852e8cd7194c37c448d8cd60f3215cc31b057108562c8848c8027082c00941a5834a0852120c241185136ae6d593dc9c5f1b547174e5d87de3972488c403122123b620588ec930710c44c1420f8a7e083a6ffc3fb1bfd3b1e0318dcc91070a5c4414ec5871a1caa739c297080a5c7c1f18e72806717f401943a787a20e9a72fc92f1cbd08060c9820085ff06e417f469187e21a443bd4ebd87f20fec5b24eb58b5e2d62654c11f19513ac60c0937c93b30f444ec4d6790424c346b34e9383020792743cc630cea3192614cc2918ee0c6c6104c29861e0c0c620447998525c2c63c42a188f20a82613cc7918861f6c677424186420c2c18b8c26808f09040238043083d27c614b89f09cf70a5c7438ee89cab00b473d971e9b5736aca2083710a69394613a91749b873a4c05144259b8610926b8ce511caa0232174c2e91ae13aa613b826b23993a9613b827123391ac63588d7e9d430224235c43508d53a760f395cc9cb7396c29a4e999ce21972749d1bd1d253a5e84590a904d2425a749d1a904d247d2744c29b1e31379eb338de7020a03cc7c449f184aa27c400f83cc9d0f08fc37182ca8187273412a80c29bcb0a5c1f18de48ee31dc434294ec9d071a4ca1b4e7f805a22fc73dc66f2bc127c6198825713e12e8638b8ba09cef033459b4e738dca0b22738c44b0c6e14d2736c563216539a61e181191209399e23784690c224eaa732c09b2b65398e2ee92ec9cbb04d415b4e5b89d61cf272bc6430f25395601f803b0a19394603280692a5909861308530996313242678cb09c9b113403b4e43964a27ac7214e4b8b12160c58e4e498a6a13ac9734de5a602379416545ff8bfe45a48d582692401387e72480c91c3d39265cc80cd16c9391eb2182ce9c4b0f3471282e90a65390eb3081869c7f0a5c1f19539260138ee2ec94809c6315e471245d58baa38bc92a86cd24b938be36486d324ad1f260de87c89c5753ac16640e580f6039250fca570192033450f48c79d0a11c2358c6b11b2503967d580e5118e3e72075d20b1fc203ac8654c59880a0f8c99489cd18b24bac97493cb11ed316620282972bea4ca40088c589c4f39e4b70815291ab139446a4e258aee59cc1e64e1f8196322234bc2990d2d1da697987689c371bc4add821e9c2f151c67e49ff8b4227fa709c467007e11ba705cb252709000e10b805d0005381e321863708dd3816272852f00e640c26ffc3f716ed37f6190830b193517a62d285e89beb132465e4df386162d926f8c5870b122bfa6f7c7151985265614b89949bcf47fc85880ed1f8d3796021938c9bc710e42364de1837a4c226eec03f009206c26edc46f08d2184421f41d787de0adc482813903ad31fe06480cb18fd375e34294b71301061604d847a82fb06140be8020990f11342364b63990e032c5b141e983d232b43898ca89bab0ccc2f293f68d830fbc0dc83cd25220a5c3604dd38aca48ca4d9d5cd03ce26ca6e5c5d90c6e371e21f846c8d330ca41bf46878d321a1c0174dc5ac7e370ea57846c9b7f33dc0668c789b7b1c4c27f4dbb89a636ea6dac0ad1b6936ee2678d289b37) (ReplayFast.packedGroup 6 0x1f4413041fd83f6084416e8b8483e731a43cf82dd03e607f418294a71b4207ec5ab8b5b099e151c1d18b5d1d6a18744308b408413150403f41fd83e61e7c16e88e103fa0824553896d294e2d6c5ab8d6716b123860fd8b5483e71e7c16e81f319390c160fd8207154d07ce5b281f305f62b7216ec21105ba0c14634838f18f10c1616e879e818b0c1406242e18bca58da16ec2e118662ff44e482e105ba4a949988cbd199e32e44708cc285bb272430e8bfd05c20844657965307261dfc57d838912fe2a2416e8bdf15be1cdc6514adf860e46d4103824515bd0b762d68393254a4cc468f85411772031c65885c510c6328c16e8bde9773350c34b84a128251c2e385833293933ac41708bb918660b844e48bfd1b1216fc56296970f0a567497c854117a33624203897f0356526ca09806f0e212ee65dc82e118652ee65fe8eb1080e2ee4ace877f11de4be400781ab29352ee67588bfd05c237d46588bd107ca101c1c9962517722a241838ed71db306b40d7895097732ee45ee87db17a937d65fe8eb11b120f94203887b05c2169cb52931f286602bc05a89570942504c0368df507ca101c1c9962517be0c1c76bd31b1f561bcc13f4c2d814e02946164eb185c208446574c33840e2baa5fec2e1041a29924e4c30f060630ca4abc95710675214a0944c780da56f216ec73705b90b8e26c89c885c3131c108883285bb1fdc3f0830705c60b741704833840e0e3c5fe4553907a20cc2a985c497fb2c0417d83eb294e074c6868cef19fa133c3ed83a31886187403f44c7840e08445fe92af041a285471e949715261dfc5468583071a131a699c6af19ed2ff6957854d841a0f842df8a15154638f42a68d3317fa3a4e4d687b89a6738f454985871a662a1426783a29a6738f45498713254a169c5248e0f2dbe046cac349ad8b4e50cc4d693e4898f16bc51b8aa10612193c69984c70dba223c41e85c50a9a15043918a992bfa1ee2719c73719d138762a085471629316e62d87371875348e691873719b5130626085c4986b16b461a4dbd9a7e1abc6af429985324dfa67fd64726812c4639b87649517134c2648b1095071324589485f807228923ffc3ed0e4658ac42f47f9a88e28323cbc32707fa1e5c3fc42a9864e0f5440582a90fda0cf23fec3ff0ffa1d42154c7571012202c3ff92ab055111de52084769347028cabc89a294db09bc8444a5187665152523c3b3023128ce00480050321285e24081b0895f12bc5a44a05969212bc5b549cf8c7a00ba3f3c1930fcd2476002814c909f138c427957c92030d5c0d848e98bb24ba477445a18b423b6a458d7251a11221e33388f690df0cbc0989540909316ec749483b8c6e36ba401c6ff28d91ae618a86b88fd3516464c47e78a8a33fa3f1c29f25e112be1118b3a88ef0ce4abc84ae887b12ac256843d08ee00823ddc7e906fd011e1f985a92ade011a0eed57d26f207723b1c22317c11d4e3f6880b13b11c6e344872c8d73088c8b741c5838a21244804551ab8e4d62245c7372afa14f441d875287b71eec0ee42e78b163872097c12f027e0082129c5a9257e558cab494d11b19085654f82e7150a085424582530bea3bbc3c195770a4229241ed8a8d15461d8c1f0950314ad122e5428253042a17d42a88a1509162a822a8c52115450856a0a8253042a167412e4215a82a2a14a6f80a104a60854abb8e3d0f022a845328aa3151a19d4b2d85910fc50f7618d83dd1c6d085612985b715422a4c54684731296162ca6f80a10f022a8c33a8713140a0852200c5b91a69094e12982c18f0607b2129ca8515420b04129807f08022a8c50a848b8b2a2a32200ced71c7a2a8c53286750b22134440988a5115a1fdc44583ff2a6629ac1c38a368583094c160848b15450b06a7f811b04a601fc5508aa31526164433a871329324b22129ca8513d20b04a0a805b0e361e0442f89e91b32537c56284012a5e2e4472e889701ba036c201873f0732094c2a842c193d20b04a0a433f940607bc50b42c1958a53fca6f89e90f02016c6cc84012a5e1a14160833f292e1cfc71395c717e61ae499b8551954229ac52b8737061e0b7a200c78107ce540c2008aa08a4316dc49d44019dae29242008a56861b138c6de42e794f60b9c54f8a8527de14842a893f11c7a16441e98a65102622c43f3892b061a3b645244551a7de14849f88591152615443898af92b9229ac1fb8819062e0c2c1868a488aa316742c88a930e26208445588472592046c98e929d01420fbc524867b062e0e9a290ca3327e105660ac8520891716443ab8a99142a2a4c54684e30b6206d4401886e87430fe455242e7950a29ec54f88e915423ac4173830da7de22ec52b42e79d620b5406e84d11a66273c1fc830d05aa2a349f78aa3019a45f41f780a1015a27e45358a4715f236d49c380d900c601bc245896b07420f3c1738a650fc238f44438959123a4a6a245c0cd08e62024405880f262a20bc445965925361544325848b084e11b2523c5170e6e1cfc9104a3f8b62569a502d4f30ec123a654f8eb111d228145418a4721062a2a502c8e9140a28fc5288a6c940b2a144748a4907a638cc33a832101520e9a474caa1150a2a8c53d88e9190a4fba474ca49064219e406e88e914ae03045028d33207523a652b83f925f202841e88a572ada1f5c40588e894a3)) (q (ReplayFast.packedGroup 6 0x106cab181451b4a1d4461b86ab0b111d4620d82b32ac608846d0821119de343437bd08319ed0886159841b055a0882355c4cf1899106e1038c23080e08840a2895f083516262d6891518c9106e2d68aeb165e161c1b0ca83122908861b08221056636842c4841b0422342a2c4c2111885106e26982b31b4216fcab1878b0d4629341088cee8443081c1b08dbb0b5a2b545968b13161a15042c289fb0cf208821b0c2b30836074cad5813d07660ec41b089848837308c1c4841b1ca1133632191888837081c28b835d18460e4c2a086f6874344ec928851b24710ace20d84cd05ba0acc6a78c551a62323c2c383030b5e132448a83a10f3d106e20d92f90142567408d84cd05ba0acc64786ab158a1e7cae485888d570acc20d84cd191e315418192f92b3a15041088bd119f9157e2678d0e899b0acc20d83ab028a0dec6a78c551a62420c690437b875610340dd87592b3a16a41bd83f3025a3aac14e83cd298e241c3cc43abad4a0eac0b38cb509410eae206897d26fa04b443d856d148d0ace20d84cd04220acc6c495c110fa33bc6218c790fba1f6c68642b38422133420d8ac50b5a14ec1d582dd0abe0aca2f7c5ad1a5633a4267854d2aa255ca159c5831b361d442e289a110ca34346328d2b0fae0f54149830301520acc1118393183d157e20d84cd04222b14ace811b07560b7429d85ad0b06366c27fc6ab0b890eae271853b0b5a160c0a28d9b0b8a218c43287d7108a13fc2af89a11a1a31946958d3f07260f540548473183e0c4c11182b307560eb451f455f828a30dc65e8cb9103a334227fc40d03761d64ace85a92b9e4be41bd83f3023604b475584ff053a1c3c1e68d8d130227bc3cc44cd8b06106c0a285a70422157c28b8d892b7e57242668e171496310c67b83b119ae1c5c1ea84c9253a0c9c2e2811b0fe1157e108841b0b4e160c0a28ac514aa5534271855f05ba1d4c2f794330236235c69f88ff099225323a9c1450abe0b742c1959d02361d4c43285c509a6132469e972519ed1d4e42288fe8abf157c4f18caf0bdf34342f78cf68ea332242f78c9c8b1331542c48ce08d5750fc47f458985260c041e7875313b224c4405870f0fae1aac4c0454d8e2e1d42266ccaf1b12331a20dc869040e106c6118d891645106e266841b2dce308c58683890a7616b40a2858905ba030428b873f0a7617044fd854d0efe41e2266c41b018216fc43e84cd180e01fc57c8afb159e5884b5c44cd98460e2443e8e1d14aa05142c4841b2dce21f470e8c232c4213323cfccfd1b1235122e0c73715e5106e7258207163a308c6c48e1d0b82106a2f7c4c9134117066c4972500fe16b40a2858995d62cbc54189a08837308c6c48b2318460e246118d890b12106c5974589899a308a2a6c5ad1ca2080c26987170e6e554a266c3e70726133472d42bb8a76237a0fec53b134105160a285890b0616142a682bb03fa170471e820d03f628822e0c1450b12160c2c2854d057607f49b842bb841a282c71e8a7e83fb15340fe8e3d038d07f62a681450b82160472583eb253a4cbc2f7833503ee04cc15d897d070207f4a2b8ac501a630422a6c1450b024afc2c28589161a1e7c1c781450b024afc108854c8fff1614614454d8b7e15323cfc1450b024afc725454d8ffe37c20a2c54d028a4cba104c60b0cd905163cf92bf0ac6529cac28e3d05f6153419a88af05ba1034adf8311256629545068c57028a010c1c882090b7e1e244d48d9b24a526a62df8789097e171443292ab151e26a44e34a8fa6ea456c23649c784222fba0f1d37d17fa078a457c54d17991e7e2a68c228def1cfc56a8acb165a2bcc59183152c3915363cf8335071e07dc45781c10dee58842a646f7915e1e7c1c783e11d262b1471e85bf138e1e141c0820d0ded271e71e83e11d262a3c562833503ee0e34b0787592b3a573c099897d0562271c608c73f041a50744da48af871e071a3cfc38f1b0d106e72d82030ebe01fc20d88af107a1e7c29d8869840e2c723cfc5ad0f3d133610185ad099a081c26985c510d2219c445879d09a639445868acb0e6e169460844cd8b5a1334658479f8f3e171272dc20715a920c6985957c899b19e426688310b8939461038af29beb3a1c626432b86565b645a24de18a224fdc31d846e8c8b144432293f69acf01acb00477b8eee1bc43bd4d1fa3663f0c13792109963081c5654c918b7e3242322c6450a6931ce94c86b68d4f57f41ab96048bdf169c35385ee933b26741e64c33a68646220f1c1e326fa28949634bfda58e01147364bb9881a57dc0f14b5d862e2f0a5accb591d4a3f8a5acd2151ca23f1a01ec03d2db92d5e7da8ea92d6a48525a0c2f705e618d430546f78a2e1cfca0e8a8f24fd19ae26c866b04320b8c37b4adf9bc257d253ec4c914f92a9e14f82f8943b44e428f923693bb195432c802e91c3141c47082f6939316a495e898093874fb44e186c90d9a49aa4e1d2750da649b24cec3c313b925b672d853091c30bcc97592e90c7e182a430c29d26fd1e7e2698203840e2cb20fec40d133a0aec1589609138507de0fe82dd03ee4dbc0fb8a1d1c7a28a428b8a8f0702062c39f8a6b02c25ba20fbc1f7147107f60fe82dd18e507f60fe879f08fa0e3c101479f83f60b743cf8b8f294e0c123e8cb990d5e2eca3cfc2dd14710c161038ab884c3) (q (ReplayFast.packedGroup 6 0x7dc6d08d3083ef34fc6d083352b3a046c48581451ab6349c64c8c610b160f5414982b90fb2211c47f41d583aa4cc469841d599ee0e245cc87f119bd071e0a28ce50fe22eba0a2c211040e07f40e381fd03aa07dc101820d03f64a940a28a650ebe360c3b8807f186a08820fdc2bb074607ec16e8c8d14c907ee0fd814507ca10140dc82971ce6383475189d487471ee461a875f00fe161c385891486c301c44e642dd828a28ec52d8a5d01521aaa15dc75f192107ee0fd8a1a83ef080c0ea81fd041a360c3b88c350ebe01fc0fb82218b0e0aec54641f783f607da101d2af03fb07540fe8203071e088215dc4c9122908863af82210c3a01fc2d6858706c22baa101c1fd03aa1d7c110861d00fe4cc43e792a50746080c16e83fd02360aec2af85870ebe088430e88de873f0e7c69843fd932e5cda1d1c221254a07540fd83a3099e2e3a1d1c1fb04424a945c781fb04424cc45d182210ebe18741d1807e83fb0754580822103fa2e6c0fd8b8483fb088495293310ebe187403f81fb170a33f467782dd099e07f21d7c47f0ec1095e3bf838f0b05080e5cd822083ab08340fd81d50406308c5978a1515721dfc4d0420383f608341018d0d15462ed411089b31b422e6c3b88d4f05ba17bc5624203840627b41108ed51451080eace811b14f6088499882fb1366187467e8e17195e2cf427f8ac483ab07ec10685bf03aa34345978d5f15462ed44ec84d3136636843b88c9d01ba36946958d4f09be34fc52a8ac51b7a2dc42718f0b08e63c1c42c41d583f608340ea8c23040628545458ab9044236241c98b2315960c7c327854104ae1a6c28a870f1626215c44d889d111620f436e85890d5e392c56e82970b41095e611820d142a07ec55c8d89164615042d6839315961ffc2e288670f3a095c2e0954684af083450a8389184507560fd84c103aa2b143dc8771136628e20ead59d02360fccae792f903f6083428b825703aa26cc95280af14d62a8451481451492134c53283d50e7e50742a0832709fe2a4c09a8147009e0ebc4be80d3077e26ac24d849d13020b4c38786730f423f7c4bd922c875f2a345508a5701ba1abc1fe8f49075d075612b84c1041a16fc29d81d509be145c39f941d0a82494229dc5ad0a2e567408d82211b420bec4fb954d0a762e6c1c98dbb05ba171443193150aa6161427f8d4c8b0b145caa685ad13ee1714433879d0e6e13fcaa38c0c8aa7339c5ca8cda8a77145caa681fb0a75095e2d685170982567408d95cf25f207ec106825713664a940578aa1145215040a28a490a12134c532831b28262a3427f80c7152624440a38a5712ae01bc3578553111e1b74325843108d9095e26085ad25f202840fd820d071207545508a290a822a142c28a8d0b8a218c4329315105e2dc43908a570cf2095c524453b9746265427f8b6e898307ec1068d0b14f62e141109331173626cc30e8cfd19ee31e46778ac50a76130441b8b7081570a5c1f480ab12de0b224f1c321062e318a488c3e51809095e2d787590372573c68e897c843f0a5c2048d2f043a0a5c2048d2f25de095c488821f0595276650c82208ee336243b849c7983a1abc60145ef871217ba4e0cb911c0107f62d681fc93730c5c1908b4a936f0ed49bf49b3a54a08823dcc7b90c3a088246fc8df00fd26b614b8ee293532d8c06680c9172d2686b298220895b086426c84ac8b0759441c983bd0b05267e2e08b22933301940c4499589a6133c5c5455b819a0c0c26c90a4875f03341498303075e156a0e8ca4129ca07424c2cd8b2b1a0082182c305169d24c65048931195125ae39b8cd6929b12840f24931823a048457b49078eae1c6493048ef8ac64f920fbc1f705ba286a46fc5ad122922be2ec85db147921ae96b82ce887b167c21e430d8b1a0c323f9c715133d13062c284c08f170f3c3c542e38d160b8a3b8c3e51d251d461e7896a8e1729f410a46838dc21a0a344c3e5135916be0de8a708b5706ec4ca41f383e6319a0fbc33503ed045e08b870a853302c414c442584c610922d1c7590ee10cde2d189b286030c0419b458387e259ba2acc6431b9500763ad801c8a8f2b743578b12867b398467884e70e5108860fd8220860b088c59f42218ea20cf41108da106090d0e74a865d08e10cf60fd85af03f60cf41108ba2867b08840a2834310d6151c38c951911561fbc0fd875104420e241c9833c8a8f07ec5da433d967e0cf45bb43438ea208842c1877f2e4a22bcace92f9072623bc08d80a1012e07ec0dc8d8d0b520514ab486890e5a4e2c2d5870f0cde2dbc2a38b8f099e55cc2ac88650fe620bc1a18721166d22be0fd85830ea25c94060877f04425b642a390648b0708842c181fb1765160e0fd814504421d442c1886b2b3a046c2a387170f420e4c59f486b83f62dba2c1c1fb04420c1227fc5830b5a13fa3e8c7d116c90abe43596c9055e5ce2435d19310d6480a437c7150e2e353a434cd4f0fe233a240ec10d03211ff611183131b091fc638b87fc8fb7032c67a433d87aa088c19e479f84e609c47e7479993821e2e1fb84128ea719dc695475183f608844db416982d221ba355c67b13e6559a2d7c221169d16262d78998898316bc260441b887204a4a78804c85670344464422184420acc2c48da1083516261108af9056626e4611441b9b12312a110c2210566) (ReplayFast.packedGroup 6 0x28451387f9098e018c1c5892b2c22202c76190fd29b60c045e04241828a0c2c207875f0f120cd4b274213828a05cc3af80c5066a145c1018da10e5657741c4873f052a489476c81b382023faa0b9c173193a03140d985f52a2205cc19a959d2ac6084c08d8c79079e323c64d8c6f0e2e0c843cc41b3828a32640b9c0c502e616e448980c502e606cc120847f07f20f3ca8885170e7e16e46328ce91a561cdc14983271a7e16c42398d7b066a1cac6a784e30e2e162c7a68f4f100911fea889331066a1cac28b873f19d2353c39b83638a7a1c5c93d4241818a16e448980c52b3a04b419a821325f2558c1f987590b3a16e428b81b904821f747559387012e15fc4e4898909e10906ace812d2b9e4be4ab1875906161674a8885b9066a145c0dc81f11bae02b40b680dd08f625342bf806f09e21c0c1fc85170e7e0904193878b10121c443fb873706c6146c8f7424199ce337c3578952836705cc06285f5066a06cc68682138b3a16e40dc956325f2573c3be953b124a3634ab29568836703140b995110bea25ac28b873f0b720cd40e08913036507063c397210e5607a494b41b3818a544428b873f0bea25acace81b304821f749c390af035203a47e241b3828a567409692f92ac60fcc2ce898d2b9e1d640e0819303b2544428b873f0bea25ac10987bf269216e419a81b9054a07c46eb80ad08f625342bf806d00c613c438188f10f8e06cc1cfc30f1a1506ce8da91e31f8a45cc13381b282e705140b98d5d018a558c20781f7079e145c23f839f052a24ac406879d028a54ac6a4439fab3a046c97c83f30eb20f3c0dc840b2b861f7434795e311321c3c8c1839f079911fe0a2959d0236558c2d4840f03ee0c2c1e783350a2e1a4438795c70f324e94672840f03ee16a4348870f2b9e4be405684a12b3a04b415b811b079e102c263837f073f0c945b4892a83ef051445e4173818a05cc0a28d5d028a07dc458959d07e616a475382030356504a0fbc5a9119a07da0b9c145018a076419a85170382064c12d95b72e9223ac3c683f32b3a4be4ae7887b2c9203740b9804707121cfc14a821323421f043d482111aea02bc027816d12ae504c7f4806d00524744133807c84234be41f985a9037235620b9c14504b623ac06e96492b9e4be4ace878d254a02b426f895707121cfc14a8fe902064992062c21102e63af4062839f26625b2c55288a7169e164433b8b8f055a2eca1cfcebd1be61e8c5d1421183f205ce0b98da1042211fc5d14211873e05cc1088da1066a03143af872b01b611fc63f87150f06436a23fc173073e036ca7f81af0a7a111a0b9cb850422031423f849f055a309a0b4d5ab03a604f40b480b502e606c40338a50893f11fc23c8c79018a1d7c19a81e90e560324aa1447fa66233f4062839f0b1a138c2ce83ef253a046c95285b3036e33bc29e890708e633da1cfc203028a368419a839f01890aee0a282ba87fb051406580c919050e7e3af85172bba1cac1c4873f052a489407780fb0202436483a847f1fd50a560a296268423031414a8211073e2d546d094ff07b62d6a1cfc211052a0e7c06294ff023636840ea8c8e873f084414a80c518ee0e7c61088c5056a22945e487f707fe0e2c635439fa6620ff46384211852a08441cf94ff0236368406281d517450e7e1088295018a2e041cf8b430f362dea1cfc59d07de4cc494e83db16f9084614a82111b42031425e80c5073e53fc08d94df014236840ea8c5505261c5424f439f9b420e7c25ecd4d07b653fa1cfd2a529fe046c0ea8da1073e3482108c0c9052a031425e8241042112f699883fd19f911fe031874287fb16741f7929d07b7046c0ea4295828a03143af88ea83ab138c29e88d6818b031414a81d48747051464c40c583aa0314173c1f9176903161d180c503aa08843be953b2ac64be4ab480a10cde07e45c78b99169e2e8c23984c505ce56a21d1c1d5060b0514172c1f9175d03160628bb503f20752062c1d5018a0a560fc8b64818b07540fc959d0236558c18583f9079e2e8c5d987510e2e202440787990fc24c544458b990b621abc06684cb018a24a436d82e50f661b7414a84bd0c9a17e433f806110fe092216ec145179e3094636831306750aee3b18c3884431df449341d583aa08846d082bb176a32746a780c90712077467442bb85761e0467d42bb828a36846a48389038d0886686814503aa0fcc68494dd254a02bc5c38479170a31e406482119a16036c06e8d33215508366718207819207720fec1451a7507ee0a2825a83ab05140ea85b101b607f46d0820703f635745da8d2b1a9e387c3c181b708e6162c2718e09071220041ed8ce883f7368406d85b1176a32746958d5f1a9e387c06e81b71b7a07ea103c0db066a145c97c959d2b9e04b4103877f072627b41c482392c2e064470f9095210e08340b08304841b30ec1118be2840f036c70f82070f02567485881af2a41081e0a280dd09be356c5098c9883fb343406d92f92ac602840fe82030efa55a43378b8519fa33bc70f84e30b1613147048bf88407051468441fd81b616c45c28c7919fa33bc6858e1f01ba06dc69981fb89c6162c23989291c0621620eac1d503f633dc69f851725f21dfc3ee97092c2e0e240c88e1f1732337c0b0908683f707ec4f68d3e83f733d40fbc1452a7634220eac1d519ee)))) (q (q (ReplayFast.packedGroup 6 0x7406281c7024e05a40e5871503b24cc42008dff16ee2d3c113c3170551076638a875f0a2e1cfc39581d917360eac11383270e6e0fdc5888f4d18aa0a9c690422798760e9c66d41d996ee2c445d141cb838e03140e595630d3e2ed20e5c1cb19d22ed46a78b9b05560c5c63241cb990a54ec5a78b77062e0e920b4c1f9024f031400e812702d22e145cd83ab18861bdc677416999ae0c9c3de80cb19ed049e0e381c1003a25ac28b873f024e343406281c7190a2e12093c5171a1a07642ce83f32a76567497c82210efa3a9c096961721ba06440ed80ef225500760e580c5038e0704204801d2a220ab4093933102d207e45c78b4f21062e620b4c13d0b3a05a2093c2ad038e07e438a95110d8616745d184e303aa14f42c688210eca046c09388ab115a1cd498e929d0fde211c3ce822701420fbc27e8755169e0e9c3fe96f2855b03140e38409003a544417341cb8382071c0e582b92662310c67b9083055a33ba15cc71507b2167415c8cfd18860754a83811b115622b498e87ef044e02843fe832482d3251c0b4856d0f21072e06281c703821024686801d8b3a06e41f995632a7608843be8ee5003a363438d95688383071c0e0875f0f0e269c25781cb093e1cdc0fc8b76895f072c4b5849f838e145c0e5873f03821d7c3c3859d0e2a4a5c395813d266256acb9081cd0b9e15b4286849b08c25c24b0b961e838307040e581c7093e1e1c0fc89a71769127e0628c852ac607e45bb83a506422eca1d2c2ab174507060e5896b0a2e1cfc0e380c5093e070466a83a51705127e6428b852ac6335c3f88cfc874b0c9c3ed87bc85571534a9e878a8397127c06281c70556072ca88838b095e2ecc5d1882129ea0e92257c1f9093f03140e382ab0396342c2ce82b918860ad4192c38b17e10ae61f7929d0236075467e42ab881254442ce9563027a074cad58787076a173c2b6850d14be186c39492eb0f59072e0e3951105722ecc15c81cb038e54441928bb52b3a046c1c58b4f167e0aac5d14325818a1024a88859d03720fbc14b92a5253a0e2c08d8ba30e2e0e9444a87ed108a5aac47f83250b16258c5c643a58a7a1c5c42b8b3e857307e40e5c1cb2ac634320e5ccfd039614f468692f92b3a04b402380c507160ae405a8255035e3ebc5f842b9838e0fcc3ac80c50b3a06e47538ee506c9072e0e380c503e245f467e87171a1a0e2c12a8011037210241f782971a5e1f3ca91887725d20ae439688b917e1071e2608145018a145c0e583e51b420e4c1d281c72c425774395873f052a096c24f962507d6088c8d1449f828a072c06281c72c423684202872b2bba145c1d283e50e7e0a5491285370726350c6408b1e875b05146ae425b828a30620e3c3ad074a03140e584051b42096c1d581c6883f05145d741c7828a071c6a4425b828a096c1e7d7490f0a0844ace43ad874a03140e583e5072610140dc82971a8654bc71f9749079a0a5c3c28d412b390e961c481ca85571c5c29e87a085530f6420982a91031072e0e582ab0ebe145c3c4873f052a0e54914810101163fba154c55505510aae0e58715018a0eb41e7820303960e2c1d582ab083e051418b83d903f212bc1568b9d0f4654641d292f2883f05140fc8b48879f072c38a81450406072c1e783eb1a4e0e9e18b867b01520e9cab343eb828a31821e7c145018a080c0e58b9b2d7e0e2c1e785911a4d0f3e40c831d17d50eb60e581450ebe25921d4c3d90b2219ecac783a90ed10dee3c781fa857308fc0218139083d081e47d825a8397051406282e517360dec6ae41b7899602a433c858b11b62fe441a83ad03960ae2062c0c5036e568463481b7018a0f3c6d085f52b420e245b78cc3040e328a1e7c1b72b42031424f9511098e0fac264813d079d13266618b111945131e1f580c5036e127c18595a119a2145c0db9511018a1cfcad095631986328c29e961c87d706dc06283ea893f06dc06283eb036e0314ad0847f83f22dba1f5d5a1195d0f6e5b3853d061a20821d7c53d061b4ecc186420d828a2eb40fc83da836f0514062820d03e60becac292bf1c7a325c2b18c8b036e2d7c4088c6d1622524c63a41b7828a0bec64b8e3d19161c4c29e8757257e1604a538c7b2b0a02840db85b303f231d41c48c6d03ba213cabe80f1109a157495583ae841b03141068213871e1302106c517018a0834109873f052a0fac3af878904060c2c91443eb828a031426082fb1ab9084e0a288110ac64afc665420d818a131c1068da1071e051423f8cbe841b08341f58301042508360a2849f08fe0bec1068bac898f0e24172c14505ca080a260c14519950fae0a283ea893f051424f8da1197e0bec6a3449f87b605cc0a281f905f62eb21f5c49f07d612f40fc81d3173912f60a28cf8893f05140b98caa88ff051464f820716d50f6e0a28d0705f632aa180c14503f22c445b94213828a2dfc1038cd282e70514b5840c587b605cc10980c5079e04f4647417387b611fc0628173042654441e7811b027a0c0223fc0c5042617d41ed83cf027a33f21edc0c5042605cc1ed83ce87f30ec475343cf8b3a16e498e8d7725390c0618583d90e2a1e646704213828a084c64c4241828a3392109c1730ebe031428b8213081e1e2418582410e7e0a549144241828a0c2c207875f0f120f643ab83352b86090409e93312b56) (q (ReplayFast.packedGroup 6 0x1f7c37f87dd0cde56740d581b90eb2573c9b1857f09c2046c0239563097e0f7499d8a61027a02fc1fa815702e607e44dc417382e605dc0cbc9710826203c44586df03f22eca0bbc74d0e8e26d201bc0eb2ac6007456281b90b6e16743ac8a7300ee4be4ae793630afe13ac39685cf0ed61c3cace83f3032e138408d80470fbe244c1ee92e90fba3aac5308095027a05dc08080ef1eee3e047b88f7f0c4e00da0bbc15702e725c40fc8b770f322dba0abcb85195e33f46778c431a1633dc1ea81b6827b0e2c17e836b176e3eac5f881f9167d03ae03b801d158a03ac09e815702ee094c0f895c902e5094e2318dea83e30514146872b2bba469414781f082ef03ac09e81570f1105ce147839482af0074562959d137606a40ab8d8d074a0d2a0abc9bb02ae1bb41d2898082af26ec1a5413d81d60074562825302ae04f40d881fb02ee196c1ca415784a60074562815700ee05cc43e830082e705140ab95dd0e56094c07580771fda07ec32d94e117d6469413882b9064a0fec1ed822302e5094e3c48157ab3a04b4ab180eb137601dc97c83f30b52007456281571b1a55a4ae394b70e5a042c275934114ce02d49ea82530dde379a0abc01d158a4be4ace812d2b9e03ac4dd8077008e0fcc3ac81b90f1a1bb4379865b0ca622644c0802f09d61c04382934114ce4f544c28157012a0f343118beb04fe03c40d241d9820647ea093d6a503624f140578d8a81d7076403b801d158a0aa4093813d2b5637ac21b8337067a10e450680eb08ae238a093c1450552076403b801d158a1cacaee812701160e54a5595c903e24692093c1d905520514aee872b1fda040409343658b4e02d401089b727c90c360a28c3f113e341a180c301024d0aa60ec878883e30ae40fc832483b3567408d956300ee011c1f985a9003a2b140ec8d8d2ad21c3cae394b70c2a042c39684eb14ce06bc10181f10551076600e8ac52b3a04b408d95cf2ac601dc02392f907e616a43ac81b90f1a06bc1ee844d016a00843ee8959012a5704238877b0e1e080c0f8839506ca0dac18081d883e307c41c5830d028a05cc0fc879916e50f7623789bd08d903ae10180eb061a48a43a5921485532d6415443db828a30c462f87a318a10f660a28eec874b194c22e84630a6a37ac3c987390e590d2e0458e98864b051461f952919550c360a296228603051476640bfae1202fc04a8e248573051450242a9828a59e20f8c1452d45075e0a2960280ef04e46a1801d158a36241f781b900ee0a5c2028393071254bc71f80ad1b1626b40f881d70dc64b9c49782cb040e0d2c1e641f1880a38c497581f125ce17c20f8c1b92e921e141e68d372b39075e2ee85e51cf501de09c801d158a36240eb81f1072601da153c2a718161c545ec42a78e261c5c5ee4077803a2b140ba9341089a020406d807683af051415c82a90272350c952801d158a36246d083ef0712591c9ee8e63087e08fc18095dd060a075cb2883bb077a0b240568d8b130a020406d8e4c83af350c95283ef082a0a9c0eb830d025a05ac2778e691c360b2a186c3ef120a0adc1644305828a23aa180c9ed2b3a4be44df812d015a0adc4648c8685cf041c07790c0854f05140ba82a7010206c445c811b17ee2f845ed86ad182d0ae61c98138855b481c083924e855704040778f84855304e46a1801d158a3624103812d055200749a08ac48553008406d8696854f11340408dc4840f1f3c1f7929d039e36b46e941d99f562faa03bd44100ed075e1f7856509da075c71841c18b9e09743c341398272167400e8ac504ba07020e3d20702023f720e0c1390382167400e8ac50b6e565a0e0c01d158a04e40f883ef0b3a1f3c95281d322fa16dc4c68dd70eb2003c00e8ac5037211ec9a0844d0102156423689bb0bc104e609c820317360c1209cc14507de074c09c872b2bba007456282030f1207e420f95c12cfe489c07d810120ee3fb403182b6827300745628203060a3584ace812d25f20adc1f781d32b9233fa093c1452c9d03160a28206803b00741c7801d2b42031428b812702720704a539585081a4afc1c285632566315c14a873f0f123fbc08092288383051409c8127003a568419a820d294e38f41c281c103f212f46768c3f11f21c4c4188dc8838305145bf8301173904e6093801d2b42031428b8b9b070a561405682950e7e1e2491480ef020243749548fee824f0bec00ec0c5038e00740e08139254a049ca7f811b1b42334461b8cc30a7a0c34af54139818a071c0e081270726274c00e813917be33440eaccb9199e30dc32783dc827303140e381c1080a53fc096813929be0e4c6d089d30a2e06e414b8389035e21dc62c8c3325d251d46e341cb999a2db46608bdd1942193c24541c1838203141d581d4838300740e581c103b2334465c83a7186d076606281c7003a321423f41c18396007415381c703821df40f641cb818a071c0e0801d0b3a22ec1f793312a764a7408d81d8838300740e3859d039607043c38d8108fe0a9a0e0c1c7018a007464281c0854f32b46528ca7210630aa0ecccaf03f20f6c5b641d5803a07020e5c0c5038e007445d81c188fe32ba0b4c5b913f9007600e8da1018a071c09394ff023617d41c4816907b21c540ea8ce117460c9c3f583fe82d321a45da41279b42274c3c08d9900b654bc662401d8382) (ReplayFast.packedGroup 6 0x155412d85451f5d030e2fa824d0bea030c95283eb0bea030c95282df0d820e0406e83a303fa13043cd83ad008e0e1c35c825a85bf030c952817f2826101c9be8563260a024c4a88041158a00742fa83e518120ac41c3960f02260cbc09982eb06fe2904b4b8785137e11fc0b187e71f56154c18d8672818705fca09840726fa158c982809312a201041f28ea701860ac414b8112818717d4203937d07ca504c2b18ea7260a59fc061417f958a007420383e5037205fc16f95b10ac615c498294330082142404a8ddf07990b7e562801d02f205fc6ba82150bea27d41b982df2e6e0adc62b87e707021a5c3958fdd0342440a16fcac5003a05e40bf8d75042a17d41b987e713ea0e1c1c0825f0d2e1cac0e34015839e4f949a78310801b101c74080150bea0d943758e8112ee4d3c03883bf001a1cfc2fa83a303fa0b7c06681011f0d0d963c280dd0d8256744fa95cf25f2137c08683652b7a39d4952849b2bca01c439f82d31302435491a924923a2488496286bf2341130e1df85f5052a158c982800b0e7e26ac03889cd080e17d41cc8d6705e61bac33483050d6e011cb9a449d8be614241df86df0bea0a542b1930500161cfc4d5810d004201c42508a9709862734370849d2c2d130e2508a970be617d428483bf0dbe0a542b1930500161cfc4d58571080e06e41a3835709861994371c4d906091b862fa953f1ace1bac18246df880e56c4006937c898717cc10a87e7080e255c223800d29362fcc0368353071a11fe7d7825a866302b42038015802a50ca089c40707ca06e419895b126fa044c00683cd0ad250ca198c40707ca158c2b887c92865030e05c81fb015a101c05984c315f600741f281b9056e52e42b185712866137c198847f052e034c061899d12f911fe20384c301ba1b044ab91f902023f42198c7c508fe131419846d787c64e8a0f9c0dd13b5033e161858b019e07ca367ce2f0baa1b3c36b928087670ecca4446dd85064a3236dd45110a6153a332c98107e6199497c46d98bea0fe20a2c145162d1b060a296488d5b05143f446ab828a57ba10ac14504291a7e0a288408d2f0514aee4691828a39f2346c1451da519fe0a2938e8ce70514522464d828a3092313c14516bd153e0a2854e8c470514578461d828a327a305c14519b117c60a28cd28bdf051467145e1828a2a422e2c1451a8d17060a28d488b7f05146a945b3828a2aca2d6c145171116860a28b728b1705145b54589828a29d22c3c14519d916160a28cb28b070514531455f828a32fa2aec145199115560a28a9e8aa7051454d454d828a28422a0c145153914ee0a28c388a1b051462f44ff828a2d2227ec145189d13be0a28c4889d7051461f44e1828a317226ac1451781134e0a28b3a899f051456844c9828a2c1a263c14515cd12f60a28ac6895f05145fb449f828a135223fc1451a7110060a28b0e87f705145ff4331828a3492162c14517250b0e0a28cba849b05146ad422f828a349a0f8c0631d6d07a636982368047008cb3681e907f60fbc1f1888303e208bc1c5936d08fe087e06888ec83e3008cb3681e92d160b320f4c0232e3e0a5cb368883049a10244c881e9043a0e941988d2f0d820f8c0f882c50dc20a441c5821f01a24db404488ec843f1024011971f052e59b40f4821d1a5e0f8c4c883a506621b041c593ba83e31024011971f052e59b40f4821d1a5e0f8c4c883a506621b049698883049a0b3410f800f002e034432d838b051207c4528818915561c3426e8a810e5507c639c81f1231211ba118cab9040a2e1210fc023059a08bc204971f052e59b40f4821d1a5e0f8c4c883a506621b041c58289273607c4476936c83e3137455541e98d1a5a1a011c883012607a40dc83ef00461004118821e804707a46d88883012607c4284802283e307a41c382c31b6207c4441966d049a102423f82b126b630f223fc145042a0ffe1059404858707a41c183ef03e259b446a83872b920b0cb458e00858705140f48db11106024c0be83ef052e06e400093d500de29a429c85b712c907a6441966d07fe0f8c1f482c3049a122c148847f03d20e2c0a2820b042907a632586a903d22bfc57e8af515c2164433a84d10db2204a0f4d38d008201141c592e90f0e127c49881e90e56443a24fc12925d61ca2245c0932ca911fe1ff82c31106024c126965511b90ffe4418093052e0ffc20082cb008602f2200c66f0d1a00b410f43ffacda220c1268297012627acb31938d2caa0c8c117940d0c1a0a421fdc2972d064b821fcc59d257e02fa1eec5b712250f6e30582f8874b1d6c3ae802e86970d2c55d80a915850d2e05295e6867b184c75d433787621e52192c145164d0c06349965685fb0e4c0f882a88557051438442a9828a2ca41028d0884a70aac09e4211832e07bc20f41f1872201da0e0c59d1c1d06de0379466832f05145944177803a2b14ae083f92b7d05ce0f481f902af055c5b3871316d9055e38a8ba0827b3f0c07490ac817f00dc075801d158a16dc2ce81c0806f56740d7801d158a06e407585b70b3a1d64539807725f2573c9b1857f09d61384ace87df2ac60fcc25f80bf006e192c4dd872d11e219bc24e8803071608441fa815713c6065a05fc01d158a03ac03b95c1182a1f7201bc0eb25f216741f98077003a2b14539803711e2127475580950b6e))) (q (ReplayFast.packedGroup 6 0xbee17d82a8864b00dc19240a98152502a193c09d0799075e1ec81d6852727ec2fb84ee815309342d183ad03ea093419781930a0a0f9ca81972503fe51f427f85b30b1616842d6862705260c0c05483d52ad23634ace83270cde1c3c08d9560865f07fc197450593da594c282432f865e525c2d945a38efe0eb21f8cda9056d0c8e1f88297298e045c1ca85150b460c8a382c29d2b96027c17992e925d6221a37bd5d907ad1bc661988e082bb05746ab437385a60dcc36486c723f91bae55a8b212b26339a370ca7917511b7e38b8b1a8db70b849d246d38e2a1c5c6a546c185e61f8c17b46bf8dce1e1235cc9430d4a09ac4a046aba41a1b1c907467b8cf61aac5e28bfa8d5719dc33a8bbc8cf734a45e1867b18351a2620487ba8ce702fc154462f8b0e07e42d64605ab0a02fa2fbc0a9014a132213cc2a504f117d681a9001033240322f9c42100924f4224ecccf023a12722e1d44b0b9d0de64cd83792a59170683080fd249d157e08f855e8af338f49b6456789ee1b6a134c2691efe4274133909084d3159c7b982691ee1159e13a8a6c8ab7028cb8696b31f59133e2678d0a8aa715947a1453986b60ca41cd45278a32146c8a4451396a6304a270c45500e65712269c58d1185133e6998c788987159c9cf44a79ba629ca24ecccf02422c6223fc4e509da054a208c6af19bd0f1e4b58d02876f174c68985cc86ff1b4c9114373a4421b5493243098c9e0c2490743658a4e35ac2bf43618b4207bc311433f857207bc2678223098d0cc611184c0865f00340cb431183ea107a16fc4bd05bb07bc26942a38bb257ea147d33b18e509e64fd80a5161909b66fa826d0cf21d4a136cecb1a5108d65668677161508b65a68b450cee2e320f0ca07171506ce5698b2b1611007e45f83c7037e06f40d9801f1bf20084031806b005a19bc1db81b92e260b2c116814d272a07820aec15d02be2dd20f0c1b3003e37e40de81b9037e0084b89806d00de01ac0f041e989b61bea0f0c02d0cde0f1c1db82cb080a0bd41c3828b005a19bc1db81b90ae615e40dd85051b3207449bb92eb25ce14e403f941d1e661b4c75f401f805a19bc0d983c7037a0edc202826d1caa5c7c16580b71d8e1f2c00f887700d601b403781e9070208d41a9801f0f9600b433781b90376078424d8279051e1bec3c18504851f0a3c01681b903764e5419f93770da21812147c1b903763abc7468d91272e09ac19f42798ae615e49d5821d0a621cfc77f41e1805a19bc2be856b094e135c0f041e9ae3e02dc016866f078e0edc16581bd037215e416a9645295e08fc0a681350a2617dc0f48201145507a60168e111c2a388c0f48d6c84db06fc0dd80d703725c4c45f422f83ea2cfa0f0c1b90376141209acd95026a001400f41d18f06540a0e7c279003e0f1c1db802d0cde577a0d9c02d0cde06f40df83c7076e06e46fc802100de06cc1658a25117d06ce1c9838f037a06fc4648dc4826b3654b1f8d651b2235e41368d7c819f0f94b92877f019e06cc6d08d2c819f033c2088398819f0f942d4877f262219bcb928047001a0e2497c959d0fba0284b0b811b035e096412d81a5019e0b74074813483670f942d494dd2e125a3c0bfc01d0b9e16dc5624135860e3e7c7ba80c90571030ea778760801b17d409a83e5080e00342dd937d1b6a4f942b481cf1b121a2410a895d2972277c4d895c904820eb42e08767018613020b1c30f0606138209ac00d0bea1a244d88113845e0fac0fe90830759030e0dc85c301325082041c6f109bd00561a981d0801b101c1f28419002a101c0418ac5003a030c7408e9103c2158ca19800d026a0f9475585f507d60e8c18181fd019a4c144ab8f750206429414a855b06c90056006808301862b1400e84070bea504c9be8563260a289c419806d0aaa0e8c12083eb0606057c71a8e39002a0e3426082950f2d0056355825b00f63e42006c0c3158a007420383e5001a25dc05988ef26f90036562801d254a085404180c3080e17d41f28015001a20cc14a873f062209040af81011f3100361f2840701860054041800d00160cc2006c3e5080e030c00a80ad158a007404185f52b62158ca1989572d2e0a5439f800d1355020e061840707ca020c14b8015016602b4089897d056e0ac41b0413581862b1400e840707ca25dc42e9413160a4df2041c0c3158a007420385f507ca00540bf81350082583c1df86dd051e0a24a09897d01a2302450682950e7e044c23e80830546058c3f3853d0bc1058e8e392792412465c938922d0c5e1b344ba4015a7ca00542b194b8826b5a5c0618ac5003a05fc02081351c7a04cc4be8e81093904d6562801d01860e640bf80412d2e17d40b1813516a2011c0a982950e7e504c00b811305d60a4407b81b302023f7c7cc851b1f9106ce188855482ff030c562801d286625442d388fc82c75a5c06185f5008204d414a873f02c504d60618ac5003a101c1f281350e3a25f4261818c82c71a5c39581b32449030e562801d080e17d41f2817f282625449be8563260a010404980c31daa0b7c4848c0905620e1cb0781130266290417586970e5622e40b181c685bf030c562801d1daa05fca09840726fa158c982809312a217d406c883300da0e041c382de86233f140cd912a85bf01041d184c1075a096c16f8715060e1f2cb1f8d1e85bf) (q (ReplayFast.packedGroup 6 0x128625081a7033a3e5a250d14103363f6a24bce712b7111ae2cd82e687f7141c8c482f287b30c6c18f84d487571c4c6f74237846e1de4006942f046f1b0c01b875f00fe078c26c840d046e0e3c9cd85bd0e7e0a5404380d109424df42b1856f09524e0422b86970e561704925851b22a508de0f184d90d8600dc3af873f0f120a5483c80fd24d1078e26c81e30d1e1a4c11b83fb07b216e43c482950e7e49a43bc83ab020603c47f7885f21b90f660f183fb092e1294349840d08d60fec0f184a309b210341ec93172b8911ae959937d123614940058cdc87f7078c24b84a5037616ec1fd8653089611aa1fdc68b09d6086211bc1e30d261364451800d097a0034b89840d03d600e442f80bb002e0a7456f828305e507ae39f829509dd078e26c81e307f6141c0f5800d05e201bc4e6971283d707ac1fd81e309b2216c17841eb87f608dc1cd83970af207aa1fdc3fb046e078c2268967016a13f4451942e89fb16ec4a3936c87f7078c2dd840d2da508de43e81e309b21b0c16a85070e7e0fec2dc8e6d006e0a5422b84550ebe0b4c29b87891fde476494585f9046d0fee0f184d905e20f66008800502da2432178d4672a8a4c8a0f1c3d909fa0bc426c840d07360e6400688910a4a078a1ecc52b09fa0bc426c83ab02d21cfc14a83d90a6e1e241ca926911220fec08180f1144a06b47c345378756103404184ef035a078a295c4fd09b2001421a80392b8913f626c84fd19d610d4234446b89fa13642358cea89fb00e467542f189b2196c1788ea119d513ae1d2969885e3136432d84eb03d6022c23741eb89b2196c37a86b50d661bec27e8397112217a4b7685b905fe103429281eb05e2217c76482908a4b3a044bb80ba89fb1cfc451800d2e4a0e34762829502a21a5c09c910c89d7136432d843108cd12f66c4942e887701cca3343298fce1552173c75f05f60b9c01b86c3065207dc1fec00d285d0ca617d82ef883e07d42aa42e785f60b9c1c093fc85cf06ec3ac82e725860fb472082fb07024db42d4959d03ee5bbc77242e7881606ec19482fb0eb20e049b6959d06ae1992158c09b0cc5098698280be84871364a3f4207acc659d20f4c69303d1073e20781f6830f24f40c387470e9a49fa0c3d28b0e9249ca0c0c9fb15c505ce7b7851d1eb105ae4fd8b03014a31120a2c195042904f67fb8ff10a363fea09cc1390a9a160c09285e0827305142af84c6824f568409c409f87fa0b9c8ad809f024e16dc39788c72735049e04f812707fa06040b882e722b60dc403882432736362c04a809315560e4caf9950127b9049e0c081ab05ce0ff4ace812705b604f48b394c3040e374204fc18105ce0ff41b88071013e0b6c6f0813d872603ae1c880ea813f0ff40c0816b05ce456c038809f0486008204fc3fd030205c4173915b06e201c409e81cf07760f0c04f939b0126061c55583932be9027e09e81cf078606041fe915b06e229cc2db8553098616644c9826104fa0e4c70083b701821bd43f2809e827b0ff40c0817105ce456c1b8807107620ed40b981872bea0e4c5558a73072216dc397859b0e5604f20b9c2e701264e6a09ec3b50762061cafa839307222aac539859b02e604f20c3cdab266e0e4c3208186839f01c40e783fd030205c4173939b012a024c1588dab04fa0e4c1658aab07ba0302158c3fd030205c41b8807105620f34afa8569072629cc55542b187fa06040b8915b080a0bbc0c3caab0dea24b20c0c2e707fa456c1b88071097a4cdc2388181074a185c219843b125e33ac0c393b92e1203820c0c37122b60b9c23784fd07fa1494295847100e212f499b84eb086a504429b817b03020ac4430453786e201c40c393b901c113f60dd8b251b3913ae173837100e213f429b8b25030e005c275453785ce456c1fe84bd06e201c429b933689fb456c17383fd08e20dc403884bd27ee4cdc27e853799d6090e121939a8a0b11ec3338aa689fb09f41b88071030e4ee4070970907de39747428e0089d702f49cd44bd85ce0ff48ad960a85cf06b454a915b1c261b7209ec2e702790ff6283915b08de0dc40d68283201d0f56046806908cd09061f1964528e6183437b40838726096c1c484eb07260e3c0418081010e090420383e3262e52b40d7856d2826289c734886a8483021c20383fd07260e3c25e83e3052e2ee40688e3f262e595474184fd059652bc736408389d6362420383fd07260e3c25e8241052e2ee4619897f07aa13bc27e80831bc913f6b3886e2848309042758393151236241d18307048a25fc14a91b489df13bc080810323f913be7e281071fa913ae1fe8210899303340fe4337aa720cda25ec3fd2ca608421fec38f00ed0fee206937d12fa15b4b6842c38572032c1fd82c3044613f21d6c77d11090b763698cce84af082c2aa40a9a816085201bc0a90aaa0eb4126803707fa0b7412b8037075a0bec1ca42dd85f619cc17d82dd019e2b541f3877f28fa07bc27f42dd85f6033c14980c10efe0f9cb5782dd0626405ca3e833e85bb0bec33980cf097a0f9c3bf947d05b9033e3bf8537019d0cbe19784ea85770aec30e42fb871e0bea1fec24d075a0f661ec97250ce50f66b9282fa87ab1cc414a81710a690cbe1028ad4858b0ff431380cd058900de01b83ac864b161c10284c8806f0c941c98335006e0aa2192c393064a) (ReplayFast.packedGroup 6 0x21c2a984a713ca398c22e823f067d0d861c781af29fe06b41c4897f133e0d842e9878115f61cac1b18b1c86c3118422d8465064a49c4883923109ee2c520e5c1af056a000ca7f8acb035a0ad400196c703de2cfa061c2b500060b041c78ccf0186193c5ef40c380060ad41c782c1199e06bca7f8aeb00060e3c0d682b52d8e0e240d786c307ea0d842c780c30396103c2e9897f1cc61e041ee82df092e1cf42f592eb0d3a13aa207c97f08b6135c1c481ad11a60cdc0408087071e06bca7f85b70a420c244f2896d082a105c2768e311c7623241748095030222a483341cb8d860fd4001838f035a0ad41c481cb08b60c9429a8cc683975b1c2e984a70f022bec39581cb0a7a1c4c93740c38d865b1c22e846308ca174c2a9878113ca01fc3959469039614f44f0871301861b5492743f580060ad40d681af05f625fc1bd83bb064a118c23294788777165c57d83a9897a174a1bdc45b08ae51e21b0c1ef16cd0d7e38793d1054d0cfe0289210866f06fc0de88c8861316dc2e985cf08b64e8217dc5972b9a0b7e2db846108ae154c29842bb840a0cfa15cc33f03f22ab2047c1f903de13fc18f8ac08007023c001828d83f207bc58040038006023c11842458a3614648a9408f87f20ad2001c2b507f2000c0478205063a2b2a047c2b5035a16e49be83f5081a000c14682052a220e54047846b0fbe17349c1846515962c4c59686af0611023e2dc82450f0e173cb90808e848b16e469a8244851b081456e4245919e023e2c08205165e230c58e4003835e06b415a85b926fa10349c3806305760b7c06c808f12264e34a888e6b077a0ec414682c905720d54001824505e30bc426a830f17910bc626a8bec8007244c69a84dd297a000c17896eb020e13ea178cc71060e2fa2001d6eb204a40d48069001000640ba146c2df035a0ad49c381af0b72244c9c6951126fa103473583b10776018c5db82451a6a1f7c26e839505e20d6c14694d929f222ba178d5ed209e129c1788af9078e1c4419d851b225509169be840d2706133c87c903b2362070c5608aed048a2b5a16fc1ad056a16e49be840d288e4e1a15dc2b52a22505a136c6a304da09e481c42b9877a0ec419b42b5806a09ee1c283890ce501464608050844b08948bd827323c1090e8ca91c504ca481a112d1b923ba09948bc412b85f60dea01ac035081e080a01ac25b010600d418983ea806b0e3c04194ab0256089401a827b0072289412180c084f7020ca55901701fa0a4c26c89a2844b0e3c0d78da12b3a1cac34b917082570e3c04181ad035e0894b9b800d1b425674a3882b90e561a5c62b812b215908961c7808304b6048c11184c7014a0b7c04181ad1b12504c4bf8295080100d601a812381060faa01ac24d071e020ca55812304b606b40d783310c9e01e4872911122d609ec14384650faa4564231845d0146226c1af916322ca1d3c30380352541048e207825b035e01e42f88083071e14ec15d94ab0c3a0c4c1b0824d0c9e0ad497a827b0bde0a1c23296bd0fa656748ac846308ba2bcc05181230fae458c8b280a5044a4a821b0c38f0c3a020c29d81ad035e1b0c01b87150752182ca38862306c202946c48237106625fc14a9022881f06bc2c383f1881e18142ab801d257e529c57c85650ac60aac8a683f08b0f103c154440190be40fa192c40106490fee9a183fa8b07003420f4579880e26922afc2971dc9098670c826086f316dc1bc413584c604d210fc21f13cd155e20780be867b18ec19e454d800a272a29bc59d263a00ec459452b8aa633c2293c0111239149657d8af92b1601fa27fcafd03de2e0219fcb7903de2bd216fc33f05bd1236388851b0a3244aa200c527227e147c93843a7a496490489a85350a3a2be402d807e8677448c388851d23dd0cbe14b83e3080a0f32192d133247a1474922422d837a16642bf85b92771077626b848a82c312342bf40cb88da11bc26b84808193032473b8b32819303240658bca814316dc2e14047808e12fc0508aa10f06174a050c04709962a32023c04706ba00345148215254a29242ce80a10f020884acd955b15422b140c5831b02c24492050c21509ae08549528a491546028451b81dd154219dc18d838d23ee299438a932b23f5077610a92a5149200344e984db01b6287c1168a56814308549528a4929be011c05094ff02360f94131831303ba2994b12833b044619dc051830d89b62a820eed4ff02922a4c2c68215254a2924189800d1452011c2ce8713061a2a844e98949143e0774562430d8cee155a023c215254a53fc1868a8d14d629242658047154619dc1c38a372a9e0ad44448a6525560524af58a92808f29ac1868a8d042a132c9528a490f02525c023959b070e299476780a2861b2a845358215254a0e1c1f283812c4a00344e980db09b6292451b8a65044651fa116c3032149078611681e084f327ec13c42ab871e0aac18682e7066a080c0fc820d0c5e0e9c27f430d85ce007403f95852b8221f43fc42ab871e0cbc173838f05560c941869083040a1002275c6cf0baa13ac35544fd8ee629ca275c5d50d961b4490b40758c8e01d42db932284fb0b1c350403184fa00c213cc27918990606616818089ab0c7418f830718ed0626032945726ae062225ec5cf08c251da254c111022a05160d88144894b037426783c724f1))))) (q (q (q (ReplayFast.packedGroup 6 0x49643a684f321ca0d748b883572c8d013e23e846522d6116c8b28629042e20549d3804f0492112402f806122220dc48ac4249a2d2146428d83a722e5013e22d916522d2013c28b851b201e4442027c4d903f611948b5845b22ca18a4230916322d22bec224804f04be4394b02867e842f11948b5846122c617f48b4842928a213cc27a90e522e20d5c5d240f7842e4f3c8b540ed8a2e45a42a280ed22d60d843a5874d22e645c407b821787ea50f48ac945f042a11f426b80a328fe13348b2806105f503de28b80ed22d245ac3a5917306c2151429e82490bc20854218859f01ee444428d91650c86116c73740f780ca0dd40c6934f05ad03b68b485450a7a145c076833f08ba118c8b285190a3645cc8888637035a178410a859f085503b68b480ed084e03dc888851b22ca11741d740f7842e06b47cf40eda2d2145c20e91690a8a085426b80a30a2e103c888851b22ca11747cf80ed01ee422a207d1690a8a085426b85990a2e0dd49ef818a867f0d848b485450a7a145c20785e1042a10c42cf84270c6e0cfc2159110867f0d848b48f9f0a360cfa215d35506ea59ec2854427a2d2145c20ed17328b61464888898f22c9103e1b083af875e3e7a1b0cf9f22d2151429e851722d61d2c3a6917322e250f48ac82911f5601541248215145e0d84218916287ab212c7d54249a2d20f54888851b22ca190c8b585170e9a45d48b8945f268e50f48b7835d07160e148ac86250006092c02e8fab22da09242fc86c528890f561ea864322ca01247cf83f58116000a1eac51722d645a43a6935522e10ebe024833fa2ca0b7e22c82de842f01242289164809345a41d780490a2e146ca1d911080930cfc13183af042e458c220807922d201241ea916b08de3eac3a684d722ce285c8b843d5842e0df61bb9162867f085c8b19169067e45c416f845f0e9a45aa19fc21722c60cfc87383ae867f4c9c1d7821722c6015c220807903260b7c22f916b07aa18a41be80cb21ca009c03e87a50d7a4e9c19f939c86fb0b7c10b916308be45aca3d9168867f0d741be833e87ab45a4024851b2222145ca1d83ae87771124222862d0c6612d48b7915921161b9c8c24049a2ea064c02b821722c60ebc121917122d20eec27c90e50092040c07a80e90146405c845849b2d3a4e34041813b017d0eee8b4854f0e9a21448b593a708be112422280a30c5a132c8b786e70499090e22091690c360eb4279854f10a24e9c22486290c5a18cc8b5916f22b2117c1218340875b1c041d69312875f085c8b1916922e61d2c8b5837788be0b7a10bc441032645a410b91730a32501c413917510aa2bec2a7853509ee06ac8724217888201e4213846d0c6e11a410b84dd0056015c0c991690d4a396415682630cb225e403e91710f4a1eac38093a710aa00bc1d793bd0892153c8ac862d09e645bc4eb872d0cd20fb41bb8ad8875f145c1c58740855b110403c842708da18dc8b494290cba45c427a93b1103621541d74217888201e4213846d0056015c0c99169055a205440d881f274e21543d7940700fa45cc1318637042e19749ac917109ea0ebe2a785170a363a7c1d3c3752221085e2208079084e11b48b493a7280e45cc31b826308d2015c37486ef22de45b431686030cbe112428b851b2222459c8ac8217083a1bf49a942ad888201e4213846d22d24ec48b8846903260e9c13182ad07510eb6173872c8753183c8b4865d285217948b98519280e209c42a854f09e6571c1738726874f45a49d89171088201e4213846d08d200ac02b819300fa1e949d3940722e60e9c26f917508fa10b4215860309e64f648b643a7a2d21ba4377916f22da18b430194bf08910d8601585fd297608543d3847d290d0cfe92c9158866f135c10a430981b6036403596c685f7522c8b784b30d3d0b7e08180a2855b1bcc8ba4245848a45140cd8fde848b069c0ce8f9884870a0c142846e844b13741d641cb87aa11c20bfc1ff26e504f62ce817e81870ebca8340818e02273a028c843093d000e15a800305820204043838f035e06b41c481930396030c28b852105f60b7c32282dd0e56045c7318c1d1d3208fc028824311ea08942b39210822f14d422d84a6818706b415a8003071206bca7f838f066e0b040e580c32d8e25fc122837b07ea0eec32582ad0612105420b81170aa61cbc2338ee70ae210dcb3b9541079a232404c80950b79045e2cb83370102021c26b84611a52519416b956b022e23241e68095120a026414e89fb121e04f2184c5d329ee11842b69464855b165c3c083a8848b0b041c781af29fe06b4b638389048a1e0402d8d9917ea5344694952f121e1bac5cf80a703de07145d34245ad8e01fc16e872b048a0e9c22d82ad0a7a2e7a122c2450f9a49ea0e5c361056a000c16081cb0c9e0fd4061838f035a5b1c184897f067e135c22d8465064a01fc57d805b1b32242cae3933b2a5e036c2a18c4721990cfe2e9878115f61cac437831f055a44a428e922486130ad400183f5071e06b4b63852106120cfc1b1c1ef02ad0c2600181ad056a0c2420b8415071e0e240d7845b08ca27942768e311192025418f90f486c30ad400181cb0c9e0fd40618081071e06bca7f81ad07120d8429082df0c8a1cac58e8717067e119493788f509ee48ba19fc003035a0ad41fa838f0a421cac1c480810c8a) (ReplayFast.packedGroup 6 0x80a02ec05d10fa041c07d80ef0202021c041800d2c4201fc0478389046e0a5439f80c120c6416480881730a36116c826408f82ce05bc11b82950e7e03047b782b31ffd021e02e887d15f20074154405d90fa041c07d81010db254440b4804d1dde1cfc02e805f878e08144cf405d80ba00e426e8fd4809b16e4489887d00be013457c8393177d017e36c80c10b7210349be81ad09ba4e6a026c1690db203040268087273501360b486d9018200244f380d110b616e407d810111920134028838f12761a8c7b488a90cf60c7c0d981c51762086c20d404d820203ec36c80c113ce03440b4800911923d942dc840d26fa0e440268339051611b47b384510e963dba026c10101f61b6406089e701a205a400488c91eca16e4206937d0a2e06ac026845308be3d841488f670a32093c3a68f6f26aa3db202ec4dd20b1014e18e8205159600741fc8af90d2221f45f5405180a60c8402883f90499014e02983f90405014e178810701f603bc02781f7081a216c4f3887d01a216e40b4937d15f2014c02f8bed15fa33cc18985b118820a5c05583e90466514c02280b7059634a4337859308e6393c416931500ba12ea02fc87d15f216e4206937d02d2279c068885b01f603bc18d831f17ce2b045dd85b1052e02ac1f4823328a6011405b82cb17ca19bc2c988db105a4c54518805d8d522a3c9774053809e07dca88839480a30c8418e82051591013e047804f0642081455a404f811e13fc18f8b348093124423d402789323e82012c027009e3e7c8b481a70049009e0278f9f22d2014c02a8057222245648b2915b22d61d2c02e4025809e3e7c012916b06fa013c7cf802b0092009c8b4805122e61d248b89175004a45ac076804f1f3e116437991652b3e0ea48ac82632779009e8b4805122e600948b580ed009e3e7c01384f30a9e21449d3940700bd009e012916b004e017e02f91648093028c02781031f3d009e8b4805122e61d248b89175004a45ac076804f1f3e11040249407042a20ac26b87af014611a421a802704c60d048b784b307ba2a1a013d16900a245cc3a4917122ea03b40278f9f00fa009c8728afb06ae2a5c29a4051804a45ac07b865b00a103de0278f9f004a45ac1bb804f1f3e06648b28049042a03dc012916b01da45a48b18469005625e415684d700fa45c432c83ad0f5613cc084419981ee00948b580ed009e3e7c8b4845522c600ac4bc807d22e21eac307870110aa153c27984f70e5a0d5c87240f784c601468ba804f1f3e03dc8b28049042a11f4012916b01da0664308845f284e028c36186e7077645bc41284b300a106668b2804f1f3e458c23486f30559042642a854e81ef00948b5805f809e0b7c7cf4025809e45a4325874b22e603dc02f91690e9a45c43a5917301ee21e4888917501da013c7cf810908a6458c0cc94bb21ca1e9c1ab930f04964f8c8b684f3004a1cac80b876d00821494074844d042e422a0b2c0411b3202fcb318154821345a43a691710e9645cc07b88792222190c380864b01da013c7cf847121764394013810900fa1e943da87b102c903de8b4874b22e61d348b8864b22ea03b40278f9f22ca11b42378049066e090a02fc26307a901762289172809f013c8b4805f00ba118c8b591690e9a1d2c8b890e722e5013e07b911100ba115c8b2846322d6013c051916907ea027c10a915908fa018417d874d22e21d2c8b9837515b103de02e845722ca118c8b5862901da013c0519169291a1d348ba882722e2215430d854f0e9613cc8b983ad26264f641fa80f7044a45b43688aa080bb03b402780a322d2458c124845d22d645d42fe874d0e9645c48b983f510f2513c88891590c5601740cc90e500760d5c125916d09061b4414182630ca22bec439887110ea14a498786bd108610a46178247093e13cc2a5835d05aa03340a88153042a0e5c84585791cf10a0e8b4824908ba45ac3a691710e9645cc076916310f244440cc90e507ea01a412f41998332159a124d16301da013c051916922ca119c141824922de12cc2218823261e0b5c19f91710e9218048b99175107645b219fc2d722ca013c233828301da028c124916f0966110c412884322c6183c1fa833f0d861b1c9ac917522da17942f1876b0d3a58cc39386a700fd0cfe02780a3093e12149688ec7202d0b5e027857a8493013c2bd9165009e119c141916301da028c8b4947322da09248b887490c0245cc40a944f274e4f048ac4249809e092423342838c6218cc8b9944f22b109261a09174842f024c9ea8ceb01b1013e8b483f5009e135c10a824921ca00ec36e9159042e0cfc131896905ad085e12490e508ca45ac8b482170e9a1d2c8ba917122e62b641ab916f04961b148b6424987ea013c26b8215034645a210bc3f5009e135c10a916900be116c8b2824906ba0fd4232916b0c5200ec36e915900c21124415944d0c9e4962027c3f5009e085410b8263050645642fd833f88b64594030846522d611848b185fd0c5245a432893ff10e2439435e93a724b211241ae815f0a2e0efc888421787ea013c10a846522d645a410b874b22e60dd416bc19d2221085e1fa804f042a11948b591690e9a0e648b8835700bf068c872404f88fa11948b5846122c6116c8b2804f04c60a0c8ac80ed22d217f43a5917300c218a4224882310564c3ca26842928a2)) (q (ReplayFast.packedGroup 6 0x155410a81ad1542075c51480cd03e6034c068840d024629ec53583f70b7208149be8a1503c627d495282ff12e62a8c5248a650756089a0d6c1d7145203340f9840d024629ec53583f70aaa16e410a820526fa28544fa92a505fe2a8c0d68a4883e729ac0918a7b14ae0c2c1fb8555042a07cc111822127dd088e2aa821509ae075c51485b9024629ec55183d30826202c95588210e5e2a4a0f9caa10aaa085426b812314f6295c1858a8d14b2037426591f8819b07cc2aa81d7145216e40918a7b042a16644f385d114ae2a3426d830b019a2a8406e8a59215507ce0918a7b042a07cc52481fda54a4fba0f9c55503e61df4551812314f60c5c1e8855503ae28a42dc89e72566295c20593a9101608149558a1510422a4c71e839683e7048c53d831703ae28a42aa8aa1151a279c52b8a5903e5075e09185b4835b0c6453241238aaa011c50a94090aaa305410a411387625092081c3150225022e0eb80830182033c081808b2735040e15481d70106030406781028227088c01240cf844a044c0d684dd09b208e41198083024600341f296251b42033c01286970e560b0c85691ad141a000c59c41238d8607f40918389006d048e04182930182048c8418585095e108c38a94f1207908e61c7942f071e08540fa8582844b137426c82250406082c10a80bf027704ec1f8422589ba080c26e85868227137436182390486044c3af803707164db2089c22509ba1364089424389ba13641128239015208fe15580be84730e1c11284d909ba1b0c01b875f0225089626e822509b2020c119c21503ea0ff420f422589ba136405484dd05f906b626c84dd00a608540d68310843707fc10a41ad835a003426c84dd00a6075ea188214835b137426c80530151066608a948e811f023c18b831d178d023e5f88313188502162cb8e9d27a1004e0268199035a1a445db8d05002602140ff808e835b01340cc81ad03ae4db448481f6835b066408380fb0202013442d821f0012086c10a81ad09b6089405a8f6304be4f12112ca7b063a0814501421b841607fc5808199009a34441ce41ed82e603cc1d08a1d0a3a1464898417382e607b428e851f216907b640b9080835b06b418e831f14ed06b66d38a348333013c1cd4173a16e432428d9084811f28b41838a4e809f023c029805d07f2013402784dd02e6000c08380ef02023f347bd8749168e13bc1ee873e82e7014c02e804d07f2013c26e810701de040404780031ef63f4c9ea839506ae4d72047c05300ba0fe4026808f0207000c9cd408f89ba013a02ec05d072603ec0778101011e000c7ab408f80a6040407780fb020e040c02e819905820e4c02681d11ad23dec1c784d70182316412c80dd1ee63e0c3e882d903de2b6c18f8abc80bb014c02e935d072603ec080804d01b646b49ea8405071e225c71f82390006014c16081ad273606c47ad845f22b658f47ae8f6d02520994153405d809a014c02e817307260b040f680db01ae101404c808e83db013402e817327aa0e4c07d8101000606b602982c1009a4e6c7b384d701b646b42028897071e38fc351823912663d6c139867a82e7040c08380fb01de040402982c1035a07446b48f571ef6121c7bf804109ae0304b31838f02aa05cc3a58f8683a30e4c00141ad8726000c029839302060174160810701f603bc0808f571ef6121c020845909ae3de40609663120a5174a3a95011f0e3e0c3a485191f0a150c1c785212c790176081810701f603bc080805300ba0666008800f11923d5c7bd84d713d50176081839301f60404029804d00c601b4035806f071e5b0c02e80f71eba3d647b0851b033252847ad82652e5a304a0cccf6701961d347b6405d80de01b40318005144a27ac1f180db07ae01740e892e9275608fc96a846e82070e4c077810100a636841f2813d0b3a568400e80770f061e04081872b00063e141ee8ea682e71cfc29085b70b2e2a042728173125e135c80c41738e7e55dc20a873f0b6e148473183e3071e1dbc9e885f3035604c4a96844d05d105be9dc815482070a9c18f82dc80a7014c09183130726096a029c04d0206014a00ec01d1589058eb2883e3077a391a024c09700910426022849b2719040e0758aaa817702fca5382aa810b2b041838ad680bb0a7414b80ba809b0fd402e85b90db201340dd810307220214adf81712b820f040d894472cfe03b40aa40858206017404283930211040e042805d2a2216e436c804d128e058c3c18bb7072a040c1f495bf02e257041de96d7288e58d20b1c05d03da0212084d5110db20134081c73f020203bc07d805f1ede13bc7c3809309b6511c05e40f7820203ec7b240ed8b2e1394a9682b10afd021602680851bfa0e7c63c4085809a0e4c0428bd3063e326a042c307061e307202ec04d00ba0e8c18580830405017602683eb06060e8a028c24d02c60c6c326404d80ba013412681f701060e4c1ec404d80a20e4420695bf009a0a5c1fd816907262be4042805d020205a400489e701a21034adf885b2a2216e40dd873f01da166c2d583230b9d03b63c38fcb1fde14647f040ab8e6e339a043c087063a0c7c1898c40810f021c18d83211775021e5ae8bec80a30174028840d2b7e05a4a8885b900ba0134001838f1226021a047c8e928ea5852043c29707c6090437888e908da378ca6b405380a6) (q (ReplayFast.packedGroup 6 0xa5c2048d2f015e0fec08d8229006a0fbc2ce806304a24f9494e82c70196260208dc28b0c6a2702076d17d006903ae0d38922817725044658d928047008c05240b3992600d2057c0350b6e03b2052c035019a0e74045c03507de0a5ca7f840513a64a9444b808b070e0294b3592e9281a527c16540a5806a274c1f78405112e4a9414b808b070e3464a6f80b3015a033402394ff117606e436e825506d637640a3821f2a25022e01a88bb254a53fc08d8405112e022c5da8b6f171e3bac5bb408b806a03340fa8046810738eca36406d80ce4b92029c7330cfa24d201ac0af019e03ac01a819703fe1554029806d014a36240f5405380a601b601a821080a702bc07580350116065c0ff85550106014c0528d89046e0e8c03680bb01e20a5439f8401215d02ee02980eb010600d4819885f09924292036c1ff0aaa014c0e180fd035e43c201ac0eb001a01b417780eb002a00dc0298da107260e2434b872b006a3f0a057c1a9002607dc1c481f7060a014c1c982b507ce02bc0cb808302560cd40f7841f1b121cfc14a84ef044a1694ab880ba8257073c0d484c103b204ac2c441d98352084c00941a983ea107c0fb800d286102be0fd80af0f1905d606e86a303c21f4479d412d803a01040628e3103523252093c1a7224d008e9528022802b00340498015003a0bba057c0370f09009632781e2802b0054049802507121552012c1fd002b024c01b800d002a00946d0805301060aac11286970e560762012c079042a0894012822701b654bc05a939b27aa113435f846e804b089410a80792736585c9ea8226802b0f94012801528e200340578175266a01cc0498079006e10c43718468815f024c036402581260094036c38d024d009600a83e510ba51c498f8093006e003405780250e56051c226969b0a69009603c802504a64ee4afe8152804b57f434b4015a63e02bc1f2885d28e24a942d3809300f200dc6d094a700a604b46c58d750726005434b872b004a44a412981c7005201b403788b923662cc48f6409380f200dc1f294df29fe16740208093008e033409e95a11b42007453987830b8e0e2420a84d7018b1cac9b181b91d561a8c04a8e310afe0f1400082330a5e116422584530c420e92049c0930b6e537ca7f800d0442139406282268443024c2ce85b70b9e10541ee825d03fa064ca6f94ff008201e41f2800d0372043c1a3823304424f2c2af87ad079a4f342bb852e844301e406d82208467398c2ac83a50e7a1c1c09c410f952e054c23f810f0a66234c09c409383fa003401b807f29be064c0c5873f044e024c06b806f020204ea113c0790443069c223421f83ea055a0fec07b001a0e1c11740c58126035c0058d5480a3151457d403787ca01443af8419080603140fd86c3006d0316028813d001a0f9420c840501b6100ca4b80c50b521ddcace92c5043d031602895690b52003406289ed0d361a14a6f80cd13a207f40568897292e100c184821f9276174c2db8ac5031605ce1cc873f01a2116c22c96da81a304ec077817280ef07d43e84051801a1e0403b800d01b61e04006805100ef0b5420280d105de1e04173877f071201dc34a8083079d01de3bf87810b52368413083931d0a39d415a834280a31e043bf824d05ce003416286ad01ba0c4403b8051215501de03b855482eb4c7ca38885d015e043454b802102ea007210dc3890f0d083615d82b88407055c3898c7e82c71bbc0b141c5838a00947fa891704ea58ec81b41c584ee09ac13890151fe658ec80e41618f020fe2066d5a100ed0296066940b014a004c1548e3d017d029606680a503ed0336006819703fe0e2400940a5838a058413d80a50ebe572406641c5870203aa0b0c00d01d50296075800d032e02940b0850d010607fc2a0416181d600340cb83892e4a086a052c0eb001a065c05280eb070200340cb840b2b92257c2df85c5038a1572075c2a905ca02a40758778819b1a5c19480cc827304e40b041779c3e05ca093c33501520b9c71e812702ee0e1415580530106083410181f90d1a134c5d1417781520bba093c0a9294e0bba054c127015104ee246833a824f049c006821f294e02fa093c00d044204ec093859d02ed04ee110800d027608fa110c0a9043f0884688821e844b033c26f42238b3a0f041dc88a125390886006839c817700941f5833104b502a611180a9001a02ec12b40a9801a4a94110813b0151088e00682028277003403b813b040508861f7800d024e27e41cd421f801a0e6a0fec61904f907ce63f8ba283b73efc7ba8f9303b607820f1c715100d075e29c839c836723cc92641ad8dbe2ba209cc3270afd02ae0558d56824706cc56a86790469047658d811d01a7330408f8ae881a355a4068877f05c903460fb83a301a22604ab482ef080a0b9c6d08389003a5674b2383cf025a4d046ba40d185ce01dc17740cd8e5604e40a8910281871ae42ef8548816b101414b83e326520f5c3d6801f235a4b8416486e513e1004e0698a490026048c53d80d115460f4c0eb8a29019a102c2aa85b9042a08149be95c9297228540bc8a991a2202d453293c502361fcc061866f0cee2a4c186843c81a7048c53d81fd0429004e066855503ae28a40918a7b042a0c8418b801306162a845248a570602087a068c12314f6075c51480cd081615544aa93ee819b) (ReplayFast.packedGroup 6 0x8d420582430f0d082610593e8835f07bc3e8413f840a2c72097ce4905a9035e2c68760812b0a34118404f805e08741044043839e25b200cc67b069640e2001c1cf04fa05cc0e7824f00061174226914d055a196c3738095025e00841c281b10a2205c49cd804301ae0bdc027801904fe0324852409582e61b9c32b81cf049e000c22e8639035e0ab4150802f027e06c429689c506aa0252001c00308c60a4c022939a80070e440018468852718441494255816a06fc96f420d89ca0b420b5c16b0e2e060200cc20d098a00620d7c3f5035e078c742939a835f05cc10980b501da11c43768e3b1b5e1bb41c98254827f0e1414883910356073c298844d025e0d4c09f8351035e0aa4703824f0e7a398c14984711b5e0b6a04ad39b0182025495342db842615ac15682db130e0b7e060939a85b73a8c04cc099012a03820b0c2511cae08ca01ac16100690336066803485b30dec01a413d827a00d216bd72d0069045e08b803485830b0401a42d593ca00d20b2c16500690b46a32803485970c2401a4085810a00d203ac07500690b1e29580348197032c01a42c587ba00d2023c04700690b0e29b80348313062401a422d845a00d215dc7f500690ae6a318034856f3b9c01a42b5923200d2050c0a1006907a60f48034856717cc01a42b186f200d2156c2db00690aae4f480348553129c01a42a5aab600d214ac52100690a4e27e80348523154c01a428f898600d2141d4f7006909f61db803484f753ec01a41c1838200d20b4c169006909de1fc803484c3321401a425d928e00d212dc94b006909664fc803484af24ec01a4255925a00d2128c9390069093e4898034849b260c01a424b98fa00d2124c8b70069091e4cd80348487255401a423f912600d211cc85b006908de5fa8034846b269c01a401b803600d2119c421006908ae9e88034845353fc01a4227ad8e00d202dc05b00690896b9580348447225c01a42219b6600d210fd7210069086ead08034842729cc01a42119b3200d20fed4df006907eeabb8034839b073401a41f7aa2200d20f5d3870069078e540803483c3294c01a41dda7be00d20ecc72f0069074e98c8034839f16dc01a41c38b2e00d20d1c77d006906862dc8034833f1e0c01a41978f0200d20bac4d7006905ce2e98034828f173c01a412d8b9a00d2095c5cb0069048e2e48034821f171c01a40ff8b3a00d2076c59b006902d62cc80348127462428382f680b300d42cc8635051d01563fd803480a71cfc2524029806a1d642b483c109ae033c01480531d4e4ce402a817500b207d410a4059806a15c42b485cf09ae033c0298029253a4f941e08759079256840e9821b025901561e080cf0eba0f243ad82f305f24ba447b4053806a15a4014929d27ca010406784d70eb202b4111805300aa24bcb4580b480a700d42b485710b9e033c3ac8787006a15a42b883cb0aee173c014929d27ca0104056822301b6033c06684d700020f241e08759059620a480c8e8500a60e341c38a97021e05cc57d4053806a036c0668215054a014c0648df7123e37a46f6898b1bf5014e01a80dd019a085404981f50d621f4494680531d71015601a87590ae215a42e780cf0f0d00a601a85710ad2173c0148055006a15c42bb845909ae253c3ad875d13ba11943ac80cf0f0e15a410d838f0386517408d80c10a5e17b457d8c5b01da016407f82711241015601a87590ae215a42e780cf0f0e0154091807908da086c02e80e901ea37a40848db6824700d43ac85710ad2173c06787870eb2086c1fa805d1afd015601a85710ad2173c067875908b6114c10d80552b02363c6c9874b1b45015601a87590f0e064c2b8857704360e3c1c995810a22030c02a85170a6606ac468835f1c5a3b7479185671e61015628980ed1dbe3cd44908e9b1d8213cc02a8902823758cc68d40eb999e2afc5ee8bd50b2a2f5a014c0350ae215dc2b485cf0052118408d84d7042a033c0008759078a03acb18812306b655ac0cf81970eea06a2091c3570a1657a2075c38d0f0d00a601a811b0aee15c42b485cf09ae085406780010eba0f243ad8759034204ac0148d8f033a0d5c6b98d9f2eb6364c4ee845f129e51d48ad87870a1656440a78d7f0592179a014c03509ae085408d81a102560cd407581a7033600a472283571e4618240918f1b04ea08ac3e193490d7a21cc0a38e8b1da21d1c79341478c561aec328830f1d59048e01a8577019e135c000875d07921d6c2b4875913ba117c4a7915b0a163c7c7d7814f059219ea08dc035079615dc2b8856909ae0854067800107921d640a381a10256081c0a8901905a21d640ff811b0246069c78f41a18342068c6c741c3806a135c3ae83c90eb627744a78e46828f00d426b8215019e00041e48461028e55ac0e18775059200d43ac85770ae215a42e784d7019e5a2c22d821507920f04b3181dd007221dc99c81cf15f607d45d187d10a7e3c820e7c52f0a620dd472141c38eb21a8c0cb81a983fe048a0cbcf1f034638a20a3c035042a15c42b4800107920f2c1e087590aee081c0a896390076406400b82d1114207d419581e11b9d04ae71081a71add046e3ac81230d46365a076c7590e560a9c2898f50814b0adc0764023806a0334011808b072d008e01a80230b5e0334052888313ea5a3c2d78db1110659b41f787590372)))) (q (q (ReplayFast.packedGroup 6 0x32c0c3404b8bd659f2016c005005a0a442b6825700fe192c0018393071225fc172824f08be12a404584f1009604a2045c5dd2c1900b61c4802c8107036c071402d872600b2025c005003a000c02e80450156267c71983df1c6e348a022cfc501ea03a481f90af00824e32016c0c7019a028404e8415005a02cc1c7800302ea0d0ca5780050a9a093c0d0865d0bca57649d580a1032e0b9400e80450546092c0628a250a262d040ed4045800a00740018241011606bc0ed805d019242aa016c09d0006031c0508197010600b407f81c30246376c1a1804500960b3416f402d819a0284001809d0cba178c1c785e52bb2065c01681a1021e0d0ca5780050006007417c82df04fe022c28989aa805b000c172812d0052046c016857f030a11ec1108203000e58fc0b7409d8006031c050819705ca17642ed86110c2611a40148123021e05d420a850b000a00741c780d5005a15fc0c2847b013a088417981db040500b60018e550059035654793f72d860c42050c00302e60e3c1c9845f02ea028430786130c1a08940b0841901aa0ed4474883e82c3016c0018005003a10142038987107e036c060816f02c102861c9800302e605d422f8005003a0e3c32e95d901aa101420380a101b61bfc06094e104220b9411281db02c3017400c40d58726000c0b9817508be001400e838f04461064172808307c6089406094e100ba006445c816b122d0336002897e818f031c002801c818f116400284e108aa000c22c839305f60b94124828f02e618e46d782b9071e001418896c3264503161b982dd11723072002c161052a00140e1808703c6139422c845f023601543808232800b031c00183f5000a0e241c782c5052a073c07f81fd07ca0bbc09e80cd082a0312063c16100060fd41c78393000a0b140b18551052a362406382a70406022c9c6867b038d031e0b0800307ea0e3c1c9838901aa0014b1f8551058a0a546c4816f1172031c045938d02d6071402e8f5e81ab18ec8ad93f72d8606c2002c00302c20e4c1c7855107120fd414a8d89000a0354a7091ad040605bc8ad864482df15440ed947505ed03560028007000605841c9838f1b12033412080d50726000c0b0838f0aa20fd414a8d8902de094a101c2a704a5076e0d288b9040626a20e3c34b20d9038e06e81af01c505860e88161058a0e3c14a81cf038e076c0ec82ef27361cac4f58045042e094a0edc295071e05841c4805d038e076c7e1872b03ce114c12341db852a0e3c0b0838900ba071c1628e7f04f2005407a845303b61cac12981092079076e0e781c309ca07ec1588417082a04e20e3c70f058a39fc1c4805d071e0e4c0b094af052a36240e38417082a0b6c0ab82a703de3eac0af8dab01fe033475381db0abe57da16dc279039e08ac09885010356542c71241c7827a07ec0b7c36302bd058616281c7071201740ed82db03620a54236838f02c2545c6c4816f04a5076e14a8d890006076a16dc46d07120b141c781c702c20a546c4800302ae01740f7815f03b703fc1f280cd1d4e005435181da838f0e241c9846d071e0a5428b81ab0a5a083402e872b0006064c16d81c706260b720e3d0fb038e159c8f043138c9e0a9a16dd21124261d24900427b83de2b2a13cc5690052084a0d7c1af05b5050e2a18737015610446374087871e09ec14983850e7e050c16383910436000c18980c1010e09e481f43138722050c16381c3062209ec1c2873f0e3e086c0018095043e07743c396130e462e44094843908a6117c0b480dd2abe1922188c3f5028909ee0e1800304f627fc3c342c782ea0b1a187c0030416004a186c1ff03ea2aba173c2e7033e000c009820b19ed0c2e0fa8ba286132be412b807e858307d45bb4029877200a2156c2090006097410a427796462cbc58e8dc115d5013e10c804e80070b0400182770129000e00181f7019e0b041fa873f052613ba154c19f0df1000e16280cf03c60fd418482a9055a07dc0018e6308e2377421f42ad819e0ab4182416fa35a05ba184c0cf055a05c4182c2c10129000e06782c10cb6000c1ca4303a05a3dbc83490090962418a180c01d01290bfe07f819f05490bf6076821285f7065c0b942f985e213142688d3c85e334a42658d1685df0ab400e42758f3e3ee413a91f48473062c11c818c823f047c55442e983ca4df42069446823b101c0c540d381a60cd4090811c85cf033c0b942e5871e58f216dc5471659058ea368e3b2b8e016a050c1732a5e0f8c20c83bd05b6391c9f0860d08060e64045816328ba51b422f84590bca38ec050825700b615b439682d1035601740688cb685b70f8c20c84032a5e022c1c7821502e6033c0b9947528ba119422c80a10316128406885428117022c06d428b9f5e1d2445c408b85b60f8c202801f052e1eb4045828b28e65912145c297080a51cc72f408b871a007c20282db052e1eb431a8659074a0cbc9dc91ad01164e34145957b0dae4baa16dc3e301b64c0414b91ad0d060b247398db926420f5a117c013045e07fc0548aca85ab03749ad8688826b283c09a8aee8543102436041ad873a1a641cd415f875606b20adc15f02b64a3c366921c82bf4a140adc15b0d8a0dfa0add2870d924852085c0ed021504d60af815b156100b6016838f072604d433d4293803a017c0fb8094851b0b7424e91008487) (q (ReplayFast.packedGroup 6 0x28657c972500fd01760ba8463014100c61318019058a0164008803100ba58c4a21817508ce10c406e80bb0586128c27540bb82e62bec00980bb035e06cc18640bb8a7e0c2a02ec019058a098cb18899900b2243c018801102ea384c94694430026119c02e8263214e41fc8518e9702ba146ca57838115f101761838c9a8063118c0ba805d00620164131801902ea0b140088ec702e6509cb188afb133205da018c463006102863298657014102de84682650972426425b91ba80e33004139832480b3016405d803f04c6004400c8175251a0234aed843305ee019410e807115f2031c05b813a818f0bdc57c81ed016f0a849e44059817600fc1318011003201640ba8405018e4a3404695db086602dc4e68065047a1b0429a947f04e60c945df40c7880a02ec01f82630022006402c8175016a58c4946808d2bb610c421980b7139a019411e8dc31d2e1b0429a813b0026149456280e7094657a42fa40bb84c6004400c805902ea119a05bc19f0cd502c68d384b3236101660ba846300b202c405b82f7050e18ec20483da816f3b1c02e40598c1a12ac7638dcd00ce0bdc32b80588163087402c401982ea0062047cfb70a323f1203ac2f708120bd41e1829d25b224fa00bc17508dd004600b845700220332038c0b50425017614781d2807302d401784750959005e00881d302ea0a3a008c05d002e004403a803900e2098c0478faa8073098c0ba845700720fd40e5407584c6001403a80691b9901d602e8017000a093c03a80e50025028605a80a080bb115431c8175016a098c02e80a1805e4a64340865c80e301d4127405d88aa00c60ba860d00b9004600880310c721a1c0ba805c8063098c018806907ea373202ece6d049d00c6008817508e1004605880b702ea02d422b843308aa12540188507002202ec45a893504ce3a3a008c457002e115405a8175016e02c421984950062141c6b1843100ba01bc227802f00220a6c4a28071139a1b5c06e40718342141c05c80712775017622b801708aa02d40ba80b7016210cc24a80310a0e0084127856d045a02841344031839e582c22683a50e89005e05a82630002031c21a8091002e12540588031039e11343a2403184c6031c0488017057a128c06480f90a2a52bc1a7861f086a10cc22b803100020174062918908760a0406f80e300060352071c17504c60e6c0e68c53043a065450f40df8156273406e405d816214540ba863f089e258437a895b039a0f5c203841501be379a00bc263018e0244219817500ba112c227801680bb02d401786872e65005e13180c7012203e428a8435006205d4991946712c2017400b40d58f0e2d5a00bc1750496098c04880f90c3e3bc4a578345086a10c40008493057e1a4c06a8017053213c412a81a101b60f5c9dd40d58a2a05d401080d50806073206ac0b501aa04540c581a10afd03560ba82910231031e13180c902ea031c227847107ea3c4a066c1752735032e1b6811d0735031e1318175018e02d401786191cda04b2063c0b5018d03260ba80b50c721154309802f018f11d494c8839057503160178945047902ae0cf81e881433eac079855a813b016c45c809983fe057a00fc01f052e0f8c197836b2af63aca04ac005012a0852049c093012b07d40ff8b0d001a2e3a049c31f0d8650e460794e308ca0bc48ff408b81ea40da040c19b024d004605a83a5264600bc008847528d501ce30a8080803302d40ee82ef003101c60db863f0006519c06e86b72e26044c744405d800a000c0e6402d89e2095200ec1a10f6d006604a800583a201cc0168071072600141c48019071e52bc00e805d1f5609ec59f4073805a01c41c98005071200641c794af0e7e0034110805d1f56144c2778fc5021203d481f40718712001439f838f00e6095c016850708de00a403881bb044e0884203816d02ce0e4c5448eb31baa0bac17083cd082e061a038c38f072601cc002802d0a0e11bc184838902ea1cfc0458123012601c402e813a80e301c440e409380e6095c1c48019000a06c45198071298606442ec82e1022a26ba045c02d00e6095c141872b030d01ce1c4802d000a1cfc1c7839300e611bc087808b0362061c04994c32abe0b84202822281270014016807308de043c1c7839307121cfc049805d2451024e212851280e70064229839300320e3ca578005000605cc17d841700e606c46ee8093002200740aa8431086e0b7c4f58e2a812700640398ddd036205cc20b841505f60e241c98511071e15cc2b880052646519c2f282e129220f3404980990041024e17d8019071e0e4ca578389000a0684098809280e70bec1c483930a2200641c794af000a06842b1856d035601cc21d819126460b8428780938e7e4ee417b89ab03b6144a00cc389005a11b40028507072602740cb8471003a000c050840507f60a5c1c7829f02ea030435193cd012601742ec801904763eaa050c09d000a00b41c98471021e007400180a100ba1cfc06e846d0a0e11c490991b524423f140ba81af04de03d402284071e7a271c18140a18006037428980ab02860c7c97d409d800a00b4238801d08da000c1c983890a2205d44bf809d080a101c06e80db035e4a5428980ab05020c7c680409d800a000c1c4897f003a088c20c83b507c61bc406086a301ba056c0558d2900ba27ec81f408b805a) (ReplayFast.packedGroup 6 0x4477040f980223542079c01104b503c6001890e81cf004412b40e5800622a2071c01129710386008891a81bf004479e40dd800653a206dc011259d035600180112705034e0019376819f000c97440cd8006342a065c0030d4503260018b60818f000c66740c5802215fa061c003165902fe0018ab4817b000c06e40bb800634a205cc011028d02de008812c80eb0044095406580224bf403a40638022018c03281e481373eec07a90348117022c7de40618006004407f855f037208a40fe83e5080a1eb402087c9079a508497592e9231a054c01187292af60ccc28096170466527404d836700c102d60088282816700440ec40b180061e1c11a40ab8022093a054c0030f0d028e00881e081431cac1464057850a015a04dc67108d9024e1fa8900808f011ca2e4035806a2d42048c0352d1d01de0028cfc80e70fd40d8401b8052006a01ac0350279016610d8005017d000e008830f019e000c0b9812d04ba067c07f93e9042900ae00881c30096140ca764025866a00140a8872b0056034c02c81ff02be009202cc02b03fe2c6a015c1ff163a1c6409083350e5600140a880258a96440a008c0a1039e00ac01c81a1004a00bc201854502fe0e1c0158005034200541f28419021e004407781071f9a547c85c401180b200440158039034248147dd92092c0e01da012c02b007207d402c80a1000a06842a2873702fe2ecc5bb8037070e0e040488bb5045e2dbc04985910049016605081cf005600e40d08047070e0162008c02b0142073c01c81a10022016601787370581004601580dd080a01cc1f28419021e08a40fe803903ea4ba4975800503420e1c04d8b3f2756527c0118011031e0be402c4073834201cc01540a1839e00ac01c81a11a29026e1c0802a812300ac0d0856f0ac64a941c38381169e11dc59f810316dd00ae0d081cf0602004c0d083fe804f00ac0ce819b1fc100860e18087039e13940f180290702024401380a10afe0b14010800f06ca3812010c10d266a008404d822081430b1473f4027870202440f180cf039e07ec272820d04561c9405081bf037a15f40108e050f26178c013824d1cfd028601483e1038615fc2478415069204e2048c14b08720832047c1e30052094416b864309ca073c09b83e1038611341628453028a08cc0a58793069a008420181bf027101f6285812909d201461fa9638805f00bc01c800514de2b140ff8134805f00140c5873f00724514028802e802f005c08f4079ac62266203ad3450afd011e0678047033e05ca023c047034202a41564071838613946b8404780e2067c0678003060a011c17f83e5158a106420180cb14de00ba039c17f007101c600193f480db07d4009406188124c8c99283fb078624fa02bc86d2e45013e0d082e880730014009402f80e244f40ba802b8072438c0178f9b0056452c8a38071227a118489783f5042a514440a93a708b644dc31485450e9611248ab8061289e447a01cc02f1f360fd410a803b0072446c038913d08b644dc230912f228e00ac8a5854b0dba447c8968061120500e60178f9b00724da48aa40398056452c3a69146805f01e40a2802b229601c489e8079009e11b48a384810e9a4552015c071227a11947cd8071227a117c897802b08b244dc02b9147225a00bc8a8862d0072098c32a806d00e601f48aa87a5274e501c22491570a2e4e9201cd12d1f36451c0d38071227a116489b80cf042a001403991552852455c29a803915f101ce038913d08b244dc02b845f225e451c0678074805f44b47cd8071227a116489b805708be44bc8a380cf0c6a01b4017807322aa01d64bc827104d6446c19e911e80e701c489e80cf26b100be10a8071227a117c897802b08b244dc02b914704c625e403e91550f4e1e949879349274e501c8ab802f229e180c44088e7085a10bc88d90e3091213cc1ac901302ca275a038c4bf02e5013e7cd8175028a013c07a9012809f01040278f9b227a0414896404f9ca605d4027914722ae1d348aa806d042a04f44f580bd2cc64c9404b8357039e07ec29181c880db451c0d38f9a809f11648a5874b228d00e628f8519228d00c60e782b4805f1984039402d89d20b4200ccaf900b601fa00bc121024a2802008c263002200640188017005e05d4059846908de184421a8e670cba576470380c3073600e40488faf005a01d406d81a5143e152c0f9402d8736068420581ad0a1205e40c1802c80730e6c05a966b03ba036c07080b9277500be06780b503ba00c400880cf08de194c234861100721254027802f043210d405982e7002e006405a8263042605cc39d86e7034619b406296d5077a0ed40eb806d035a3ebc13f9385001602dc8468ac50162099c047406d88de22348ad97232c3205dc5624017816a05d40ee8017033e08da00bc019058a00c4008817508d210d400b80b3046e004c23481972daa01b413184690c225764a138195048a5284145406d88d2184413195d90026062c1c08dc5152e08a404e40178062004400b405984ea028a018c0b50032098c0ba80312c620164a218213031207aa02ec2630bfe503c03887108063098c00c817500b20b14018805d288601b4050963113320044055843102ee41f437a84a305864eea055c03104c605d402e801108cd01b613182a9033e01b405582e329b2370c07881071d2d))) (q (ReplayFast.packedGroup 6 0x3c051820700ca000c202811f0a090036002801115f6151401a8007005e00341c38b3f00f607fc013831f060e02fc01180c8801b00340088afb0a8a003c0c9801705da03dc015c081004f003c7dd4017800a00d40038011005e2bec2a2800f037200541f280512c4a2cfc7d785d71b1e015c223400d80222bec2a28007001e064c5d5806b088d001e01a8011032e003c0c981bb001a0884113823f00d6043400b8151144602cc0518007005200ac06c82b304722bec68e854501ee049200bc035044e064c086822100d6005c01a8227044201ac11f800d0022064c01082c5270a001c06c8e73006a065c00cc0cb001e04ac499401787020632008c0110326005c05a8150802f004400780350326003400a931b1f8e100c20280ef005e3e240fd8e26802303cc05a8011006a0e040c99619269e089c0174011816a00440c99619006a0f841c0947d266900460188027001f00b400b80190022003c0448193152e054423f80ff024e084a016c035071a003a00bc011001e00d41c680168033001401680111746003c01a803700b60064028803303fe2aa41078ab680670e0c0174011816600dc0078035005a11841198387005d003e0028035006e00b40c996310066070c008801900f215140178403007a00fc021803b04be0534aed800f00d206e41f281fd0166028c59f8135148603441b4846500523aac90d805c808700cc01b8937016500fe033928d04be00fc0944033832658c401a802d0066010c1c0802f291e045a021c049002d00ce0248033006a00b400b803d870200ba00bc005006a08a40168ba30a9600dc02d8193002d00ce0028035009208a40168ba30a9600dc02d81930066005e0ab8017220500ce00281932c6200b401a8049006e0e04a4783e11746152c02d82290066011c021803f007a0cb439e92e7092e05d40254043808e00b40c99631291e01240468069008618f40558005005a2e8c2a58035006e016c1148033009704144e14049800a00b45d1854b032600d401b805b174a25a401d825f2bb601a41c0802f0a6a0b140218103025e011c0828107138603c486340378326012c02a8011006e012401a8071070257b202ac049071a00d2024c04b006e00d40c9804903860044272805501120b4403a81970326012c01a8037009200441708701285501d60c982a501e6288c093404b806e012c36d807181ce00d202ac46103ce065c03a404b806a00dc1c0873e8093571c03e4037806e00d40168055005e0e04073872a806f00d40168055005e070c1c08071037200dc11481fd009602cc014850300920312038c02d02fd015602a824708b602ca02ac02d0326015404282fd08b601c429a408580aa1cac08b8035005a064c1c6948280ab00d402a83810e55015601a821105fa185422d80550e060e04396407d8e5652dc1f38197021500be01780050dc101460028387158a29e40174033805a064c069402d806a089c006807d066a064c019808914460aac01280b3010a1184016403380fa0cd401a822704420aac006819312d23b1c0288033014605d4395811b0142047407e9006806700d400682ab00fa064c1108ec72bb600fc0289443080e038c789822712d20cd40dd8025017602cc16c80852ad6119403f900f0a8a34744fd8371006501460c980350442576c01f9631044e25a403e833505560034055802500a202cc0428129019e119403f80dd0a8a270a03ec0ab006a01f404a838d006a089c0c980110702403a04ac07d006a089c11082ab001a06ec0c98cd1012a0044059900f0052510c0758d1d021d025603e8035001a089c0c980b301121184511820d005b00b41c3945680fb01f401a8089071a01f401a8221001a122c04881ff051200d41f182270556003416682c90cde03e40bd8276812300d4155872b001a032c0728181013241b203ec0350442003424581932bb6101c0718f1300fa07fc01a82ab0196003456a8b1d0a960aba03ec007006a088403e8e73059501f601a82ab001a3344063809503fe134433a8ae502be2afca9992ad01ad01460e1807d00a21ca427382d0810b08340428457048d01be0258184806b0ffc01a8193041238f4098839680c713940e1806304a20db41b3812080c70dbc1b48120806b082c0a18209016208240a2895907fe00d41f6825925f2573c04881c102660294088806304c202b457c806f13ea111a037c73f00c607ac06a824500de04e447240ad838204cc05280ad01d904460568545158a03b64248db5089a07c473880428123082c1ff8209006a0fb40a280ed1d4e098423c8cfd0a9636fc8534035832600d49dd814503721d64076819325f2567404896912e1204446eb847b018900d61048261006a0244b3f81ea828b082410583f3028609849528259017a044c23c82c50e7e0f1c9104143800a2e12036c005017a041c250400583de07e40fa806d00260014580406d80b201b209ece7f018904eea6385aa81071d64054407183320152008c01100e1000e00180828273000c0a140a18006028209bc00329cd04d600182d48263000c121412d80065a2a075c00301d504ae00181a8824f004464a4125800609b2090c0110271014e0018052823f000c382411d80060b7208dc003093904660088364822b000c008827c8227000c267410f80060752083c0030fa104160018e3a8207) (q (ReplayFast.packedGroup 5 0x14f403980e901ea059c58e90af207e021c084938d018204a409d94468013005400180ab00222be41028cef014e017c00b873f19ee11cc2d8801919fa002405e8dbf022643548399447271900260008015000a000c04380a902d200240a0843902521daca6382d30b5619e46214019802202ac0018015000a2be41028cef0b2606d402f873f0a7a138c79280530ac2056400e40178002000c00a873f15f20a4c00080050022087c93f853d027e01da00ac00103ee0012009c001009a0012008c0590001003e0dd80058006001400080590461003600180830035002e00181148003000400940078116040407d8f66800700e4000c007015600d407380030452002c012800107c20f8c060809080030034014803501ce000c114800f032a004400a8019006a08840dd8001000608a40c982cf1bca0f0c0ef4015806a004400684070832048c01482210376039c0078003032a00040c980cb026e04140968e6501b600540ef83c307661b941994015803e0f5a008c00d005200d420382210376039c00180010452030406f9663065e379409b8105025a0cccabd88d8801b00d4203822101ce003c001819504524e6c04f80c101be4bbc0968de4801700d411081bb01ce003c0018195038602cc05c8029082e002c00682b700de0312006c1c3006a101c00081930aea1394070400b8052070c01a840701c606ec0008193004225dc0708e812a12256a000c003001e00d420180010386002c1f180b7032a00a41b3800d037608840bc8014801b0004051800f000600040058035032a0d9c0e180b7005202e41f184031cfe0f349c484470a8a018c57d400b800200d420180030452088c16380c1003100060008035000e0aac005872b2b9201fc2a2840301c6089c0018229001e0e1c1b8800d001e52bc11d94e10bb24c8c2364001801600d400382ab2b9201fc2a2840301c6089c0bc82210376064c1f1838706e2377c0088001002b0f3468e944701f100463958035000608a4007800d813a0804153910280170e0401a400783fe0014001803504522ae2001c005001600d40018007001e064c00682c500222e8c0a7854b01ee00ac1c08e0a8023003c01a8021011d003601a8007007a000a005c0050006001c01a800f002a05245d1854b1b1e0014003800302922e8c2a5800f088e003401a8007002207f40cb800f0326002c030806c801b001c001803507020b1401740038326003401a800303fa010423f81b901fe001c0088197001e0b141098029018a018404b806d02fa046454b9515048d000e0c98151001a028c0f1802909ca070c09e800d032605440f1802909ca070c2938007006a) (ReplayFast.packedGroup 3 0xa00040014005800a001a000c001000f002c006801b0012001a005c0090026006c04d4001800200540234003802e14d4001400588b2002a000c00507220002006c0050002005c0494005803a00640028011001a0552004c00500120044055938c801b0064004800d002e000c0078005015d007600b80730001001600b804f0009006e1fa800080330024b3f8003000221f40024017800600040b880048013000c00095c10009001e00980070e9a2ce2001c0090006005c10280cc802f0044061400980060054008805f002e02a439f8af90012000c00980010156004400a800507ea045490480451f8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38176 : (runProg 6 (evenMask 217) (s38176,get4 s38176 0) p38176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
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
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h64 h80 h88 h92 h100 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R Z6905 u88 88),(R u1 Z3 1)⟩,⟨(R u16 Z789 16),Z4904,(R (R Z7667 u88 88) u108 108),(R u16 Z789 16)⟩,⟨(R u29 Z1567 29),(R Z5393 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),Z6154,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3821,Z7059,(R u100 Z176 100)⟩,⟨Z1019,Z5024,Z7833,Z1019⟩,⟨Z1931,(R Z5560 u103 103),Z1931,Z1931⟩,⟨Z2763,Z6414,Z2763,Z2763⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z4160 u103 103),Z7269,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1203,(R (R Z5147 u63 63) u127 127),Z1203,Z1203⟩,⟨Z2171,Z5739,Z2171,Z2171⟩,⟨(R u113 Z2921 113),Z6608,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z556,Z4374,Z7535,Z556⟩,⟨(R u92 Z1440 92),Z5264,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2329,Z5990,Z2329,Z2329⟩,⟨Z3306,Z6743,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z6956,(R u65 Z34 65)⟩,⟨Z883,Z4930,(R Z7683 u88 88),Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5420,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2574,(R Z6208 u108 108),Z2574,Z2574⟩⟩,⟨⟨Z247,Z3866,(R Z7106 u64 64),Z247⟩,⟨(R u93 Z1088 93),(R (R Z5053 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1968,Z5596,Z1968,Z1968⟩,⟨Z2783,(R Z6456 u88 88),Z2783,Z2783⟩⟩,⟨⟨Z475,Z4202,(R Z7333 u88 88),Z475⟩,⟨(R u8 Z1221 8),Z5179,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2212,(R (R Z5801 u63 63) u127 127),Z2212,Z2212⟩,⟨Z2990,(R Z6640 u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z576 16),Z4454,Z7562,(R u16 Z576 16)⟩,⟨(R u29 Z1470 29),Z5296,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2361 109),Z6022,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3339,Z6798,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,(R (R Z6981 u64 64) u88 88),(R u65 Z66 65)⟩,⟨Z934,Z4959,(R Z7779 u108 108),Z934⟩,⟨Z1765,Z5460,Z1765,Z1765⟩,⟨(R u113 Z2614 113),Z6258,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4062,Z7149,(R Z297 u72 72)⟩,⟨Z1131,Z5077,Z1131,Z1131⟩,⟨Z2032,Z5636,Z2032,Z2032⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6488 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z500,Z4258,(R Z7379 u108 108),Z500⟩,⟨(R Z1331 u28 28),Z5208,(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u60 Z2248 60),Z5839,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3049 u124 124),Z6682,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z671,Z4540,(R Z7611 u64 64),Z671⟩,⟨(R u93 Z1492 93),Z5322,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u16 Z2448 16),Z6070,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3471,(R Z6825 u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R Z7019 u108 108),(R u1 Z104 1)⟩,⟨Z988,Z4985,Z7810,Z988⟩,⟨(R u100 Z1857 100),(R (R Z5502 u63 63) u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2708 113),Z6368,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4118 u63 63) u127 127),(R Z7181 u108 108),(R u8 Z354 8)⟩,⟨Z1169,Z5116,Z1169,Z1169⟩,⟨Z2083,(R (R Z5692 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2867,(R Z6566 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z531,Z4316,(R Z7500 u64 64),Z531⟩,⟨(R Z1382 u28 28),Z5231,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2312 45),(R Z5907 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3179 u64 64),Z6722,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z768,Z4660,(R Z7649 u88 88),Z768⟩,⟨(R u93 Z1527 93),Z5358,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),Z6116,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3536,(R (R Z6868 u64 64) u108 108),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z6915,(R u65 Z21 65)⟩,⟨(R u16 Z793 16),Z4910,(R (R Z7671 u88 88) u108 108),(R u16 Z793 16)⟩,⟨(R u93 Z1590 93),Z5399,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),(R Z6167 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3827,Z7082,(R u100 Z183 100)⟩,⟨(R u92 Z1029 92),(R Z5031 u103 103),(R Z7841 u64 64),(R u92 Z1029 92)⟩,⟨Z1943,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1943,Z1943⟩,⟨Z2771,(R Z6422 u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z408 1),Z4172,Z7285,(R u1 Z408 1)⟩,⟨Z1208,Z5161,Z1208,Z1208⟩,⟨Z2182,(R (R Z5746 u63 63) u127 127),Z2182,Z2182⟩,⟨(R u113 Z2934 113),Z6614,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z560,Z4402,Z7541,Z560⟩,⟨(R u92 Z1445 92),Z5280,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u45 Z2333 45),Z5998,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6747 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R Z6964 u108 108),(R u1 Z38 1)⟩,⟨Z906,(R (R Z4936 u63 63) u127 127),(R (R Z7687 u64 64) u88 88),Z906⟩,⟨(R Z1733 u36 36),(R (R Z5430 u63 63) u127 127),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2578 49),Z6216,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3875,(R Z7112 u88 88),(R u8 Z263 8)⟩,⟨Z1102,Z5060,Z1102,Z1102⟩,⟨Z1972,Z5601,Z1972,Z1972⟩,⟨Z2787,(R Z6464 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z481,Z4220,(R Z7340 u88 88),Z481⟩,⟨(R u93 Z1281 93),(R (R Z5186 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2232,(R (R Z5813 u63 63) u127 127),Z2232,Z2232⟩,⟨(R Z2994 u124 124),(R (R Z6652 u64 64) u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z593,(R (R Z4466 u63 63) u127 127),(R Z7570 u88 88),Z593⟩,⟨(R u29 Z1477 29),(R (R Z5302 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2365 109),Z6030,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3353,(R Z6805 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,Z7001,(R u65 Z70 65)⟩,⟨Z960,(R (R Z4965 u63 63) u127 127),Z7792,Z960⟩,⟨(R Z1789 u36 36),Z5476,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2626,Z6272,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z308 8),Z4078,(R Z7156 u108 108),(R u8 Z308 8)⟩,⟨(R Z1142 u88 88),Z5084,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u8 Z2039 8),Z5645,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2844,Z6534,Z2844,Z2844⟩⟩,⟨⟨Z504,Z4268,Z7386,Z504⟩,⟨(R u92 Z1337 92),Z5217,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2255,(R (R Z5846 u63 63) u127 127),Z2255,Z2255⟩,⟨(R u60 Z3055 60),Z6695,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z715,(R Z4592 u103 103),(R (R Z7617 u64 64) u108 108),Z715⟩,⟨(R u93 Z1497 93),Z5329,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2475,Z6078,Z2475,Z2475⟩,⟨Z3496,Z6854,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,Z7025,(R u65 Z118 65)⟩,⟨Z993,Z4998,(R Z7817 u64 64),Z993⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z5520 u63 63) u127 127),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2720 113),Z6380,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4126,Z7212,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1173,Z5125,Z1173,Z1173⟩,⟨(R u109 Z2116 109),(R (R Z5707 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2872,Z6578,Z2872,Z2872⟩⟩,⟨⟨Z541,Z4334,(R (R Z7505 u88 88) u108 108),Z541⟩,⟨(R u92 Z1390 92),Z5241,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2316 109),Z5958,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,Z6726,Z3183,Z3183⟩⟩,⟨⟨(R Z774 u80 80),Z4688,(R (R Z7653 u88 88) u108 108),(R Z774 u80 80)⟩,⟨(R u93 Z1531 93),Z5366,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),(R Z6124 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3545,Z6879,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z6930,(R u65 Z25 65)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4916,(R Z7675 u88 88),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u16 Z1620 16),Z5404,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2551 113),Z6182,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3854,Z7089,(R u1 Z195 1)⟩,⟨(R Z1038 u88 88),Z5037,Z7846,(R Z1038 u88 88)⟩,⟨Z1954,Z5573,Z1954,Z1954⟩,⟨Z2775,Z6430,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z441 65),Z4184,(R Z7308 u88 88),(R u65 Z441 65)⟩,⟨Z1212,(R Z5168 u103 103),Z1212,Z1212⟩,⟨(R Z2186 u108 108),(R Z5790 u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 Z2947 60),Z6624,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z564,Z4416,(R Z7546 u108 108),Z564⟩,⟨(R u92 Z1453 92),(R Z5286 u103 103),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u45 Z2337 45),Z6006,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3318,Z6766,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R Z6973 u88 88),(R u1 Z42 1)⟩,⟨Z922,Z4946,Z7757,Z922⟩,⟨(R u100 Z1749 100),Z5438,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2589 49),Z6238,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z283,Z3879,(R (R Z7117 u64 64) u88 88),Z283⟩,⟨Z1114,Z5067,Z1114,Z1114⟩,⟨Z1976,(R Z5617 u103 103),Z1976,Z1976⟩,⟨Z2810,(R Z6472 u88 88),Z2810,Z2810⟩⟩,⟨⟨Z489,Z4234,Z7362,Z489⟩,⟨(R u93 Z1293 93),Z5193,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2237 u108 108),(R (R (R Z5822 u63 63) u103 103) u127 127),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2999,Z6664,Z2999,Z2999⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4500,(R Z7574 u88 88),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),Z5308,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2393 45),Z6048,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3413,Z6812,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3725,Z7010,(R u1 Z89 1)⟩,⟨Z970,(R Z4971 u103 103),(R Z7801 u108 108),Z970⟩,⟨(R Z1817 u103 103),Z5489,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2651 u36 36),Z6284,(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z340,Z4096,(R Z7166 u64 64),Z340⟩,⟨Z1146,Z5097,Z1146,Z1146⟩,⟨(R u8 Z2046 8),(R (R Z5652 u63 63) u127 127),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2852,(R Z6544 u108 108),Z2852,Z2852⟩⟩,⟨⟨Z508,Z4292,(R Z7394 u64 64),Z508⟩,⟨(R u92 Z1345 92),Z5222,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 Z2297 45),Z5853,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),Z6704,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4606,Z7628,(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),Z5336,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2485 u80 80),Z6086,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3506,Z6859,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R Z7030 u64 64),(R u65 Z128 65)⟩,⟨Z1001,Z5005,(R Z7821 u108 108),Z1001⟩,⟨(R (R u100 Z1870 100) u108 108),Z5535,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2742,Z6392,Z2742,Z2742⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4134,(R Z7230 u88 88),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1193,Z5133,Z1193,Z1193⟩,⟨Z2133,(R Z5727 u103 103),Z2133,Z2133⟩,⟨Z2880,Z6586,Z2880,Z2880⟩⟩,⟨⟨Z545,Z4352,(R Z7509 u88 88),Z545⟩,⟨(R u92 Z1394 92),Z5247,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2320 109),Z5966,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3198,Z6734,Z3198,Z3198⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4706 u63 63) u127 127),(R (R Z7659 u64 64) u88 88),(R u16 Z780 16)⟩,⟨(R u93 Z1535 93),(R (R Z5372 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2518 113),Z6138,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3568,Z6885,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3635,Z6951,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4923,(R Z7679 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5411 u63 63) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),Z6194,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,Z7098,(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),(R (R Z5046 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1962,(R (R Z5580 u63 63) u127 127),Z1962,Z1962⟩,⟨Z2779,Z6440,Z2779,Z2779⟩⟩,⟨⟨Z455,Z4192,Z7318,Z455⟩,⟨Z1216,Z5174,Z1216,Z1216⟩,⟨Z2197,Z5796,Z2197,Z2197⟩,⟨Z2965,(R Z6630 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z569,Z4442,(R (R Z7551 u64 64) u108 108),Z569⟩,⟨(R (R u92 Z1463 92) u124 124),(R (R (R Z5291 u63 63) u103 103) u127 127),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u109 Z2357 109),Z6014,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,Z6777,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,(R Z6977 u88 88),(R u65 Z62 65)⟩,⟨Z930,Z4952,Z7774,Z930⟩,⟨(R u100 Z1753 100),Z5449,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2604 113),(R Z6247 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z293,Z4052,(R Z7145 u108 108),Z293⟩,⟨Z1119,(R (R Z5072 u63 63) u127 127),Z1119,Z1119⟩,⟨Z1996,(R (R Z5624 u63 63) u127 127),Z1996,Z1996⟩,⟨(R Z2835 u127 127),(R Z6480 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z496,Z4248,(R Z7370 u108 108),Z496⟩,⟨Z1327,Z5202,Z1327,Z1327⟩,⟨Z2241,(R Z5828 u103 103),Z2241,Z2241⟩,⟨Z3041,Z6674,Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4526,Z7591,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1488 93),Z5314,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2412 109),Z6062,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3458,(R Z6821 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,Z7014,(R u1 Z100 1)⟩,⟨Z983,Z4980,Z7806,Z983⟩,⟨(R u100 Z1850 100),Z5495,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2670 100),(R Z6354 u88 88),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4106,Z7170,(R (R Z349 u72 72) u103 103)⟩,⟨Z1155,Z5110,Z1155,Z1155⟩,⟨(R u100 Z2068 100),Z5675,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2861 u64 64),Z6552,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z512,Z4306,(R Z7489 u88 88),Z512⟩,⟨Z1353,(R Z5227 u103 103),Z1353,Z1353⟩,⟨(R u45 Z2303 45),(R (R Z5862 u63 63) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6715,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z724,(R Z4636 u103 103),(R Z7632 u64 64),Z724⟩,⟨(R u29 Z1507 29),Z5345,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),(R Z6098 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3530,(R Z6863 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z141,Z3800,(R Z7036 u64 64),Z141⟩,⟨(R Z1013 u28 28),Z5010,(R Z7828 u108 108),(R Z1013 u28 28)⟩,⟨(R u109 Z1917 109),(R (R Z5541 u63 63) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2750,(R Z6402 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u8 Z366 8),Z4146,(R Z7234 u88 88),(R u8 Z366 8)⟩,⟨(R Z1198 u88 88),Z5142,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2152,Z5733,Z2152,Z2152⟩,⟨(R Z2891 u88 88),(R Z6600 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z550,Z4364,Z7525,Z550⟩,⟨Z1402,Z5259,Z1402,Z1402⟩,⟨(R u109 Z2324 109),Z5978,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3208,Z6739,Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z4718 u63 63) u127 127),(R Z7663 u88 88),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1555 29),Z5386,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),Z6146,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3574,Z6893,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3594,Z6909,(R u1 Z18 1)⟩,⟨(R u16 Z790 16),Z4905,(R (R Z7668 u88 88) u108 108),(R u16 Z790 16)⟩,⟨(R u93 Z1580 93),(R (R (R Z5396 u63 63) u103 103) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),Z6155,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3823,(R Z7061 u108 108),(R u100 Z177 100)⟩,⟨(R u92 Z1023 92),Z5025,Z7835,(R u92 Z1023 92)⟩,⟨Z1936,(R Z5561 u103 103),Z1936,Z1936⟩,⟨Z2764,Z6416,Z2764,Z2764⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4162,(R Z7275 u108 108),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u8 Z1204 8),Z5158,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2172,(R (R Z5742 u63 63) u127 127),Z2172,Z2172⟩,⟨(R u113 Z2927 113),Z6610,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,Z4378,Z7537,Z557⟩,⟨(R u92 Z1441 92),Z5266,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 Z2330 45),Z5992,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3310,Z6744,Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z6957,Z35⟩,⟨Z894,Z4932,(R (R Z7684 u64 64) u88 88),Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5425,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,Z6210,Z2575,Z2575⟩⟩,⟨⟨Z256,Z3868,(R Z7109 u88 88),Z256⟩,⟨Z1091,(R (R Z5056 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1969,(R (R Z5597 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2784,(R Z6458 u88 88),Z2784,Z2784⟩⟩,⟨⟨Z476,Z4206,(R Z7334 u88 88),Z476⟩,⟨Z1223,(R (R Z5182 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2229,(R (R Z5806 u63 63) u127 127),Z2229,Z2229⟩,⟨Z2991,(R Z6644 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z578 16),Z4456,Z7564,(R u16 Z578 16)⟩,⟨(R u29 Z1471 29),(R (R Z5297 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2362 109),Z6024,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3341,(R Z6799 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,Z6993,(R u65 Z67 65)⟩,⟨Z936,Z4960,(R Z7780 u108 108),Z936⟩,⟨(R Z1786 u36 36),(R (R Z5463 u63 63) u127 127),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2615 113),Z6260,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z298,Z4064,Z7150,Z298⟩,⟨Z1138,Z5079,Z1138,Z1138⟩,⟨Z2033,(R (R Z5637 u63 63) u127 127),Z2033,Z2033⟩,⟨Z2840,(R (R Z6489 u64 64) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z501,Z4260,(R Z7380 u108 108),Z501⟩,⟨(R Z1333 u28 28),Z5211,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2249,Z5841,Z2249,Z2249⟩,⟨(R (R Z3050 u124 124) u127 127),Z6684,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z682 16),Z4546,(R Z7612 u108 108),(R u16 Z682 16)⟩,⟨(R u93 Z1493 93),Z5323,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u16 Z2453 16),Z6072,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3488,(R Z6826 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R Z7020 u108 108),(R u65 Z115 65)⟩,⟨Z989,Z4986,(R Z7811 u64 64),Z989⟩,⟨(R u100 Z1860 100),(R (R Z5505 u63 63) u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2713 113),(R Z6374 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R (R Z4120 u63 63) u127 127),(R Z7187 u64 64),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1170,Z5118,Z1170,Z1170⟩,⟨(R u45 Z2084 45),Z5700,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2868,(R Z6568 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z534,Z4318,(R Z7502 u88 88),Z534⟩,⟨(R Z1383 u28 28),Z5233,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2313 109),Z5935,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3180 u64 64),Z6723,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4666,(R Z7650 u88 88),(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5362 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),Z6118,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3538,(R Z6873 u64 64),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R Z6916 u64 64),(R u65 Z22 65)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4912,(R (R (R Z7672 u64 64) u88 88) u108 108),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1591 93),Z5401,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),(R Z6168 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3829,(R Z7083 u88 88),(R u100 Z187 100)⟩,⟨(R u92 Z1030 92),(R Z5032 u103 103),(R Z7842 u64 64),(R u92 Z1030 92)⟩,⟨Z1946,Z5567,Z1946,Z1946⟩,⟨Z2772,(R Z6424 u108 108),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z420 1),Z4174,(R Z7286 u64 64),(R u1 Z420 1)⟩,⟨(R u8 Z1209 8),Z5163,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2183 u108 108),(R (R Z5749 u63 63) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2939 113),Z6615,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z561,Z4406,Z7542,Z561⟩,⟨(R u92 Z1447 92),Z5281,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 Z2334 45),Z6000,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3314 u127 127),Z6748,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,Z6966,(R u1 Z39 1)⟩,⟨Z907,Z4939,(R Z7747 u64 64),Z907⟩,⟨(R Z1734 u36 36),Z5432,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2579 49),Z6220,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,Z3876,(R Z7114 u88 88),Z267⟩,⟨Z1107,Z5062,Z1107,Z1107⟩,⟨Z1973,Z5603,Z1973,Z1973⟩,⟨Z2791,(R (R Z6466 u88 88) u108 108),Z2791,Z2791⟩⟩,⟨⟨Z483,(R Z4224 u103 103),(R Z7341 u88 88),Z483⟩,⟨(R u93 Z1286 93),Z5188,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2233,(R (R Z5816 u63 63) u127 127),Z2233,Z2233⟩,⟨(R Z2995 u124 124),Z6654,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4468 u63 63) u127 127),(R (R Z7571 u88 88) u108 108),(R u92 Z594 92)⟩,⟨(R u29 Z1480 29),Z5303,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2382,Z6034,Z2382,Z2382⟩,⟨Z3355,(R Z6806 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R Z7002 u108 108),(R u65 Z71 65)⟩,⟨Z962,Z4966,Z7794,Z962⟩,⟨(R u100 Z1799 100),Z5477,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2628,Z6274,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z309 8),Z4080,(R (R Z7157 u64 64) u108 108),(R u8 Z309 8)⟩,⟨(R Z1143 u88 88),(R (R Z5087 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u8 Z2040 8),(R (R Z5646 u63 63) u127 127),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2846,Z6536,Z2846,Z2846⟩⟩,⟨⟨Z505,Z4280,(R Z7387 u64 64),Z505⟩,⟨Z1341,Z5218,Z1341,Z1341⟩,⟨(R u60 Z2258 60),Z5848,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3060 60),Z6696,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z716,Z4596,Z7620,Z716⟩,⟨(R u93 Z1498 93),(R Z5332 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2482 u108 108),Z6080,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3498,(R Z6855 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,Z7027,(R u65 Z125 65)⟩,⟨Z995,(R (R Z5001 u63 63) u127 127),(R Z7818 u108 108),Z995⟩,⟨(R u100 Z1867 100),Z5521,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2726 113),Z6382,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4128,(R Z7214 u64 64),(R u8 Z359 8)⟩,⟨Z1186,(R (R Z5126 u63 63) u127 127),Z1186,Z1186⟩,⟨(R u109 Z2121 109),(R Z5717 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2874,Z6580,Z2874,Z2874⟩⟩,⟨⟨Z542,Z4336,(R Z7506 u88 88),Z542⟩,⟨(R u92 Z1391 92),Z5242,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2317 109),Z5960,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,Z6727,Z3195,Z3195⟩⟩,⟨⟨Z776,(R (R Z4692 u63 63) u127 127),(R Z7656 u88 88),Z776⟩,⟨(R u93 Z1532 93),Z5368,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2515 113),Z6130,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3563,Z6881,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R Z6931 u64 64),(R u65 Z26 65)⟩,⟨(R u16 Z800 16),Z4917,(R Z7676 u88 88),(R u16 Z800 16)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5407 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2552 113),Z6184,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3858,Z7091,(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),(R (R Z5041 u63 63) u127 127),Z7849,(R u29 Z1044 29)⟩,⟨Z1956,(R (R Z5576 u63 63) u127 127),Z1956,Z1956⟩,⟨Z2776,Z6432,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4186 u63 63) u127 127),Z7311,(R u65 Z446 65)⟩,⟨(R u8 Z1213 8),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2187,(R Z5791 u103 103),Z2187,Z2187⟩,⟨(R u60 Z2958 60),(R Z6625 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z565,(R (R Z4418 u63 63) u127 127),(R Z7547 u108 108),Z565⟩,⟨(R u92 Z1456 92),(R Z5287 u103 103),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u45 Z2338 45),Z6008,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3319,(R Z6767 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R Z6974 u88 88),(R u1 Z43 1)⟩,⟨Z926,Z4947,Z7761,Z926⟩,⟨(R u100 Z1750 100),Z5439,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2591 49),Z6242,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z290,Z3881,Z7137,Z290⟩,⟨Z1116,Z5068,Z1116,Z1116⟩,⟨Z1983,Z5620,Z1983,Z1983⟩,⟨Z2817,(R Z6474 u88 88),Z2817,Z2817⟩⟩,⟨⟨Z491,Z4236,Z7364,Z491⟩,⟨Z1304,Z5194,Z1304,Z1304⟩,⟨(R Z2238 u108 108),(R Z5823 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3002 60),Z6666,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z618,(R (R Z4510 u63 63) u127 127),(R Z7575 u88 88),Z618⟩,⟨(R u93 Z1485 93),(R (R Z5309 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),Z6050,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3417,Z6815,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3726,Z7011,(R u1 Z90 1)⟩,⟨Z972,Z4974,(R (R Z7802 u64 64) u108 108),Z972⟩,⟨(R u100 Z1845 100),Z5490,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u100 Z2660 100),(R Z6292 u64 64),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z343,Z4100,Z7167,Z343⟩,⟨(R Z1147 u88 88),Z5098,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u8 Z2050 8),Z5658,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2853,Z6546,Z2853,Z2853⟩⟩,⟨⟨Z509,Z4294,Z7395,Z509⟩,⟨(R u92 Z1347 92),Z5223,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2299 45),Z5855,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z6708 u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4608,(R Z7629 u64 64),(R Z720 u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5339 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6088,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3509,Z6860,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,Z7032,(R u65 Z129 65)⟩,⟨Z1002,Z5006,(R (R Z7822 u64 64) u108 108),Z1002⟩,⟨(R u45 Z1873 45),Z5536,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2747,Z6396,Z2747,Z2747⟩⟩,⟨⟨(R u8 Z363 8),Z4136,(R (R Z7231 u88 88) u108 108),(R u8 Z363 8)⟩,⟨(R Z1195 u88 88),(R (R Z5137 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2136,(R Z5728 u103 103),Z2136,Z2136⟩,⟨Z2883,Z6588,Z2883,Z2883⟩⟩,⟨⟨Z546,Z4354,(R Z7510 u88 88),Z546⟩,⟨(R u92 Z1395 92),Z5253,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2321 109),Z5968,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3199,Z6735,Z3199,Z3199⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4708 u63 63) u127 127),(R (R Z7660 u88 88) u108 108),(R u16 Z781 16)⟩,⟨(R u93 Z1536 93),(R Z5382 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2519 113),Z6140,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3569,Z6887,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3637,(R Z6952 u108 108),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4924,(R Z7680 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5413,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),Z6200,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3862,Z7099,(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),Z5047,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1963,(R (R Z5583 u63 63) u127 127),Z1963,Z1963⟩,⟨Z2780,Z6444,Z2780,Z2780⟩⟩,⟨⟨Z459,Z4194,(R Z7319 u64 64),Z459⟩,⟨(R u8 Z1217 8),Z5176,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2198,Z5797,Z2198,Z2198⟩,⟨Z2978,(R Z6632 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z570 16),Z4444,Z7554,(R u16 Z570 16)⟩,⟨(R (R u92 Z1464 92) u124 124),Z5292,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u109 Z2358 109),Z6016,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3331,(R Z6778 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R Z6978 u88 88),(R u65 Z63 65)⟩,⟨Z931,Z4953,(R Z7775 u64 64),Z931⟩,⟨(R u100 Z1754 100),(R (R Z5453 u63 63) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2605 113),(R Z6248 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4054,Z7146,(R Z294 u72 72)⟩,⟨Z1121,Z5073,Z1121,Z1121⟩,⟨Z2001,(R Z5627 u103 103),Z2001,Z2001⟩,⟨(R Z2836 u103 103),(R Z6482 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z497,(R (R Z4250 u63 63) u127 127),Z7375,Z497⟩,⟨(R Z1328 u28 28),Z5203,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2243,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2243,Z2243⟩,⟨(R (R Z3046 u124 124) u127 127),Z6676,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4534,Z7601,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),Z5316,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2421 109),Z6064,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3462,(R (R Z6822 u88 88) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3737,(R Z7015 u64 64),(R u1 Z101 1)⟩,⟨Z984,Z4982,(R Z7807 u64 64),Z984⟩,⟨(R u100 Z1851 100),(R (R Z5498 u63 63) u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2673 100),(R Z6356 u88 88),(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4108,(R Z7171 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨Z1158,Z5111,Z1158,Z1158⟩,⟨Z2070,(R (R Z5679 u63 63) u127 127),Z2070,Z2070⟩,⟨(R Z2864 u64 64),Z6556,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z518,Z4308,Z7493,Z518⟩,⟨Z1358,Z5228,Z1358,Z1358⟩,⟨(R u45 Z2305 45),(R (R Z5865 u63 63) u127 127),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6717,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4644 u103 103),(R Z7644 u88 88),(R u16 Z729 16)⟩,⟨(R u29 Z1508 29),Z5347,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),Z6102,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,(R Z6865 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3813,(R Z7041 u88 88),(R u8 Z158 8)⟩,⟨(R Z1015 u28 28),(R (R Z5011 u63 63) u127 127),(R Z7830 u108 108),(R Z1015 u28 28)⟩,⟨(R Z1920 u103 103),Z5554,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,(R Z6404 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4148,(R Z7235 u88 88),(R u16 (R u8 Z367 8) 16)⟩,⟨(R Z1199 u88 88),Z5143,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2156,Z5736,Z2156,Z2156⟩,⟨(R Z2892 u88 88),(R Z6602 u108 108),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z551,(R (R Z4366 u63 63) u127 127),Z7528,Z551⟩,⟨Z1404,(R Z5260 u103 103),Z1404,Z1404⟩,⟨(R u109 Z2325 109),Z5980,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3209,Z6740,Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z4720 u63 63) u127 127),(R Z7664 u88 88),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1556 29),Z5388,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2524 49),Z6148,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3575,(R Z6894 u108 108),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R Z6910 u108 108),(R u65 Z19 65)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4906,(R (R Z7669 u88 88) u108 108),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1581 93),Z5397,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),Z6156,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z181,Z3824,Z7066,Z181⟩,⟨(R u92 Z1024 92),(R (R Z5028 u63 63) u127 127),(R Z7836 u64 64),(R u92 Z1024 92)⟩,⟨Z1937,(R Z5562 u103 103),Z1937,Z1937⟩,⟨Z2769,Z6418,Z2769,Z2769⟩⟩,⟨⟨(R u8 Z372 8),Z4168,Z7280,(R u8 Z372 8)⟩,⟨Z1205,Z5159,Z1205,Z1205⟩,⟨Z2179,Z5743,Z2179,Z2179⟩,⟨(R u113 Z2928 113),Z6612,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z558,Z4388,(R Z7539 u108 108),Z558⟩,⟨(R u92 Z1442 92),(R (R Z5267 u63 63) u127 127),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 Z2331 45),Z5994,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6745,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R Z6959 u88 88),(R u1 Z36 1)⟩,⟨Z901,Z4933,(R Z7685 u88 88),Z901⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5426,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),Z6212,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3873,(R Z7110 u88 88),(R u8 Z261 8)⟩,⟨Z1095,Z5058,Z1095,Z1095⟩,⟨Z1970,Z5599,Z1970,Z1970⟩,⟨Z2785,(R Z6460 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z478,Z4210,(R Z7335 u88 88),Z478⟩,⟨Z1254,Z5183,Z1254,Z1254⟩,⟨Z2230,Z5807,Z2230,Z2230⟩,⟨Z2992,(R Z6647 u108 108),Z2992,Z2992⟩⟩,⟨⟨Z580,Z4462,(R Z7565 u64 64),Z580⟩,⟨(R u29 Z1473 29),Z5298,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),(R Z6026 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3351,Z6800,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R Z6994 u108 108),(R u65 Z68 65)⟩,⟨Z941,Z4961,Z7785,Z941⟩,⟨(R Z1787 u36 36),Z5474,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2616 113),(R Z6268 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4066,(R Z7151 u64 64),(R Z299 u72 72)⟩,⟨Z1139,Z5081,Z1139,Z1139⟩,⟨(R u8 Z2034 8),Z5639,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2841,(R (R Z6490 u64 64) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z502,Z4262,(R Z7381 u108 108),Z502⟩,⟨(R u92 Z1335 92),Z5213,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u60 Z2252 60),(R (R Z5842 u63 63) u127 127),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3051 u127 127),(R Z6688 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z696,(R (R Z4550 u63 63) u127 127),(R Z7615 u108 108),Z696⟩,⟨(R u93 Z1495 93),Z5325,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2456 u64 64),(R Z6074 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3489,(R Z6827 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R (R Z7021 u64 64) u108 108),(R u65 Z116 65)⟩,⟨Z990,(R (R Z4990 u63 63) u127 127),Z7813,Z990⟩,⟨(R u100 Z1863 100),(R (R Z5508 u63 63) u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2714 113),(R Z6376 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4122,(R Z7203 u88 88),(R u8 Z356 8)⟩,⟨Z1171,Z5120,Z1171,Z1171⟩,⟨(R u109 Z2110 109),(R (R Z5701 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2869,Z6572,Z2869,Z2869⟩⟩,⟨⟨Z536,Z4326,(R Z7503 u88 88),Z536⟩,⟨(R u92 Z1388 92),(R (R Z5234 u63 63) u127 127),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2314 109),Z5954,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3181 u64 64),(R Z6724 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4668,(R (R Z7651 u64 64) u88 88),(R Z772 u80 80)⟩,⟨(R u93 Z1529 93),Z5364,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2512 113),Z6120,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3540,Z6876,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R Z6920 u88 88),(R u65 Z23 65)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4914,(R Z7673 u88 88),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1593 93),(R (R Z5402 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),Z6170,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3830,Z7086,(R Z188 u72 72)⟩,⟨Z1031,(R (R (R Z5035 u63 63) u103 103) u127 127),Z7844,Z1031⟩,⟨Z1948,Z5568,Z1948,Z1948⟩,⟨Z2773,Z6426,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z434 65),Z4176,Z7290,(R u65 Z434 65)⟩,⟨Z1210,(R (R Z5164 u63 63) u127 127),Z1210,Z1210⟩,⟨(R Z2184 u108 108),(R (R Z5752 u63 63) u127 127),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2942,Z6616,Z2942,Z2942⟩⟩,⟨⟨Z562,Z4408,Z7543,Z562⟩,⟨(R u92 Z1450 92),Z5283,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u45 Z2335 45),(R Z6002 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6757 u108 108),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,Z6969,(R u1 Z40 1)⟩,⟨Z920,Z4941,(R Z7752 u108 108),Z920⟩,⟨(R Z1735 u36 36),Z5434,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2587 49),Z6224,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z281,Z3877,(R Z7115 u88 88),Z281⟩,⟨Z1108,Z5064,Z1108,Z1108⟩,⟨Z1974,Z5606,Z1974,Z1974⟩,⟨Z2794,(R (R Z6468 u88 88) u108 108),Z2794,Z2794⟩⟩,⟨⟨Z486,Z4228,(R (R Z7342 u64 64) u88 88),Z486⟩,⟨(R u93 Z1287 93),(R (R Z5189 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2235,(R Z5817 u103 103),Z2235,Z2235⟩,⟨(R Z2996 u124 124),Z6656,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u92 Z599 92),Z4470,(R Z7572 u88 88),(R u92 Z599 92)⟩,⟨(R u29 Z1481 29),Z5305,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2383 45),Z6036,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3357,Z6810,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z87,Z3718,Z7007,Z87⟩,⟨Z967,Z4967,(R Z7799 u108 108),Z967⟩,⟨(R u100 Z1800 100),(R (R Z5480 u63 63) u127 127),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u60 Z2633 60),Z6278,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u8 Z310 8),Z4088,Z7159,(R u8 Z310 8)⟩,⟨(R Z1144 u88 88),Z5093,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2044,Z5648,Z2044,Z2044⟩,⟨Z2847,Z6538,Z2847,Z2847⟩⟩,⟨⟨Z506,(R Z4284 u103 103),Z7390,Z506⟩,⟨Z1343,Z5220,Z1343,Z1343⟩,⟨(R u60 Z2261 60),(R (R Z5849 u63 63) u127 127),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3066 60),Z6701,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z717,Z4600,(R Z7622 u64 64),Z717⟩,⟨(R u93 Z1499 93),Z5334,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6082,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3500,(R Z6856 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,Z7028,(R u65 Z126 65)⟩,⟨Z996,Z5003,(R Z7819 u108 108),Z996⟩,⟨(R (R u100 Z1868 100) u108 108),Z5527,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2731,Z6384,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z360 8),Z4130,Z7224,(R u8 Z360 8)⟩,⟨Z1190,Z5127,Z1190,Z1190⟩,⟨(R u109 Z2122 109),Z5720,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2877,Z6582,Z2877,Z2877⟩⟩,⟨⟨Z543,(R Z4338 u103 103),(R Z7507 u88 88),Z543⟩,⟨(R u92 Z1392 92),Z5245,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2318 109),Z5962,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3196,Z6728,Z3196,Z3196⟩⟩,⟨⟨(R u16 Z778 16),Z4702,(R Z7657 u88 88),(R u16 Z778 16)⟩,⟨(R u93 Z1533 93),Z5369,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2516 113),Z6132,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,(R Z6882 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,Z6946,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4920 u63 63) u127 127),(R (R Z7677 u64 64) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1639 92),Z5408,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u113 Z2553 113),(R Z6186 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R Z7094 u64 64),(R u65 Z226 65)⟩,⟨(R u29 Z1057 29),Z5042,(R Z7851 u64 64),(R u29 Z1057 29)⟩,⟨Z1957,Z5577,Z1957,Z1957⟩,⟨Z2777,Z6434,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4188 u63 63) u127 127),Z7312,(R u65 Z447 65)⟩,⟨Z1214,Z5172,Z1214,Z1214⟩,⟨(R Z2188 u108 108),(R Z5792 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u60 Z2959 60),(R Z6626 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4420 u63 63) u127 127),(R Z7549 u108 108),(R u16 Z566 16)⟩,⟨(R (R u92 Z1461 92) u124 124),(R Z5288 u103 103),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u45 Z2339 45),Z6010,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3320,(R Z6772 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3679,(R (R Z6975 u88 88) u108 108),(R u1 Z44 1)⟩,⟨Z927,Z4948,Z7764,Z927⟩,⟨(R u100 Z1751 100),Z5441,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2602 113),(R Z6245 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z291,Z3946,(R Z7138 u108 108),Z291⟩,⟨Z1117,Z5069,Z1117,Z1117⟩,⟨Z1984,Z5621,Z1984,Z1984⟩,⟨Z2820,(R Z6476 u88 88),Z2820,Z2820⟩⟩,⟨⟨Z492,Z4240,Z7367,Z492⟩,⟨Z1307,Z5197,Z1307,Z1307⟩,⟨(R Z2239 u108 108),(R Z5824 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 Z3007 60),Z6668,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4512 u63 63) u127 127),(R Z7576 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2397 45),(R Z6054 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3422,(R Z6817 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,Z7012,(R u1 Z91 1)⟩,⟨Z979,Z4977,Z7803,Z979⟩,⟨(R u100 Z1847 100),(R (R Z5493 u63 63) u127 127),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2664 100),Z6350,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R Z347 u72 72),Z4102,Z7168,(R Z347 u72 72)⟩,⟨Z1148,(R (R Z5101 u63 63) u127 127),Z1148,Z1148⟩,⟨(R Z2051 u36 36),Z5661,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2856,Z6548,Z2856,Z2856⟩⟩,⟨⟨Z510,Z4298,(R Z7396 u64 64),Z510⟩,⟨(R u92 Z1348 92),Z5224,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2301 45),(R (R Z5856 u63 63) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z6712 u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4614,Z7630,(R Z721 u80 80)⟩,⟨(R u29 Z1505 29),Z5343,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6092,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3512,Z6861,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,Z7034,(R u65 Z130 65)⟩,⟨Z1005,Z5007,(R Z7823 u108 108),Z1005⟩,⟨(R u109 Z1905 109),Z5537,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2748,(R Z6398 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4138,(R Z7232 u88 88),(R u16 (R u8 Z364 8) 16)⟩,⟨(R Z1196 u88 88),Z5139,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2150,(R Z5730 u103 103),Z2150,Z2150⟩,⟨(R Z2889 u88 88),Z6592,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z547,Z4356,(R (R Z7511 u64 64) u88 88),Z547⟩,⟨(R u92 Z1396 92),Z5254,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u109 Z2322 109),Z5974,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3206,(R Z6736 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4714,(R Z7661 u88 88),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1553,Z5383,Z1553,Z1553⟩,⟨(R u113 Z2521 113),(R Z6142 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3570,(R Z6889 u88 88),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3639,Z6953,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4926,(R (R Z7681 u64 64) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5414 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),Z6202,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,Z7101,(R u65 Z239 65)⟩,⟨(R u93 Z1082 93),Z5049,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1966,(R (R Z5586 u63 63) u127 127),Z1966,Z1966⟩,⟨Z2781,(R Z6448 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z471,Z4196,(R Z7320 u88 88),Z471⟩,⟨(R u8 Z1218 8),(R (R Z5177 u63 63) u127 127),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2199,Z5798,Z2199,Z2199⟩,⟨Z2979,(R Z6634 u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z572 16),Z4448,(R Z7556 u64 64),(R u16 Z572 16)⟩,⟨(R (R u92 Z1465 92) u124 124),Z5293,(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨(R u109 Z2359 109),Z6018,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3333,Z6793,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,(R Z6979 u88 88),(R u65 Z64 65)⟩,⟨Z932,Z4954,(R Z7776 u108 108),Z932⟩,⟨Z1756,Z5458,Z1756,Z1756⟩,⟨(R u113 Z2612 113),Z6254,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4056,Z7147,(R Z295 u72 72)⟩,⟨Z1127,Z5074,Z1127,Z1127⟩,⟨Z2002,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2002,Z2002⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6484 u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z498,(R (R Z4252 u63 63) u127 127),(R Z7376 u64 64),Z498⟩,⟨(R Z1329 u28 28),Z5206,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u60 Z2245 60),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6678,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4536,Z7606,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),Z5318,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6066,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3463,(R Z6823 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3738,(R Z7016 u108 108),(R u1 Z102 1)⟩,⟨Z985,(R Z4983 u103 103),Z7808,Z985⟩,⟨(R u100 Z1854 100),Z5499,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2676 u124 124),Z6362,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4114,(R Z7172 u64 64),(R (R Z351 u72 72) u103 103)⟩,⟨Z1161,(R (R Z5114 u63 63) u127 127),Z1161,Z1161⟩,⟨(R u100 Z2073 100),(R Z5681 u103 103),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2865 u64 64),Z6560,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z519,(R (R Z4310 u63 63) u127 127),(R Z7494 u108 108),Z519⟩,⟨Z1360,Z5229,Z1360,Z1360⟩,⟨(R u45 Z2306 45),(R (R Z5868 u63 63) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6718,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z750,(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7646 u88 88),Z750⟩,⟨(R u29 Z1509 29),Z5350,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z6106,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3533,(R Z6866 u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3816,Z7045,(R Z165 u36 36)⟩,⟨(R u92 Z1017 92),(R Z5021 u103 103),(R (R Z7831 u64 64) u108 108),(R u92 Z1017 92)⟩,⟨Z1924,Z5555,Z1924,Z1924⟩,⟨Z2757,Z6410,Z2757,Z2757⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4154,(R (R Z7237 u64 64) u88 88),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1200,Z5144,Z1200,Z1200⟩,⟨Z2157,(R (R Z5737 u63 63) u127 127),Z2157,Z2157⟩,⟨Z2893,(R Z6604 u108 108),Z2893,Z2893⟩⟩,⟨⟨Z554,(R (R Z4368 u63 63) u127 127),Z7531,Z554⟩,⟨Z1406,Z5261,Z1406,Z1406⟩,⟨(R u109 Z2326 109),(R Z5982 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3304,(R Z6741 u108 108),Z3304,Z3304⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4730 u63 63) u127 127),(R Z7665 u88 88),(R u16 Z787 16)⟩,⟨(R u29 Z1564 29),(R (R Z5389 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),Z6150,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3579,Z6897,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z6914,(R u65 Z20 65)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4907,(R (R Z7670 u88 88) u108 108),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1582 93),Z5398,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),Z6164,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3826,(R Z7067 u64 64),(R u100 Z182 100)⟩,⟨Z1025,(R Z5030 u103 103),(R Z7839 u64 64),Z1025⟩,⟨Z1940,(R Z5564 u103 103),Z1940,Z1940⟩,⟨Z2770,Z6420,Z2770,Z2770⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4170,Z7281,(R u16 (R u8 Z373 8) 16)⟩,⟨(R u8 Z1207 8),Z5160,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2180,Z5745,Z2180,Z2180⟩,⟨(R u113 Z2933 113),Z6613,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z559,(R Z4392 u103 103),Z7540,Z559⟩,⟨(R u92 Z1444 92),Z5279,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2332 45),Z5996,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z6746,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,Z6963,(R u1 Z37 1)⟩,⟨Z905,Z4935,(R (R Z7686 u64 64) u88 88),Z905⟩,⟨Z1712,Z5427,Z1712,Z1712⟩,⟨(R u49 Z2577 49),Z6214,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3874,(R (R Z7111 u88 88) u108 108),(R u8 Z262 8)⟩,⟨Z1096,Z5059,Z1096,Z1096⟩,⟨Z1971,(R Z5600 u103 103),Z1971,Z1971⟩,⟨Z2786,(R Z6462 u88 88),Z2786,Z2786⟩⟩,⟨⟨Z479,Z4212,(R (R Z7336 u88 88) u108 108),Z479⟩,⟨(R u29 Z1255 29),Z5185,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2231,(R (R Z5810 u63 63) u127 127),Z2231,Z2231⟩,⟨(R Z2993 u124 124),(R Z6648 u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z583 16),Z4464,(R Z7569 u88 88),(R u16 Z583 16)⟩,⟨(R u29 Z1474 29),Z5299,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2364 109),(R Z6028 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3352,Z6803,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,Z6996,(R u65 Z69 65)⟩,⟨Z959,Z4962,Z7789,Z959⟩,⟨(R Z1788 u36 36),Z5475,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2617 113),Z6270,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z4070,(R Z7154 u108 108),Z300⟩,⟨Z1140,Z5083,Z1140,Z1140⟩,⟨Z2038,(R (R Z5642 u63 63) u127 127),Z2038,Z2038⟩,⟨Z2843,(R (R Z6492 u64 64) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z503,Z4264,(R (R Z7382 u64 64) u108 108),Z503⟩,⟨(R u92 Z1336 92),Z5216,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u60 Z2254 60),Z5845,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3054 60),Z6692,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z714,(R (R Z4552 u63 63) u127 127),(R Z7616 u108 108),Z714⟩,⟨(R u93 Z1496 93),(R (R Z5326 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2469,(R Z6076 u108 108),Z2469,Z2469⟩,⟨Z3495,(R (R Z6828 u64 64) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,Z7022,(R u65 Z117 65)⟩,⟨Z992,Z4997,Z7815,Z992⟩,⟨(R (R u100 Z1865 100) u108 108),Z5516,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u113 Z2719 113),Z6378,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4124,Z7207,(R u8 Z357 8)⟩,⟨Z1172,Z5122,Z1172,Z1172⟩,⟨(R u109 Z2115 109),(R (R Z5704 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2871,(R Z6576 u108 108),Z2871,Z2871⟩⟩,⟨⟨Z539,Z4328,(R Z7504 u88 88),Z539⟩,⟨(R u92 Z1389 92),Z5240,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2315 109),Z5956,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3182 u64 64),Z6725,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4680,(R Z7652 u88 88),(R Z773 u80 80)⟩,⟨(R u93 Z1530 93),(R Z5365 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2513 113),(R Z6122 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3543,(R Z6877 u64 64),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,Z6924,(R u65 Z24 65)⟩,⟨(R u16 Z796 16),Z4915,(R Z7674 u88 88),(R u16 Z796 16)⟩,⟨Z1606,Z5403,Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z6178,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z3831,Z7087,Z194⟩,⟨(R u92 Z1035 92),Z5036,(R Z7845 u64 64),(R u92 Z1035 92)⟩,⟨Z1951,(R (R Z5571 u63 63) u127 127),Z1951,Z1951⟩,⟨Z2774,Z6428,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z440 65),Z4182,(R Z7291 u64 64),(R u65 Z440 65)⟩,⟨(R u8 Z1211 8),(R Z5167 u103 103),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2185 u108 108),(R Z5789 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2946,Z6620,Z2946,Z2946⟩⟩,⟨⟨Z563,Z4414,Z7544,Z563⟩,⟨(R u92 Z1451 92),(R (R Z5284 u63 63) u127 127),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u45 Z2336 45),(R Z6004 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3316 u124 124),Z6761,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R Z6972 u88 88),(R u1 Z41 1)⟩,⟨Z921,Z4945,Z7756,Z921⟩,⟨(R Z1736 u36 36),Z5436,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2588 49),Z6228,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z282,Z3878,(R Z7116 u88 88),Z282⟩,⟨Z1111,(R Z5065 u103 103),Z1111,Z1111⟩,⟨Z1975,(R (R Z5607 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2797,(R Z6470 u88 88),Z2797,Z2797⟩⟩,⟨⟨Z488,Z4232,(R Z7361 u64 64),Z488⟩,⟨(R u93 Z1292 93),(R (R Z5192 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2236 u108 108),(R Z5819 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2998 u124 124),Z6660,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u92 Z605 92),Z4490,(R Z7573 u88 88),(R u92 Z605 92)⟩,⟨(R u29 Z1483 29),(R (R Z5306 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2384 45),Z6046,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3359,(R Z6811 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R Z7009 u108 108),Z88⟩,⟨Z969,Z4968,(R Z7800 u108 108),Z969⟩,⟨(R u100 Z1801 100),(R Z5483 u103 103),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u60 Z2646 60),Z6282,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z320,Z4094,Z7165,Z320⟩,⟨(R Z1145 u88 88),Z5096,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u8 Z2045 8),(R (R Z5649 u63 63) u127 127),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2850,Z6540,Z2850,Z2850⟩⟩,⟨⟨Z507,Z4288,(R Z7391 u64 64),Z507⟩,⟨(R u92 Z1344 92),(R (R Z5221 u63 63) u127 127),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2264 u36 36),(R (R Z5852 u63 63) u127 127),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),Z6703,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4604,Z7625,(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),Z5335,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6084,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3505,Z6857,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7029,(R u65 Z127 65)⟩,⟨Z999,(R Z5004 u103 103),(R Z7820 u108 108),Z999⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z5531 u63 63) u127 127),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2734,Z6390,Z2734,Z2734⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4132,(R Z7229 u88 88),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1192,Z5132,Z1192,Z1192⟩,⟨(R u109 Z2128 109),(R (R Z5724 u63 63) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2878,Z6584,Z2878,Z2878⟩⟩,⟨⟨Z544,(R Z4340 u103 103),(R Z7508 u88 88),Z544⟩,⟨(R u92 Z1393 92),(R (R Z5246 u63 63) u127 127),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2319 109),Z5964,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3197,Z6729,Z3197,Z3197⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4704,(R Z7658 u88 88),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1534 93),Z5371,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2517 113),Z6136,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3566,(R Z6883 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R Z6947 u88 88),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4921,(R Z7678 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1645 92),Z5410,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2554 113),(R Z6188 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R Z7095 u88 88),(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),Z5043,(R Z7852 u64 64),(R u93 Z1070 93)⟩,⟨Z1960,Z5579,Z1960,Z1960⟩,⟨Z2778,Z6436,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z452 65),Z4190,(R Z7313 u108 108),(R u65 Z452 65)⟩,⟨(R u8 Z1215 8),Z5173,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2189,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2189,Z2189⟩,⟨(R u60 Z2962 60),(R Z6628 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z567,Z4426,(R Z7550 u108 108),Z567⟩,⟨(R (R u92 Z1462 92) u124 124),(R Z5290 u103 103),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u109 Z2356 109),Z6012,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3323,Z6775,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,(R Z6976 u88 88),(R u1 Z45 1)⟩,⟨Z928,(R (R Z4951 u63 63) u127 127),(R Z7769 u108 108),Z928⟩,⟨(R u100 Z1752 100),(R (R Z5442 u63 63) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2603 113),(R Z6246 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z292,Z4050,Z7143,Z292⟩,⟨Z1118,Z5071,Z1118,Z1118⟩,⟨Z1987,Z5623,Z1987,Z1987⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6478 u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z495,Z4246,(R Z7369 u64 64),Z495⟩,⟨Z1315,(R Z5200 u103 103),Z1315,Z1315⟩,⟨(R Z2240 u108 108),(R (R (R Z5827 u63 63) u103 103) u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 Z3009 60),(R Z6672 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4518,(R (R Z7577 u64 64) u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),Z5313,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),(R Z6056 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3427,(R Z6820 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,Z7013,(R u1 Z92 1)⟩,⟨Z980,(R (R Z4978 u63 63) u127 127),Z7804,Z980⟩,⟨(R u100 Z1848 100),Z5494,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2666 100),Z6352,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4104,(R Z7169 u64 64),(R (R Z348 u72 72) u103 103)⟩,⟨Z1154,Z5104,Z1154,Z1154⟩,⟨(R u100 Z2067 100),(R (R Z5662 u63 63) u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2859,Z6550,Z2859,Z2859⟩⟩,⟨⟨Z511,Z4300,(R Z7397 u64 64),Z511⟩,⟨(R u92 Z1349 92),Z5226,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2302 45),(R (R Z5859 u63 63) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6713,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z722,(R (R Z4620 u63 63) u127 127),(R Z7631 u64 64),Z722⟩,⟨(R u29 Z1506 29),(R Z5344 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),Z6096,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3528,(R Z6862 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z139,Z3799,(R Z7035 u64 64),Z139⟩,⟨Z1008,Z5008,(R Z7825 u108 108),Z1008⟩,⟨(R u109 Z1906 109),Z5538,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2749,(R Z6400 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u8 Z365 8),Z4144,(R Z7233 u88 88),(R u8 Z365 8)⟩,⟨(R Z1197 u88 88),Z5141,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2151,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2151,Z2151⟩,⟨(R Z2890 u88 88),Z6596,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z548,Z4362,Z7523,Z548⟩,⟨Z1401,(R (R Z5257 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u109 Z2323 109),Z5976,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3207,Z6738,Z3207,Z3207⟩⟩,⟨⟨(R u16 Z784 16),Z4716,(R Z7662 u88 88),(R u16 Z784 16)⟩,⟨(R u29 Z1554 29),Z5385,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,(R Z6144 u108 108),Z2522,Z2522⟩,⟨Z3572,Z6892,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3641,Z6954,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4929 u103 103),(R Z7682 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5417 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z6204,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,Z3864,Z7103,Z244⟩,⟨(R u93 Z1083 93),(R (R Z5050 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,Z5593,Z1967,Z1967⟩,⟨Z2782,(R Z6454 u88 88),Z2782,Z2782⟩⟩,⟨⟨Z472,Z4198,(R Z7331 u64 64),Z472⟩,⟨(R u8 Z1220 8),Z5178,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2209,Z5800,Z2209,Z2209⟩,⟨Z2982,(R Z6636 u108 108),Z2982,Z2982⟩⟩,⟨⟨Z574,Z4450,Z7559,Z574⟩,⟨(R u29 Z1468 29),Z5294,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2360 109),Z6020,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3335,(R Z6794 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,(R Z6980 u88 88),(R u65 Z65 65)⟩,⟨Z933,Z4955,(R Z7778 u108 108),Z933⟩,⟨Z1763,Z5459,Z1763,Z1763⟩,⟨(R u113 Z2613 113),Z6256,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4058,Z7148,(R Z296 u72 72)⟩,⟨Z1128,Z5075,Z1128,Z1128⟩,⟨Z2030,Z5633,Z2030,Z2030⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6486 u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z499,Z4254,(R Z7377 u108 108),Z499⟩,⟨(R Z1330 u28 28),(R (R Z5207 u63 63) u127 127),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2246,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2246,Z2246⟩,⟨(R (R Z3048 u124 124) u127 127),Z6680,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4538,Z7608,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),Z5321,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,Z6068,Z2435,Z2435⟩,⟨Z3470,(R Z6824 u88 88),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,(R Z7017 u108 108),(R u1 Z103 1)⟩,⟨Z986,Z4984,Z7809,Z986⟩,⟨(R u100 Z1856 100),Z5501,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2682 49),Z6366,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4116,(R Z7176 u88 88),(R Z352 u103 103)⟩,⟨Z1167,Z5115,Z1167,Z1167⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R (R Z5686 u63 63) u103 103) u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2866 u64 64),Z6564,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z522,Z4314,Z7498,Z522⟩,⟨Z1380,Z5230,Z1380,Z1380⟩,⟨(R u45 Z2310 45),(R (R Z5871 u63 63) u127 127),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3158,(R Z6719 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z767,Z4652,(R Z7647 u88 88),Z767⟩,⟨(R u29 Z1510 29),(R (R Z5351 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2509 113),Z6114,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3534,(R Z6867 u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z175,Z3817,(R Z7056 u88 88),Z175⟩,⟨Z1018,Z5022,(R (R Z7832 u64 64) u108 108),Z1018⟩,⟨Z1930,(R Z5559 u103 103),Z1930,Z1930⟩,⟨Z2759,Z6412,Z2759,Z2759⟩⟩,⟨⟨(R u8 Z369 8),Z4156,Z7254,(R u8 Z369 8)⟩,⟨Z1202,Z5146,Z1202,Z1202⟩,⟨Z2159,Z5738,Z2159,Z2159⟩,⟨(R u49 Z2895 49),Z6606,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z555,Z4370,(R Z7532 u108 108),Z555⟩,⟨Z1412,Z5263,Z1412,Z1412⟩,⟨(R u109 Z2328 109),(R Z5984 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3305,Z6742,Z3305,Z3305⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (R Z4732 u63 63) u127 127),(R (R Z7666 u64 64) u88 88),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1565 29),(R Z5392 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2526 49),Z6152,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3589,Z6899,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38176 ok38176)
