import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s20550 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 116560312827956) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 129752305074196) (lf 11745452171) (lf 11745452171)) (lf 1712209) (lf 2072827)) (node (node (lf 112710479093899) (lf 16845438984) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282388627) (lf 8707691961886615994416) (lf 12282388627) (lf 12282388627)) (lf 680011) (lf 3375437)) (node (node (lf 12013723795) (lf 1130534360702631992) (lf 12013723795) (lf 12013723795)) (lf 2056381) (lf 1925351) (lf 7822122127965194256400)) (node (node (lf 101165338640520) (lf 8560081958509419560968) (lf 101165338640520) (lf 101165338640520)) (lf 57729259986953) (lf 1135037413527748780) (lf 100066027552796))) (node (node (node (lf 13221601413) (lf 138550679928886) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 8560036937906308562980) (lf 130304007577765) (lf 130304007577765)) (lf 123159329734800) (lf 70927023792239)) (node (node (lf 7527046286980976582788) (lf 1130504671069667342) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 99517816152213) (lf 9445831940813982957616) (lf 99517816152213) (lf 99517816152213)) (lf 8389402717) (lf 3391835)) (node (node (lf 99516339658901) (lf 16846225512) (lf 99516339658901) (lf 99516339658901)) (lf 16980091061) (lf 16443547845) (lf 9297969740255699828752)) (node (node (lf 14899724430) (lf 9445669789237164769288) (lf 14899724430) (lf 14899724430)) (lf 1044949476249747652) (lf 16577880243) (lf 7896125283639350624284))) (node (node (node (lf 1122313) (lf 1736788) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 8707755005684329529380) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 117112149942421) (lf 141304291885280)) (node (node (lf 26939175854089) (lf 1130534358420930582) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857885867424645268) (lf 8707800059272789360708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14832738461) (lf 3178861)) (node (node (lf 47832447000599) (lf 7674476113383164837896) (lf 47832447000599) (lf 47832447000599)) (lf 46734412161093) (lf 16040911047) (lf 9298077826646756917264)) (node (node (lf 3691372583) (lf 6494001588452941152268) (lf 3691372583) (lf 3691372583)) (lf 59928820162573) (lf 2023543) (lf 112161729380396))) (node (node (node (lf 900803498022609030) (lf 117661435084876) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1450033) (lf 8707745999584586399782) (lf 1450033) (lf 1450033)) (lf 12618104422856248573974) (lf 3424565)) (node (node (lf 97316511015053) (lf 1130538757541249062) (lf 97316511015053) (lf 97316511015053)) (node (lf 1515577) (lf 129756331606096) (lf 1515577) (lf 1515577)) (lf 8657838173) (lf 3441021)) (node (node (lf 1253401) (lf 6789140484234552836104) (lf 1253401) (lf 1253401)) (lf 5839069255) (lf 9224444023324234301610) (lf 123155503644696)) (node (node (lf 7046897703) (lf 96766553096206) (lf 7046897703) (lf 7046897703)) (lf 8117504253868195217548) (lf 16577896681) (lf 7896026214343152943150)))) (node (node (node (node (lf 1204359) (lf 139650057355316) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 8781695095570539806740) (lf 26941055082509) (lf 26941055082509)) (lf 6510223433) (lf 2072701)) (node (node (lf 112709673787525) (lf 1130537656016338952) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482805) (lf 108863462883376) (lf 1482805) (lf 1482805)) (lf 1810635) (lf 3457359)) (node (node (lf 1220629) (lf 16845930564) (lf 1220629) (lf 1220629)) (lf 1466539) (lf 7315726437) (lf 94567664025616)) (node (node (lf 1946329101) (lf 101164197019656) (lf 1946329101) (lf 1946329101)) (lf 57729796874249) (lf 140203773485231) (lf 9297978754052024352796))) (node (node (node (lf 7231862348606289805445) (lf 112162400469046) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 96768029491236) (lf 130303739076749) (lf 130303739076749)) (lf 14430150867) (lf 115457101795695841518534718)) (node (node (lf 96216999387275) (lf 1130531059349127182) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447573) (lf 114361557975096) (lf 103916265447573) (lf 103916265447573)) (lf 6241820701) (lf 3318163)) (node (node (lf 117110136316053) (lf 16846323828) (lf 117110136316053) (lf 117110136316053)) (lf 1135011022027194524) (lf 1892455) (lf 100065222246416)) (node (node (lf 6509797393) (lf 134149546344456) (lf 6509797393) (lf 6509797393)) (lf 1044949476249747592) (lf 13724904574675183108148) (lf 9371909845535072895004))) (node (node (node (lf 4899151881) (lf 139652339056726) (lf 4899151881) (lf 4899151881)) (node (lf 131403519221927) (lf 129753378816036) (lf 131403519221927) (lf 131403519221927)) (lf 134704470204565) (lf 3482023)) (node (node (lf 44533509398543) (lf 16845668388) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730989123407855654) (lf 134153572876356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 794719) (lf 3285391)) (node (node (lf 10268893319) (lf 7674485120582419595272) (lf 10268893319) (lf 10268893319)) (lf 117111747322053) (lf 15503777959) (lf 117657408552976)) (node (node (lf 126456052433063) (lf 96766418878476) (lf 126456052433063) (lf 126456052433063)) (lf 100344827939107644646129676) (lf 17114783987) (lf 1409068))) (node (node (node (lf 13624254603) (lf 9372081013107238862932) (lf 13624254603) (lf 13624254603)) (node (lf 3288702993) (lf 8560226090190170095654) (lf 3288702993) (lf 3288702993)) (lf 135804116066455) (lf 3506487)) (node (node (lf 114910844559503) (lf 1130512369932877872) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825639449) (lf 9445795929609149972560) (lf 3825639449) (lf 3825639449)) (lf 141302345474257) (lf 3383707)) (node (node (lf 3825410071) (lf 8781388844198808289288) (lf 3825410071) (lf 3825410071)) (lf 127008023044231) (lf 139104127639757) (lf 7822338305145354944536)) (node (node (lf 7046832165) (lf 6789077440436839301140) (lf 7046832165) (lf 7046832165)) (lf 8707854109071898083468) (lf 16577798329) (lf 117659421818926)))) (node (node (node (node (lf 4630618117) (lf 123157382692916) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 8781587010278994346006) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 44535388905489) (lf 114852565098911132447113276)) (node (node (lf 95118293049477) (lf 1130500272888872972) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864341) (lf 8560226095687728234544) (lf 64325255864341) (lf 64325255864341)) (lf 2056415) (lf 3424597)) (node (node (lf 46732801187861) (lf 16845946950) (lf 46732801187861) (lf 46732801187861)) (lf 1548349) (lf 7852564549) (lf 95667175669776)) (node (node (lf 120956816359564) (lf 107761266884616) (lf 120956816359564) (lf 120956816359564)) (lf 110514274869385) (lf 139654017663150) (lf 116558702215196))) (node (node (node (lf 11208302727) (lf 139651399532616) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488486540) (lf 101166076067876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14430134419) (lf 9445881521099197104318)) (node (node (lf 11745222791) (lf 1130493676355878932) (lf 11745222791) (lf 11745222791)) (node (lf 103915996881045) (lf 129754720993336) (lf 103915996881045) (lf 103915996881045)) (lf 15101305045) (lf 3490145)) (node (node (lf 117110136283269) (lf 1130533264412213352) (lf 117110136283269) (lf 117110136283269)) (lf 8523341871) (lf 7986864231) (lf 116557896908816)) (node (node (lf 125906229502117) (lf 9445777875628221857800) (lf 125906229502117) (lf 125906229502117)) (lf 15772262603) (lf 16980549861) (lf 98967589650476))) (node (node (node (lf 84122371432581) (lf 2080894) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384971407) (lf 6789194543922755797030) (lf 131403384971407) (lf 131403384971407)) (lf 1098995421161226388) (lf 3391773)) (node (node (lf 3288473613) (lf 1130511269750145062) (lf 3288473613) (lf 3288473613)) (node (lf 135801968418967) (lf 8707800060372300988486) (lf 135801968418967) (lf 135801968418967)) (lf 1040479) (lf 3252619)) (node (node (lf 118207768879239) (lf 7674512142180183867400) (lf 118207768879239) (lf 118207768879239)) (lf 125908377247941) (lf 15638257865) (lf 85772107743256)) (node (node (lf 3288653861) (lf 101164465455116) (lf 3288653861) (lf 3288653861)) (lf 130305886871693) (lf 17114783959) (lf 116559775957036))) (node (node (node (lf 1155085) (lf 1130481580922486792) (lf 1155085) (lf 1155085)) (node (lf 97318457409680) (lf 130853024677926) (lf 97318457409680) (lf 97318457409680)) (lf 1108003719927611542) (lf 3547567)) (node (node (lf 114910844559497) (lf 1130534360165761072) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416622745) (lf 140753058660456) (lf 12416622745) (lf 12416622745)) (lf 1153045214564942032) (lf 3506559)) (node (node (lf 3825410057) (lf 7674593206973476683784) (lf 3825410057) (lf 3825410057)) (lf 1035945575462789254) (lf 139104127590573) (lf 7895981168451274506268)) (node (node (lf 3825606665) (lf 8781442893991406600212) (lf 3825606665) (lf 3825606665)) (lf 7449747471) (lf 17248886969) (lf 109962840309806)))) (node (node (node (node (lf 11074084997) (lf 112162400469046) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 6789149506826970382372) (lf 130304007577771) (lf 130304007577771)) (lf 123709085556881) (lf 9445872513900345131196)) (node (node (lf 6346382602072256233604) (lf 1130533258238197772) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93091568025198314593337364) (lf 130853695766576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1126021967398977738) (lf 3424599)) (node (node (lf 99516339626131) (lf 1130537660177088582) (lf 99516339626131) (lf 99516339626131)) (lf 8389107757) (lf 15638241445) (lf 98965710602256)) (node (node (lf 12819030159) (lf 114358336749576) (lf 12819030159) (lf 12819030159)) (lf 128107132035269) (lf 16577896691) (lf 138548935098396))) (node (node (node (lf 13355835527) (lf 1671244) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060967) (lf 7305793448880598712356) (lf 61026184060967) (lf 61026184060967)) (lf 12544308438262509879364) (lf 17249067261)) (node (node (lf 1140973581) (lf 16845537300) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759972) (lf 8781695115361749106744) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832804045) (lf 3195235)) (node (node (lf 7822230218758660702340) (lf 1130534364192292972) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1564847) (lf 16577798375) (lf 139647641436176)) (node (node (lf 125355869642884) (lf 7674512144379207122956) (lf 125355869642884) (lf 125355869642884)) (lf 42336231399437) (lf 16443547829) (lf 7822239236948668891180))) (node (node (node (lf 684626317392527492) (lf 139651399532616) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8781442908838841073806) (lf 101166210285606) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12618104422856248672326) (lf 3457325)) (node (node (lf 5435957257) (lf 1130531060959739942) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 134153707094086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 17114587351) (lf 3219847)) (node (node (lf 12282159239) (lf 82472499068936) (lf 12282159239) (lf 12282159239)) (lf 1026932878649892996) (lf 16040960235) (lf 98966247473176)) (node (node (lf 3825606695) (lf 129751768203276) (lf 3825606695) (lf 3825606695)) (lf 130306155323533) (lf 16577650871) (lf 139649520484396))) (node (node (node (lf 86321394720907) (lf 1130500272620437512) (lf 86321394720907) (lf 86321394720907)) (node (lf 3691421747) (lf 7231952435987167510576) (lf 3691421747) (lf 3691421747)) (lf 761939) (lf 3293509)) (node (node (lf 936845489248239752) (lf 1130512370469748792) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 94905178124558540946620442) (lf 140753863966836) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1594336947366314084) (lf 83572547584016)) (node (node (lf 101715094446217) (lf 9445480638052814864392) (lf 101715094446217) (lf 101715094446217)) (lf 57729259987013) (lf 1135037413930598572) (lf 7379481341585722294300)) (node (node (lf 3154485291) (lf 108861583835156) (lf 3154485291) (lf 3154485291)) (lf 12322848423588385046542) (lf 140753999036600) (lf 138550143057966))))) (node (node (node (node (node (lf 1138821) (lf 117659824472116) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 130851816718356) (lf 15772016811) (lf 15772016811)) (lf 5436448841) (lf 2089211)) (node (node (lf 112711552835723) (lf 1130531058946473992) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308953267) (lf 8781478938181588418608) (lf 16308953267) (lf 16308953267)) (lf 104576584825608356753915930) (lf 3457357)) (node (node (lf 14161207443) (lf 1130537659237564472) (lf 14161207443) (lf 14161207443)) (lf 1564851) (lf 1990887) (lf 85771570872336)) (node (node (lf 101165338624136) (lf 8707655911099364409352) (lf 101165338624136) (lf 101165338624136)) (lf 57729796874309) (lf 1957999) (lf 7379517370382741323804))) (node (node (node (lf 11074183301) (lf 139650191573046) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511117) (lf 9445480653445977653284) (lf 103915728511117) (lf 103915728511117)) (lf 123159329702032) (lf 115457138711704186634747998)) (node (node (lf 1171471) (lf 1130511268139532302) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 107764488110136) (lf 134702322573477) (lf 134702322573477)) (lf 6510321693) (lf 3473755)) (node (node (lf 117108525703317) (lf 16846258284) (lf 117108525703317) (lf 117108525703317)) (lf 12684992669) (lf 16443547813) (lf 100065222246416)) (node (node (lf 122058542596238) (lf 127552476479496) (lf 122058542596238) (lf 122058542596238)) (lf 936859236700815496) (lf 9224480056519836713138) (lf 112160655638556))) (node (node (node (lf 1677860873) (lf 139652204838996) (lf 1677860873) (lf 1677860873)) (node (lf 91277957943850287122137102) (lf 8781541981979301953572) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 134704470319253) (lf 3187075)) (node (node (lf 44531361898505) (lf 1130494776941264932) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 127556503011396) (lf 1499191) (lf 1499191)) (lf 16980353181) (lf 3244397)) (node (node (lf 10268893331) (lf 8781280757807751200776) (lf 10268893331) (lf 10268893331)) (lf 11953940565911115726917) (lf 16040911015) (lf 116557896908816)) (node (node (lf 100617059360903) (lf 6789194529629104635916) (lf 100617059360903) (lf 100617059360903)) (lf 59928551661581) (lf 69826975260759) (lf 116559775957036))) (node (node (node (lf 900803498022609028) (lf 9371909871923351961676) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3288719405) (lf 108862791794726) (lf 3288719405) (lf 3288719405)) (lf 135804116164807) (lf 3522869)) (node (node (lf 114908697059469) (lf 1153059504457252902) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655861) (lf 130855843250256) (lf 3825655861) (lf 3825655861)) (lf 8657838161) (lf 3473789)) (node (node (lf 1677910037) (lf 90169080578056) (lf 1677910037) (lf 1677910037)) (lf 12027736550504451858438) (lf 1941613) (lf 1245208)) (node (node (lf 7046750217) (lf 107761669537806) (lf 7046750217) (lf 7046750217)) (lf 8707800064226900869260) (lf 16577896633) (lf 100067235512366)))) (node (node (node (node (lf 1204363) (lf 7822338320538517733428) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 96767089967126) (lf 59926672416805) (lf 59926672416805)) (lf 5436416017) (lf 70926889558125)) (node (node (lf 95118293082253) (lf 1130481581190922252) (lf 95118293082253) (lf 95118293082253)) (node (lf 29140480991253) (lf 8707755012281399296048) (lf 29140480991253) (lf 29140480991253)) (lf 2056413) (lf 3539279)) (node (node (lf 29139004497941) (lf 1130531062973005892) (lf 29139004497941) (lf 29139004497941)) (lf 2056371) (lf 7852597349) (lf 7822194185559232315408)) (node (node (lf 85837127663780156267462668) (lf 8560117987306438590472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12101532530700077023240) (lf 140203773452463) (lf 9371765730346996776988))) (node (node (node (lf 4764917767) (lf 117659958689846) (lf 4764917767) (lf 4764917767)) (node (lf 6936768500368374268044) (lf 8560081973902582349860) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16309199059) (lf 141304358953199)) (node (node (lf 9731956871) (lf 1130533258372415502) (lf 9731956871) (lf 9731956871)) (node (lf 101716973625493) (lf 8560226100085774745656) (lf 101716973625493) (lf 101716973625493)) (lf 8389369933) (lf 3375457)) (node (node (lf 99516339626117) (lf 16846340214) (lf 99516339626117) (lf 99516339626117)) (lf 1564735) (lf 7449944167) (lf 9297978747454954586128)) (node (node (lf 6509764625) (lf 135249057988616) (lf 6509764625) (lf 6509764625)) (lf 1044949476249731208) (lf 16980549875) (lf 138548935098396))) (node (node (node (lf 84122371432583) (lf 1835104) (lf 84122371432583) (lf 84122371432583)) (node (lf 105015240155279) (lf 134151425392676) (lf 105015240155279) (lf 105015240155279)) (lf 1098999269653364932) (lf 3514795)) (node (node (lf 1140957193) (lf 1130537657895387172) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 140750642741316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8523620447) (lf 3482023)) (node (node (lf 12282175639) (lf 78074452492296) (lf 12282175639) (lf 12282175639)) (lf 112713432342661) (lf 9076870068535266164902) (lf 123154966773776)) (node (node (lf 126455515504774) (lf 8560081960708442816524) (lf 126455515504774) (lf 126455515504774)) (lf 114912724082885) (lf 16577880279) (lf 138550008840236))) (node (node (node (lf 11476787339) (lf 138552827412566) (lf 11476787339) (lf 11476787339)) (node (lf 97318524526737) (lf 9445669805729839185958) (lf 97318524526737) (lf 97318524526737)) (lf 1108007568553951430) (lf 3359035)) (node (node (lf 97316510998665) (lf 16845766704) (lf 97316510998665) (lf 97316510998665)) (node (lf 101717107974297) (lf 9445804936808404729936) (lf 101717107974297) (lf 101717107974297)) (lf 1153045214564942032) (lf 3408255)) (node (node (lf 1677893641) (lf 9445471630853560107016) (lf 1677893641) (lf 1677893641)) (lf 126458200129735) (lf 139104127639725) (lf 112160387203096)) (node (node (lf 3825508361) (lf 6494001592850987663380) (lf 3825508361) (lf 3825508361)) (lf 5436432455) (lf 17248985321) (lf 1425454)))) (node (node (node (node (lf 4630683653) (lf 138550545711156) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238057828838834188) (lf 130851950936086) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 53331750395921) (lf 141304224719085)) (node (node (lf 112710479093893) (lf 1130512367516958732) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987297813) (lf 8781587024572645507120) (lf 64324987297813) (lf 64324987297813)) (lf 1728715) (lf 3473749)) (node (node (lf 86321931657363) (lf 1130531063107223622) (lf 86321931657363) (lf 86321931657363)) (lf 4094074925) (lf 15906709733) (lf 7527055287578597376016)) (node (node (lf 120958896808084) (lf 8707745983091911983112) (lf 120958896808084) (lf 120958896808084)) (lf 128107132035271) (lf 139654017630382) (lf 117658213859356))) (node (node (node (lf 13355786375) (lf 116561923440716) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 8560118002699601379364) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1089988771796639890) (lf 9408965512754617893054)) (node (node (lf 783705509597364358) (lf 1130494775867523092) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702859460757) (lf 130854232637496) (lf 134702859460757) (lf 134702859460757)) (lf 15101305037) (lf 3514795)) (node (node (lf 6641530511650192507012) (lf 1130534363923857512) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819292335) (lf 7449927719) (lf 123154966773776)) (node (node (lf 125905692565637) (lf 6493893502061884063756) (lf 125905692565637) (lf 125905692565637)) (lf 13758980235) (lf 16980549845) (lf 7822230229749414133804))) (node (node (node (lf 110510650499205) (lf 139654889193596) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384938639) (lf 7674638259462424887334) (lf 131403384938639) (lf 131403384938639)) (lf 1098999269653250196) (lf 3440925)) (node (node (lf 5435957261) (lf 1130512369261789222) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 127556637229126) (lf 135801968320663) (lf 135801968320663)) (lf 15101321431) (lf 3309943)) (node (node (lf 118209782161559) (lf 81372987424776) (lf 118209782161559) (lf 118209782161559)) (lf 117111747289221) (lf 15638241481) (lf 7526974227183351070744)) (node (node (lf 3825524773) (lf 8707691942095406694412) (lf 3825524773) (lf 3825524773)) (lf 121510062301381) (lf 17114783927) (lf 9371900847131911159852))) (node (node (node (lf 42333143965709) (lf 1130484879457419272) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879694480) (lf 134151559610406) (lf 11879694480) (lf 11879694480)) (lf 1108007568553853078) (lf 3178821)) (node (node (lf 792713258540826760) (lf 1130538758212337712) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 101717040857240) (lf 134156257230956) (lf 101717040857240) (lf 101717040857240)) (lf 140752589668560) (lf 3539327)) (node (node (lf 84122774184073) (lf 91268592222216) (lf 84122774184073) (lf 84122774184073)) (lf 126458200121478) (lf 130307497500845) (lf 94568469331996)) (node (node (lf 7046897713) (lf 7674674278363839266836) (lf 7046897713) (lf 7046897713)) (lf 7449698375) (lf 140753999134952) (lf 117659421818926)))) (node (node (node (node (lf 13221568645) (lf 116560447045686) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 7231871364596804927524) (lf 130303739125925) (lf 130303739125925)) (lf 123709085524113) (lf 9445872513900345000124)) (node (node (lf 7526974222789667537028) (lf 1130485979371716622) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93091568025198314593222676) (lf 135251742343216) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1810525) (lf 3473751)) (node (node (lf 117108525670547) (lf 1130538759688732742) (lf 117108525670547) (lf 117108525670547)) (lf 8389107741) (lf 16443613413) (lf 7527082309176361648144)) (node (node (lf 12751913102) (lf 8560226073697495678984) (lf 12751913102) (lf 12751913102)) (lf 114912455598217) (lf 16443662547) (lf 139648446742556))) (node (node (node (lf 11208417415) (lf 138552156323916) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060943) (lf 107763145932836) (lf 61026184060943) (lf 61026184060943)) (lf 12544308438262509879316) (lf 141304359002337)) (node (node (lf 26939175854093) (lf 1130531059751780372) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424759956) (lf 108864805060676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16980353237) (lf 3178857)) (node (node (lf 7822230220957683957892) (lf 1130537662727225452) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 17114325167) (lf 15638257863) (lf 109960827043856)) (node (node (lf 125356406513796) (lf 6789140486433576091660) (lf 125356406513796) (lf 125356406513796)) (lf 59928551710733) (lf 16443416757) (lf 7896026213243641315372))) (node (node (node (lf 7379382255801213173892) (lf 116561923440716) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8781505959783715651726) (lf 8560118003799113007142) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12617996332616565440534) (lf 3506477)) (node (node (lf 44533509398537) (lf 1130533259983028262) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076626847213796245654) (lf 140750776959046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1827031) (lf 3375485)) (node (node (lf 14429642887) (lf 8781325793804024987656) (lf 14429642887) (lf 14429642887)) (lf 1026937276696404100) (lf 15906726091) (lf 100065759117336)) (node (node (lf 3288653833) (lf 140746884644876) (lf 3288653833) (lf 3288653833)) (lf 130306960629957) (lf 140204310421687) (lf 98967723868206))) (node (node (node (lf 95117487743115) (lf 1130504670667014152) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282405043) (lf 7674674293757002055728) (lf 12282405043) (lf 12282405043)) (lf 761931) (lf 3162439)) (node (node (lf 10134659219) (lf 16845832248) (lf 10134659219) (lf 10134659219)) (lf 1564861) (lf 1892581) (lf 7822104113566684741648)) (node (node (lf 828746454143238280) (lf 6789194527430081380360) (lf 828746454143238280) (lf 828746454143238280)) (lf 40136939708425) (lf 1067481769849749676) (lf 7895990175650529263644)) (node (node (lf 11745468587) (lf 8781541973183208931348) (lf 11745468587) (lf 11745468587)) (lf 12322920481182422974478) (lf 140753864818872) (lf 139649654702126))))) (node (node (node (node (node (lf 1204357) (lf 1474612) (lf 1204357) (lf 1204357)) (node (lf 1053937981860438154) (lf 134150351650836) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 6510223437) (lf 2056435)) (node (node (lf 86321394720901) (lf 1130533257969762312) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308920467) (lf 7305793455477668479024) (lf 16308920467) (lf 16308920467)) (lf 1827037) (lf 3490125)) (node (node (lf 14161436819) (lf 1130512371275055172) (lf 14161436819) (lf 14161436819)) (lf 1564843) (lf 1990891) (lf 6641602564839673528336)) (node (node (lf 237595) (lf 8781442887394336833544) (lf 237595) (lf 237595)) (lf 44535120437257) (lf 8523735087) (lf 7527091322972686172188))) (node (node (node (lf 13221666949) (lf 109963377180726) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 6789194542823244169252) (lf 130304007577741) (lf 130304007577741)) (lf 1728595) (lf 115457138711704186634616894)) (node (node (lf 3154255887) (lf 1130512367651176462) (lf 3154255887) (lf 3154255887)) (node (lf 134702322573461) (lf 108863999754296) (lf 134702322573461) (lf 134702322573461)) (lf 6241820749) (lf 3490139)) (node (node (lf 99516071190661) (lf 15972810779) (lf 99516071190661) (lf 99516071190661)) (lf 16980091053) (lf 15369543845) (lf 7527091316375616405520)) (node (node (lf 1946361873) (lf 129751499767816) (lf 1946361873) (lf 1946361873)) (lf 8560226109437932765320) (lf 2007157) (lf 116558702215196))) (node (node (node (lf 40133852274697) (lf 1753174) (lf 40133852274697) (lf 40133852274697)) (node (lf 91277957943849737030778894) (lf 114360215797796) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 134705007206597) (lf 3318163)) (node (node (lf 3288473615) (lf 1130500274499485732) (lf 3288473615) (lf 3288473615)) (node (lf 65424767508519) (lf 129755526299716) (lf 65424767508519) (lf 65424767508519)) (lf 1826911) (lf 3260781)) (node (node (lf 100615582834835) (lf 9002641686692668473352) (lf 100615582834835) (lf 100615582834835)) (lf 11953940561512800755716) (lf 16577781959) (lf 9298113855443775946768)) (node (node (lf 127005875364007) (lf 7305703363693911605260) (lf 127005875364007) (lf 127005875364007)) (lf 100344237589254090412032012) (lf 69826975031351) (lf 117659287601196))) (node (node (node (lf 9597722763) (lf 138552693194836) (lf 9597722763) (lf 9597722763)) (node (lf 26941189365777) (lf 8781541983078813581350) (lf 26941189365777) (lf 26941189365777)) (lf 118211661586583) (lf 3424567)) (node (node (lf 97316511015049) (lf 1130504673351368752) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339772813337) (lf 134154378182736) (lf 31339772813337) (lf 31339772813337)) (lf 12987084341976450695248) (lf 3506557)) (node (node (lf 13745439023113) (lf 8560027915313891016712) (lf 13745439023113) (lf 13745439023113)) (lf 127008023060679) (lf 68726792233005) (lf 138548666662936)) (node (node (lf 3825606693) (lf 114358739402766) (lf 3825606693) (lf 3825606693)) (lf 8707854109071898132620) (lf 17249001705) (lf 112161863598126)))) (node (node (node (node (lf 80273610948740) (lf 112162266251316) (lf 80273610948740) (lf 80273610948740)) (node (lf 59926672416781) (lf 8781478923887937257494) (lf 59926672416781) (lf 59926672416781)) (lf 6510223377) (lf 114852675792889672658288700)) (node (node (lf 112710479126669) (lf 675616911731638284) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638464533) (lf 8781541988576371720240) (lf 31339638464533) (lf 31339638464533)) (lf 1827027) (lf 3375445)) (node (node (lf 46731190542357) (lf 1130533261996294212) (lf 46731190542357) (lf 46731190542357)) (lf 2056363) (lf 7047258181) (lf 94567664025616)) (node (node (lf 103914386137229) (lf 8707691939896383438856) (lf 103914386137229) (lf 103914386137229)) (lf 114912455614661) (lf 139654017663206) (lf 109961632350236))) (node (node (node (lf 9597689991) (lf 139650191573046) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488486564) (lf 8707655926492527198244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14295916691) (lf 9445881521099734106334)) (node (node (lf 11745239183) (lf 1130534357884059662) (lf 11745239183) (lf 11745239183)) (node (lf 134702591025317) (lf 8781587028970692018232) (lf 134702591025317) (lf 134702591025317)) (lf 6241755165) (lf 3408225)) (node (node (lf 117108525670533) (lf 17180917883) (lf 117108525670533) (lf 117108525670533)) (lf 4228309039) (lf 7047274567) (lf 109960827043856)) (node (node (lf 3557138469) (lf 140746616209416) (lf 3557138469) (lf 3557138469)) (lf 1663051) (lf 16443662549) (lf 139648446742556))) (node (node (node (lf 110510650499207) (lf 139653010145376) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403519221903) (lf 140748495257636) (lf 131403519221903) (lf 131403519221903)) (lf 990909030104334484) (lf 3547567)) (node (node (lf 26939175837705) (lf 1130500274633703462) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107859607) (lf 8707908145663846449220) (lf 101717107859607) (lf 101717107859607)) (lf 778327) (lf 3277173)) (node (node (lf 14429659287) (lf 8781289765007005958152) (lf 14429659287) (lf 14429659287)) (lf 125908377215173) (lf 1908841) (lf 138548129792016)) (node (node (lf 126456052375686) (lf 8781442889593360089100) (lf 126456052375686) (lf 126456052375686)) (lf 114912724082829) (lf 16577880247) (lf 139649520484396))) (node (node (node (lf 13624270987) (lf 139652339056726) (lf 13624270987) (lf 13624270987)) (node (lf 97318457409680) (lf 127554489745446) (lf 97318457409680) (lf 97318457409680)) (lf 999917328870719638) (lf 3391803)) (node (node (lf 114908697043081) (lf 1130531061630828592) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639157) (lf 129757942218856) (lf 12416639157) (lf 12416639157)) (lf 123709958095056) (lf 3441023)) (node (node (lf 3825410069) (lf 6494001586253917896712) (lf 3825410069) (lf 3825410069)) (lf 117661167575174) (lf 130307900154029) (lf 6715389547731715719196)) (node (node (lf 7046897701) (lf 91269397528596) (lf 7046897701) (lf 7046897701)) (lf 7449747527) (lf 17248985273) (lf 138550143057966)))) (node (node (node (node (lf 9463472261) (lf 139650057355316) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 8781695096670051434518) (lf 97318390292645) (lf 97318390292645)) (lf 123709085556937) (lf 141304224653533)) (node (node (lf 112711552835717) (lf 16845471756) (lf 112711552835717) (lf 112711552835717)) (node (lf 93089501971846011145191444) (lf 127555160834096) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 2056403) (lf 3359063)) (node (node (lf 99516071190675) (lf 1130533262130511942) (lf 99516071190675) (lf 99516071190675)) (lf 4094074909) (lf 16443580645) (lf 95667175669776)) (node (node (lf 120958896808076) (lf 108860778528776) (lf 120958896808076) (lf 120958896808076)) (lf 114912455614601) (lf 1144045712696983726) (lf 123155772080156))) (node (node (node (lf 10134610055) (lf 117661435084876) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 8707691955289546227748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1744981) (lf 2105473)) (node (node (lf 1187857) (lf 1130504671472320532) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 134152767569976) (lf 134702322458773) (lf 134702322458773)) (lf 16980386013) (lf 3539297)) (node (node (lf 7822122132367603810436) (lf 1130537662458789992) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1564855) (lf 7986798663) (lf 1179664)) (node (node (lf 98967590576260) (lf 7674485122781442850828) (lf 98967590576260) (lf 98967590576260)) (lf 128656552321162) (lf 16980549813) (lf 98967589650476))) (node (node (node (lf 110511187370117) (lf 112163608428616) (lf 110511187370117) (lf 110511187370117)) (node (lf 7010555477762724118670) (lf 96768163708966) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1761367) (lf 3490077)) (node (node (lf 44533509398541) (lf 1130517866820010022) (lf 44533509398541) (lf 44533509398541)) (node (lf 7010591510958326464662) (lf 129755660517446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 17114603743) (lf 3449251)) (node (node (lf 12282159251) (lf 8781316786604770230280) (lf 12282159251) (lf 12282159251)) (lf 1026937276964864197) (lf 128108541542600) (lf 94568200896536)) (node (node (lf 2617548809) (lf 8707754992490189996044) (lf 2617548809) (lf 2617548809)) (lf 130306155323589) (lf 16577781975) (lf 117659287601196))) (node (node (node (lf 42334217707533) (lf 1130493675550572552) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879678096) (lf 140748629475366) (lf 11879678096) (lf 11879678096)) (lf 9076798001593970114710) (lf 3195205)) (node (node (lf 936828446616682632) (lf 1153059505128341552) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 516139) (lf 140753327095916) (lf 516139) (lf 516139)) (lf 140752589652176) (lf 5756068777307456864272)) (node (node (lf 101715094462613) (lf 8560036922513145774088) (lf 101715094462613) (lf 101715094462613)) (lf 1646665) (lf 139104127393965) (lf 6715398554930970476572)) (node (node (lf 7046832137) (lf 101165002326036) (lf 7046832137) (lf 7046832137)) (lf 7449665551) (lf 140753999134904) (lf 9371909855430677545006)))) (node (node (node (node (lf 10000375941) (lf 117659958689846) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511141) (lf 7305658340891777351716) (lf 103915728511141) (lf 103915728511141)) (lf 123159329734856) (lf 9445872513899808129212)) (node (node (lf 7527046280383705464964) (lf 1130494775464869902) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740197) (lf 140749300564016) (lf 101716973740197) (lf 101716973740197)) (lf 6510321749) (lf 3490135)) (node (node (lf 117110136283283) (lf 16846028880) (lf 117110136283283) (lf 117110136283283)) (lf 12685058221) (lf 15906676933) (lf 7822230214356251344912)) (node (node (lf 14899396750) (lf 8707800026287440527368) (lf 14899396750) (lf 14899396750)) (lf 128106595131529) (lf 16443662515) (lf 109961632350236))) (node (node (node (lf 13355901063) (lf 139651667968076) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810447) (lf 8707745998485074772004) (lf 61026049810447) (lf 61026049810447)) (lf 102762974726246480931749908) (lf 17249067233)) (node (node (lf 44531361898509) (lf 1130537656821645332) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002839869819446395028) (lf 8781541999571487998020) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14832803997) (lf 3211625)) (node (node (lf 7822230220957885309060) (lf 5239505895649074839560) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 2089151) (lf 15638257831) (lf 7822338300747308433424)) (node (node (lf 1026919682631049348) (lf 7305649320498383061004) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 59928820162629) (lf 139104664330421) (lf 100067101294636))) (node (node (node (lf 900799099506311300) (lf 9298113888429124780108) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8781505959783715618958) (lf 8781478932684030279718) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12618104422856248672278) (lf 3457327)) (node (node (lf 5436219409) (lf 1130534359494672422) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 9076870049835984470086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2089183) (lf 3391869)) (node (node (lf 14429905047) (lf 6125057697579801018376) (lf 14429905047) (lf 14429905047)) (lf 1026937276964839556) (lf 16040943819) (lf 112160387203096)) (node (node (lf 7046832167) (lf 8781713105571002810380) (lf 7046832167) (lf 7046832167)) (lf 130305886822541) (lf 9372058511608756486326) (lf 98967723868206))) (node (node (node (lf 112709673787531) (lf 1130511267736879112) (lf 112709673787531) (lf 112709673787531)) (node (lf 12148170899) (lf 101166881374256) (lf 12148170899) (lf 12148170899)) (lf 778323) (lf 3293511)) (node (node (lf 12013707411) (lf 1130531062167699512) (lf 12013707411) (lf 12013707411)) (lf 1548467) (lf 1925349) (lf 6641530507245635469328)) (node (node (lf 84122707067016) (lf 7674638242969750470664) (lf 84122707067016) (lf 84122707067016)) (lf 57729796874311) (lf 1135037413930401964) (lf 95667980976156)) (node (node (lf 11611234443) (lf 114359142055956) (lf 11611234443) (lf 11611234443)) (lf 12322920488879407054862) (lf 1024123) (lf 100067638165556))))) (node (node (node (node (node (lf 1138823) (lf 138550545711156) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 140747421515796) (lf 1417261) (lf 1417261)) (lf 5436448785) (lf 2056427)) (node (node (lf 95117487743109) (lf 1130534357481406472) (lf 95117487743109) (lf 95117487743109)) (node (lf 1089971177462849682) (lf 107763951239216) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1810643) (lf 3359055)) (node (node (lf 945853788350218387) (lf 1130517868833275972) (lf 945853788350218387) (lf 945853788350218387)) (lf 2056383) (lf 133056612319460) (lf 6715389541134645952528)) (node (node (lf 1286173) (lf 9445525674049088651272) (lf 1286173) (lf 1286173)) (lf 57729259970569) (lf 13503584176538450182190) (lf 7896026204447548293148))) (node (node (node (lf 13221798021) (lf 7896125297933001785398) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884133) (lf 7305703376888051138596) (lf 130304812884133) (lf 130304812884133)) (lf 5839167571) (lf 115457138711704186097745982)) (node (node (lf 9731956875) (lf 16845488142) (lf 9731956875) (lf 9731956875)) (node (lf 103916265447589) (lf 8781541992974418231352) (lf 103916265447589) (lf 103916265447589)) (lf 8389369941) (lf 3539291)) (node (node (lf 117108257235077) (lf 16846274670) (lf 117108257235077) (lf 117108257235077)) (lf 16980091037) (lf 9003074085041038983332) (lf 7822239221555506102288)) (node (node (lf 6509797401) (lf 130851011411976) (lf 6509797401) (lf 6509797401)) (lf 1044945627757707400) (lf 68727329169461) (lf 117658213859356))) (node (node (node (lf 4899086345) (lf 138552827412566) (lf 4899086345) (lf 4899086345)) (node (lf 97318524477583) (lf 127554355527716) (lf 97318524477583) (lf 97318524477583)) (lf 121510330671253) (lf 3449251)) (node (node (lf 5435957263) (lf 1130504672546062372) (lf 5435957263) (lf 5435957263)) (node (lf 65424767508503) (lf 130855037943876) (lf 65424767508503) (lf 65424767508503)) (lf 6510338135) (lf 3162479)) (node (node (lf 118207768879251) (lf 6493893499862860808200) (lf 118207768879251) (lf 118207768879251)) (lf 11953940565910847266820) (lf 16577781927) (lf 9371900831738748370960)) (node (node (lf 100067236438150) (lf 7674638245168773726220) (lf 100067236438150) (lf 100067236438150)) (lf 100344827939109294114947084) (lf 13798700558169410289718) (lf 123156845821996))) (node (node (node (lf 11476770955) (lf 139652204838996) (lf 11476770955) (lf 11476770955)) (node (lf 3288719377) (lf 114360350015526) (lf 3288719377) (lf 3288719377)) (lf 135804653068487) (lf 3473719)) (node (node (lf 114908697059465) (lf 1130511270421233712) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655833) (lf 140751448047696) (lf 3825655833) (lf 3825655833)) (lf 141302345490641) (lf 3359103)) (node (node (lf 1677910025) (lf 8707601867903835865096) (lf 1677910025) (lf 1677910025)) (lf 118210990497927) (lf 13429720636300764741676) (lf 139648178307096)) (node (node (lf 3288637449) (lf 129751902421006) (lf 3288637449) (lf 3288637449)) (lf 8707854107422429315212) (lf 17249001657) (lf 116559910174766)))) (node (node (node (node (lf 4630585349) (lf 9298113875234985246772) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 8781541974282720559126) (lf 59926403915789) (lf 59926403915789)) (lf 53331750395977) (lf 114852675792889672121417788)) (node (node (lf 112711552868493) (lf 1130494775330652172) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864357) (lf 114361021104176) (lf 64325255864357) (lf 64325255864357)) (lf 1827019) (lf 3391829)) (node (node (lf 46732801155093) (lf 1130534361507938372) (lf 46732801155093) (lf 46732801155093)) (lf 1126004373065187498) (lf 7315693637) (lf 6715398548333900709904)) (node (node (lf 103364630315148) (lf 8781478916191355863048) (lf 103364630315148) (lf 103364630315148)) (lf 128106595147973) (lf 131407344877742) (lf 112160655638556))) (node (node (node (lf 10134560903) (lf 1638472) (lf 10134560903) (lf 10134560903)) (node (lf 8707655931444491223180) (lf 8781442902787499622436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16309215443) (lf 9445881521099733975230)) (node (node (lf 11745222795) (lf 1130538755930636302) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025301) (lf 127555697705016) (lf 134702591025301) (lf 134702591025301)) (lf 8389369885) (lf 3473761)) (node (node (lf 117110136348821) (lf 17181925504) (lf 117110136348821) (lf 117110136348821)) (lf 8523341879) (lf 7047274535) (lf 112159850332176)) (node (node (lf 99517413499013) (lf 8707908112678497615880) (lf 99517413499013) (lf 99517413499013)) (lf 630859) (lf 16443662517) (lf 95669054717996))) (node (node (node (lf 110511187370119) (lf 2064508) (lf 110511187370119) (lf 110511187370119)) (node (lf 96218744414351) (lf 9445777891021384646692) (lf 96218744414351) (lf 96218744414351)) (lf 1098999269653364884) (lf 3375389)) (node (node (lf 44531361882121) (lf 1130504672680280102) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669479) (lf 114362497499206) (lf 135802102669479) (lf 135802102669479)) (lf 8523604055) (lf 3309941)) (node (node (lf 100615582834823) (lf 6789068426640514777096) (lf 100615582834823) (lf 100615582834823)) (lf 117111478853765) (lf 1621353597059760200) (lf 139647641436176)) (node (node (lf 1035927981531652230) (lf 9445525676248111906828) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 112713566560397) (lf 17114783975) (lf 109962706092076))) (node (node (node (lf 909820592747806859) (lf 1130480481410842632) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11879694508) (lf 129753513033766) (lf 11879694508) (lf 11879694508)) (lf 1108007568553951382) (lf 3522875)) (node (node (lf 114910844559501) (lf 1130533260654116912) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416639129) (lf 130857453863016) (lf 12416639129) (lf 12416639129)) (lf 140752589668572) (lf 3473791)) (node (node (lf 31337759285257) (lf 6789149491433807593480) (lf 31337759285257) (lf 31337759285257)) (lf 126457260597382) (lf 139104127590605) (lf 94568469331996)) (node (node (lf 7046733833) (lf 96766955749396) (lf 7046733833) (lf 7046733833)) (lf 5436399631) (lf 16443580601) (lf 139649654702126)))) (node (node (node (node (lf 10000343173) (lf 109963377180726) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 6494001601647080685604) (lf 97318390292621) (lf 97318390292621)) (lf 114912724066449) (lf 9445872513900345131228)) (node (node (lf 112711552966797) (lf 1130531059214909452) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337380) (lf 129754184122416) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 2056395) (lf 3408215)) (node (node (lf 117108257235091) (lf 1130534361642156102) (lf 117108257235091) (lf 117108257235091)) (lf 8389107765) (lf 15638241477) (lf 9297942718657935556624)) (node (node (lf 990895282651824268) (lf 8781541966586139164680) (lf 990895282651824268) (lf 990895282651824268)) (lf 128106595147913) (lf 7986913395) (lf 1277980))) (node (node (node (lf 11208351879) (lf 123158993305676) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 8781478931584518651940) (lf 1433647) (lf 1433647)) (lf 64327135043605) (lf 70927023841377)) (node (node (lf 9346855575561) (lf 1130512368053829652) (lf 9346855575561) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 140749837434936) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15101304989) (lf 3162467)) (node (node (lf 7822230220957885309074) (lf 1130538761970434152) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 17114325175) (lf 16040927463) (lf 138548129792016)) (node (node (lf 125356406571173) (lf 8781289767206029213708) (lf 125356406571173) (lf 125356406571173)) (lf 1679437) (lf 16443547861) (lf 100067101294636))) (node (node (node (lf 110511187435657) (lf 138551887888456) (lf 110511187435657) (lf 110511187435657)) (node (lf 8781505959783715651750) (lf 8560081975002093977638) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 65426780905495) (lf 3522845)) (node (node (lf 3288473609) (lf 16845684774) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 130855172161606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843423) (lf 3187075)) (node (node (lf 14429642899) (lf 6789077433839769534472) (lf 14429642899) (lf 14429642899)) (lf 954875284611965060) (lf 7449976939) (lf 95667712540696)) (node (node (lf 7046750245) (lf 9002947933666353479692) (lf 7046750245) (lf 7046750245)) (lf 114912724033677) (lf 16577781943) (lf 9371909854331165917228))) (node (node (node (lf 42334217805837) (lf 1130494775062216712) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 9445777892120896274470) (lf 1466419) (lf 1466419)) (lf 778333) (lf 3227973)) (node (node (lf 936845489248256136) (lf 1130511270958104632) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 516123) (lf 140753461313646) (lf 516123) (lf 516123)) (lf 942183) (lf 6641512492847125954576)) (node (node (lf 101715094462601) (lf 8781397851398063046664) (lf 101715094462601) (lf 101715094462601)) (lf 44535120453701) (lf 1135037413930598604) (lf 95667980976156)) (node (node (lf 7046897673) (lf 8781478922788425629716) (lf 7046897673) (lf 7046897673)) (lf 12322920488879407054918) (lf 135256306679992) (lf 123156980039726)))) (node (node (node (node (lf 11074117765) (lf 1490998) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 91270471270436) (lf 97318390243469) (lf 97318390243469)) (lf 114912656949392) (lf 9335178535360133824700)) (node (node (lf 7527046286980976582794) (lf 1130500273023090702) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973740181) (lf 9445804919216218685488) (lf 101716973740181) (lf 101716973740181)) (lf 6510321741) (lf 3359067)) (node (node (lf 86321931657349) (lf 1130537660848177232) (lf 86321931657349) (lf 86321931657349)) (lf 12685058205) (lf 15906676901) (lf 98965710602256)) (node (node (lf 14899724438) (lf 9002947931467330224136) (lf 14899724438) (lf 14899724438)) (lf 128107132035209) (lf 16577880275) (lf 7822338307344378200092))) (node (node (node (lf 13356032135) (lf 117661971955796) (lf 13356032135) (lf 13356032135)) (node (lf 91277957880799342247591950) (lf 108862657576996) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 134704470319301) (lf 17249050849)) (node (node (lf 1140973577) (lf 16845553686) (lf 1140973577) (lf 1140973577)) (node (lf 9002857884217955877012) (lf 114362363281476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16980353229) (lf 3309929)) (node (node (lf 1237015) (lf 6493884492663606050824) (lf 1237015) (lf 1237015)) (lf 1613893) (lf 16577847527) (lf 112159850332176)) (node (node (lf 1368103) (lf 90169349013516) (lf 1368103) (lf 1368103)) (lf 44535388872717) (lf 9298262528114529304756) (lf 109962706092076))) (node (node (node (lf 900803497552822404) (lf 9371900864724097204300) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959233624260750) (lf 107763280150566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12618104419007622332438) (lf 3522863)) (node (node (lf 79724190736521) (lf 1130537658029604902) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 127557308317776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1843297) (lf 3416479)) (node (node (lf 7896026202252887867526) (lf 6493992579054663139336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1630279) (lf 16040943787) (lf 116558433779736)) (node (node (lf 3825524745) (lf 7674638246268285353998) (lf 3825524745) (lf 3825524745)) (lf 8707854109071898132676) (lf 17249001717) (lf 100067235512366))) (node (node (node (lf 95118293049483) (lf 1130512367248523272) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308936883) (lf 8560118009296671146032) (lf 16308936883) (lf 16308936883)) (lf 778315) (lf 3457353)) (node (node (lf 14161191059) (lf 1130533261190987832) (lf 14161191059) (lf 14161191059)) (lf 1548459) (lf 1990885) (lf 85771570872336)) (node (node (lf 101165338640532) (lf 96766150443016) (lf 101165338640532) (lf 101165338640532)) (lf 44535120453641) (lf 9298226494919463764140) (lf 98966515908636)) (node (node (lf 15772000427) (lf 8781587009179482718228) (lf 15772000427) (lf 15772000427)) (lf 12322920488879407022094) (lf 1040507) (lf 112162266251316))))))
set_option maxRecDepth 524288 in
private def p20550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16662fd85990bf12ffe28e835897fb14dc2aa863d164d2fee5938bce97f301e40064be3866a2e725d2c63d09e52dde25b819096432c8451581d914412c860f081f3142d2c6e12486e98a86072a36fc54906e11b5629d83708d970c645d246b3805a2f8a358c5fd16ed16f630085bc8d4f130459046118bfa18420c5c185031519c619c8b1a8c5317fc31446258bfe1892311c5ff0c4518362fe860c8c1f17f430746278bfe189a32bc6710cad1a8635986a08d4b1acc35846858d661a12341c6cb0d0519fe365867e8cc31b54330466d8dbe19b217cc6df05f11a7e374869e89071a9c24146a38d46120a34fc69f09051a8635284828cdb1a8424142f98cda0be25fbc54106d52fd625b8b8a8c3b180430e4445807611125f9c53d16c5168e30285a28c5b180c316462f8c0618ba318c6030c61158630385608c37180430d46198c02186230bc6010c2d187e300861e96170c6c58542d380760b4a234c54508d12efe01d8bbe8143180c05046d1807e1b4258ec4bf16392fc61eb835897df10a42354bed828600325f5c0a700192fa62d9864097cf0a9418742358062091c0e5422f845e0bfc11a4be58bb217da5f1c0e500b12f86019837297bf15041b74bdd84e62c4413a4b1386662c4a35fc031178519e635f86789693000c05942d385a62d22167c2cf0393151c0e4458189821602347c6df0d1d166e2cd8499020610ca5edc03f16712e8e07f8498888f111c5d14bd9859a1a725ebc06909312f5601c83729787151c5e14bd38ab6126236cc4670db111a601e846906e12f4625c844e979f14dc2aa4bcd8a2210dc2d4466b8dd219ac17c4bcb812e04d25e4c5050b1d2f1e29d839706dd0b6e2ec82da88a705cc02f445188a2121c2294bc58bb211c2354c4bd032119f627e858e8b8f124c247846a855319f435485c6853f0aa414f830e8acf155c2b346d988c61262369c15303011ae62e48506871f0e3c2aa44f98db21ae427c46a98d521b4a322c6450cf1161e310858697870b3c0e64bc18ab2163a5acc17516b1080e101830e977f14f42224bbd867a088e26e819e842f088c10b830e977719f435fc6bf0a9d2ee624783de8d7f1aa435f447387221b5a238c471091a11ca5dbc02502f52d2e01f8b4a86c710a423742dd8a6a115c1b142db85b60c0c16e4bb5802a037c5cc42c180720dba15ec2c105fa0af25d9c4b11763134c276469d807e1a725d7c14d09b611ba5d6c415174d2eae00a8059000e02725d4c01f03690ba617482e30eb52e9e25884ec8b03002c0408b0c8afb160427e857c974b17f4255807516ee159410886598dc61b2c32c41bd8a4a06f25d1c44109312e860328098973f0bec5cec4d70341073e19a8339039d2e6e19982d4960f09042ff8b06971303ec09c40c7818e2e244da80d113bd2e66032809c972f12441874b19963212625cac0b303fa01941194b93896212cc1ae44f583561d8a279c4f5090a13ca379c6f30cdf0be4338866e97230b2c5c7c6ed0ccb1b543324b8d834a1e5a3b0c761035606a43a84b8b89ae13b25c4c0c50172271a5c3c0650135031e06380d301ba26ca366c1fd00191b2636486cc970b09ec1874b83804a04d2481c5430a0d22f6481828d11792e0637086918daa1a4236bc01b06b5167e28386050b3e126233dc6d70cf52dfe0d2876293d305ac0b3817113d1166e302859a96fb14341c183448b37166c24c45bd8b7a186a5bdc0fb02692de60cf833d06721642050c4dd067a18c204fc09f0006028235bc3350d6d2dde18c85650c1d2dd624e84e48f2b180425d85b30c3d1d863b081a50f29187625f861c827b180430d861d0b32146c2834137826e001409e4b7380322dc62918063855a06ea030c063000201825b7c02506ad2db62ae83b496d701a41e6809c96cf00f45b34b698dce1aaa5b3c46916752d9628b835496c714642aa4445859a073221fc43f088a12625b0c53d03992d7e29e81ca96bb16ec2fb4b5b804a04e25acc0fb02bd18ce301863296af009c00646cf885212621edc51d07b60d72363c6d70d8d191632286ce96ab1494013835896a70e4c5a8c53b06dd2d3e037800c960b15042a4825685470a8c291859d0b7d1a265828688969b15642c64b4b8a920dba5a4c54703992d1e20a84ec968b12dc32a4b4386462bea5a0c12d0236003259fc117024e003257dc4bd15f52cf625c844c967715141b94b398a920dca368c549039d1a1e37486868d871b44361466389660f82326c64d0cc52cde300861c8ceb1b6433a469d8a92073234ac6e90d29192632486888d331acc34e46478c8e1a6259ac69d0d6619a257ec4c115f9194e33086d50ca52cce0a681809663130c1938194965f15642bc4b2d8cc21b543704b2b83f6095a594c5030a0a1632593c4fb09fa1632592c6e70db52c8e184825e9643024c0ca4b1f83f608c258ec601064a15d430f4b0b8bfa2c2a328c6df0ca12c6e05881a09633040c0cf4b17884e10ea58ac42708b92c4e13d8b1183f60c741874b0f863e04840c94b0d832a064418f8138961712bc3064b098252060a35bc14b033d164e290835a8b23164428085928cbf193432f46438c861adc27c4b079606189a582c6cb0ddd2c0e377865d8d961972580c0fb00192bfe214844e8dbb1b7c36e46e78dd21b9a57ec0970cab0c8c0ca464b8c96195257dc1230325) (ReplayFast.packedGroup 6 0x33ea16ec323191504be25e812e854b12d431d402b80560b7207ec2a501f911262908448987f009c61f4d0b8986342a60ec39d18391b7e01f86de837b009c0de4d75832a34e404e4d73832606540328b40994b133c652462f89aa0cdc3174d718b76113a66ec32319b935be0458d009adb023468e4d6b912a12626b4c4dd067a18ba6b3c3af094a120a6b2c485091a337e2dd8cde9ac7052c19a82d49ac316d430c4d5f8982065230ec5750c391ae62e786b8980b0cf460241cf839e067a694c4cd084e34a422d40fd81fa16726aec3951a95112601284489ab700bc07d817302bd35662a0858c8dfb00041b746f79ab21bdc08686fc9ab3044408786f49aaf0e34649c3d516a92f3600f8d568d93009c64945a98d9216a2322c6451799355e28f8229037135561d0805c9aa70bbc0e64d518032324a1cbc39708d5353e2898c5c9a9b14fc2c74c938442324a6a5c0ed002a01726a4c2cd038d018e03181bb0556113a62dc03f18b52ce601f8b3897872f0c2374d3f8a3a006c1cd8d3e9a8f14f45b6461b802e05fa2d5c5ab0c35168e2d585a2871f14ec1c74d458a6e16326a1c55912053506280857a9a7f0f541ac4b3997b22f0c2378b388b7b12ec19085bc9a7b147428d844a9a77181c2ae8498989b12f4036806509320c040ca41318262313269ccb31003a2cb269bc15702b6003269ac49f078d2c1e0fc80a5160d34ce19a84db02ba067a698c4c709962122697c3ab074614ec1b94d2d866a052c0cd4d2b89b605340ce4d2987f2349e324869a9a4b136c0a6819e960f09941988585160d348e19a81590335348604981969a3f124c247846e9a170c9c30d4cf9898633e2596c4c31a150a6e596829a9a23130c688425d8ba21364317425984ba0c1412c4d1d82461aa2680c31f1a011ac624f8cc30d61346e31a84f29a33109c34f4d1782a2060268ac4d50c7a0cec3184d13896e2c3a688c1211a15343e0468b309a1b18fc2794d0b864e064a684c08d03211b2e0fc82650d950a662d382989a0f005c02e4d05806e071a5cdcb9b0dc1340e26a84ee9a0304840c74c938a3e06e2120c24119260ff267fc03b038d06de28f81b685170a2c0c54cfd8962327a14bc279035a0a5a67dc5650956184267cc327166d33de26a863d09dd33d625586b099e70c9c57d4cf18bce11c2677c5a7196d0f1e1d783c699db134c2784b9b8d2210ea0e1c1c3173533ae18b85a70c1933a6648845c99cf106425984ec99cb021c03d800c99c709ec15d4b35966a0b2a670c49307c9337e094844e99bb12dc66e463b89aa18ec2774cdd968a064c00e807f0226003265bc317196e183266ac32319a9336e26a84ec99b310b40834cd783aa295a66ac4b71915334e115851f03753346214846c859307041644ccf8116063a666c4b5193d332e1d783fc9993303c1f24cc782520aea644c4ff1911331620f84f299871b9435284e4965314fc5944cc189ae1ada379c5ff0b8a09e43794c998672326265fc54506d532f634483f6997713441d78cb4997316143134cad995a0fda65bcb2d053132d6313868907f932ce184822c996310a42254caf867e04242264cad8d1218a2097c12f03251eae2b287aa995716d430d46a18d421bc2654c5b30c351bce3798628994f135c2774ca58b8a1892651c4d7192d32862588c97091a112a64fc4d309dd327618984a500ee326e088818a993302b45ce4c97896213ba64ac0ad04b5324e32f868a99231a643784c8f8d0a1b92646c3b50931322e0458194991314142bb4c87804606d2642c4b70329320e01e836c8dab146400c81b88b370e5c36a4443890e110c2cd4b01806a2c02640c0fd050d31fe26a862e98fb00e45ef4347886e0d1a351c3fd0c921a8a129c03704a52f262818bc898f7007c0dc438f8a2e0e3a637c52518dd319e0118c668b3b16741434c798046148c15a81ba98ef00841ab4c758a4a009c1ae4c738abe0812638c0fb055604e2637c02706b531b61c68bf098d7145c1cc8bf08b2700942c94bf180422fc2634c6830d45319e28c8c65855606ea631c03d16a115861d8856098c309ec16c4c5f8bde114262ec53b0aa9316e2a481ca98b308541874c578a4606ea62ac48508dd314e27d836e98a30c7458f4147828e041a623c0190062311a627c519037131362dd8450989705cc02c4c49805e0172623c53d0a3207340e581bb162606e2622c5250375310e18282309883006c1cd805c987f14940dc4c3d843e06e261dc02f02ee016261cc019036930de019839700b92f1e0198bc6986b006c1ce805c87d3048418f84c103250f8e1f1848907d11ba607d8bea84a7094c3744c33866a0b62224c44906b930c6280857680cf157c0338204985f14dc5e04c2d866e0c3a594cb290bb930ae25a8616977714245dd4c2985fe0652613c5090a9d309635e854e984715041b94c218962113260fc33d09ba0682600c4b307bd14460088c00868f14441a34c1d8036306e28b8358983309f40834c178502041a590cb21146628640ee8a24982b13040c84c1389723046226849307c1303e24784ec963700c458d4b4f833a12345a74c0d89ae0672605c03100b9164e2248592981300cc1b646d580661b52603c53d0aa92d3e0cd819d06060c142478107169d301626e81a298070ecc0374b6d8a2615521e7c069079e2db2600c3bf16f9)) (q (ReplayFast.packedGroup 6 0x41a0b7ca7d12fe05bc4f74165941625fc0b289ee9cf7131c22c4d91800e3642131c26704c61c2273cc4bd05b939de00480010275386e2d68e1a9c6712ec7194e75967e060a739c27905f139c6080830e9cdf0244168c11f031d04061688100933f032c4cf40bd800602f2736c177033d39ae70e8de29caf006402c45b18ae216c430c4e03874e108a35cc5690d71040608085a18b420a1a5c7c4d1014a395a164c32f0b8a380c5c782c899370c5464d4e5d965a044c72e8d2c993712a464d41c7838e363401d817a9543169c5504e5f8982047c72f4b03960608fa734c5bb198d05460a8802d0301399e00a817a812f0c8c04b499b83ae266a732c32f1c05398e26d83629cc3008c1154e5f8126064272ecd391b51396e0a5817e9cb30894138459f8a8a167a6d5c48f1b5509960878b16848307e4132824085f307e418982f89caf161471f4611862e184272acb2d1a7204e230ec3250c3916ae19285aa9c9312e41f38e4907c9394e28f85769ca3002c00480b29c9f0d4c0144e4d8ba20d8a725c5d30c6539261a48422826700740994e47889a113c2db83589c8b0a141874e438016001404d4e418b4e129c0878cb69c07133c7014ca9897632a271fc3af080e0ff271ec015013538ee0a082f48d731ae430bc4bf0c2d38e6050824d183d185e2b785b10c2d38de29d85069c6b0bf416c4e338b66185a718c24d04e1358e216842b050d2e46187806b84a201aa17ac32f0b8a2e4465241cb9a5a052c0e58d62848714640dd423f84860bd411f4e2f8bb2054c16d8c5b08e138b628c822e8533044414c4e2b8b6e16b42c44e29802e04ca713c429175d173e2e785549c4b050c1434e238a721772710c0271889387e01680b29c3b001400480589c3716dc2834e19846208b470bc01f18ad32ae1908caa9b0b007c00e82b68b1316246c24e15864237ec30f4e138576008c15c4e11800e000404e4e0f802a302a706c12118f63402705c53f1b420032601c2010102300a704c3491679381e28d85788cb32a04512820f1385084e32c82129c0b147c2bc4e038b8a18a2101c60704053806280857882b305640aa800c9bff271c01d82549b2b18146ca4c73803a007c15e49c784b609542a181cc8d9f12e436740cf867a36da05ec001016501ae0358c72816f02f406780b70186271a690c4c1063e34826d1cd81063e13041f486a70b02368c6b04c7b9bfe31ec15b4dff856e148c15d4241866202942c284d1080e0ebc1204dfd8b6a342a6fdc2b90a3e1a12102c205061d37e600b81349bef133434386951beb0ff4240845c99af12e41ef4a2b83da295a0e5c1cb05b125764b7895d03da25d250bc495091611324bcc53712f1257e4af8a2b19ae26024afc95f03c607bc50b4cb589a232d20e1c14f0385257e4af81d712d9378618e81af1bc137ce247807f00dd37c60f881f503b6296a6f7c0a10bce361a6f6c27b05a937ae0cf80350341277e18e812b0122063a4d9c059128e005c0c74947802a0162067c9471366033c4ef4de9927e21ec0f98882927f21e447281f711d902f64a3893f017a25f26f3c8e5119a077c43c49798a7218ca4b5c96b12f1072e2a3803703950a86150830e9bb70cc42c284d11bb62c0c3144de5886634ea6f1c02f02bd378600a822a9b6713746d94ddf806207326eec5d31ad12c4619c8b109bb716146ed49b186c22a220e4c1c90da2071c01d847092d725ac0eb89b09bb7029412141c584f6371c589860504f62c4c1998607038937660a6817e9baf16ec09482bc9bab14fc2ee458b8676162c12b85471b0d374e18282329ba3160c2e08d869973134465c4dcf867a13746dd4dcd805a00d40be436782a20d9c2384dcb890e124c1f34dc98c0e07fc1874dc7863a06c42dc82b897db05245f64da5805a017204bc0971b4937160a18cd89b87102c1b083f89b83060c624cc4902fd36fe13e8b109b5302c46d44dbd835e049415e4d8399ea323c6c14d21825634826ddcdb71a0136e60d78b869b6f06840328c589b6b137435b4db3861e06846d8c06b18b136be08c812b0019360e25585651b0536b60e6825e9b570ecc62c467d89f619f25e5c01d179536a6057800c9b4f04540064d7f833e2c640af46458c8a0d1a342c2b90576008c0dc465b84fa003218cc4b9069235fc225421184ca07e418c84ab0aca01d4108865b0d0a0f1a6d2c4c1032d35ee0948d7a825f130418f812f0d4e064c33885811b4704640064d9b84ae366c12d420587620ecc1024da18402097a6cfc021075536660c98d990329367600f8c4e9b3700dc0e64d99803a02726cbc195032600745cc4d9584fe0c3a6bccd79057d31660cf81a1006a02ca14ec31d053a31626c9c02106b93646005815e9b1f0f642104be187562f841d04d8d8062071a6c5cd691a9a02826c4c29d061d361e26e833d0c6536162c585069ae712f46b94d8380ea0f1e20383c684231594108456183fe158261ec01f1879360618f812e9aff124c1ef4d7d825211426bdc34908a1071628385cd038a0b5a6bcc309046535de117823303f609ca2e6c5cd0bae141a108c075042130ce13d8c329ac30c7c0c944438926110a603c39f180d160600185809abb131c58a4c278a56309a69ac4051a692c1e2688b06994b0cbc6524cfb86423582675c0331ab9322e2538cea868f004c1a3463b8632) (q (ReplayFast.packedGroup 6 0x77446b4c539d720e1c1ba8c530066220275dc30d092e0c047448ceb00be03c40378231001a03240da4eb9924239ee28c8e369b27152401f8d5787560dba638c6070c0a364a49dc8490b0a1fa248fc02318e1142e284850b1276247c6ab89188b2b181c30185949c6f181c3028e369c2f007c10f80e117310ad615a85be9c0b08e43f84ded87860d1246ac8d511a2234c6ab88da9817181c3008c0a9963181c650c6031ab1302e1108e0495eb24841c0888095e72204488837b12112ade4848383123916562a08594956b181c30285250a0d292e637841518e926fe10589be940b148469e49f39b2231624d8c74d0aca1cfa4d4c2ab175119fe1568e1688a700bc00b845288cf119c65f42d582620b5230dc08d07c5185e1d883e48b0f087c61f438b843e367216ac5390aa90a3614989f28263154c41785e50bc2154c28c85130a2e185c4278cb10262281414685e50bc217a42a985190a26145c30b884f0a720b5457985e50a7217842f485530a32144c28b8617109e0a34502813105aa0d0441c82bd09fe15342c3838b0ba2214431b8a4b10950e2e08485c1108a17741c58ab510950e2e21384a71cf61a5c34d868f0cfe10ec271860b1d720e2a2c3c28d0bc217a428c82bd0bca154c28985170c2e213c502813105aa207c1738763068220e41bd89a902e6186c425863710a217441b0884485ab0d0441c8eb70bb2174c13d884510a2371c15c87c906020b5455b86371096161c39a8bdd04d226c255bc2b906023adc57a8a4d15b62adc0f28377153a2b9c0788bdc95e72bd45268ab703a6377c75d4ab5896633da30dc5e90bc2146475b85170a26154c27f85390bca12cc2c38cf7193e186c6f685dc949712cc64f41318bca17842f485530a32144c28b8617109e0a345028eb71082036c098876300920b9c40f89a900be00bc0188dec851b20142a9882f0bca17842f485530a32144c28b8617109e0a345798a4b156a0a3c5244a4b8bca17a428c85130a2e17842a98617109e182c55a85e5051e292a579cab505c6207c2e9885115f218dc650884a949714645264a058bca17842f485130aa6146428b8617156a213a146cec50bca17842f485530a32144c28b8617109e21042d38ab505c6207c2e9885115f2292c579863703a60a3455b884b1d7628142c38c0a9d8b17942f085530a32144c28b8617109e3b144204ab5956a2ac2762ccb1068220e230bccfb1c6616c430b8839100a1f244178841068206b451d42d585f60bf423486df05a927461de83c3155203b44e8461b85a6186c0c04ec3892612242254ec18fa2159442d4ebf83e207ac5164ebd8972112a2c3c4190b0d302e00b8c0a956f2ad455b81eb13512ade525860b14992ad655b860b15693aee53a860b14e5186e30d8c0a9d7329240f58ab099632b24565860b158926a64d289ad0c1626a25dcc4b11961161e2598bb909d514c629885869a7b12c457f4bd38006000402a8e748aef34f42bb860717a538ee13c8e3a998f09ec1758cc69d5f0ce426e8c1f1d2f067c0a18da89c1f16d475c46b98c7238cc35c8d689baf14ec1b54b9b9916169c5cd45b1864a16c26e2c0eb1c1d32e608b8dc4978b0cc465c46f3865e1bca374c0350dd1262e19787de92833a5c4c5411d8b760d3c08e844e927b26441c189a2828f054c5e240db85e2375a064c115028d030628b8eae817702dc06080bb0192250206ac0db01aa24f26c9c5490a0d27964f28a8e87bb0f746c94ead85a611aa73fc1ef03aa29a252bce7f13ca036c4a541b18b7206c2293ca5706ad06c60d8852693cb39fc4f24eab9d56264475689a29d433a844d181dd12e50dc627d83709d730c8430f497d92fa29ea75bc30305f60ae275ac00b000a02726dcc31d045a36e41184de98986187a6c2c95f185a23b443c8cb383c6233249fcde9127d026e04d81af19663612759c387157d37a66f481f103ea23f2758cdaf032525b64ba896c9d5f00841ad4eab9d562b0c1bd8ad29d5b0de44ca4eab87020e1c55d4ea9893e12744194ea794fa25fc0f58a2898e731cc5cc41478862051a6bac4c3166201946ba497d92fa077c5294ea58a2a146415c4ea389961ac2750c1db03ea29b274fc51706b537c6652881a8f3f128c24f849d0f3d295e0138a56931728a452a81d512fd25d66f8897503ba07cc4b749759be225d40ec898a9d3b17b415f4e9b85e2060a74cc31f0cb636bc15d4e979d2e25cc0e889629d2f079c0ed8a1e84fb0224006414784fa051a08ec11d00191cb639681a90f193a566c3833d08d2067a749c2fb0c65369e00e8da69d232b3c56f838113313a3e28e83549b2714746c94e8d802e369c02f4e8b828a37b2744c033003201726c4c0191b4930b61538d889467180c13d8c2c94431c8c0d4878092cb05cc0cf495d92ca28cc51081d703de2572519c96503ee07844ae4a2192c2078c50c496592ca28840e981eb12b9288652d81d5131525965198a2103be2592743ce871d12075c0f789729d13258c0f18a1e9d0f291c4d181d514d935e626f87610dfe069c37c4a57863a00840128d7892db3a1c5288a5703ee25b2743ce87130207844bd4e8783c6077c53f4e85829a11b2741c4a1093e20ea740c31f0cb60c3a73fc0c101922662131c2630f5e09a43884d5f811a357a73ec9c9041e28a242ec4a1093e127442e49ef890e) (ReplayFast.packedGroup 6 0x7d444044758a9a24fa1bac09b1221071e04d81b5038e241448a851f181623a423a89130c1621fc00c81bb051207cc47c8b73055624641ba88b68c1711d44898c0b0a8707d44744475981623a428f86070c0a11d443f81db11a614f4283447591d206d41868307073e301c5e788d308ea245a0e3ce7b1242071c27bcc0b1245071e27b8c710a3e2d2c1ca81c689ef124418384f7119a078c22288be89ef124418381dd03ea21dc222c3950ec23a221bac50d068e191433a84f71849026e47086070c060dd46a286b30a860ef41df809b12622f3444b409b81360dd43598543077e22442228bcd0c1511161ba809b0d66150c1df844481371acc2a183bd077e026c45d857f1132385c42b4543813622ec1af81b511dd14b6303830d060e180c2c685910a860952222c89107de14b40da88ab113a227c2a181f503e621c445086bf088a22bc44d8bbb0055224604d835f04a6224400f8901119a07d447b88769203007c04d835f03c6077443c88f7805a037c6aa489191220774447489d9152227c0ee889c91eb00b400c848b01be2e1c5878e5686eb0fb404d86b3117606d43038605114e24e41de88f5126614641ba885491eb1acc1f6809b1176229c49c83bd06be06d42a688ef87422152359c09b120e23bc359890b0a3223ce3038605114714dc283457f8c0e180428f82210afd1ace04d890709220c1c1f683ef121e228c12988d103c2078c0ee88f710fa239c00c8e6d0d6523be1f6890e91c7248c5e68d6a8d770c0424582ab02f21aec09b80eb0329238604d891c802300446f648a78c0e1804729488b87da24e242bc3ef1155182e1f7888a846b148c63c82ad142e16fa0e3c88503ea23ba04dc09b038e238447d892b03ee07840f9888111ae23ac2a38b1b046a249c1fa88a6838f026c0e3835f124224ac29685e312521254245844b1212248428681b50bce24bc30588b90cf20d1a305c1b50c0222541558c870a3e248c3058857074e142c35dc019055605e470e81388cf706d42a743f387e61a7a04dc1c70136248227cc8d903be23f204dc09b124e14d40da86070c0616342a184f90d7619ec468850d0a9d19ee29a81b503ba19ec2a748bf910a302c43c467b8a1a142476444f9836a19ec01588d703ba07840f18881003222fc47588fb01e230ea04dc35f038e026c27c48958046319227cc5c1036a180c497862110b20e9c2f98b730bf1026e47085c10b06071c1af84f90a9614d40da8491092a2424235850d0136153c35e86bb0cea19ec01588bf00760b345ac88b9068e17b4494409b91c223ec04d8c0b03e623aa04dc5c1038e17dc0da88e11246309c1fa88a70d7a19d4484850d09f213ec3028301091618041858c791172285c00985bf068a0edc1e1889518f60194071821f0326026a470c1c712411f86078806089f314d40e381b51242242428687e10a3e148c49189290aae165c2a784f90d791f8630386050a0d071e0e3838b8a32181c3028374838f071c3f088e1071614645e781b5061a0c1c16a8bf304ae1fc4301885900821cec1338de711e617c431088e303b623d2470c1c70a322f3c3f088e111e20e2e1c5841e91c3181c30281db0a0e14f446e47e18a322f3c0e387e101d22d8c29e88e111e2076c46e48e18fc206d430188e10b0a2162470c0ad0fe11f8624883070341071e24883071102071c3b0c0e70341071e440801904860e7c0e3447584ae38120e3cd8900c20174017849106be14645e7830d060e125416a8bf304be0bc420f84750716071a285c30d06021f821bac5510a0d06d63b0850b156a14f4710837518de06d44568c67110223ec460c1df11ad142e0da850b15e50e2e24b848b18160e2c1f348bb892e122c1f08bcd07bd22b624584951ae11d863b081b50a162bd448947618a1606d4440838112211cce3b08d790e651f8607680f104610b1e2d48b5484770fb445641b5860e06d4016849103b300bc0d141c7838e23c41fa889e838f0c1c18582df038e23041fa889a838f071c44e81d91141071e0e388cf11c2237422b82c704761f820e3c3f503b224020dac375003201741868497036a22ec6a580e700dd06d600c837500be01741868307061612540068ab71176352c07381b51d1a041c0bb8145138e071c47588fb03b2235a45dc3750032017c285848b092a22ec7108cdf18dd2ade2858375092e122c6a880f101d60f945aa88bb921224441bb891c8a170dd424b848b18a6142c4408e89047222ec6a880f101d60f945aa8ab691770dd42858881003200cc02f8e89061a125c45d8ceb01ce01bc00681b5019230220dac30d060206d40dd851f046122ee1ba8c530a16220411c8ab706ea314c2858881047214946388ec684730064019805f1d1239ec1868307121630fc2928e21156a11cc5aa8d6f18e21504094808f11b224cc45d88971d9a23b412b823903121df2766c0f10b51235673d852518e21b1646c81db11d916a624b848b0d92161c1f2450b9d72314c1ba83890a1607dc0f185a9169623422d4c35f0c0e125c248848b004e30fc2928e21156a2d54637820718e2167c1448541076e10d446a88cf11c223745b8856711be1b142cb85a89d93243460588e68a17314c1af83751212388463785bb0a15314e75c838718a60dd41c18ec911013b2e43b81dd10f13b266388e89123a03c4763c8eb1d8b)))) (q (q (ReplayFast.packedGroup 6 0xc2c15d8129156a149461f830d19262fc41188013124201045ae800f187e324c18683010a4a2fc411887e103ee003c55a854703c221da020c30106160aec09487e1124221ec5ae854703c6233a009c00f1c420c0418582bb025230fc649830d0a4a2fc411887e1156a23ec440853d118100460098041001e2ad4008805f0a8e018c364805880bf004402f80130a9a087c007405980b223340f088e480c7236c0f088fe8023017c008800f0a4a122c24a8b73038d017e0078525002211cc02f86070c0a240c49383ed1221017e200800f18ea16a4763801280b307740f988ce802700440078013073a2482009c011002610040078ab51c42009c0da8307061631bc163805900be244c47c85390a7a246c16b88d3058a209202fc0630252017c016852d0475018e180830b0b760aea02cc00f18de2d540088525092a2dcc11a4013801e0cfc1c8823880230104007801100b2004c0318e7b11aa1b244984063801e2ad448a89130d9214f447481db11a5004e02c800f0022010400989150d92150a009c0130802003c04d85a900c631d204dc00f1c4201642928c710a9a026a02cc00f00220104292888510fe1b2408e40138022003c292801300b221fc08ece7b068d01660098011001e016446a88e903e223e202cc4750027010427b4011808210040078ab506be004416386c9111614dc1d4401186be10040078ab51c4214942458495002214f41d48c6f127e0ab40e34011801e2ad402c801311da14dc0084013801e2ad402c81d9023a14dc009411d83b604720ecc8830a6e07d208ec3ed11b901662a6800f1c42026c7654041801e1494020811d068601641a381d910fd0d1e43c888318e20d1a0ecc11d00820d0c02c888310f207641a3c1dd10ed07660208059001e14943038605120607d202cc00f187e158c1868301023a08c40ec80590a5907660078c3f0ac60c34180811d0462076411d8059801e3884013830b092a01620ecc00f187e158c1868301023a08c41a381d9122d0d1e0078c3f07223a240478b5483b304742b1800f187e0c341808231001e07641c88e21004e0c2c24a83f1114a016601680df00ca01645ab8bed068b369c08341d9801e30fc5aa808f03b10d0e0078c3f0ac60c34180811d0462010455a8e211cf614dc1a1839d183a31bc0478061025222b211dc3ef047504760208401001e2ad4163811d073a39ec29b834390fe07d61f68886823b003c20085a918ea161c1638e21061a125c245849503ea0d0c1d480e5009a01bc08e434383ea003c71084010b5231d41638ab506021244183830b00c60ea47348b5d0bae175472b8e6b005a068a10fcb5d1c4107d600784010b5231d471085250c0e125c248848b0b3e07d2020c0410ac610040078ab5043e0d1446a834707520d0a1a3c5370a7a249c1a381db07da23a21a3c3ed11a50d1600784010b5231d403182c7043e2ad4292855100820ea463884f8843f01042b184010a9a087c1a1c00f0a4a125c245849516aa31bc16383e5127e19fc11ac89517a1087e2a680410802003c7108525075231c410f85870135087e248800f0a4a122c3038497008210042a683a90b3e158c71083e518ea07d65ae8063801e1494013848b092a018a0e3c895089d026e020830d060e24fc0fa8d8480230fb4478400f838e1004008804106ea39ec6c9801106ea39ec007809b0d89004e0ed88d8801f004c1ba8e7b002201040e381b5043e242c46c800f0a1e0ef41a2867303be23f411a8935196224cc1a3853306850d1e45483f112650d0e485850f080200e41a189330aae190c2cb89370a8a355a1a1c24d0b29087e008809b83c6235a009c343124500460e384011176026c18683010026146473d887f00321b541218011068608c4479891711ea087a008c013013639ec43f86d5040e241428c81c7080222ec0da857f187a2454449850f077a004433b86c30c0e18142b388a3122d004e04d80131221087e1f888a48027004c490821f0686181c65089388687071c20088bb114d087e0e3840111760d0c486851f0afe31c410f88e6868714ac0e381b50a1a153c35e86750a22125c248848b092a238a009c88112422424009803318e2148c34e854906e62f94248849517b22f0a009cec7038e0ef428488d70a5e07840e381b5002619e45be4013836a004c33c81b5068610d447d86bb1171087e0ee88d0838f026c48e81c70ac6087c1a3838b12261114441438b9cf621fc1cf86d50a1607621a3c21f123a071c04d81b50c0e181433d89051226143c28c838b18ce08d445b8919068e19cc28385290a6e14e448b891b0aae165c321438b81360e2c5b188f90a7a077c469467b843e3ae21b8c02f1895087e04d8911043e32c4493421f923a0dc410f86b3110219160fb88fa843f1afc359852b038e14240da867b0d7a19d43b082350c8a215c43e888900220d1c437821f10e5215e11a8675038e14240da81e311a2237c0088347111e22cc10fc21f135108d6302860104691d8643c8645196519ee0e385090cf51afe359852b038e142404d81b5120a23a443f86bf0cf206d40088893043e19fc5d4891905560d1c45b46bf83ee23e2359c09b088a24420ecc01909220c1c6d281d900b91116248830708890dc648e81c70ac60dd4305801900660e5474480e70a163aec1b881b88c8b124424a8b388c17) (q (ReplayFast.packedGroup 6 0x15c0a68baf0bce06021e2cc69078923f62598b4691f3015c0be48f789b6334247ac73704ce1fb21bac27b06e915a61e58ba316b510ae25c85b31d86112c66b842b0ad2141a479c5d7185201ba478c1130bad23be26b8159033d19ce339849891db0c9c6ba48eb81d6080403748e991d226240ea8a3091d3074c0ef896291cf09e4677425f83f6097a472c3031645238e31e857e91c3037c4a348df831e064417d8485033d23762e88d8691b7105c07c48d9896e2ec246bceb712ca0af246ac31f1abd234e60f864089f313e44b58a2303c6293a468c4a11986322a451c33b1145233e70d84bd16822bfa466c69d1d59232e31f8c2a919306bc32d48c79d6a39520ecc1d9033d03fe00b8453001a03fc237457b8a0a15ea462c525112912ae01680e51869120e25583af0905230e1938de88d7f06740cd84850d7d167e002800102bd086e007821a8acf10142cf45098a12159a460c2e51c75110e2468442917f12c4676415385de054a39dc4bb0e750dc600b837087db136c1f648bd82ea247a357c00f188d18be31e862e87a30f4435745618ada158245dc00f118521d60078874916f003c46248b59bd635fa459c5471c1504be1f4812e8de7133c37945279d1e149a458c31f1d610a6618d8298915f13346e1429d801e0a720e2c2ed038922b626e8e949157003c61648a985e239a2111c2230dd2307a453cdb71a39036e06d8c3f07e9142e20d8b8a83a3142c0e881e712dd22962da8b1c9147135431848a185de38ba44fc6371949227626b819e90ef135c67341d783ae21da44dc2791c812266265862687df130c1f748978dd62f12449c41b174d224651a8a810412274a447c50b12f60754528488b911626240b68952911705c40b589f482c727a40b1816912b122261808192910f12cc664487f896233da43ec63d04b90b6e25a863f194d054e0a982da90f718fc666473b8b662bfa06ac4d91c99033620a84f28177102439d40b7816e02ec06a8949019a26d243cc9b10e1921ce1fa8b5501b5188e00380010c4519b62fe84a70cd921c619c8b9c90df1334205836107fd215e2c28a9290ab0ab45e24813867202b40cd434789ba0d1a406c3390da9089e31e82268c47135c5f680ab033916a60d08deb1ae50fb6218815708dd0fae2ff83eb07da19b4375862284ab07ec12a8b1f0b5208aa3b0c2f102fd1cce26b86708dab135c5ce8b01033d089e25b8d028437086c113830e809f0154027800c8d8b019400e8b008d87068435fc2fb032916ae19285ab0b622cdc35ec56b0a0d18be2e9862e8d7700e41b644f18ab215042834457884e131c22d42a989a62fba0a7c4b3083213c20a2c145029e09f2015c02b08ae0aa2359c02107ba0d74290861e8d5f156c03483b48cff0dbc28083b48cf7039c6d24679894e2e6a148c01b06ad00c601882910c1723ec00781ed11910b66624806085232484497860b0cf2179401885eb052214a447d81d311ad0a46007830b06020ae41868497060e122c300853d1b8a377c6a3855504660b6428b845307ce0a4449188130f6a15944064679910200c400788c903d623ea305c0310a5223ac0f288fa89ef005c01780fb02be2ecc09c4291801e13dc46388cb052222c227bc8bd051e0a4c45a40378a7a377a018c679006e3b1401b860b04c21244183819f00620c3418384f6806f00dc47544f7859a05dc6c684f700c100de29481d711ae124418381a1033e00dc1238d488cf324842f8892e8cef07440f388768ceb003c46688c503aa21e2339c0ff1632191617d81928c87009c61f8c51188918b6098855484fb01f413e45d7810a2fe20b1c9e9129e058c4ab45a98a3e350a2cfc40910a916560fd859487e702b469642f7899e17fc213849d09ca1aac37386950c4a188c22c82f707e5165e0fd826b04b5165619c8c948b0f136c04b457f89aa18b22a7c48b092213c22a1c31b031514ce31b8cf483e314cc5168a3503e2259a299c533131a079c54045339d7e07944c144f992d607540f78a7683d32c8427c81e503d2074452d44f989f2074c515452f8d5e1392296c9a103aa29aa295c3310b0a029465a4529801e2322288cb2519e9143e2538427021e2e6a286c00f0455142e50c8a2503b6258227cca5103ae29fa04bc0ad012d13de05689c688eb02b460f447386c20fda12ec33d04b911160528e3e886b0cd40a58c6087eb16ec6be43f1850e2e420cbc4c1011a065a1f7c327032d0e6619e8d2487171304684437586420aea1a3c33d18b10d0e26d8e8485af015c0c142c78992101435842ad96d2139205cc0b9128602fc4db40b9819602e44a6423b88362e9211cc4d308d501060208a88846b134c236420f9516289c10789c4843f135c25b84ee83eb177c05041dd867234920ecc4850325071e56383f513c506d61fa8a98823b08244ec40d7950e0dec544409b86c224ea04bc3390341018e19c819e80bf195c6b34059802a367a020ca9b08ae282a009c4fb1a81004600880d7018a252a008c9e1017e25fa007c011123a003c71080130b76003c7108013055a23ec0208c6e8027003c7108c3f0026149444a848b092a113c5258c6f18ea105c04b82f10e65004e007801318de0e64490800f002631bc1cc839b156a191443d81e110ee151c2fb401391f6003c009804187320e6c49081f71101004e0078e210602) (ReplayFast.packedGroup 6 0x175619785d48e1f161438748a191420722167cc5b059e0b34238498980360d7230acab509f1152e1b285510a951756198870e8b4316844c4454b8baa152a061c9e1018625fa147c4c919950a36147828c8ad718542b58c8c8a27144c716461f83c2294a0fec1fd00dd164e5ff85930c3d287e017803319a125ce1eb822e8bc7172c2f1461994fa2a540f08a548bc717542f1861891d323a44b981eb03be287a474c8e914b118b62ea862c8c3315c430c4b5798c611aa5a4c4fb18612d1e62e84709673372c235497391d225ca1eec3a7156e0f741164a2b801a28ac03745ab83fa16aa326c83b0c6e20f214ac2950c9a1ad259bc797164b069c3b14b2390a218dc4274b21903620641a08816963f151429c83a88a4f0d5429085268ab710a4235803d06c514d626483af080a0fe2015c535005504f62ad813c9637128c24e87a49633398c53bc5d514ed240e0a684db120517ce2df85f28df70d3c1d346f78dee1c0437d810b0e392c0e202873e960310143a04aff8aba2bee03683b495eb104c41c4153828e2d2c0a94af3890e31522b6c5730ada141a55bc243156b38841d34aa184ce1fba15dc5df0bce0aea150c00f0541262e198898a9537056c69b86cd00dd2a662a885530a0d2a2e217846e950319fc24c4a7f9a76158253bc4291c36258c1a88ebc94eb213c645884094e712240374139946a2d2409c4a2b80fe28aa533c83b1066322c3ff4a51860a37ac3664a4f89b60ce40d0819f02ae36a232ac5e31a150d9e00683670bce1952207c40f16e92626366830e8cab00340278d1689eb136c6998a6b06462bf427a833903f606840cf80af131234dc04889df031e1954011848b04660c3c6448c80928b0cc44bd489b804608ca27ac4f50e691d8619184bd0caa25840c945ab80fe01bc24486548a370b9444d44f589ea29ac69983991a563414527851b0ec218d427185ab0bc6342c47ac7390c6e1cda3b0ca6b15fa146c69580a31a4a0cac1cc87110e7225ec397451b94d6293c2e08d2b1a6634143b089430732146c31a84e30b56178c68588f510a61fbc4118843101207042d38a7291eb18dc3f6882111ea25122d5c9f51a56053426d8dd9030205445288113001a019432a848708da30dc1ca8adf15520784533451b949e27d4695839909be146c2f38dd902a2044c00680651662190228dca4f0b9627d43b08d2b029a250c19184db0b5637640c08151022600340328b310caa121c2368c370bf6315c2df851b1729293e4fa8d2b029a11c41f68baf0072121c00680650ca916ae4fa8d2b1a6634140a684db149e130c5968b311a162de42d5811300fe178c2f7854b00720032527cd2b1a6634141cc8a4f0fde208c0e08a74949f1d84692830512862bf41918a77149e29fc2f18e19175e146c21785be949f2bf43b08a77128634ac69980a304c22a0440c87e50382293a53fca8110761f9453f883295032a044d887ec9503104c26589b111a21f9a53fc267154129de3ff89b10fb529ae39a8a5b83521e5a528c18102fe005c6d24a4f8b0a2c0c5e2457b861e03f464088c309fe15ea51ac009000204e2518c41506920e8a516c325195128ae048800c8b6318e42d880a11ad21af62e485888ae315c435e4a27867207ec19189f503b224a46d48bed1be606820ecc1430226076211fc1c1047d289625984e7082a2452511c5f505aa17ea4a2c1c11bb503664eb80d91289286617d8db680b301645c34a0b925212340898c1687c70d2c1f149f5864639ba10ecb251915085610a821d061d27be2c78d86920f12dc48347a9978a1ea24f4cbc510d9278e0fe81588c23129c2d3861093a712cc20a8cda936f0c7c00e49b59b52300a4d8cb8f0d122f12141cb1f04560954141821a935309ec0e549a186723a5c438401d896e32140c9801d131b0cd447780651739262659686c51661260e6478d3492f716142028cba8a7f14fc5e08cfa85a3175c168496f869634ba4b5c4b904fa0d4c60849678a8a0dcc5b38965807230124b1c5d50b96141a2edc3370bb618ca2adc55b166d03560a680d492c30634096894b0d8a35cc01c88f692b3136c69b81a292af16ec6bd494d8102024c006494395f60bec6924223867a088a21ecb810879245e1c5808d0982245a46fc94311bd252e26d8429097a06740d086c31a6e0c1c5eb49498646333a46fc14d1a4a34ac46f830305f602ac0c989ef0bad24e626d8933033a24e43614943823e044c4998d2a927f24cc0ce493980f234da3b0c14d02421d8249bc43102ae046460c46bf95f6347417e82fb010a01e465c893317da066a31dc9330d7d10e621c8b810c7524d6760860e922f397c089819505f624cc0cd86c30292245c5f6493381562faa497cd2d123a2faa495c12315f6397c68e82fd010232e45f6800d05f637340cd4929867236a40cd492797da2ef248fc91d066a12f40cd81a102aa123c2eb88f30d5124760558d2292371acc60f46a996821aa248bc48f11e51ace055891687df0c9c26186b307de0094224835d0a3a230a1bac2ed06e924665de8b31165a1b1460f48ad983e31f44564917814e2d041c5444d967e00341a9844c922b00c424c491386d60db427d800106b1243e1ac8bb8921700f41b749098a8a0b02483c323168a01fc0c980911019241620f8bf492072ebc23685d50581240631e80a091ff))) (q (ReplayFast.packedGroup 6 0xbbc0e5495b8502045c66c416782ce05c40b4895a82cf263c0b38a0c94570bbc3694a25884e174a18cc417063106f66b480a10b92353435c8de4836f06f40db83e693e7015c20b80f493c706045b385f68bb72f242ed497d85d625f2344ce650d1211ca481c9031a55277e1d785850d41201e1d788068fff1614379476b967e05f231dc26b03f61daa045c08b126618ec0a487fe9387047c0c849a9875e1a862ff84270d4239924bec3351351184e3098dfa8ed70fcc19c876a866f0cdc725491f822a060a470c04b0019211e43982f100ae2c2229fc639064a14fa08ac115024a0032351c4cd0d45205e31a8c9e87df135c5de833d0c5e21f44f9415b973a2e7c606830502b6055c1f74807899a3462239c4cd075e100c23943d189b60f4202fc185193a109c02f466d8962113a22ec66d08b91ec617f82011b311b2e365836a8ecb0c7c6b08119032b175c0ca475d98ea08ca365c6bb0d951cde1b08cbc8d9715045a582588d630eac29d83a28cb729e453d83bf13850aee3b2875c85070c7c301833d09ba0a0c5de8deb183e36442cf865b1d0236bc03580a10576361a354cbbd123a307c0aa85d70d9624ca0ffc1ff10711a4e37886a50d1b0ac427245d3994a05044be45b1978a1f92132c201001907fe0ff863500b61b44132832719f2342c4228ca90ac616945968b31021201c425ec49f1082109c237c46f087509960ff86d10e7618d426f87611ad21704050858300b621146ee84dd067a180c24f884f103e05040d58c1f177a37ac39a80a315fe029c2cf8283116a01ac25e8df71d0221043468265100914fe2d8833d014235a45de853f1a9a04046e4445d8d2e11722d5c361102d16a60a085c51629056648e891f014e35cc3548b4105fa02142eb815919b111be470869284cb169c13242e5863a0cd4176827b19c6384c15c8dc91b8e0a842e687b085070c8c04588068447137419e8db1183d07fe0d58283034e07fc48c879683ff07fc1118709058e1cda111c05b050607fc23785a9098e307c05184dd067a37ac5de849f014e1cec27286ab0d5a1a1c36e828f0b06361c0508def0bbe174c2cf85ab04463a6444586b101ce0b9455445a98f8a0b1c423446f834e1dbc163879883ff07fc39a82830da2277c18e808b0446063a0ffc28300b61b4419181ff108a1c6419e84dd123216a439b850f0e6107fe141849f00b607fc60f80a30e76174c6c3858308dd201e5de8c1f0b3e1ba40c741ff81160c8c5de8e790b3e07fa199c2010665143618e81fb0a1a2c423d8c9e318651ac63d886b1100d0a0e141872b83561cd21bac5b506e91c1e35586ad0dce1b74652870719ea1caa4bec5c519d10a0e42886d100b6132c141881f108a32942e288c102821bb440286471b022c5442042838da21cec48e84cb12fa1fac0568813050605543e485d70d622cc4427497d893e25ee202885492c310143bac5c505ed1dae0568dff1025168e6528bc50ee9016e02d876b00b606ac2d1873e80b7016c3b147898c6a09743b046378f9a18dc3e547658df2360c3b2405b880a016c52781ab034e168c27a84df08421c0c69c857d10f22b822d1c4db012e016a217c42f0b450cce1998b8485070ccc19181fb011609ac14185968edb1db467a878892970d34228493981462512477ccf50aca01dc4c148e18d0634d2469c585038229c2463c3310bfe39ca386c74d19ea1c320ffcb89031d06ce6728571046208bc0ff86cd0366141a2c9c0250b25178e19285e28fff1b3451544838c6a2892168c00505a10b3e2fe848283930b3c0e4428f880a0a3a05dc40d01750ac62068b0285430ac415047db866a23ba3b0cb2310951d5e01688e08887125422143eb89a20faa27bc17309ed016e02d873b880a20e22d5c82119ea1eda261c58510a10f4669b819e818f136c214852f189a02ac07186a880b72cdc1e884df1a66031c31a805b0ec6130c320452f897a136c4a580850d85130e05b8d3309b63a0c46e833d183e2ef42c18deb0146029c0ab85d70d5211bc40c883b0ffe146c419446f89920a3c324852e818f0f44741825d018e1f9441e864d0e75031e1e88b3704ba11bc0d58e830b56031c12e84c309961d5c73c873b0fda1ac43d74757816e132c39d87ed0fce23443ed473b899621522d5c3d11645130e0d58d330e72208c42984c9016e2c8c404851b108639e435887cc816f136c49b80b7010a01e44998d37033902de26d89370d9618ec69b8933016d11be69984db0eba1d5c3ad87650ece0cb41d784c90c6e1614313852b12f61bac37c80a30dba06840ce8cf505f6055c0ad87550bae1d842d5818f0ebe36bc645875887df339411843d18c02136c6998b3709862cc469c83ef00b601e449c8d370ce610c41e888c30bbe11ba1f7cb31064e130c1f78cab195213d446346d1834e1e5a365c31f0256063a1f7c4db0c0233e42618b311a720f44339893880b71cd402d84f50c6a35e40d588ed0eaa1d743ab86cb0ec9031e27a872f0e6e1ce47518708816f06841828a730d85016e6bc8735183e016c05b84f51756137c21084f504e2031a05bc4df0c821cd426f842109ea09c420680b70da21cec1f746d187460eac36885f104c625f202dcd7909ea234c193805b09ea294c39a473b92c21cea529c4df084209c42b389e480b7130c69c81951c22016a469c4df11a5) (q (ReplayFast.packedGroup 6 0x16c0ee826508ea204c05683f300de04fc0a4814317da09f404480f508021e5c03e8801108620fc40d827905c60bd203ec4c900fa04940e1c6ab09c9049637386950565036e652884480fb016c40488230f9a09e40888313035a0b8c14a8b7480b7016c251849d093e01f406d81ff0ea636043b440db81b6360402d84a309421e64144807d02420bac2c3847501b6360402d84a308f211dc26f85bd04aa1e043a8879b0ba61e4a06dc07d00b62c6c46a82ea80fb036c02d849b161e2c6a02dc125038635e417581ff0eaa016c48c82ba80b7070c09282eb00b621140ff87551af2360415e807d05750bae6bc8d810512048409788b10bba131426e80b11a46211415e81ab0e721c8c5128730857b1be43b3875b06661d7a0e1c125038616e2044c089082e014c07a41c3824a235459b41258512070c090826510260524178812500de247a159c845194a16ac22b412589be070c1448121039a0bc440981430292025c24883f3015a11d413283391a4a19040c18125022a080415985f5165222cc6d642838f561e8a0e6c2f11026052404b848507e602b423a85b51c1e004c5a68e15039a23920e1c1c307d23404587848505e20a24090833906ea06820e1c2f10512048406d81c3097e307c7578125057a0064342427f83521e4212dc12500aa060a0e1c28902420ce469282eb038609ec4228283055a10343a641c3851204840e185b506420ce469282f104ea096c05780b10d0a0454176425b8672096c13f85950bed0ab626382ad144118de5ec8bbf074d0dd65da86848507211413d82830f4a1c0c40f8333881a1dd2141c4c703521ca43a18283113d09ee31b87ac83870bc4190860106ea09ec0e183330229099640981490286025c24783f3015a0ce40288bed11d609922d7c275138d12fe2d784be8d0b02bc058891e85d709ec0a582eb038634b4057811502fd0ace1598be68a3f06841008b9685db0af400c81b9189e13fc2fb40a98eda1e1203ec5b511860c8413d82ed0572147c176827b0b6a0c84342406f840202a41d9807d00dd151e34e8ddf0a8e11c2458c4c10b0222c22dcc1ff0ec512fe2dc84bf0b120282454cb0517a922961bf8ad28187295c06189e48c27121c670427f867237fc0cd425b89fe1a14184827f1baa096a2cac30905fe3a9434244bf8b7216bc2ef859484ab0bb413d82550c820c8425f86131c1d0fae2e083ea84cb09944e345958b12361a12ac0ad067209ac0fd831d0b2a023c6ca825490df00f41a245dd867224dc6908da91806256227fc4ff09f61772423c409105d1ea602888e08e23132c20488548da3015c46d46b3881a1c42156c2ad1949048609087ea8d533294141c5c50dda191c1f541bd89ba06f2111cd5d1a4e0a3a0c7c9391a55046e0ac86b30236066c6f180f4819f27d419181d90d6e37ac0678a510b42063c1878d8717923202090c8050242088c3548282868b259c6118d868507088c09084dd067a36ec53542238242088c3b1834505061b421a2c0b70da1088e09084dd067a307c5de8deb044639441a2815f14660c7c6bc434580b6368c6bc412196060484428897d019221bc4238d31068a18d439d87a890df137c1a286410c6a0324698897d13de229406d884510821d3c376864707d6171440f47a99d5221143c6c2ad0e9f329440f434592fa16442c283450e76193457b4345819222a41a2879709460614698874f108a21042c288391352207a3a7cd3110aa19363d48b2287d7128c0c2842705ee0fac22c463783521d3a090cb03024217360d48734886b2c7c2ee421188121392090c1210f2e0bc468883e902f623d43268637086a084442944359a2218dc1f482410c990486090879b0dfe173427a84350f261e0465286ef0c921e345c7878e8f1b10d43c08ca50dde19242e28585081a029417b886f0f22255c3c645cd960e1dba090c1211ac2121418f82f102f617346dd4b03964a25243b181ff13df23543cb47a9897e1ea24a4c72b0ec5081624b8204837b18e425f81bc85bb0ca4035408b92920b744fa81130912022a4b5c0ab014e32e459f896b1265171e1f388ad0b8d1aa619e84dd0d511f8e3fd8ca50fc522a606d831d11511ea631a8cab16451aa660f8bbd1bd6029c08a8bed00a23a6a141c6a905050f8e20b80ab126609f41f147a18b461ea22e4c431126514463d485110f410d165878d01010a01e41a240c981920494064814d00a205f2282c5c5194a32446ae4347977a050c60f839909ba180c260892b068e01b424c84330a0614142e489ee8b9b0c0c7064435863a0bc419a827b086a371c6e485cc91530bc42dd88a9198e17ec2fa827f1c4505ee0908d011ac2024403f848517da067470f817a8e4f1d1c652872685170fa46398d0080d7180c19e80a11ad2307c0358bbc842712bc2fe831300ee084c67a86db0dca19ac325828a889b12e42264145828a256c13e42138aca01dc1098cf4836f2ea40db429b9916169c088829a956b2f0427d8b2e8a5f1acc2974aa985fa041a53dc0e9183d01ae0358e7094f3039460f493d927a2662539c02506b129be4d28aed03c629ba026c053009a0032538c0fb170516a62d48a5999223992529c0e1183d1d76747875c819334ac0648932868b2fb42438485033e067418180ab068a24ca2d4c4cf0b511a262c286888fff0c4c0fc87fe941b) (ReplayFast.packedGroup 6 0x29c0a2895b036e003459f80511c9d04f62a2813c84cb3494695830312d50656015819504ca01bc090891710a22f143758799030a1f2c463882084cb01bc3fc419580560654132884504fb10a44814265805601bc2c88121122e131c132827d052e11ec251878b0f062f142c284090e6d0a5e4168711104909f63e481f9062621442c289250de50996015806f0fd506562d9805706320d2420b86b10ade10aa037c097102601bc246814902861132015c84104fa00ac0ca821d177a04fc60f80a30732246442282650242131c24e840d031e0ab2132c02b032a0e6414b8845177a087409f8c1f0146127413242978056065448c83991b6a09f409082bb067a13746f58bbd0286307c49982d10622047c028886b1916169c370866103060b843e2829710390aee263802b032a2ef460f827d0242127410e813f014624640c7873b055b234441d427d805606541cc8475108a087448c82b1177a04fc24e84c709ca1ab436e8c1f0146016c0c78a66843b245c14a8346832b21440ca827d043a0ab20cac21d032a1d0a156c7e7160e1f0a13ec21d00560a540ca81dd108a016c04e885d055a0b1c15d831704fa0af416f82eb194a1bac36e893485d7360c3dc42df852a20ca163c195043a00ac02d809d10c90af60ca821d00560a5402d809d055a0774422870b0e7a1d1429986db0dce09f439342bb8e3a1ecc4058d83101d0ab63a388690fa6360c42f409d852a027210ec1950056214415682c705da0874422802b1a56349417d8d97090e028c699898b0242132c5d785c10c4a1bac36e8c8b00b60aec3f689b114cd0aee38b89450e81087616f8121057a0aec19a8b01043a0baa176c2ed0056065415688ed1a562114596810916620b1c428840d084e132c24e84df09ca1ab4347843b0b4a230c72c8d8f04c62a3a176c02b032a0ab44768d2b108a34b416388510996127434982eb8baa32943878898858f0ab442881950056077442284cb093a09f4158878c84fb1adc0a582ef04fa121408f8e6703210af621382bd058e2c0464586790db604243738ca5080a1c941778e5a858f0af4265849d09ca23443a0870705ee1adc0a58d2d05de17042428e351b2d0af602d87050e360b1c39042ad855a00ac4288195057a0a5416fc121081a132c24e88d110aa1fb215ec29509be0aca15dc4cb093a234442a87168567164413182710c822a7c2c28714855b00ac72f8851032a2cb45988113010225345f682ad108a34ac0168039166611c46788654855b132c2138735165a04245988295093a098c138840d09ca1ab4347843b0b4a230c1ec8a8e852b397c14a8143136a2fb214ac3391252067c08981d9091a2aa204ec3390c022cb469c8b311cba0c9c04e82010af509fe084867884fb1adc0a58a0a83971fa40e587de832b065442042778f9a25ec3e041958056065446f8844832b127401581950992245c13b827d104625ec40c427d893a132448b8851194a1bc4352873b09c909de015819504aa1f7c0158255122e072e3f789610fc9065612a86b7123a0cd4177848503960bf4140819484ab025c40980ad090a123c0a481430bae23cc4e1800c80eb01d43cd42458f42168c3bd4089866a022206dc6b7091e12140a5891d125e09f40288bb707c101f642180db1035017e02889328057017c015825500be00ac13f8700805700ac5de813f183e028c1cc805f00fa1e7c12281a90e920996263818f0e5d0916122802b8056017c3d2825583521cc2015c05f005601f43cf81a900b609ec38487190e5e132c64e86510d5a1a32015c05f005609ec37f80758ede2c1c3bb402b83ba2114264805f00fa1e7c3c78427013e09ec37f876f056217fc03a83af05ee139415685c50b861aac696814b0d0e1a7c05188af0a6a00ac446405f80be2102109c1f9065a084a02fc05f073201f43cf8255108a11d45de8c1f027e028c263818f1b6a2ef40908111084e19e40c2813f10321f043f2883b04f20cb431c8d690b82357434b892d05f1095602f8245873201f43cf87a709922ef409f8c1f01461e3c0c7c405075e139435586870d2a0ff46e88d5c80bf01f402f818f108620cc41f8d2b03ba028c4a287e6831f017c03e879f10ce216c263840510aa13943f386ab07e61b9c6f8405f80fa1e7c3cb805f10a2132c132818f1a5a34cc0518835128a1fa20c7c05b04aa061412282770f8a063c3d742779316132c0c28c9d0c9e195c37386251132170426585ff1276359c2128bae848b20643e082450fc9099602d825503ba20d43e28c9d080a194435684e484ab04840ee880280bf2144132805b04aa17fc263805f0e76215202fc7e500be1eba132c05b04aa17fc263881307e604fc282881900be1eda12ac4c702420fcc35487fc80fb2c6c03e4245918e225a03ec07d14d502260a5818103960144140892e80fb01f409080890f2e09141cc88410222213c2d38c8b0dc221143488b16848b01f404487eb0992048442883310b0a189c37586dd14e906fe5e483f0811301f43cb80890992061409082551a5a34cc0a5833501461fac42885ff0662161431386eb0dda1bbc323865d0f9207e417c824504ee211442081bf07d60b7a12ac4c9024206143f582651a4a0cac428858504aa189a132c8510fd6061409282558dd61f24463881e824b1d3c4f44089977a0e640a181bc80fb))))) (q (q (q (ReplayFast.packedGroup 6 0x251441d412784f20a5a045c00501161e5a07ec12706a60514014807501fa086a0bdcd6f02f5081618a829a840731dc3ae4201894e239a0ffc00f042907e62f385e283eb172c21741bf851204820cac16103fd0476300856a822f0f4c2b4410182ae2a6a07fc0050a7e00142ba808f0c3a2c7426f8be9099217b42ef8089020203fc4208845103e1aa442840ff829a34ac59984db02a205fc05380fe8203015c16b89f3030203ec1f140d58c760482058c025030502a60548e7d041a26fa054ca49023a2a5a035c84f11a22102033cba3027500ae4dc829313ad007e4fe829315c90016002833d09ba02a40158067114e007a033c0050056019c0918eaf1a3a00840df40678056001406a806701520ac426f8421032a02c401580af167e016c08b8329000a0cf41a2806b03ea01540278bed04ea32e44ad82850612162c6cd8101129616220fac0b1015e2cfc19e8603030634bc6f7834f069a09440068e450b1101ae058802b015e2cfc002806b1d5e006c0dfc451020304047158d8680d702c401580af167e0014054805b03060ca403585f11d221cb208bc0a9000a019c26f84210562045a0cacc1f0009045e31c8ae680cf00ac054800509ba0cf408b80d500cd045e68e82951b6d040671581f480eb372c59e406780ea0014033805b022e0ca40548bbd067a180c0808db280eb00140338967022e016c19480a9000a0cf426e86030056137c5de84b90292050c080807504060c3c2498201167e2fb41a984510bc2381c72483df002a380a033c11701520014015805b09be06546c38329067a180c55a8bc900ce052c6028e511b6a0a1a0a5c14b1c49019e187820500ce39220cac0051b0e00ac71581451d5d045e00286b9005501d625c849907661132002c075005600140548845128606a40ee819480eb01d405482b100ea00ac00280a9108a136c0a683630b8210a4236835f022e132c69580a31a4a077419586250dde19241ff85850a6a1c4a08bc0a9000a2114015894304f501d60158005108a12e426d814d085211b41b18b190c0e0ec436c4005815200ac26f8005003e33cc320807508421f242be883908262ba405dc565109d01d600f802b1a3a01c46798005015221e439f89830e19007e3cb81a901521cd2002c02b12560014054807503521c8c19a814b04f600ac26f82ef003e045c1318271056616cc05d4075800a00ac05484df0e061e0403a814b05de007c08b40fd9ac603f459e40058152173400240bb89be36ac0cf819b091a2e8475e8e4906920f5405d8a8e800b02a4002819580ea1bfa08bc929022e05fa00fc0030002049c1a98bd31cea108c00a8c12800b00ac16180a900b6137c0ca85b317d20ca4002801f1252002408b842d02fa382402e401f8672050c5f68da90b3a147a002c05b005616cc19485b70b5a0ce425c80a909be000c0028001024e0d4c226859d142e12342498203061e06842bc824f07be372c211801f002a2a6427c419580560b0c22a8145032a06fc4948117085a2f420dfc3390286356c6d48bd1091a06820cac02b028a0654494811702f906560158145067202a4161814902862fb46d482010b5d0516093835308a104f65de8c1f014e2fb402884750d7e04f2054c0a9177a307c0538bed00a211d401586bf00b604f65de8143067a13746f58db5183e180c73a813d065206fc6f7413d8c7202846c585591c6502a60548195027a051401582110d7e022441387bb11de1e1a054c0a9027a06540a28089105223bc3de40a9827a07e40ca81450056182435f80890f1602a436d86e70b4507e60fc8195805608440a2813d032a091409086bf04ca084c3ea832f0996218467a86db0dce24ec3134213830a1f5c43182130fe909963b885110ef509160ca8264842334ac05580a7167e053447c827c827b04f4108408987e60222108c1f90112207a0fcc3f3103d04f6015819503f21f2c09e87c483f3065442884cb03f20cbc0158245030a099410888c70dd618942e08e27108908463f48d25085209f447f82110fd909962c38844848b065401586bf0f3204f43c9421185f632a20fcc05b0242161c401413d89b634940a6842908da2ebc13e88ff0c0212ec17d813d093106560a2802b0d7e131c0ca81f90ede128c13b41f980561afc0ca832d046e048413c8851194a1bac2ff82f9030a1e5a0cac8510fd6065413c8ca50dda19942e2832f102604fc0dbc2e30595065602d880481130bbc044414580b600ac0a28195036e20ac0fc8917005601bc0908195036e21b4198893b11321bac3ea88c7030a1e9a0fcc02b036e065403787f2836f09f420b8264832b0654015805b028a207a0cac02b122e016c0378145032a048418b81b703f208440c284a1194a1bac36e88c71616183c2d285630632091214bc2e30591091638887ce8423115425082450dd61b74307860d0ac6169418c87110f3907e6015891700b601bc0a2819502420c5c0db81f90fc6128437586f10dba1a94585860f0b4a158c18c84c704221fc20fcc4c708aa128412286eb0de21b74352860f0c1a158c2d2831904221de20dbc05b00560514416802b00b605140ca81b700de048414b87d9065a09e40c284c7062e12842fe81f905f219ac35686db1616183c2d285630632084442c4297922e1eb20dbc02b00de1fea0a2c4b90d6e34b448e814b091e) (ReplayFast.packedGroup 6 0x17440448919012e2ef460f88dd15fa0e2c0ab8ab516b60f8c2e340898ba2136430184290d9e11ac1d883b30ab6233c5a085411d26065a033c01300e2017c260808d003e0a2426e833d1232246c04b8bbd183e37ac57e838b10de03ec5c4815f16b6005c01180670bb62ad421983e30c3634ec53d858f015225e475587be80e3252419e84dd0512180c0098005144e033a035c06b002718d403880131646023c6fe88048027023c0388013100a048426e84bf025e16e41788a270516307a038c089002602743e484f5108a18d45918a2d1082109c30e8ea9011620e40d487971a1633e42d28563165a2cc4084807108dd027604e87630356022a04ec089040e2c8c26f8289002618d404580ad0f2e33e404e827104c62cc46c7859110a21fac2068856815b06a4045408981122464047ca5b0117004c39a40898c060a2400986350e6a06ac0d487630f2e13746b480a1067a377460f821d011238c441c857d0f9202ec1348a9681130c8c6f589f503b21682037cba9190e0642009c0130ec616e403781a71a1e1e5a009c01303ba022c00980891a56207c682859110a2234c3f5408b802618d412e401380262112037c4df00261e24422401381161e5c592801301fe2c8c06a863b011e049c402401381fe2c8c06a863506720fcc31d80ad1026052407a88411c6632a403782ff00262d346d640f581aa03fc1f9881f04f221442e2832f102604fc17180f481ff11d406a40f5966a357206ac0d501162cda06ac089103e1fac0458797030a138406a84c70c6a03d430e853f145a20e442889df108103d604587970242138c06a86350f9206143f5828908aa1ffc4288d690142307c5de813d0b82160c051813f028621046fb81bd0c9e327441c40d581161e5c59280f509be1d84263863509c636d406a8d690142307c5de85c10b06028c09f80ff103e1fac13c832d036d03d604584df0ec218d407a412785120734090412586da320c01c819a82372fb40ce410f821e1e4207fc6670cd2192434c8df481eb03d409040fd8ede06b43bf40f398120db401c80f281eb0a2416e408b811603d468785b881eb022c6878cf30c6a342c67c8b2d1662042403885630b4a12f441c408b81fa137c3b0891b01ea03f426f8761011606fc22a8635177a37741c5859f171103f62dc80f59646245c35f8839108218d45de8d690142307c09f85c10b06028c11140db8b4e10e204dc48107ed023e32688048117137c12a85b908ea343c3b0407d9abe0bec1c5808d023501ae687805e80cf137419b405f8b72007e002801f011e017c13580d50512019c03e808b183e2ef41cc833d14f629e405380ab17da03f44b784c9108e01aa045c067000a09ac26f85910c821fac2618af680fb0bbc19a8d2d141a03a414080da80cf03fc045401f80be022c00f805700ce307c5de83990146029c055813f10de2fb4264809a80cf019c02f801f0112015c00280d50e7609ac04584df0c8201f407a8d2b11422ccc05180e905c2084c10a852d040901f6002805f04d6022409280d480cf017c00f8057000a09ac192853f0b22019c6928d2b114209445998303060a03842a581f903ea0fb42b8889b1265019e02f8127000a09ac04480d50a7e01f40334127800a09ac04480d50a7e049610880f58fd601f64288845103e1614093401f800a035439d801f00fa1324035407d800a09ac29f807d1a56028c043c7eb10a2251441c407d800a14fc00f826b0116128c044806700fa214200fc4df000a107401880d505121cec1358089010e03d460f8bbd09ba0cf45298a79014e02ac0a18bed167e39d46f78bc915fe0a1c0ff8a45005210fc00f40f589be107439d85910fd619042618aea810f022410883250b66021c3ca824f043208946b180f5061e029c05581990ed5017e002863b00be022c00280d5183e2ef41cc833d1b6a0a2429f80a70156050c5f68ce500a203e420084c9024a03f4035412589922ef45f6886f027e307c05184df083a026e04d84a3107221140c7884081372cfc73a834f18be1bea02fc00500be023c36887eb10a2022c251807d8e2220ba02fc00500be0a2406a405f8b22001406a805f00ae022403e8d251a5608441288b3306060bec05180ab02120b840e482150a96026c1098201103d026e0fc81f507da06ca03ec0890e76022c25184c90fd6139435586e70249019e0e587e680bf022c0c380050062017c044809b00ce159c26480890116128c0028325010e070c373807d039604960928850810f01443ca84bb0b662ffc2258451091a10b46ad893e80cf137c20e84c90112001406a808b01f203dc03880a3010e08540e58c9b0c9e194437386ad024a086c207883080bf240c69580670862017a04dc00501aa022c11e805104ee159c18a827b013508f6018800501aa09ec045818700ce08f213dc98b0fde0cb4411423d8ace0c5404dc4c90946061427286ab0d6a1b9c343809b0435019e4818d251a56136c1088251090e124c21882fb060a02ac0338ce51cc1026e13d87ef10a6208c41888490bfa09e404d8473047a19ba13dc4c91132189449d8bc50b8a1f7a13bc9030b9234aa043c0f701f2029c055808717da1daa132c5850fd509460a6817c849f12ec227859308950916079822f00a206ea10dc5b11079026e29a809b051d085642187e7128a20ca109c8530fda)) (q (ReplayFast.packedGroup 6 0xe0c1bb8ad7178e2bba072c04901ca03ac078826b0b2201ec0d6889300a613cc0ca8ce70c7e17c40fe804d181a05540808be1169204bc1de83bf13b90126135859100f6012420080ef023a20bc27985f1075503be077811d870a269a077c1ad02ce100403d8cd500be09ac417889301de316c01d8b5f074903be0b380ef02d605c44fb8a5d01f604d409b81af03aa28da077c16712ee263c0b6895501f604d409b81af03a625a2024c26b0b222b8c1358591035a106c4178049134d03a6132885081c32acc0b48a1280f7017c26b807b01de03a420c841b173a06745cf8b55060a066419a820317fe12c4001859f085233f408e857680f7135c66a805f03662e9c276807b004a29c41ed8c0d01c2067a03dc07b09e617b42f8826b09ae06cc0de831d05ca0afc181819f173a33fc0db41bd89ae01ec27985f10366017c1798335033e2e7416681b781ca3a1a03dc8770366135c0d68ba7037a14740db807b014e06645ce41bd93120d74012888a836f06b40db81bd0fb506de0d681b7037b009400d888a836f148428b851d03662e942fb84ff1a6e0f4460680e181c206620d9c525004e2e4c5c541ad80be1d8a0cdc2e90eb1066617d8dd2831f0a4c402412f9066206441e85a91069045627d837280bf004c097841b09e618d40ca8cd50336063c31188770a1620e424384b511fe045440288410f2e213c42284cd00bd045617882d704b6060407d8115126633940fe412f84d6063c0cd801310ee20e4420882f068233543cb87eb025e2284515881f038206640d68804833304444f68b6f14bd04be135801310ee1fac422882f107233040978198835b0bc41db83410a4e2a8c4c881df03ee07ac52f8ac317e628ea0d5cc1f014e249a0d4c9331819066e009826b034e106420d84b10335069e00984b11715066e660827d171629ec41c87eb105e21140ccc8510d12207a0cbc4b10025063e07580e501e2004c0ca81fd0f52063c07d8c0c832b1224607419195e62ec20c7c0e501d601440258b4f01ca03ac028818f091207f45f6418f802603c45c541879a261d8a0bdcd3b0769043e08788048137171404d4147890e2e2a06bc0d712fd050e4bf8a8907022a52097cc1f014e2ef40a187a9193222b419e84d7025e18f43188d8b09fa0d545e78eaa823f188c26b84b711e2047c49986c2827b135c449412f8c7a325a093c5e5072d048e27d8e0082430a0c3b9411b8616003c15b40ff96922db207ac39d0dad037e03280df1c79026e26686290dda1bbc323864901361162067c4d311f9029626b8b9d189a1b52050c63d0aa6033c6b485e9047609cc2f080a1185e232c6c5855f067a087c05289d309aa13cc64b8c1f07de0e7c05e8e51030604ec1508db910f207c2052c553019e18f44e980f510fa028442285830fd620e405284cd088a1a2c32f8267047d03d6317881e819f18f406780d5867631fa067c6bd1a2902ee17d8c42815b0984448820b041a26ea054c4b71ac1017e25785fd030a017a04ec9c1031227aa03bc4af00ee33d42b283af0dc61b94341864b079232bc0c5405f8222109c64586db0dca1a7c325805f193501c65158395028d0016002884509a613042778d2b029a34940ee8e5105f601c4642408b800a2114695808b1a49021e00288450026134c25b84ef003e34ac0a68d2503ba394417d8c851b2e01c64a6803919e2054202dc93d00b62b7c1c28ac280b70e24759401f800a21144fa8afd002612dc5d88cdd000e002426984ef06ce107a002c013096e329c00282950026016c2f884b7000a007c3d88275000a115426b833910e2067c03389051cda22a40ba83a700422dda02dc013120a004c002805b00aa019e26b89a080b700140098183023e044c6d48870803f289c002c0051a2601c43ee8005096e344c038801f194e013c31a871f160e1ed200fc005044e344c0388814800b007c04382f102f6373c02d800507d2019c426408780e200144084071802601c40438123108101c600984b7194e18d4038842704fe021a04bcc0d033e022e17d8d96810f12dc26b8b771432064a038c01300d70b6c427404f97ea12dc65384d7064633745a28b4313ea01fc03580090292046c0278a51007206042f8827307b901ae57e841e80cf20dc12087c680bf129c2d383b9077610f4308405b800a1d2a00fc0050fed004e425800580262c940024013800a004c00f85cc800b1e5c02f80710b0e21140098005032a2bf402d880500d6001403880670026143c460884102b2207a02fc06700d61fac02f80130b22137c30486410b0a2bda038c72b000b1d8c0358797002600145138013000a2bf40458b43003e182427a88450242021c05280708117004c00f873480d701ac033879703561d8c05a805f0026137c0028afd15ea022c2c88421010e031413282731525021e02f8013010d023e17d819e8117004c513800480d71e5c427806b0e6902260fd831d0a1a232411540718d661fb403887e680fb14bc03e406790a2017e02f86030026019c02d84dd067a04845de8c1f0ce211d46df8b131b5213d40af82f1097e36f2033c05f00ce11d409040678026017c0338089000a1c640d587588113017c0908afd144e16e2033c77f03521c6202fc05f166e004c00f85cd00cd01c6263801311a1019e3cb805f8512004c038801f00be0234260806709b2) (q (ReplayFast.packedGroup 6 0x39a049c4b709ae024c4a683cd131a03ec0ab8645013102960098b7701f6029410f8012814b004c5bb8c8505f608fc17f84d7096e1b0c03f802f008601bc13a82c70416029409c42c78026010c03f8275047e00bc6d4820b0217010c0098275005e0b1c08581f0858f004c0178043074e02f413a87631152039c69982f2814b004c64282fb09ae12dc3618b77005e010c0528b41085202bc1368125074e2f6c4af4125824a08b211fcb5b08820292105c5f101ce1d8a0acc3cb004a111c74f40e794fa05c44bf402f81ce00bc1b8894716ed039e26b8c0d033e00b417d89b280ff004c142807f003a04bc2c882f3033603a4541407f825e0a1400984b7008601bc17d8b9f113a05641798d0500fe066c073888e82b32e7c05382fb113a0a1469981590fb60554042823f01f2106c20c86bb01ad02461e1883880ff1d8c142807f01f206340b7407f8eae13dc5bb404380260b4c5a2807f01220c8c25b81930daa0cf466a81b709ae0b1c3b189070086088c10542d399aa1cd2168c1bd0e690b2e25b84d705e60aac4af82c98be213ba163c75706e2067206ac53701a90b0e29b801301ab15545fd8bfd0262035215fc62f002509ce1398838857b01b403283e68577093c56d42b7957e26641278ace84b7096c54442b38c6a13a448a40d58afe035433e428394e6111c003c4fb0506001c1b742b190f6004a156c4b70ec90a864d2825d15a90a6e074859114050a665768ad504ce269211ac4d30d3a233411a4297852e265413b8aba852f099c1208990852b2694147cac504ee2bb2145c9a5158a093c56a428984de2b12143c81f01d2210442285a910a10a160978222850713f41a883b4850331dc14880f884ff176457941df83f2077a13dc86f12ca0d12080c1010cee19d2134c877002509861e5844684b725fc1278a86845b2a545438241151106f604480130ec602d410481a5120e1e5a0cdc19b05d206f20d7c0b5045e190c1044015802a369206ec1f91089034602780151b8101a6034827a818b00841eb8b86816b09a43e44089810e02d408380dd01a20314130801306721ccc43881dd015e135c033819f108a09fc3cb8269099a1f240fd8089063a06bc6f08021012a08b441c8563095a0ebc1e386810d0e0ff41fc858303f22cac31b825a84ff20143cb80b5020e004c660881f05c609e426b8339033e04fc0ee884501a20b6c427827f1082328c43f863505ea214213fcc9b0ca60a6213ec1f9132909ee1e683b484cb34f400941c18c5635620c4c065149e02ca0bbc8fd0025047626986ce813707e404d409d89a6027207ecad915ca04b456440e58962391a04ec46d090e33c464f404f802605dc0bc84d7181a067c17d80fd013a344c25b804f000a365a04ec09d01c9041e1048734813b05dc0098179013a03f626b819f0606303402880e71266051c083409d802633040bb84d7033e0ce46c68c0d177a05e407e873910461e6c3f78aa10382088c4f5809d022200545c38843175a369207ec013051205dc26b819f067230340e4801302ee135c0cf8339181a05e447e8055170e088c1328b79023a30e41318a2f031203f208ec30505f604720c4c19f067209945bc89f10312273213bc387105d011e023882e84e710444174271880620ba137c385105d09ae1c1882e84cf0e04417425d86fe20ba12ac37d105d093e1bd882e84830de4417412d86ee20ba08fc389105d013e483804e81b7129406d40a5825a0292089c113023d01f66b6807c834314ec0d04087816a021a08dc301023503d628b80f482b7133c35040498092056a11fc4b716ee005c58640ff838603fa0a1c51714e5035e41780d716ca050a11ec3ff08fe0fea11dc87d002508ae1b1842916ad088e137804904e508762e58a8a84370e7c10cc4f30025085620a80128427062437a4045808a20ba108c40b105d083e5c98bb0841b12cc009420b8b2203a44c2820984ce1faa102cbe31bc5080e0c1888b0ec5080631f801280b7016c1d5882e83fb003c5aa8c6f07961b3a0fcc361105d06861c98b62813306840cf88b501321b1444440999b22167c04c41f7841e07dc4de820b13a907de104820d1481017e1d4805f105d07d601e8c2283e33aac41741eb868220ba0efc46108fa117a0edc4270d45076621383af099a1172099ce430265073611380128397346c00941c9817a36920e1c2db002506fe139890704e9031e0638bb2837b0b9c3fe41b799aa007a0d9c8d9002506b65d8801282db0d64502835682d3051c009416789da004a09ac4d3002504be64c8012823b334c05d410f977a00d460f40e585e2201202fce9100be03944ca410b960a0dba080c8bb116e076c43a40f1896a004a056c0ad0cb103be4878bb9004a34f206cc8050216043a069c0d901a6267a075c2d304a618ca072c37d134501ee5228e7f133625c202fc38911490126009826b0092160c48080e88093012431e8a7b09e5014e05085cf11c5012626b804904d6164403d8ac6809309ac2c881ad19aa017c02480f101ca03ac029882f07060ddc0778ab9178e2a9a077c16d02d203bc2298a09178e27ea077ca15178e283a029c05f19aa06b4135859100920394449805301de280c5bd80e081df05b455940eb955a05b40b489ff142203ec00b8453112604d2072c04901e209ac2c88ae3009209ac2c880e5105e) (ReplayFast.packedGroup 6 0x21cc121822f03ee1f22029c05701fe0a140288c1b1082014c62781f70f8207ac0f28a3880a7004c02b80ff01aa0a1402780511836012c289822f017609142aa80530d5e165c037853901d22af45328add058a2c8203bc271107101ae0bf804f02f90136543827712fd012600984d3117e1794115403b8472004a010c013004218bc04940218026008409e803b009233f4100884e8077025c010c01310a204bc26b884101d200843b186b7103e00ec20d850b11fa051c279849b096e20e43cb88ff075e06140ad88448077004c026803b00d5013600984d700421d8c35b881f1082237c06489030f2e0b6c40284870952213c13c85a702220b8c40b8cb68043004c4208851025e1fac2c880e900422114026841b019e2ec42798839093612d425b8635109e1e5c5e2831b021a1bac32886dd0316183c1e08ae2809b004c010884502c201dc43d884e8043004c42884d1025e03a44208455084e0a1c48e8335113a2e7409f81550146029c4998021007607e4427845b0d361924686840104790086009845508360134010409780262114097813d012e1d8c2c880e9013207e440f891d06da2b5a04cc8510b8a05040748a5903bd025e009813d10a2133c09787eb0662135c35b8ce7174e207c41c84010b8a03a40fc83af195900ee0098845025e1fac428833109ae00ec04b87630d6e339c40f883901d209c404d409780261e5c4228841025e0a140b0810d012e247419a859101d20db444e8b9d03f2055454689fb126637e4011899703ce290a04bc12f050d00ee00988451082109c0978cd500761f2441c81eb01b620140c389b7050d01de00987631a66207c024884100ee1e5c25b80b7102e146c40240778092004c3b18841021a04bc43b883903d61644074829b16de2b1a024c013025e1fac42883310c12135c2588bb319fa10a4063881708021064159879701d220e42bb83ad063632d403b80a300921f22049c097109e08ec0494097854a004a049c0131202004c2fe8845183e028c0878583012e024c11380510f2e06142578099096212cc4208839075e076c200827100430084697409999ee004a04bc013183e029c0878bbd0c06135c2cf86e902be025c0818797096e0e2c0bd8672812f004c5de813f030a135c422863d10fe35a40a788410b82076441c4093825e06ac2c8408f82d62692005c0050016023c0098491092e125424584ef0566013c30386051532248444081ef0a51023e0098491092e125424584ef056618143038a990c162482005c491060e002c04780930236005c04b8b7b033d025e007830b0b760ae2049c0130922125c24a848b09de0acc047839b0016106c007830b1c3a3a74157844b1bf1023e44080130922122c27787630a5205c447d85f103de2482005c013092e1254248848b09de120c3b182b30836003c1868601011e002c04b88b9026604dc2bb82330c02024a04bc16b1101002e0098497092a124424584ef0ec60acc1cd800b142e036445c409392460694090400b80260c1c005408f8026125c24a8491091613bc24187630566106c0478093111617b445c844f0ded024e007830d0922122c3008495026604dc2bb823310f2248a047c0130922122c2778497092a0acc20d83070736023c45c800b9c52005c00586d4811f042450b86f6811b004c01886350a9d022e1d381f0810b241c009408190ea075c441407f9462004a03ec97f04ba2a22010c2850036008203cc2730e69008601080f880df0c7411880bb1d161b32036c0af1b41010e0fc8ad2805f07e4544401d94fa179c02040058026007401d8005003a2bf401d84c10086064c3538c8501022034131826d013200bc26b8bf516d610541eb8673129a13bc0368c0d007a096a036c039041607c2021c01d00762bf426b84c105f637ac0cf804301262e2a021c4d705f6067c18f8327173e0c0400e803b15fa130460a80fb047e2fd420a81bf00861604057806d057a098c367812316da0492021c01d00760b4400e803b05f60bfc5cf831f182a135c0cf80fb047e2fd420a8deb01661b5405280eb04ae0354085403b850a10640468d5f00fa245c1c580f905f6160400b86d4803b007400981b709ae12dc045811316ee064c042807917da023a00ec013003a0c7c64280a9023204ac0218285055a02dc66a89330352081401d806f00fe0aac4a0407f92ea3674474406f803a010c054812b023224cc14280b70352081407b841b055a00f46c080d6808701fc0df802f003a02a4095831f190a1d8c021806f01cd01fe0df802f003a02a409589b7063e321425b804300de025c6cb887119fe0b2a037c263173221c200ec0430026135c25b806f003a0a1409781cd00fe038c5988c8516ee1b0c17d80a30156029c44e86d5168204fc00b80f90802106c2be81391a6621140798839075e07e469481f70fa104e61798d0503360742071c01d002612dc042898d01c61d5c0768b9f181a13dc0c940e380260074042898d05e604bc02184b700de038c6068cff11d1038e25b80e31715026625b830706021b540c9401d8026089c021801d006b02d439a401d8086004c04b802f096e01bc3b1801d006a365c052818d0272026417982cd04ea257a09cc013005e12dc26b8043059209d40b7401d8086004c0178763173e21c400e826d05e6039a04bc4b709ae025a04cc04304ea)))) (q (q (ReplayFast.packedGroup 6 0x353c12d4031841a00c406780518c5a0b0c0a18135050a17c4111827500a20ce405e806d07a2025459c822111d101465a581a111d100c60a1805101c608ec018808b1696088c07f81dd050a09d457e822303f604d40318339024a01b41e8815d0242025417988ab005103fe2fb8469121202ba028c28500a2022c0968b4b056217b4111827512ba31e407f82a3067207fa028c5ef0bd6014463180fc828701743f0412f823204ba092c591049a039a090c29f026d006e010818300363702077c0eb034e0a42075c20d014d036606c8762819303ac0af40bf83f234a205ec24701cd02b60ce819f067202f2006c3b10766141c1b4800c812f04d404b408f84ea097c1114049811e02b4024825d15c10126024808f05422b42056c049011e0a844ce408f80920a64024828b18d62694010804915aa27640778a01017e03242f880ab011e02b2064c5170192048404c40bf809202fc56a40ef924602a405fc13501b902a60ac81428093012419f829500421cd429d82c113ce02fc4d24049829e2bb402480ef029e05446eb8b5100023a7c08e83cb015101260a78acd0a7601245a58a610aaa14640ea8a3c81df053c0a8804901de01e41448ac081df244c09a8153024a000c000836f0cfe13ec1aa843f01dd0546498890d0a2e38da024c14f132626bc28b853b00921bf41ac40498a2e22146eb8b5100020d6c08e83cb0091053e4d28151029d054e1418b6e82a315340a886df14dd054608f8ae1026a07f40f78a48829f153414741458042018203ec07d151d04c612d8c6302c904b64d68af104ee2b2a058cad701622b1a093cc83015d03f656582bb135903e654a897f04ce2a22025c04b154903d60268a9481cb2dfc3cb40798042107a02bc84500f2015a003c0f5122603e431a8031085204d40cb8499000e0d64539800101c903d65b2835505220d5c27d86fd00bd01c615b8071132204b44ca4091850a03d420f820d012203da058c24f134d02462f885eb01ea024414282750446107c29e85030672019c0ee819f028a36f442280b1029607fc0fc8067028a23a40b98841157627e421b8ad881eb140c14282190bd617c411182750136029c19c8067014a08340cf8dbd016201e40a580fd056e07fc0b98a45051a2012058ce9f01ea02c2090c20d06a902b60c180cb042501c615b825d04de2aea02ec13502ee005a025c071155d005e0a6801306be0174678817f002e04d40258da51a5501c61208aa280bb04d40258219019e083420f40138242053c03881690026240c2a683a106ca015409a8119015a04bc027804b149e05340e78d2b044606240984013826a053c038821902d2004c0938135009601741118735037a2a5202ec05500cd004e0a7807102320484056812f02d204d4027804b02a60174009801902a22f1c03c8a451556074c5344151843205a409a846b0bca2b4a0a7c04f02a234aa038c04f00e2005c6ec4071829a04d4025805d073e0e540278071029e2a92038c135009601c402e414f94c60784569407180e2151a090c135009604840548a1f1881048600d814f0a4a036c090414f826a012c0198a3f026a012c019804f154a04d4025803301ea07b45694033803600cc1c8805c80a318b40288b46828304d424984891a3e157423681c1012d04e62f2847081cb065c07280031501048e1088734822320e4203873481ff10a409c40ad836602a407f81ad015a044402d821902e6048c2ef814102e605e409a804b002e293c0ce88d71ca204ea0a0c1ad015203fc056811100b604d40b9827f02f2012c078820d169215f46a882291bbe04c639a88390112196c203861f1521044610c85e502d22eba07fc251009e3762076c5f1043102b601283da80ef0a1413a405783f22b3a029c09b0095014628a81310be9012e02b80510096014c03b867b1a560db2029c05100ae044403b867b009e0a140298a8914fa278405682c3036902b61168a9516aa07b4514405380a2015c088814f028201dc0568155108a07e402940ad81da013c02b828501fe34fc5aa80ad045e1f220aac84503e6010a0a7c057009e0444148814f01ff2a945518241155e03fc55889d11071053e02b811105220a140aa822d029e07cc561414f80ae04440a7415580ae0444148807700a219ec02982c3029e071a03bc11100ae0294142828100ee2afc0a7c84103d620e20a3c147157e2aec12a8ac2828f051c567824115bd051e096826b15a5050647b842902e6039209ec1e503e6291a009c2350025027604e801281cb039400941399842004a08ec11d002504ce3318012825f3004009412b8cda004a092c16d002503be0778012824706440094121841e004a08dc901002504660ca80128227205c00940a18142004a088cce70025019e0338012821f0fbc009410d93a6004a085c8a3002503ee443801281f322fc00940f7994e004a079c2a9002503ae3998012819b033400940e790e2004a071cbb90025036e525801281af328c00940d5990a004a067cc9f0025032664b8012818f331400940b79982004a057cc0d002502ae5bb801281532ecc00940a79716004a052cba70025026e26b8012813313bc009409789d6004a049c4e900250246273801280df12dc0094053802603b4028805719ce0a1460d80ff00a62a5c4e280911509014e02b80ff050a03b4028867b00a6) (q (ReplayFast.packedGroup 6 0x26422804301ba00240f68a3e80130b84045802100320b62000c0370002009c10a805f007601c428b8551041a010402280cd0be200240418031153215842c8834b00fe026c0de833914fe00d44228d37005d00d602f8a990c0e11542198103020a085c01a404580e201dc61f8940808300040138037042a017c038803b00822a6401880450ac216441248253018500d602f80711d4e00d40e28e20808b01dc05a8c3f1d4d01062f880cc807709a439a4031821a009e02880270ec6011c01b8001028600ec02e82c3006e009c000820d035a0f54058806d008a00c201dc03700ba0b54000803b008201c201dc037008e00ec03b80b512fd00ee000803700ba0b5401d8431092a11c40798135008e009c01082c3000a01d40588b39008a2f2c01881bd026101d616a80f3026a0f5c05480db1aee0c740ae80d903360bcc4a7405d800a008401b80270002017c04583d507ae0f2c007805d00a2011c13e8845026a04740fe83011aed003e045802100ee003a02ec08b00be036c0108d77063a04dc028804701b2254a028c0210e690136111808500ed0106079803b0182184a01bc02701d6008410a8060806b00bc4228435008100be09c8096804f04540138021000200bc6c480350042022c28c8555006e0b4412d40378122022a017c027005e00d6710804d18dd00be0138001005e00dc01a808b0a322fcc2aa809104b100d60108034806f000401380210586022c01ac019009e014c6e0402f8042088c08380ff04b5009e013802f006a02dc01b4035805e009c010820d00a203fc083803503f6029c161833904ad014601780270002014410a801501222db200ac21505860264200802100ba2114029820d011e028c00a83e700ea007c1d6813f017e2102047c215058601dc0108053011e03440cc409980ee00841eb8d3f095606640474051815e01dc0978225023204ca01ac021006900be0758027042a0004028802f01c603f42f880b7029201ee5b088e8805f0834017818080a3085428b85550a7a23a4019c20d005f17c407b40278002009c017805f07ae022a017c0270042083402980a701a1009e08a8001002e014c027801b0096051c09e8401005e003401381ed03c228741208a1a804f291c0e98a6c802f3a1c045805f07aa0854010800d001f03e40d78734801b02f41114009841a141c2b686168003045401080171d120034004820d00b6009c000800f022600c2007c2d101e900060078b4b06da1aec5fb836b0d96000447284fb04ea2c440dd401380260182013c0210446041c07a4017801a2d2c00b8c091d0d005e010800d16963a1c00b8060801b00245a58dd7178e14ec2aa8519001a250409a820d00a20262006c0091a9e04ba004c38f00420024092800d004e08341f28bdf007a05045fb4027811a0f3c5fb8135041a05a424c400d99620f2c5ef800117ee04741ad823b164d00260198b4b1d0e00341e58009001e036c08e86bb1696088c19c808e801b002400680270a4a30f407d402780662d2c743400d80662d2c364812300f500260198b4b00120f5408f400980662d2c004811f001a00cc5a5896d18da040406d802703722dc446280bb0256099424686bb1906068a080c00d18da0f2c0198b4b0202083411781290d9604d424c846500c504a6131895e801b2d2c01984fb0a4a0b044af8259020d002600484fd17ee150411d858c80132f7c000800917ee04d45a5803302020d6c00686ce824b1474278411f9d42047c54a4033804200ca038c3a300e1048606589ca807f03fc088803f0242049201fc69d007e15245ed8d530da5049607f897e8243078c52a411f92fe047c5474115841a029e10a80a6822303fc2a6805f01160444710804d01b5044651480ff03de25fa07fc021005e03be20080ee805f02dc07f804f0c3200bc02a80671b1900be088805d181200bc422411180f22a3a07fc02101fe211402e8111151e0e7c20f411180ba042e010811081ff03fc22a859b005d03fe1cf8a8f073e0084077c0eb022102be1ce80ee80a705cc00f402d912a008c08a8ab6803f014c00f809b02ee02bc03181c8803f02bc04d819f05f600b4037801f1b2d00b605780df0136018c5de802d0c6a088c0888735107208244e48073075e1df429587ac805b00b4063c09b00c500b601080af005a02dc6c68223009e08640bf8d07073e17ec63c81e8810308340b3404d809a065c1788d6507ea2c241cd8166809b0fd409482f1003501265de806301d1002e180800a808b008431a8045018d001e02d800700bd011631a821900420184024804d0ec6008439a804502160b544d1404d8092008403087630042160c39a8045009a0b546c380fe809b06f44c040498042018402487350ec6048404081bd0099020602283d7035e25fa024c54d004201843b181210092155c10683b70e6a01142c18635044609d411b82070ac2142436086c70a6226ac09283d707960204096814384fa2112096c02104ea258c2ec85210a4a288c6bb831d05e502065a58cbf08ce118c0408498824b15340108061052e32fc2a2846912c6176453b836f036228d417981628243008439a83d5024201b60de806c824300842c182750ac215cc08582d512c632fc045410b8c6a160c111810b00421cd402280ff9356188442840e3841a18d407b40958a06242c10e406d81ea) (ReplayFast.packedGroup 5 0xbc6e0800d00360064004809116da004400a80788023008407d8056801f014400981830112001c0078017006e088c0068067004623a2007c0130306003c0a480b7000e0044012802300f6022a008c09b00a205dc0078089010e019c111804100660042009c0510136008400382e1000205dc00280870112013c00980ad033a018c04e8b870446211400e80428027014400282f1009e0224000800702ea004c111800d01ce00a42f883a71c423a1a014c09b00a200040bb8007135a032c30a85ef13b6385c57c8a07031e2932009c03f153a17c454a4005800a00c43b14007813600840288013000e06740cf8063007202cc17d806501aa0394005c02100a2026c0cf82fb033a00e403180b300ca035472880ad011201ac178813b0446029401f8b531529001e04d8051007a004c0008177038601243b18089029a05d402782f103ea2f6c1b9850309f615440a5803b000e088c01f8a94800f026c0288021010e05dc02280e70672019c59581ff000e01640058216800f0144014838d069e29142df88050056034c0658006807701440108087013e09d401f803a8093026c009800102ee070c01881cd00962142009c013000a00c65c680508027012404d8051007a2d9c0268763005e004c0fa827b06e6011c28085510306278c2fc8449088600c4005809309322bec03480e701d202e2026c09b02ee320c0a687628093003c3b1809b16f20124070404b80a2213c41c8d8313621f2404287ea808f0144044805501fe019c1114045804203ba021c051130e032c4e7404180a225fc06589c8807701440908980806b014403780e480671b1406f8182805f05340074027895e150a00bc00b0119003e00f8180800300840198001001e00d402f400f800200cc021803b001e008401980010086009c178808b1c4200ec073841f018a005a013c03b01ce008400080330086010420f808b004e026c017400f811601e41eb804d001d010601080010066010c04580c5007601e41ea8041008a003c1258077053a35da007c08b07aa190c00740458042009c17e82fb17ba0a9c0074041804200cc000803b008601e404580c51c42003c1238e86801f022c1ea8041001d010e01080348077010c01d804f0ec5010e010816100c200ee0008033007501061ea89728077088c07c820900a1000600080138d76049a003c29312a100060038021026a0254000841e800f04d4040802100660d7c0098006806700840768033083d00de04d825b01f202a403e4035809e0182018c05300b500be1eb80d501560c7c1308116804f24844408267122100260a3822d0116009c025800900a60512013c04f0fc1))) (q (ReplayFast.packedGroup 3 0x2a000c19700de005c22a80050c6a002400082ab117a39dc09b801f005900260cb80f10bf6166429182b48007005c22a827b000a18d400e8003001200640e682bf002e115406380c91c72003c00680150081002605080131c72044454a4003800a18d406b801d01420064008808b02360cf433e835d00060022008c01d008e004200ec01900f2006e0e580048033038c0024017908a001431a80cf00de121c0188763029a00bc0058342802b06f4028401381120142008c021021d003e0108e42801b008473540098042026c62c400780e60142002c0050042004c0078053008e0344003802100a2011c04480ff00a6) (q (ReplayFast.packedGroup 2 0x1c31a8027006a042410d8e9a80171334213864f0cae201c16785ff10a500261d78007030a0f142ff85fd10a5000600b80f1000a065c00c84550c6a00040048763003601e403580470292022c101837316760bc428184fb0be5002603780308003000402980348003000400b845501162f6c01a895d02ea) (ReplayFast.packedGroup 1 0x1431a80f7000600640858017000a03c4037849b032e20e43cb8841030a001c21384cd00120cfc0f580010016326c402884f1072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20550 : (runProg 6 (evenMask 217) (s20550,get4 s20550 0) p20550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h39 h44 h56 h79 h80 h84 h96 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4537 u32 32) u56 56) u96 96) u120 120)
  have u81 := (R (R (R (R Z4538 u32 32) u56 56) u96 96) u120 120)
  have u33 := (R (R (R (R Z4539 u32 32) u56 56) u96 96) u120 120)
  have u97 := (R (R (R (R Z4540 u32 32) u56 56) u96 96) u120 120)
  have u20 := (R (R (R (R (R Z5369 u32 32) u56 56) u84 84) u96 96) u120 120)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s20550 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5601 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),(R (R Z7273 u44 44) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2030,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z282,(R (R Z6004 u44 44) u108 108),Z282,Z282⟩,⟨(R u93 Z1292 93),Z7638,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2306 45),Z3671⟩,⟨⟨(R u65 Z446 65),Z6520,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1488 93),(R u113 Z2511 113),Z4761⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6823,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1828,(R Z2786 u120 120),(R (R Z5127 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5661 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1134,Z7495,Z1134,Z1134⟩,(R (R Z2080 u103 103) u120 120),Z3216⟩,⟨⟨Z299,Z6128,Z299,Z299⟩,⟨Z1341,Z7686,Z1341,Z1341⟩,(R u45 Z2332 45),Z3735⟩,⟨⟨Z497,(R (R Z6632 u44 44) u108 108),Z497,Z497⟩,(R u93 Z1533 93),(R u113 Z2556 113),Z4836⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z6862,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,(R Z1865 u108 108),(R u113 Z2934 113),Z5159⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5734 u32 32) u56 56) u96 96) u120 120),Z141,Z141⟩,⟨Z1172,Z7534,Z1172,Z1172⟩,Z2171,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z359,Z6280,Z359,Z359⟩,⟨Z1359,Z7743,Z1359,Z1359⟩,(R u109 Z2364 109),Z3810⟩,⟨⟨Z522,Z6723,Z522,Z522⟩,Z1723,(R u113 Z2613 113),Z4874⟩,⟨⟨(R u20 Z941 20),Z6959,(R u20 Z941 20),(R u20 Z941 20)⟩,Z1940,Z2999,(R (R Z5455 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z5803 u56 56) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1201,Z7592,Z1201,Z1201⟩,(R Z2214 u44 44),Z3566⟩,⟨⟨Z382,Z6444,Z382,Z382⟩,⟨Z1413,(R (R Z7798 u44 44) u108 108),Z1413,Z1413⟩,(R u16 Z2451 16),Z3876⟩,⟨⟨Z565,Z6795,Z565,Z565⟩,(R u39 Z1770 39),Z2731,(R (R Z5007 u32 32) u96 96)⟩,⟨⟨(R u20 Z998 20),(R (R Z7111 u44 44) u108 108),(R u20 Z998 20),(R u20 Z998 20)⟩,Z1972,(R u124 Z3080 124),Z5526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5607 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,Z7279,Z1107,Z1107⟩,(R u39 Z2035 39),Z3158⟩,⟨⟨Z286,Z6020,Z286,Z286⟩,⟨Z1307,(R (R Z7653 u44 44) u108 108),Z1307,Z1307⟩,(R u109 Z2315 109),Z3684⟩,⟨⟨Z459,(R (R Z6544 u44 44) u108 108),Z459,Z459⟩,(R u93 Z1493 93),(R u49 Z2523 49),(R (R Z4802 u32 32) u96 96)⟩,⟨⟨(R u16 Z682 16),(R (R Z6832 u44 44) u108 108),(R u16 Z682 16),(R u16 Z682 16)⟩,Z1837,Z2828,Z5136⟩⟩,⟨⟨⟨Z87,(R (R Z5676 u56 56) u120 120),Z87,Z87⟩,⟨Z1140,(R (R Z7505 u44 44) u108 108),Z1140,Z1140⟩,(R u109 Z2110 109),Z3237⟩,⟨⟨Z329,Z6148,Z329,Z329⟩,⟨Z1345,(R (R Z7705 u44 44) u108 108),Z1345,Z1345⟩,(R u45 Z2336 45),Z3756⟩,⟨⟨Z501,(R (R Z6644 u44 44) u108 108),Z501,Z501⟩,(R Z1552 u96 96),Z2575,(R (R Z4845 u56 56) u120 120)⟩,⟨⟨(R u16 Z792 16),(R (R Z6866 u44 44) u108 108),(R u16 Z792 16),(R u16 Z792 16)⟩,(R Z1869 u108 108),(R Z2970 u60 60),Z5182⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5742 u32 32) u96 96),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1181,(R (R Z7547 u44 44) u108 108),Z1181,Z1181⟩,Z2182,Z3335⟩,⟨⟨Z363,(R (R Z6376 u44 44) u108 108),Z363,Z363⟩,⟨Z1382,(R (R Z7751 u44 44) u108 108),Z1382,Z1382⟩,(R u45 (R u39 Z2384 39) 45),Z3823⟩,⟨⟨(R u79 Z543 79),Z6740,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1749,(R u113 Z2617 113),(R (R Z4890 u56 56) u120 120)⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z6975 u44 44) u108 108),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,Z1949,(R u124 Z3026 124),(R (R (R (R Z5460 u32 32) u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5852,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1213 20),Z7606,(R u20 Z1213 20),(R u20 Z1213 20)⟩,Z2235,Z3578⟩,⟨⟨Z389,Z6460,Z389,Z389⟩,⟨(R u20 Z1427 20),Z7811,(R u20 Z1427 20),(R u20 Z1427 20)⟩,Z2475,Z3881⟩,⟨⟨(R u16 Z571 16),Z6802,(R u16 Z571 16),(R u16 Z571 16)⟩,Z1811,Z2768,Z5022⟩,⟨⟨(R u20 Z1002 20),Z7177,(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z1976,(R u124 Z3087 124),(R (R Z5536 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5643 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,Z7373,Z1119,Z1119⟩,Z2043,Z3183⟩,⟨⟨Z290,Z6056,Z290,Z290⟩,⟨Z1323,Z7661,Z1323,Z1323⟩,(R u109 Z2320 109),Z3710⟩,⟨⟨Z478,(R (R Z6576 u44 44) u108 108),Z478,Z478⟩,Z1500,(R u49 Z2530 49),(R (R Z4815 u32 32) u96 96)⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z6841 u44 44) u108 108),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,Z1848,(R (R Z2837 u103 103) u120 120),(R (R Z5141 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5716 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1145,(R (R Z7515 u44 44) u108 108),Z1145,Z1145⟩,(R u109 Z2122 109),Z3261⟩,⟨⟨(R u79 Z343 79),Z6180,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1350,(R (R Z7713 u44 44) u108 108),Z1350,Z1350⟩,(R u109 Z2356 109),Z3762⟩,⟨⟨Z505,Z6656,Z505,Z505⟩,(R u29 Z1568 29),(R u49 Z2586 49),(R (R Z4852 u32 32) u96 96)⟩,⟨⟨Z927,Z6873,Z927,Z927⟩,(R u109 Z1905 109),(R u124 Z2983 124),(R (R Z5432 u32 32) u96 96)⟩⟩,⟨⟨⟨Z178,(R (R (R (R Z5749 u32 32) u56 56) u96 96) u120 120),Z178,Z178⟩,⟨Z1190,Z7567,Z1190,Z1190⟩,(R Z2186 u108 108),Z3452⟩,⟨⟨(R u16 Z367 16),Z6412,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1402,Z7771,Z1402,Z1402⟩,(R u45 (R u39 Z2396 39) 45),Z3854⟩,⟨⟨Z547,Z6756,Z547,Z547⟩,Z1755,(R u124 Z2662 124),(R (R Z4910 u32 32) u96 96)⟩,⟨⟨(R u20 Z990 20),(R (R Z6985 u44 44) u108 108),(R u20 Z990 20),(R u20 Z990 20)⟩,Z1960,(R u124 Z3031 124),(R (R Z5490 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z5960,Z247,Z247⟩,⟨(R (R Z1251 u96 96) u120 120),(R (R Z7614 u44 44) u108 108),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,(R Z2239 u108 108),Z3620⟩,⟨⟨Z398,Z6480,Z398,Z398⟩,⟨(R u124 Z1455 124),(R (R Z7822 u44 44) u108 108),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R Z2485 u80 80),Z3885⟩,⟨⟨(R u16 Z582 16),Z6810,(R u16 Z582 16),(R u16 Z582 16)⟩,(R Z1815 u97 97),Z2778,Z5096⟩,⟨⟨(R u20 Z1006 20),Z7234,(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R u39 Z1987 39),(R u124 Z3096 124),(R (R Z5547 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z5654 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1125,Z7490,Z1125,Z1125⟩,Z2071,Z3206⟩,⟨⟨Z294,Z6084,Z294,Z294⟩,⟨Z1330,(R (R Z7669 u44 44) u108 108),Z1330,Z1330⟩,(R u109 (R Z2328 u77 77) 109),Z3719⟩,⟨⟨Z491,Z6592,Z491,Z491⟩,(R u29 Z1509 29),(R u113 Z2552 113),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R u79 Z767 79),(R (R Z6856 u44 44) u108 108),(R u79 Z767 79),(R u79 Z767 79)⟩,Z1856,(R u113 Z2921 113),(R (R Z5146 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z5721 u32 32) u56 56) u96 96) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1155,Z7522,Z1155,Z1155⟩,(R Z2157 u44 44),(R u124 Z3291 124)⟩,⟨⟨(R u16 Z355 16),(R (R Z6208 u44 44) u108 108),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1355,Z7719,Z1355,Z1355⟩,(R u109 Z2360 109),Z3767⟩,⟨⟨Z509,Z6676,Z509,Z509⟩,(R u93 (R u79 Z1593 79) 93),(R u113 Z2603 113),(R (R Z4858 u32 32) u96 96)⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6909,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1931,(R u124 Z2987 124),Z5447⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5785 u56 56) u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1197,(R (R Z7581 u44 44) u108 108),Z1197,Z1197⟩,(R Z2210 u44 44),Z3531⟩,⟨⟨(R u16 Z371 16),Z6428,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1409,(R (R Z7779 u44 44) u108 108),Z1409,Z1409⟩,(R u109 Z2420 109),Z3868⟩,⟨⟨(R u79 Z555 79),(R (R Z6772 u44 44) u108 108),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1761 u97 97),(R u113 Z2708 113),(R (R Z4980 u32 32) u96 96)⟩,⟨⟨(R u20 Z994 20),(R (R Z7017 u44 44) u108 108),(R u20 Z994 20),(R u20 Z994 20)⟩,Z1966,(R u124 Z3035 124),(R (R Z5505 u56 56) u120 120)⟩⟩,⟨⟨⟨Z275,Z5984,Z275,Z275⟩,⟨(R u29 Z1255 29),Z7633,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2298 45),Z3639⟩,⟨⟨(R Z405 u80 80),Z6500,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z7831 u44 44) u108 108),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4740 u32 32) u96 96)⟩,⟨⟨Z605,Z6817,Z605,Z605⟩,Z1821,(R Z2782 u120 120),Z5105⟩,⟨⟨(R u29 Z1044 29),(R (R Z7258 u44 44) u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u39 Z1999 39),(R u124 (R Z3103 u108 108) 124),(R (R Z5582 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5602 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),(R (R Z7274 u44 44) u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u39 Z2031 39),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z283,Z6008,Z283,Z283⟩,⟨(R u93 Z1293 93),Z7639,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2312 45),Z3675⟩,⟨⟨(R u65 Z447 65),Z6524,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u93 Z1489 93),(R u113 Z2512 113),(R (R Z4764 u56 56) u120 120)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6824,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1830,Z2787,Z5128⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5662 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1135,Z7500,Z1135,Z1135⟩,(R (R Z2081 u103 103) u120 120),Z3232⟩,⟨⟨Z300,Z6132,Z300,Z300⟩,⟨Z1342,(R (R Z7690 u44 44) u108 108),Z1342,Z1342⟩,(R u45 Z2333 45),Z3738⟩,⟨⟨Z498,(R (R Z6636 u44 44) u108 108),Z498,Z498⟩,(R u93 Z1534 93),(R u113 Z2557 113),(R (R Z4838 u32 32) u96 96)⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z6863 u44 44) u108 108),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,(R Z1866 u108 108),Z2942,(R (R Z5161 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5737 u32 32) u96 96),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1173,Z7535,Z1173,Z1173⟩,Z2172,Z3318⟩,⟨⟨Z360,Z6352,Z360,Z360⟩,⟨Z1360,(R (R Z7748 u44 44) u108 108),Z1360,Z1360⟩,(R u109 Z2365 109),Z3813⟩,⟨⟨(R u79 Z539 79),Z6727,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1733 u33 33),(R u113 Z2614 113),(R (R Z4885 u56 56) u120 120)⟩,⟨⟨Z979,Z6971,Z979,Z979⟩,Z1943,Z3011,(R (R Z5457 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z193 u84 84),Z5806,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u20 Z1202 20),(R (R Z7598 u44 44) u108 108),(R u20 Z1202 20),(R u20 Z1202 20)⟩,Z2229,Z3570⟩,⟨⟨Z383,Z6448,Z383,Z383⟩,⟨(R u20 Z1415 20),(R (R Z7799 u44 44) u108 108),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u16 Z2455 16),Z3877⟩,⟨⟨(R u16 Z566 16),(R (R Z6799 u44 44) u108 108),(R u16 Z566 16),(R u16 Z566 16)⟩,(R Z1789 u33 33),Z2734,(R (R (R (R Z5008 u32 32) u56 56) u96 96) u120 120)⟩,⟨⟨(R u20 Z999 20),(R (R Z7130 u44 44) u108 108),(R u20 Z999 20),(R u20 Z999 20)⟩,Z1973,(R u124 Z3082 124),(R (R Z5528 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,(R (R Z7336 u44 44) u108 108),Z1108,Z1108⟩,(R u39 Z2037 39),Z3169⟩,⟨⟨Z287,Z6032,Z287,Z287⟩,⟨Z1315,Z7655,Z1315,Z1315⟩,(R u109 Z2316 109),Z3688⟩,⟨⟨Z471,Z6548,Z471,Z471⟩,(R u93 Z1495 93),(R u49 Z2524 49),Z4806⟩,⟨⟨Z696,Z6833,Z696,Z696⟩,(R Z1843 u44 44),Z2831,Z5137⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5694 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1142,Z7506,Z1142,Z1142⟩,(R u109 Z2115 109),Z3242⟩,⟨⟨(R u79 Z331 79),Z6152,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1347,Z7706,Z1347,Z1347⟩,(R u45 Z2337 45),Z3758⟩,⟨⟨Z502,(R (R Z6648 u44 44) u108 108),Z502,Z502⟩,Z1553,(R u49 Z2576 49),Z4847⟩,⟨⟨(R u16 Z795 16),(R (R Z6867 u44 44) u108 108),(R u16 Z795 16),(R u16 Z795 16)⟩,(R Z1870 u108 108),(R u124 Z2973 124),(R (R Z5188 u56 56) u120 120)⟩⟩,⟨⟨⟨Z172,(R (R (R (R Z5743 u32 32) u56 56) u96 96) u120 120),Z172,Z172⟩,⟨Z1182,(R (R Z7549 u44 44) u108 108),Z1182,Z1182⟩,(R Z2183 u108 108),Z3337⟩,⟨⟨(R u16 Z364 16),Z6392,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1383,(R (R Z7753 u44 44) u108 108),Z1383,Z1383⟩,(R u45 Z2385 45),Z3830⟩,⟨⟨(R u79 Z544 79),(R (R Z6741 u44 44) u108 108),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1751,Z2626,(R (R Z4894 u56 56) u120 120)⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6976,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,Z1951,(R u124 Z3028 124),(R (R Z5462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5858 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1230,Z7611,Z1230,Z1230⟩,(R Z2236 u108 108),Z3589⟩,⟨⟨Z391,(R (R Z6468 u44 44) u108 108),Z391,Z391⟩,⟨Z1442,Z7814,Z1442,Z1442⟩,(R Z2482 u108 108),Z3882⟩,⟨⟨(R u16 Z576 16),Z6805,(R u16 Z576 16),(R u16 Z576 16)⟩,(R (R Z1812 u97 97) u103 103),Z2769,(R (R Z5025 u56 56) u120 120)⟩,⟨⟨(R u20 Z1003 20),Z7215,(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u39 Z1978 39),(R u124 Z3089 124),(R (R (R (R Z5538 u32 32) u56 56) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5648 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1120,(R (R Z7379 u44 44) u108 108),Z1120,Z1120⟩,Z2045,Z3195⟩,⟨⟨Z291,Z6068,Z291,Z291⟩,⟨Z1327,Z7663,Z1327,Z1327⟩,(R u109 Z2322 109),Z3712⟩,⟨⟨Z486,Z6580,Z486,Z486⟩,(R u29 Z1505 29),(R u113 Z2549 113),Z4817⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z6843,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,Z1850,(R (R Z2838 u103 103) u120 120),(R (R Z5142 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5718 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,Z7516,Z1146,Z1146⟩,(R Z2133 u97 97),Z3263⟩,⟨⟨(R Z349 u103 103),Z6184,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1352,(R (R Z7714 u44 44) u108 108),Z1352,Z1352⟩,(R u109 Z2357 109),Z3763⟩,⟨⟨Z506,Z6660,Z506,Z506⟩,(R u93 Z1590 93),(R u49 Z2588 49),(R (R Z4854 u32 32) u96 96)⟩,⟨⟨Z928,Z6889,Z928,Z928⟩,(R u109 Z1906 109),(R u124 Z2984 124),Z5436⟩⟩,⟨⟨⟨Z180,(R (R Z5752 u32 32) u96 96),Z180,Z180⟩,⟨Z1193,Z7570,Z1193,Z1193⟩,(R Z2188 u108 108),Z3454⟩,⟨⟨(R u16 Z368 16),Z6416,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1406,(R (R Z7776 u44 44) u108 108),Z1406,Z1406⟩,(R u109 Z2409 109),Z3856⟩,⟨⟨Z548,(R (R Z6757 u44 44) u108 108),Z548,Z548⟩,Z1756,(R u124 Z2668 124),Z4912⟩,⟨⟨(R u20 Z991 20),Z6987,(R u20 Z991 20),(R u20 Z991 20)⟩,Z1961,(R u124 Z3032 124),Z5493⟩⟩,⟨⟨⟨Z262,Z5964,Z262,Z262⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R Z7615 u44 44) u108 108),(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,(R Z2240 u108 108),Z3632⟩,⟨⟨(R Z400 u80 80),Z6488,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1460 u84 84) u96 96),(R (R Z7824 u44 44) u108 108),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,(R (R Z2486 u80 80) u108 108),Z3886⟩,⟨⟨Z593,(R (R Z6811 u44 44) u108 108),Z593,Z593⟩,(R (R Z1817 u97 97) u103 103),Z2779,(R (R Z5098 u56 56) u120 120)⟩,⟨⟨(R u20 Z1007 20),Z7240,(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R u39 Z1989 39),(R u124 (R Z3099 u108 108) 124),(R (R Z5573 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z5656 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,Z7491,Z1128,Z1128⟩,Z2074,Z3207⟩,⟨⟨Z295,Z6108,Z295,Z295⟩,⟨Z1333,(R (R Z7671 u44 44) u108 108),Z1333,Z1333⟩,Z2329,Z3721⟩,⟨⟨Z492,Z6596,Z492,Z492⟩,(R u29 Z1510 29),(R u113 Z2553 113),Z4829⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z6857,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,Z1857,(R u113 Z2927 113),(R (R Z5147 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5723 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1158,(R (R Z7524 u44 44) u108 108),Z1158,Z1158⟩,(R Z2159 u44 44),Z3293⟩,⟨⟨Z356,Z6212,Z356,Z356⟩,⟨Z1356,(R (R Z7734 u44 44) u108 108),Z1356,Z1356⟩,(R u109 Z2361 109),Z3793⟩,⟨⟨Z510,Z6680,Z510,Z510⟩,(R u93 Z1594 93),(R u113 Z2604 113),(R (R Z4864 u56 56) u120 120)⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6948,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,Z1934,(R u124 Z2988 124),Z5448⟩⟩,⟨⟨⟨Z189,(R (R Z5798 u56 56) u120 120),Z189,Z189⟩,⟨Z1198,Z7582,Z1198,Z1198⟩,(R Z2211 u44 44),Z3533⟩,⟨⟨Z372,Z6432,Z372,Z372⟩,⟨Z1410,(R (R Z7781 u44 44) u108 108),Z1410,Z1410⟩,(R u109 (R u79 Z2421 79) 109),Z3873⟩,⟨⟨(R u79 Z556 79),Z6775,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1762 u97 97),(R u113 Z2713 113),(R (R Z4991 u32 32) u96 96)⟩,⟨⟨(R u20 Z995 20),(R (R Z7021 u44 44) u108 108),(R u20 Z995 20),(R u20 Z995 20)⟩,Z1967,Z3038,(R (R Z5510 u32 32) u96 96)⟩⟩,⟨⟨⟨Z276,Z5988,Z276,Z276⟩,⟨(R u93 Z1281 93),Z7635,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2299 45),Z3642⟩,⟨⟨(R u65 Z434 65),(R (R Z6508 u44 44) u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1484 93),(R u113 Z2506 113),Z4744⟩,⟨⟨(R Z612 u80 80),Z6818,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1822,(R Z2783 u120 120),Z5109⟩,⟨⟨(R u93 Z1070 93),Z7261,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u39 Z2000 39),(R u124 (R Z3104 u108 108) 124),(R (R Z5583 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5604 u32 32) u56 56) u96 96) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1091 u81 81),(R (R Z7275 u44 44) u108 108),(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u39 Z2032 39),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z284,Z6012,Z284,Z284⟩,⟨(R u93 Z1299 93),Z7643,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2313 109),Z3677⟩,⟨⟨(R u65 Z452 65),Z6536,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u93 Z1490 93),(R u113 Z2515 113),Z4800⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6825,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1831,(R u39 Z2807 39),Z5129⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5668 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1137,Z7501,Z1137,Z1137⟩,Z2083,Z3234⟩,⟨⟨(R u39 Z310 39),Z6136,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1343,(R (R Z7698 u44 44) u108 108),Z1343,Z1343⟩,(R u45 Z2334 45),Z3739⟩,⟨⟨Z499,(R (R Z6637 u44 44) u108 108),Z499,Z499⟩,(R u93 Z1535 93),(R u113 Z2558 113),Z4840⟩,⟨⟨(R u16 Z788 16),(R (R Z6864 u44 44) u108 108),(R u16 Z788 16),(R u16 Z788 16)⟩,Z1867,Z2946,(R (R Z5174 u56 56) u120 120)⟩⟩,⟨⟨⟨Z159,(R (R (R (R Z5739 u32 32) u56 56) u96 96) u120 120),Z159,Z159⟩,⟨Z1174,(R (R Z7539 u44 44) u108 108),Z1174,Z1174⟩,Z2179,Z3326⟩,⟨⟨(R u16 Z361 16),Z6356,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1369,(R (R Z7749 u44 44) u108 108),Z1369,Z1369⟩,Z2382,Z3814⟩,⟨⟨Z541,Z6728,Z541,Z541⟩,(R Z1735 u33 33),(R u113 Z2615 113),Z4887⟩,⟨⟨Z980,Z6973,Z980,Z980⟩,Z1946,Z3018,(R (R Z5458 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5848 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1204,Z7601,Z1204,Z1204⟩,Z2230,Z3575⟩,⟨⟨Z385,Z6452,Z385,Z385⟩,⟨Z1416,(R (R Z7800 u44 44) u108 108),Z1416,Z1416⟩,(R Z2456 u44 44),Z3878⟩,⟨⟨Z567,Z6800,Z567,Z567⟩,Z1799,Z2754,(R (R Z5010 u32 32) u96 96)⟩,⟨⟨(R u20 Z1000 20),(R (R Z7145 u44 44) u108 108),(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z1974,(R u124 Z3083 124),(R (R Z5533 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5621 u56 56) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1111,Z7349,Z1111,Z1111⟩,(R u39 Z2039 39),Z3181⟩,⟨⟨Z288,Z6037,Z288,Z288⟩,⟨Z1321,Z7656,Z1321,Z1321⟩,(R u109 Z2318 109),Z3707⟩,⟨⟨Z472,Z6552,Z472,Z472⟩,(R u93 Z1497 93),(R u49 Z2525 49),(R (R Z4809 u56 56) u120 120)⟩,⟨⟨Z714,Z6834,Z714,Z714⟩,Z1845,(R (R Z2834 u103 103) u120 120),(R (R Z5138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5704 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1143,Z7507,Z1143,Z1143⟩,(R u109 Z2116 109),Z3258⟩,⟨⟨(R u79 Z334 79),Z6156,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1348,Z7708,Z1348,Z1348⟩,(R u45 Z2338 45),Z3759⟩,⟨⟨Z503,(R (R Z6651 u44 44) u108 108),Z503,Z503⟩,(R u29 Z1564 29),(R u49 Z2578 49),(R (R Z4849 u32 32) u96 96)⟩,⟨⟨(R u20 Z894 20),(R (R Z6868 u44 44) u108 108),(R u20 Z894 20),(R u20 Z894 20)⟩,Z1871,(R u124 Z2975 124),(R (R Z5189 u56 56) u120 120)⟩⟩,⟨⟨⟨Z174,(R (R Z5746 u32 32) u96 96),Z174,Z174⟩,⟨Z1184,(R (R Z7551 u44 44) u108 108),Z1184,Z1184⟩,(R Z2184 u108 108),Z3339⟩,⟨⟨Z365,Z6404,Z365,Z365⟩,⟨Z1394,Z7754,Z1394,Z1394⟩,(R u45 (R u39 Z2393 39) 45),Z3847⟩,⟨⟨(R u79 Z545 79),Z6744,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1752,Z2628,(R (R Z4899 u56 56) u120 120)⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6978,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1954,(R u124 Z3029 124),(R (R Z5463 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5859 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1248 u84 84) u96 96),(R (R Z7612 u44 44) u108 108),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,(R Z2237 u108 108),Z3591⟩,⟨⟨Z392,Z6472,Z392,Z392⟩,⟨(R u124 Z1443 124),(R (R Z7818 u44 44) u108 108),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R (R Z2483 u80 80) u108 108),Z3883⟩,⟨⟨(R u16 Z577 16),Z6806,(R u16 Z577 16),(R u16 Z577 16)⟩,(R (R Z1813 u97 97) u103 103),Z2770,Z5090⟩,⟨⟨(R u20 Z1004 20),(R (R Z7220 u44 44) u108 108),(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u39 Z1983 39),(R u124 Z3091 124),(R (R Z5540 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5649 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1122,Z7384,Z1122,Z1122⟩,Z2067,Z3198⟩,⟨⟨Z292,(R (R Z6076 u44 44) u108 108),Z292,Z292⟩,⟨Z1328,(R (R Z7667 u44 44) u108 108),Z1328,Z1328⟩,(R u109 Z2323 109),Z3716⟩,⟨⟨Z488,Z6584,Z488,Z488⟩,(R u29 Z1506 29),(R u113 Z2550 113),(R (R Z4822 u56 56) u120 120)⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z6849 u44 44) u108 108),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,Z1851,(R Z2839 u103 103),(R (R Z5143 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5719 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1147,Z7517,Z1147,Z1147⟩,Z2136,Z3264⟩,⟨⟨Z353,Z6192,Z353,Z353⟩,⟨Z1353,(R (R Z7715 u44 44) u108 108),Z1353,Z1353⟩,(R u109 Z2358 109),Z3764⟩,⟨⟨Z507,Z6664,Z507,Z507⟩,(R u93 (R u79 Z1591 79) 93),(R u49 Z2589 49),(R (R (R (R Z4855 u32 32) u56 56) u96 96) u120 120)⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6893,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,(R (R Z1920 u97 97) u103 103),(R u124 Z2985 124),(R (R Z5439 u56 56) u120 120)⟩⟩,⟨⟨⟨Z182,(R (R Z5757 u56 56) u120 120),Z182,Z182⟩,⟨Z1195,(R (R Z7571 u44 44) u108 108),Z1195,Z1195⟩,Z2189,Z3456⟩,⟨⟨Z369,Z6420,Z369,Z369⟩,⟨Z1407,(R (R Z7777 u44 44) u108 108),Z1407,Z1407⟩,(R u109 Z2411 109),Z3861⟩,⟨⟨(R u79 Z550 79),Z6760,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1759 u97 97),(R (R Z2677 u84 84) u120 120),(R (R Z4955 u32 32) u96 96)⟩,⟨⟨(R u20 Z992 20),Z7004,(R u20 Z992 20),(R u20 Z992 20)⟩,Z1962,(R u124 Z3033 124),(R (R Z5495 u56 56) u120 120)⟩⟩,⟨⟨⟨Z263,Z5976,Z263,Z263⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R Z7617 u44 44) u108 108),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,Z2241,Z3633⟩,⟨⟨(R Z401 u80 80),Z6492,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z7826 u44 44) u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2487 u80 80) u108 108),Z4733⟩,⟨⟨Z594,Z6812,Z594,Z594⟩,Z1818,Z2780,Z5103⟩,⟨⟨(R u20 Z1008 20),(R (R Z7241 u44 44) u108 108),(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u39 Z1996 39),(R u124 (R Z3101 u108 108) 124),Z5576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z5657 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1132,Z7492,Z1132,Z1132⟩,(R (R Z2077 u103 103) u120 120),Z3208⟩,⟨⟨Z296,Z6120,Z296,Z296⟩,⟨Z1335,(R (R Z7672 u44 44) u108 108),Z1335,Z1335⟩,(R u45 Z2330 45),Z3722⟩,⟨⟨Z495,(R (R Z6604 u44 44) u108 108),Z495,Z495⟩,(R u93 Z1531 93),(R u113 Z2554 113),Z4831⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z6858,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,Z1860,(R u113 Z2928 113),(R (R Z5153 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5724 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1164,Z7526,Z1164,Z1164⟩,Z2161,(R u124 Z3296 124)⟩,⟨⟨Z357,Z6224,Z357,Z357⟩,⟨Z1357,Z7737,Z1357,Z1357⟩,(R u109 Z2362 109),Z3794⟩,⟨⟨Z511,Z6713,Z511,Z511⟩,(R u93 (R u79 Z1595 79) 93),(R u113 Z2605 113),Z4869⟩,⟨⟨(R Z934 u81 81),Z6950,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1936,Z2991,(R (R Z5450 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5800,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1199,Z7584,Z1199,Z1199⟩,(R Z2212 u44 44),Z3540⟩,⟨⟨(R u16 Z373 16),Z6436,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1411,Z7792,Z1411,Z1411⟩,(R u109 (R u79 Z2424 79) 109),Z3874⟩,⟨⟨(R u79 Z557 79),Z6793,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1763 u97 97),(R u113 Z2719 113),(R (R Z5003 u32 32) u96 96)⟩,⟨⟨(R u20 Z996 20),Z7027,(R u20 Z996 20),(R u20 Z996 20)⟩,Z1969,Z3051,(R (R Z5517 u56 56) u120 120)⟩⟩,⟨⟨⟨Z277,Z5992,Z277,Z277⟩,⟨(R u93 Z1286 93),(R (R Z7636 u44 44) u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2302 45),Z3649⟩,⟨⟨(R u65 Z440 65),Z6512,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 Z1485 93),(R u113 Z2507 113),Z4755⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6821,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1824,(R Z2784 u120 120),(R (R Z5111 u56 56) u120 120)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7265 u44 44) u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u39 Z2001 39),(R u45 (R u29 Z3115 29) 45),(R (R Z5587 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5606 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,(R (R Z7277 u44 44) u108 108),Z1095,Z1095⟩,(R u39 Z2034 39),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z285,Z6016,Z285,Z285⟩,⟨(R Z1304 u81 81),(R (R Z7645 u44 44) u108 108),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 Z2314 109),Z3680⟩,⟨⟨(R Z455 u77 77),Z6540,(R Z455 u77 77),(R Z455 u77 77)⟩,(R u93 Z1492 93),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z4801⟩,⟨⟨Z671,Z6828,Z671,Z671⟩,Z1834,(R Z2809 u56 56),Z5132⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5674,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1139,Z7503,Z1139,Z1139⟩,(R u45 Z2084 45),Z3235⟩,⟨⟨(R u79 Z328 79),(R (R Z6144 u44 44) u108 108),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1344,Z7701,Z1344,Z1344⟩,(R u45 Z2335 45),Z3741⟩,⟨⟨Z500,(R (R Z6640 u44 44) u108 108),Z500,Z500⟩,(R u93 Z1536 93),Z2574,Z4842⟩,⟨⟨(R u16 Z790 16),(R (R Z6865 u44 44) u108 108),(R u16 Z790 16),(R u16 Z790 16)⟩,(R Z1868 u108 108),Z2965,(R (R Z5179 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5741 u32 32) u96 96),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1180,(R (R Z7546 u44 44) u108 108),Z1180,Z1180⟩,Z2180,Z3333⟩,⟨⟨(R u16 Z362 16),Z6360,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1370,(R (R Z7750 u44 44) u108 108),Z1370,Z1370⟩,(R u45 Z2383 45),Z3818⟩,⟨⟨Z542,Z6736,Z542,Z542⟩,(R Z1736 u33 33),(R u113 Z2616 113),Z4888⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6974,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,Z1948,(R Z3023 u60 60),(R (R Z5459 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5849 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1207 20),(R (R Z7605 u44 44) u108 108),(R u20 Z1207 20),(R u20 Z1207 20)⟩,Z2232,Z3577⟩,⟨⟨Z386,Z6456,Z386,Z386⟩,⟨(R u20 Z1421 20),(R (R Z7802 u44 44) u108 108),(R u20 Z1421 20),(R u20 Z1421 20)⟩,Z2469,Z3880⟩,⟨⟨(R u16 Z570 16),Z6801,(R u16 Z570 16),(R u16 Z570 16)⟩,Z1800,(R Z2757 u56 56),(R (R Z5011 u32 32) u96 96)⟩,⟨⟨(R u20 Z1001 20),(R (R Z7153 u44 44) u108 108),(R u20 Z1001 20),(R u20 Z1001 20)⟩,Z1975,(R u124 Z3085 124),(R (R Z5535 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5636,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,Z7366,Z1114,Z1114⟩,Z2041,Z3182⟩,⟨⟨Z289,Z6052,Z289,Z289⟩,⟨Z1322,(R (R Z7660 u44 44) u108 108),Z1322,Z1322⟩,(R u109 Z2319 109),Z3708⟩,⟨⟨Z475,Z6556,Z475,Z475⟩,(R u93 (R Z1499 u77 77) 93),(R u49 Z2528 49),Z4814⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z6835,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,Z1847,(R (R Z2836 u103 103) u120 120),(R (R Z5139 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z5713 u32 32) u56 56) u96 96) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1144,Z7508,Z1144,Z1144⟩,(R u109 Z2121 109),Z3260⟩,⟨⟨(R u79 Z340 79),Z6164,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1349,(R (R Z7712 u44 44) u108 108),Z1349,Z1349⟩,(R u45 Z2339 45),Z3761⟩,⟨⟨Z504,(R (R Z6652 u44 44) u108 108),Z504,Z504⟩,(R u29 Z1566 29),(R u49 Z2579 49),(R (R Z4850 u32 32) u96 96)⟩,⟨⟨Z926,Z6869,Z926,Z926⟩,(R u45 (R u39 Z1873 39) 45),(R u124 Z2976 124),(R (R Z5420 u32 32) u96 96)⟩⟩,⟨⟨⟨Z176,(R (R (R (R Z5748 u32 32) u56 56) u96 96) u120 120),Z176,Z176⟩,⟨Z1186,Z7556,Z1186,Z1186⟩,(R Z2185 u108 108),Z3451⟩,⟨⟨Z366,Z6408,Z366,Z366⟩,⟨Z1395,(R (R Z7769 u44 44) u108 108),Z1395,Z1395⟩,(R u45 Z2394 45),Z3848⟩,⟨⟨Z546,Z6753,Z546,Z546⟩,Z1753,(R (R Z2649 u56 56) u60 60),(R (R Z4900 u56 56) u120 120)⟩,⟨⟨(R Z988 u81 81),Z6981,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1957,(R u124 Z3030 124),(R (R Z5469 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z244 u77 77),Z5956,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R Z7613 u44 44) u108 108),(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,(R Z2238 u108 108),Z3596⟩,⟨⟨Z395,Z6476,Z395,Z395⟩,⟨(R u124 Z1449 124),(R (R Z7819 u44 44) u108 108),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R (R Z2484 u80 80) u108 108),Z3884⟩,⟨⟨Z579,Z6807,Z579,Z579⟩,(R (R Z1814 u97 97) u103 103),Z2777,(R (R Z5091 u32 32) u96 96)⟩,⟨⟨(R u20 Z1005 20),(R (R Z7231 u44 44) u108 108),(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u39 Z1984 39),(R u124 Z3093 124),(R (R Z5541 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z5653 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1124,Z7489,Z1124,Z1124⟩,Z2069,Z3205⟩,⟨⟨Z293,Z6080,Z293,Z293⟩,⟨Z1329,(R (R Z7668 u44 44) u108 108),Z1329,Z1329⟩,(R u109 Z2325 109),Z3718⟩,⟨⟨Z489,Z6588,Z489,Z489⟩,(R u29 Z1507 29),(R u113 Z2551 113),Z4824⟩,⟨⟨(R Z722 u77 77),Z6852,(R Z722 u77 77),(R Z722 u77 77)⟩,Z1854,(R u49 Z2895 49),(R (R (R (R Z5144 u32 32) u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5720 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,Z7518,Z1148,Z1148⟩,Z2156,Z3267⟩,⟨⟨Z354,Z6200,Z354,Z354⟩,⟨Z1354,(R (R Z7717 u44 44) u108 108),Z1354,Z1354⟩,(R u109 Z2359 109),Z3765⟩,⟨⟨Z508,Z6668,Z508,Z508⟩,(R u93 Z1592 93),(R u113 Z2602 113),(R (R Z4857 u32 32) u96 96)⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6897,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,Z1924,(R u124 Z2986 124),(R (R Z5443 u32 32) u96 96)⟩⟩,⟨⟨⟨Z185,(R (R Z5784 u56 56) u120 120),Z185,Z185⟩,⟨Z1196,Z7572,Z1196,Z1196⟩,Z2209,Z3458⟩,⟨⟨(R u16 Z370 16),(R (R Z6424 u44 44) u108 108),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1408,(R (R Z7778 u44 44) u108 108),Z1408,Z1408⟩,(R u109 (R u79 Z2412 79) 109),Z3866⟩,⟨⟨(R u79 Z551 79),Z6768,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1760 u97 97),(R u49 Z2682 49),(R (R Z4968 u32 32) u96 96)⟩,⟨⟨(R u20 Z993 20),Z7013,(R u20 Z993 20),(R u20 Z993 20)⟩,Z1963,(R u124 Z3034 124),Z5498⟩⟩,⟨⟨⟨Z267,Z5980,Z267,Z267⟩,⟨Z1254,Z7622,Z1254,Z1254⟩,(R u45 Z2297 45),Z3635⟩,⟨⟨(R Z404 u80 80),Z6496,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1475 29),(R (R Z7829 u44 44) u108 108),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2496 49),Z4738⟩,⟨⟨Z599,Z6814,Z599,Z599⟩,Z1819,(R Z2781 u120 120),(R (R Z5104 u32 32) u96 96)⟩,⟨⟨(R u20 Z1009 20),Z7244,(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u39 Z1998 39),(R u124 (R Z3102 u108 108) 124),(R (R Z5577 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5659 u32 32) u56 56) u96 96) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,(R (R Z7494 u44 44) u108 108),Z1133,Z1133⟩,(R (R Z2079 u103 103) u120 120),Z3209⟩,⟨⟨Z297,Z6124,Z297,Z297⟩,⟨Z1336,Z7684,Z1336,Z1336⟩,(R u45 Z2331 45),Z3733⟩,⟨⟨Z496,Z6620,Z496,Z496⟩,(R u93 Z1532 93),(R u113 Z2555 113),(R (R Z4834 u56 56) u120 120)⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z6860,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,Z1863,(R u113 Z2933 113),Z5158⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5732 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1171,(R (R Z7532 u44 44) u108 108),Z1171,Z1171⟩,Z2170,(R u124 Z3302 124)⟩,⟨⟨(R u16 Z358 16),(R (R Z6268 u44 44) u108 108),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1358,(R (R Z7741 u44 44) u108 108),Z1358,Z1358⟩,(R u109 Z2363 109),Z3799⟩,⟨⟨Z512,Z6719,Z512,Z512⟩,Z1712,(R u113 Z2612 113),(R (R Z4872 u56 56) u120 120)⟩,⟨⟨Z936,(R (R Z6952 u44 44) u108 108),Z936,Z936⟩,Z1937,Z2997,(R (R Z5454 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5801,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1200,(R (R Z7590 u44 44) u108 108),Z1200,Z1200⟩,(R Z2213 u44 44),Z3543⟩,⟨⟨Z380,Z6440,Z380,Z380⟩,⟨Z1412,(R (R Z7797 u44 44) u108 108),Z1412,Z1412⟩,Z2435,Z3875⟩,⟨⟨Z562,Z6794,Z562,Z562⟩,Z1765,(R u113 Z2720 113),(R (R Z5005 u32 32) u96 96)⟩,⟨⟨(R u20 Z997 20),Z7110,(R u20 Z997 20),(R u20 Z997 20)⟩,Z1971,(R u124 Z3079 124),(R (R Z5521 u32 32) u96 96)⟩⟩,⟨⟨⟨Z281,Z5996,Z281,Z281⟩,⟨(R u93 Z1287 93),Z7637,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2303 45),Z3656⟩,⟨⟨(R u65 Z441 65),Z6516,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1486 93),(R u113 Z2508 113),(R (R Z4757 u32 32) u96 96)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z6822 u44 44) u108 108),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1825,Z2785,(R (R Z5116 u32 32) u96 96)⟩,⟨⟨(R u93 Z1077 93),Z7268,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u39 Z2002 39),(R u45 (R u29 Z3121 29) 45),(R (R Z5599 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20550 ok20550)
