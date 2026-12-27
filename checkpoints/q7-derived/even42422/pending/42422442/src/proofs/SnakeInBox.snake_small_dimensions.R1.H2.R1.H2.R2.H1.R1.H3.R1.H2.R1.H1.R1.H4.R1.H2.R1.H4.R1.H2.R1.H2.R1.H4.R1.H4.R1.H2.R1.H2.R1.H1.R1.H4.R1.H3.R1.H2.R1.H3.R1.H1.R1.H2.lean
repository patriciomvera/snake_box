import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s39110 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244337) (lf 130852890460196) (lf 286725)) (node (lf 237595) (lf 963886879429279828) (lf 237595) (lf 237595)) (node (lf 140750441922748) (lf 954868679756546112) (lf 140750441922748) (lf 140750441922748)) (node (lf 1843297) (lf 1130533261996294212) (lf 1843297) (lf 1843297))) (node (node (lf 4899151881) (lf 3473761) (lf 135255768875116) (lf 4899151881)) (node (lf 3825606693) (lf 105562780467216) (lf 3825606693) (lf 3825606693)) (node (lf 630859) (lf 10403020812) (lf 630859) (lf 630859)) (node (lf 7047274567) (lf 9002677715489687502856) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938927759) (lf 734172511369134104) (lf 8707908129171172032550) (lf 96217938927759)) (node (lf 11215908654132681342992) (lf 95667980976156) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704933395) (lf 1098963531162615828) (lf 5704933395) (lf 5704933395)) (node (lf 16443662547) (lf 9445624753240890982408) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670533) (lf 1008900885470511148) (lf 8560262135479863541828) (lf 117108525670533)) (node (lf 516157) (lf 7527082324569524437036) (lf 516157) (lf 516157)) (node (lf 9076798002144061472918) (lf 1130533259848810532) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105569) (lf 882783596853985294) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1597579) (lf 3522881) (lf 14496235568) (lf 1597579)) (node (lf 990895282651873420) (lf 5829855753602429288464) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681115943860034904130) (lf 14227767368) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214564942040) (lf 1130537660177088582) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13624270987) (lf 3342701) (lf 828752495148138532) (lf 13624270987)) (node (lf 15772016811) (lf 6346391613663047041048) (lf 15772016811) (lf 15772016811)) (node (lf 12249124497688531337228) (lf 1062934733606715404) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9076870068535266164902) (lf 129751499767816) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398541) (lf 13087473688) (lf 936857579513495600) (lf 44533509398541)) (node (lf 64325255864341) (lf 10469572636) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 1130531059885998102) (lf 64327403610133) (lf 64327403610133)) (node (lf 1103514964915290292) (lf 9445831918823750402056) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118207768879251) (lf 98966985834548) (lf 9445705852119044259910) (lf 118207768879251)) (node (lf 2056383) (lf 7822338316140471222316) (lf 2056383) (lf 2056383)) (node (lf 123709622509781) (lf 1044926383417786406) (lf 123709622509781) (lf 123709622509781)) (node (lf 3514795) (lf 127553281785876) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3375437) (lf 118760409858116) (lf 11074084997)) (node (lf 1351843) (lf 85771570872336) (lf 1351843) (lf 1351843)) (node (lf 56630687883271) (lf 698140414741495816) (lf 56630687883271) (lf 56630687883271)) (node (lf 1876163) (lf 1153040262265569368) (lf 1876163) (lf 1876163))) (node (node (lf 86321394720907) (lf 3219847) (lf 9445624768634053771300) (lf 86321394720907)) (node (lf 1062944631225090188) (lf 8264952076524132401176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 1130504671069667342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429720636300764741676) (lf 8560036922513145774088) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114358941221000) (lf 13087506460) (lf 1153049056546455600) (lf 114358941221000)) (node (lf 9002857885867424759956) (lf 94568603549726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 16845930564) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001705) (lf 8560027917512914272268) (lf 17249001705) (lf 17249001705))) (node (node (lf 13745439023113) (lf 918839888039215168) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 105564793733166) (lf 4094009373) (lf 4094009373)) (node (lf 1810643) (lf 118757658394672) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 8560181044298291658772) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79187223900077411688054791) (lf 3408215) (lf 127557308317776) (lf 79187223900077411688054791)) (node (lf 56628003266567) (lf 94567664025616) (lf 56628003266567) (lf 56628003266567)) (node (lf 57729259986953) (lf 1130517864806744072) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 7305541231908302716936) (lf 7315693637) (lf 7315693637))) (node (node (lf 6346382602072256233604) (lf 783715955024183312) (lf 1153012772662280230) (lf 6346382602072256233604)) (node (lf 855780147877691534) (lf 6346391615862070296604) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223433) (lf 1130493676355878932) (lf 6510223433) (lf 6510223433)) (node (lf 16040960209) (lf 8560117987306438590472) (lf 16040960209) (lf 16040960209))) (node (node (lf 46731190509573) (lf 13087522846) (lf 8560262128882793775160) (lf 46731190509573)) (node (lf 1107989973884518550) (lf 105563719991326) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103367511432038939215151126) (lf 16510050422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153056760913527000) (lf 90169483231246) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 101715094462613) (lf 116561319460936) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575583) (lf 8265006135112823734324) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 1130517868027969592) (lf 15101304989) (lf 15101304989)) (node (lf 3440927) (lf 7305739397988488773654) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 11140464678) (lf 77978150488493595035746308)) (node (lf 1269907) (lf 1008922877850550356) (lf 1269907) (lf 1269907)) (node (lf 565315) (lf 8265060184905422045248) (lf 565315) (lf 565315)) (node (lf 1585337444088922200) (lf 1130538759554515012) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 684626317392527492) (lf 3162467) (lf 140753461313646) (lf 684626317392527492)) (node (lf 7046897701) (lf 9664266256) (lf 7046897701) (lf 7046897701)) (node (lf 1053954476615417994) (lf 747682759690207244) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798663) (lf 7674521149379438624776) (lf 7986798663) (lf 7986798663))) (node (node (lf 783705509597364358) (lf 864780748853870616) (lf 882806686598234160) (lf 783705509597364358)) (node (lf 12148170899) (lf 7896017197248293535772) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 738675561106538518) (lf 14295916691) (lf 14295916691)) (node (lf 7852679253) (lf 8781587002582412951560) (lf 7852679253) (lf 7852679253))) (node (node (lf 7822122132367603810436) (lf 11544059948) (lf 9445777908613570691140) (lf 7822122132367603810436)) (node (lf 516123) (lf 98967589650476) (lf 516123) (lf 516123)) (node (lf 48934106603593) (lf 1153011674963247140) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 7969876223440722624526) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3227973) (lf 16509747248) (lf 1089541)) (node (lf 10551960965571011592206) (lf 7084234350616960499728) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115943859833552900) (lf 116561923440716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 1044949473161969744) (lf 843877) (lf 843877))) (node (node (lf 42332338626571) (lf 3195253) (lf 1098968476816900132) (lf 42332338626571)) (node (lf 59926672416781) (lf 7527046284777389129752) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 1098963530625744908) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908965) (lf 140746616209416) (lf 1908965) (lf 1908965))) (node (node (lf 10035389090457605750796) (lf 810737553593761820) (lf 1153030364848504880) (lf 10035389090457605750796)) (node (lf 93091568025196665124454420) (lf 7896161312436369653788) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308436063486623764) (lf 1130538756467507222) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1684411689229664342) (lf 90169349013516) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 10268893319) (lf 954862087988478004) (lf 8707836094666878156880) (lf 10268893319)) (node (lf 1400987) (lf 7896161321232462676012) (lf 1400987) (lf 1400987)) (node (lf 123709622509721) (lf 1071947981182058534) (lf 123709622509721) (lf 123709622509721)) (node (lf 3211529) (lf 135249863294996) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 134153572876356) (lf 13221601413)) (node (lf 1351717) (lf 7084261372214724771856) (lf 1351717) (lf 1351717)) (node (lf 126457193447558) (lf 1130493675550572552) (lf 126457193447558) (lf 126457193447558)) (node (lf 1892547) (lf 1071984265065775208) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093899) (lf 3441021) (lf 9076770951952484466724) (lf 112710479093899)) (node (lf 1433647) (lf 8265006119719660945432) (lf 1433647) (lf 1433647)) (node (lf 7449747527) (lf 936833944174329870) (lf 7449747527) (lf 7449747527)) (node (lf 15906676941) (lf 882780298319101960) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 810737553727979550) (lf 1153056753127964720) (lf 12013707411)) (node (lf 12416606375) (lf 95668115193886) (lf 12416606375) (lf 12416606375)) (node (lf 9002984002601856041108) (lf 16846028880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577798329) (lf 972854491231944716) (lf 16577798329) (lf 16577798329))) (node (node (lf 48929945346057) (lf 954870336271843392) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559213) (lf 11677532206) (lf 12953559213) (lf 12953559213)) (node (lf 1827027) (lf 129752774836272) (lf 1827027) (lf 1827027)) (node (lf 3326231) (lf 108861718052886) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13355786375) (lf 3211609) (lf 140751448047696) (lf 13355786375)) (node (lf 127005338427527) (lf 7822203192758487072784) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745221) (lf 1130531058946473992) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 78074452492296) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980775231620) (lf 864770297789153296) (lf 9445561719338782097446) (lf 7527046286980775231620)) (node (lf 1071961176664227982) (lf 7526983236581629083676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388905489) (lf 828747553519894548) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248919785) (lf 7969876220142187741192) (lf 17248919785) (lf 17248919785))) (node (node (lf 99516071190675) (lf 810742495423397932) (lf 8560181070686570725444) (lf 99516071190675)) (node (lf 3825639449) (lf 10603790366) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 747687708499165220) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153056760108089528) (lf 107761669537806) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 119309428007063) (lf 954875282128011340) (lf 119309428007063) (lf 119309428007063)) (node (lf 1581121) (lf 963869282075738164) (lf 1581121) (lf 1581121)) (node (lf 1008927826794610844) (lf 1071957876786708536) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3195173) (lf 8560172038198548529174) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 130853024677926) (lf 1335429)) (node (lf 10478020865789331144716) (lf 1008923977362178134) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1614019) (lf 116561118134336) (lf 1614019) (lf 1614019)) (node (lf 141302345490649) (lf 1130522267014070342) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 83572548509830) (lf 3178857) (lf 747687701318516772) (lf 83572548509830)) (node (lf 7046832137) (lf 123154966773776) (lf 7046832137) (lf 7046832137)) (node (lf 59928820162629) (lf 828747552983023628) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 91268592222216) (lf 15638257863) (lf 15638257863))) (node (node (lf 1187857) (lf 107212584845336) (lf 1044936275599491120) (lf 1187857)) (node (lf 16308920467) (lf 7527136358968959959068) (lf 16308920467) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 137998776008726) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724904574675183108148) (lf 8560262102494514708488) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822230220957885309060) (lf 918829992434565166) (lf 8560226107782356140102) (lf 7822230220957885309060)) (node (lf 1564861) (lf 7896071249239915102252) (lf 1564861) (lf 1564861)) (node (lf 48934106505241) (lf 1130504672680280102) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260675) (lf 90169885884436) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 114361557975096) (lf 1409392645)) (node (lf 999886538786652302) (lf 83572547584016) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 954875284410613892) (lf 117661971955796) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 876647) (lf 1130534362313244752) (lf 876647) (lf 876647))) (node (node (lf 24740957921293) (lf 3162487) (lf 8560118002699601379364) (lf 24740957921293)) (node (lf 90673421184014633310388236) (lf 94568200896536) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724033677) (lf 10403037198) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 8560027915313891016712) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059469) (lf 85766739353628) (lf 1153035862406725680) (lf 114908697059469)) (node (lf 103916265447589) (lf 123155772080156) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530389) (lf 16845684774) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781975) (lf 108861046964236) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171532435) (lf 1008913530995081268) (lf 8707908156658962727000) (lf 118208171532435)) (node (lf 1548349) (lf 117659287601196) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 101165472088112) (lf 14564368537) (lf 14564368537)) (node (lf 3244301) (lf 9445471637450629873684) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3457359) (lf 118760544075846) (lf 1105927)) (node (lf 125906229502117) (lf 86871082516496) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 137997836484616) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925283) (lf 1153059508886437992) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787525) (lf 3383707) (lf 9445831934216913190948) (lf 112709673787525)) (node (lf 26941189316623) (lf 10201137176) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879407054918) (lf 1130531059349127182) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1957999) (lf 1044909887320358920) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 86866250981406) (lf 8560172056890246201400) (lf 1220629)) (node (lf 12013854871) (lf 7822230222052832739358) (lf 12013854871) (lf 12013854871)) (node (lf 48934106587159) (lf 15570526312) (lf 48934106587159) (lf 48934106587159)) (node (lf 17248985273) (lf 9445561705045130936332) (lf 17248985273) (lf 17248985273))) (node (node (lf 48932092846101) (lf 12885426211) (lf 48932092846101) (lf 48932092846101)) (node (lf 12684992669) (lf 8265096203806836424750) (lf 12684992669) (lf 12684992669)) (node (lf 1728715) (lf 134150821412912) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 130851950936086) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3440987) (lf 135254426697816) (lf 11208417415)) (node (lf 2617548809) (lf 810727102596153360) (lf 2617548809) (lf 2617548809)) (node (lf 48933703852041) (lf 1130537656016338952) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443613413) (lf 8559928836122088685576) (lf 16443613413) (lf 16443613413))) (node (node (lf 2080514063) (lf 954852740864573456) (lf 7674737338654227218470) (lf 2080514063)) (node (lf 26941189365777) (lf 6420241642551826022428) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101206733) (lf 1130512368053829652) (lf 15101206733) (lf 15101206733)) (node (lf 1153052362330144976) (lf 9076680864566774104072) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 117110136283283) (lf 878307491996762156) (lf 9445624786226239815748) (lf 117110136283283)) (node (lf 1515701) (lf 116558836432926) (lf 1515701) (lf 1515701)) (node (lf 135804116164759) (lf 828752501791981604) (lf 135804116164759) (lf 135804116164759)) (node (lf 8658002029) (lf 127552879132686) (lf 8658002029) (lf 8658002029))) (node (node (lf 119309428007049) (lf 963882476215304259) (lf 119309428007049) (lf 119309428007049)) (node (lf 11806492703664705601592) (lf 8265060178308352278580) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6510338079) (lf 1130512371275055172) (lf 6510338079) (lf 6510338079)) (node (lf 3375405) (lf 8560226081394077073430) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 12348489776) (lf 1335431)) (node (lf 121506572181645) (lf 15033720928) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 954875276826345544) (lf 1613893) (lf 1613893)) (node (lf 141302345474257) (lf 1130533262130511942) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 5033271307) (lf 3195245) (lf 8707610890496253411364) (lf 5033271307)) (node (lf 11745468587) (lf 7526974227183351070744) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386436) (lf 936833944040112140) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911015) (lf 108860778528776) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854089) (lf 954852741401444376) (lf 936856480001851440) (lf 26939175854089)) (node (lf 29140480991253) (lf 105563585773596) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 891797948437413910) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547861) (lf 9445777875628221857800) (lf 16443547861) (lf 16443547861))) (node (node (lf 10256524826167014998022) (lf 11677491246) (lf 9076734941847163109446) (lf 10256524826167014998022)) (node (lf 2056381) (lf 954857684640268332) (lf 2056381) (lf 2056381)) (node (lf 53332287234073) (lf 1130512369261789222) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 107762072190996) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 135252279214136) (lf 4630683653)) (node (lf 303139) (lf 7084252365015470014480) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 1130480481410842632) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 1044953871208480856) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143932933) (lf 3309943) (lf 8560172045895129923620) (lf 42333143932933)) (node (lf 130304812884133) (lf 7895990173451506008088) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 1130494775464869902) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 747672308155727880) (lf 1941613) (lf 1941613))) (node (node (lf 936828446616682632) (lf 954870333855924252) (lf 1153040260453302320) (lf 936828446616682632)) (node (lf 134702859460757) (lf 774706002158518302) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771141) (lf 12349300792) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781975) (lf 129751768203276) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429708439) (lf 13087703092) (lf 14429708439) (lf 14429708439)) (node (lf 532541) (lf 864786790799114286) (lf 532541) (lf 532541)) (node (lf 778315) (lf 108862053597232) (lf 778315) (lf 778315)) (node (lf 3457297) (lf 7305739396888977145876) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 134153707094086) (lf 4764803079)) (node (lf 1026915284114751620) (lf 774698305577123856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874311) (lf 1130511267736879112) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726437) (lf 5460866824533992112136) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049477) (lf 684626312694005776) (lf 936839987327270950) (lf 95118293049477)) (node (lf 91276186993368266130636814) (lf 8265096191712208519192) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1712209) (lf 1130538755930636302) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 7231952413996934955016) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944596496389) (lf 963857187447791646) (lf 8560181064089500958776) (lf 15944596496389)) (node (lf 1107989974287270054) (lf 7527136360068471586846) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 47834326425623) (lf 15973179502) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248887001) (lf 8707836057283482812428) (lf 17248887001) (lf 17248887001))) (node (node (lf 10330573028832560988180) (lf 112155286896675) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592287) (lf 864790089333997620) (lf 4362592287) (lf 4362592287)) (node (lf 1663131) (lf 1130511270958104632) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 7969732112650693017622) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3318163) (lf 135255500439656) (lf 1122313)) (node (lf 7046832167) (lf 864770298124697616) (lf 7046832167) (lf 7046832167)) (node (lf 99135164195684672269221896) (lf 1153059502443986952) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 7674512142180183867400) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365067) (lf 1008913528579162128) (lf 8560262118987189125158) (lf 87420906365067)) (node (lf 4362477613) (lf 7527046286976412385308) (lf 4362477613) (lf 4362477613)) (node (lf 123159329734800) (lf 1044920335634071572) (lf 123159329734800) (lf 123159329734800)) (node (lf 140753462165712) (lf 8560181037701221892104) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 99516071190661) (lf 918841537910636588) (lf 8781587035567761784900) (lf 99516071190661)) (node (lf 106115288703129) (lf 8264925065921484406828) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002144061571270) (lf 1130512369127571492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 208914994790460) (lf 140747018862606) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 7969822186296669536392) (lf 1008918479804039244) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 141300197728441) (lf 116560312827956) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101321431) (lf 1130522266879852612) (lf 15101321431) (lf 15101321431)) (node (lf 3522861) (lf 108862657576996) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 548871) (lf 3326257) (lf 134151425392676) (lf 548871)) (node (lf 253979) (lf 963886881576763476) (lf 253979) (lf 253979)) (node (lf 140750441922744) (lf 12885491776) (lf 140750441922744) (lf 140750441922744)) (node (lf 70925010280529) (lf 1071964473856475204) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 140753327095916) (lf 79791760533807327459983364)) (node (lf 3288637449) (lf 918813493921644560) (lf 3288637449) (lf 3288637449)) (node (lf 876619) (lf 16845471756) (lf 876619) (lf 876619)) (node (lf 7047274535) (lf 82472499068936) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911371) (lf 774708756306296856) (lf 9445777892120896274470) (lf 96217938911371)) (node (lf 1466419) (lf 7084360458003596869660) (lf 1466419) (lf 1466419)) (node (lf 7718232147) (lf 1130537656821645332) (lf 7718232147) (lf 7718232147)) (node (lf 16577880275) (lf 7969930263337716285448) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136348821) (lf 1008900880973979692) (lf 8707836088069808390212) (lf 117110136348821)) (node (lf 499755) (lf 7822230229749414133804) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 1071946881670430756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105537) (lf 891790796242944014) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1335443) (lf 3547567) (lf 15570108464) (lf 1335443)) (node (lf 8117414155484147122316) (lf 6346364587667236257808) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926090784102505085681668) (lf 1008923970718318664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942032) (lf 1153059506604736582) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 972867685371478052) (lf 7453250302387237781643)) (node (lf 1417261) (lf 7895918115857467949080) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 1130533258238197772) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 130851011411976) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398537) (lf 774708756574732316) (lf 972886377069330480) (lf 44533509398537)) (node (lf 64324987297813) (lf 7822338307344378200092) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 1071941933532561430) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 78074720927756) (lf 2023543) (lf 2023543))) (node (node (lf 87421443301511) (lf 918833290969448500) (lf 8707908146763358076998) (lf 87421443301511)) (node (lf 1466539) (lf 7896125292435443646508) (lf 1466539) (lf 1466539)) (node (lf 14564384981) (lf 1130531060959739942) (lf 14564384981) (lf 14564384981)) (node (lf 3547567) (lf 129752305074196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 127556503011396) (lf 13221568645)) (node (lf 1368227) (lf 6346391609265000529936) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 10402988040) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 1153059507812696152) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743115) (lf 3375485) (lf 8560262117887677497380) (lf 95117487743115)) (node (lf 1062952877763674252) (lf 98966247473176) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854107422429315212) (lf 882790748645785614) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 8707610875103090622472) (lf 15906726093) (lf 15906726093))) (node (node (lf 1204243) (lf 774708756708950046) (lf 1153051255569743920) (lf 1204243)) (node (lf 9002839869819446395028) (lf 7084333437505344225310) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406084) (lf 13288824902) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249001689) (lf 8707601870102859120652) (lf 17249001689) (lf 17249001689))) (node (node (lf 31337759301653) (lf 918839882200670272) (lf 31337759301653) (lf 31337759301653)) (node (lf 499757) (lf 918829986596061230) (lf 499757) (lf 499757)) (node (lf 1810635) (lf 138003205521456) (lf 1810635) (lf 1810635)) (node (lf 3326229) (lf 8560226080294565445652) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 129756331606096) (lf 9597689991)) (node (lf 10847144907794593103878) (lf 7084333429808762830864) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852101) (lf 972862740790706184) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564549) (lf 7969624018563054534664) (lf 7852564549) (lf 7852564549))) (node (node (lf 7526974222789667537028) (lf 810737552788455440) (lf 7231952430489609371686) (lf 7526974222789667537028)) (node (lf 1071961176664260774) (lf 6641539521041959993372) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436416017) (lf 747682760227078164) (lf 5436416017) (lf 5436416017)) (node (lf 17248936169) (lf 8707691939896383438856) (lf 17248936169) (lf 17248936169))) (node (node (lf 46732801187861) (lf 783720904101576748) (lf 8707908139066776682552) (lf 46732801187861)) (node (lf 1515577) (lf 918821190503039006) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 16846340214) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153056760913526968) (lf 91268994875406) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 119307280507029) (lf 589859) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564847) (lf 105565196386356) (lf 1564847) (lf 1564847)) (node (lf 14832804045) (lf 1130522266074546232) (lf 14832804045) (lf 14832804045)) (node (lf 3473695) (lf 7674674279463350894614) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 101166210285606) (lf 1106053)) (node (lf 1269899) (lf 14228414548) (lf 1269899) (lf 1269899)) (node (lf 581699) (lf 112163071557696) (lf 581699) (lf 581699)) (node (lf 1585337444088922192) (lf 936857584546742342) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 684626317392527492) (lf 3195235) (lf 135256305746036) (lf 684626317392527492)) (node (lf 7046733833) (lf 112159850332176) (lf 7046733833) (lf 7046733833)) (node (lf 1679437) (lf 1130494775330652172) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 8559964864919107715080) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206245908618) (lf 878307490654584856) (lf 891813885987192880) (lf 783713206245908618)) (node (lf 16308936883) (lf 8264952078723155656732) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 747682760361295894) (lf 16309215443) (lf 16309215443)) (node (lf 7852679221) (lf 9002947931467330224136) (lf 7852679221) (lf 7852679221))) (node (node (lf 7822230220957885309074) (lf 11543273516) (lf 9445795923012080205892) (lf 7822230220957885309074)) (node (lf 417835) (lf 864785691287486508) (lf 417835) (lf 417835)) (node (lf 48934106603545) (lf 91269867372582) (lf 48934106603545) (lf 48934106603545)) (node (lf 3187075) (lf 9445705821332718682126) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3260741) (lf 17180917808) (lf 872488965)) (node (lf 10551960982613777399830) (lf 684626313029550096) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377247941) (lf 8265105227498765598796) (lf 125908377247941) (lf 125908377247941)) (node (lf 942181) (lf 1130531063778312272) (lf 942181) (lf 942181))) (node (node (lf 24740957888523) (lf 3277173) (lf 1107975676205858852) (lf 24740957888523)) (node (lf 59926403915789) (lf 7822194189957278826520) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 698139315632504846) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 6125057697579801018376) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090457605750792) (lf 864780749122306076) (lf 972891874627551280) (lf 10035389090457605750792)) (node (lf 93091568025198314593222676) (lf 8265096193911231774748) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308434414017740820) (lf 11007123492) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1684411689229664342) (lf 91268860657676) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 118207768879239) (lf 963869287243235380) (lf 9445705857616602398800) (lf 118207768879239)) (node (lf 2056363) (lf 8265096202707324796972) (lf 2056363) (lf 2056363)) (node (lf 14564384921) (lf 1130534359494672422) (lf 14564384921) (lf 14564384921)) (node (lf 3227913) (lf 140747421515796) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3539277) (lf 135253084520516) (lf 11074183301)) (node (lf 3557138469) (lf 711647910793822224) (lf 3557138469) (lf 3557138469)) (node (lf 1035945575395639430) (lf 747682759421771784) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892515) (lf 1130534363923857512) (lf 1892515) (lf 1892515))) (node (node (lf 112711552835723) (lf 3473789) (lf 9445705833427346587684) (lf 112711552835723)) (node (lf 26941189349415) (lf 105563317338136) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436399631) (lf 1130517865209397262) (lf 5436399631) (lf 5436399631)) (node (lf 15906676909) (lf 891787497708060680) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 810734798842003486) (lf 7305793459875714990136) (lf 14161191059)) (node (lf 12819308711) (lf 7084360459103108497438) (lf 12819308711) (lf 12819308711)) (node (lf 9003002017000365523092) (lf 14496235547) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577667257) (lf 1044912086343614476) (lf 16577667257) (lf 16577667257))) (node (node (lf 48932092846103) (lf 963877535526600768) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559197) (lf 8265060175009817395246) (lf 12953559197) (lf 12953559197)) (node (lf 1827019) (lf 138004547862576) (lf 1827019) (lf 1827019)) (node (lf 3408153) (lf 114359276273686) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134610055) (lf 3277145) (lf 127557845188696) (lf 10134610055)) (node (lf 1035923583015338118) (lf 8264925050528321617936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 1130533257969762312) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 639585917098639368) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980976582788) (lf 79169669586960) (lf 7969876236634862157862) (lf 7527046286980976582788)) (node (lf 8781505959233624260750) (lf 7822131141761518780444) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 1130504671472320532) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906709713) (lf 8560172030501967134728) (lf 15906709713) (lf 15906709713))) (node (node (lf 117108257235091) (lf 878300894926897196) (lf 8707755023276515573828) (lf 117108257235091)) (node (lf 4362543129) (lf 7822338308443889827870) (lf 4362543129) (lf 4362543129)) (node (lf 119311441649815) (lf 1130494776941264932) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153055660596461752) (lf 108861181181966) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 101715094446217) (lf 954875276826345539) (lf 101715094446217) (lf 101715094446217)) (node (lf 70922862534705) (lf 12080185396) (lf 70922862534705) (lf 70922862534705)) (node (lf 1826911) (lf 1130534360702631992) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 8707745990788493377558) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 134151559610406) (lf 1597573)) (node (lf 1279055281468424212) (lf 14362632278) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1630403) (lf 8265105220901695832128) (lf 1630403) (lf 1630403)) (node (lf 141302345490641) (lf 1044943975603830854) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 83572548509828) (lf 3211625) (lf 6789149506826970382372) (lf 83572548509828)) (node (lf 7046897673) (lf 6346382606463792283672) (lf 7046897673) (lf 7046897673)) (node (lf 44535388872717) (lf 882790748511567884) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 9127198728) (lf 15638257831) (lf 15638257831))) (node (node (lf 9346855575561) (lf 918823944382414872) (lf 1062950674377408560) (lf 9346855575561)) (node (lf 1482805) (lf 7822284264148849655836) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 828747553654112278) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 8707836055084459556872) (lf 16443662549) (lf 16443662549))) (node (node (lf 1237015) (lf 1008901984982138926) (lf 8707800060372300988486) (lf 1237015)) (node (lf 1548467) (lf 8265006130714777223212) (lf 1548467) (lf 1548467)) (node (lf 53332287332425) (lf 882796796832153638) (lf 53332287332425) (lf 53332287332425)) (node (lf 3285391) (lf 91269397528596) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 118759604551736) (lf 2483134469)) (node (lf 999903581552459926) (lf 5829873768000938803216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026932878448541828) (lf 123159530176596) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942183) (lf 1107999867945271376) (lf 942183) (lf 942183))) (node (node (lf 42333143965709) (lf 3211639) (lf 8707691955289546227748) (lf 42333143965709)) (node (lf 90673421238059478307651596) (lf 7084333434206809341976) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 16845488142) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726091) (lf 8707601867903835865096) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059465) (lf 107212853280796) (lf 1044953867785797680) (lf 114908697059465)) (node (lf 101716973625493) (lf 6420241643651337650206) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 393243) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023655) (lf 114358605185036) (lf 2023655) (lf 2023655))) (node (node (lf 14429642899) (lf 12080021539) (lf 9445777919608686968920) (lf 14429642899)) (node (lf 4362575925) (lf 123156845821996) (lf 4362575925) (lf 4362575925)) (node (lf 15101272217) (lf 138001057775664) (lf 15101272217) (lf 15101272217)) (node (lf 3293453) (lf 9002758786880050085908) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 127556637229126) (lf 1006706695)) (node (lf 125906229436549) (lf 6420241635954756255760) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259987013) (lf 828747552714588168) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 1071986464089030764) (lf 1990851) (lf 1990851))) (node (node (lf 95118293082253) (lf 3178881) (lf 828753594659766310) (lf 95118293082253)) (node (lf 61026184060967) (lf 7896125281440327368728) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322848423588385046542) (lf 1130533258372415502) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7449960495) (lf 1062924286098276360) (lf 7449960495) (lf 7449960495))) (node (node (lf 15944596496403) (lf 918821190502998046) (lf 9445615772429915291704) (lf 15944596496403)) (node (lf 12819161239) (lf 8264952079822667284510) (lf 12819161239) (lf 12819161239)) (node (lf 65426915254343) (lf 16846225512) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443580633) (lf 7969930265536739541004) (lf 16443580633) (lf 16443580633))) (node (node (lf 48932092846089) (lf 12886237248) (lf 48932092846089) (lf 48932092846089)) (node (lf 864795044384964764) (lf 116559910174766) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 2056403) (lf 138005084799024) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 135249997512726) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3473755) (lf 140751984918616) (lf 13355901063)) (node (lf 7046750245) (lf 7527082309176361648144) (lf 7046750245) (lf 7046750245)) (node (lf 57729796874249) (lf 1107970729612066824) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 81372987424776) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154255887) (lf 954842291477438480) (lf 9445624769733565399078) (lf 3154255887)) (node (lf 4362477615) (lf 6641602571436743295004) (lf 4362477615) (lf 4362477615)) (node (lf 123709085556881) (lf 936833944576983060) (lf 123709085556881) (lf 123709085556881)) (node (lf 140753462198504) (lf 9445615746041636225032) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 86321931657349) (lf 107213927022636) (lf 7969930296323065118788) (lf 86321931657349)) (node (lf 12953526425) (lf 117658348077086) (lf 12953526425) (lf 12953526425)) (node (lf 135804653068487) (lf 1130504672546062372) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711438234930479164) (lf 129751902421006) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 828746454143238280) (lf 963882483530252364) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11806492703664705601584) (lf 112162266251316) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 778327) (lf 936856485035114564) (lf 778327) (lf 778327)) (node (lf 3391789) (lf 91270471270436) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 13153894448) (lf 1597575)) (node (lf 846763051944411276) (lf 15033172035) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 46734412161093) (lf 13690830920) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441489) (lf 1071965573368102982) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9597722763) (lf 3244397) (lf 8781397866791225835556) (lf 9597722763)) (node (lf 11611234443) (lf 7895909108658213191704) (lf 11611234443) (lf 11611234443)) (node (lf 12248998395249496195084) (lf 972862741059141644) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577781959) (lf 114358336749576) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898505) (lf 10200834072) (lf 972885277557686320) (lf 44531361898505)) (node (lf 64324987412517) (lf 918820090991411228) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 936833944711200790) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443547829) (lf 9003074032256896827400) (lf 16443547829) (lf 16443547829))) (node (node (lf 10256777027746147745798) (lf 13087653934) (lf 9445669823322025230406) (lf 10256777027746147745798)) (node (lf 1564851) (lf 963864884029227052) (lf 1564851) (lf 1564851)) (node (lf 12691792317210438565912) (lf 936839992360697894) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3416479) (lf 108861583835156) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3408201) (lf 140749837434936) (lf 4630814725)) (node (lf 319523) (lf 702640711539064848) (lf 319523) (lf 319523)) (node (lf 5839069255) (lf 698136016694919176) (lf 5839069255) (lf 5839069255)) (node (lf 1892581) (lf 1130531064315183192) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 3342711) (lf 9445615761434799013924) (lf 42334217805837)) (node (lf 130303739076749) (lf 95667712540696) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 85221681004558) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742797) (lf 6789149491433807593480) (lf 7315742797) (lf 7315742797))) (node (node (lf 936828446616682632) (lf 963877533110681628) (lf 1062977062656868400) (lf 936828446616682632)) (node (lf 134702322458773) (lf 7527046288075924013086) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 16845832248) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249001717) (lf 130851279847436) (lf 17249001717) (lf 17249001717))) (node (node (lf 14429642887) (lf 105564055601216) (lf 14429642887) (lf 14429642887)) (node (lf 4094074925) (lf 7527136368864564609070) (lf 4094074925) (lf 4094074925)) (node (lf 680011) (lf 138001997414448) (lf 680011) (lf 680011)) (node (lf 3490065) (lf 7674674278363839266836) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543626759) (lf 3473749) (lf 135253218738246) (lf 1543626759)) (node (lf 1026919682161262724) (lf 7527046280379342618640) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453641) (lf 891797947497889800) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852597349) (lf 76974940848136) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093893) (lf 734172510832263184) (lf 972868784883105830) (lf 112710479093893)) (node (lf 91277957943850287122169870) (lf 116558433779736) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436448841) (lf 9932333076) (lf 5436448841) (lf 5436448841)) (node (lf 131407344877742) (lf 7305739390291907379208) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004497941) (lf 1008893184392585246) (lf 7969930289725995352120) (lf 29139004497941)) (node (lf 1107989974287270038) (lf 7822284265248361283614) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 65426780905495) (lf 16846274670) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248886969) (lf 8707908114877520871436) (lf 17248886969) (lf 17248886969))) (node (node (lf 10330573028832560988168) (lf 112155286896707) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228243487) (lf 7527136372163099492404) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956932425629850) (lf 891813891691561016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 9076536757075279380502) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1677860873) (lf 3375457) (lf 140753058660456) (lf 1677860873)) (node (lf 3825524745) (lf 7527136352371890192400) (lf 3825524745) (lf 3825524745)) (node (lf 99135754527523827993837576) (lf 698136016963354636) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15369543845) (lf 7969660047360073564168) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387275) (lf 10939924496) (lf 8707836071577133973542) (lf 96216999387275)) (node (lf 3288702993) (lf 7895981168451274506268) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 1130531059751780372) (lf 1728595) (lf 1728595)) (node (lf 140753327947984) (lf 8707754990291166740488) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 117108257235077) (lf 954857689941966892) (lf 9002947964452679057476) (lf 117108257235077)) (node (lf 12953526453) (lf 95669054717996) (lf 12953526453) (lf 12953526453)) (node (lf 8191327264458147414166) (lf 972867689868099620) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105473) (lf 7969732108252646506510) (lf 2105473) (lf 2105473))) (node (node (lf 972878684850667656) (lf 13691543628) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115624304824) (lf 117659824472116) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321375) (lf 1044942876092203076) (lf 15101321375) (lf 15101321375)) (node (lf 3359023) (lf 114360215797796) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 286739) (lf 3162419) (lf 135250937036836) (lf 286739)) (node (lf 1286299) (lf 1008922875703066708) (lf 1286299) (lf 1286299)) (node (lf 140750441906360) (lf 7822338327135587500096) (lf 140750441906360) (lf 140750441906360)) (node (lf 12987084341976450662480) (lf 1130534361507938372) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 84122371432583) (lf 3514795) (lf 134156391448686) (lf 84122371432583)) (node (lf 7046832165) (lf 954842291477479440) (lf 7046832165) (lf 7046832165)) (node (lf 15772262603) (lf 738675560435449868) (lf 15772262603) (lf 15772262603)) (node (lf 7986864231) (lf 7231799291609604079624) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911367) (lf 878296495538143256) (lf 9445804913718660546598) (lf 96217938911367)) (node (lf 11289920812058490978322) (lf 810733699665920028) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 14430150867) (lf 10403102742) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 8560226073697495678984) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136283269) (lf 1008913530458210348) (lf 9445705851019532632132) (lf 117110136283269)) (node (lf 516147) (lf 7896017206044386557996) (lf 516147) (lf 516147)) (node (lf 1777753) (lf 1130537657895387172) (lf 1777753) (lf 1777753)) (node (lf 17248821441) (lf 972855590743572494) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3178821) (lf 15838576688) (lf 1597587)) (node (lf 1302559) (lf 6420151563962208682000) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 14362001480) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564909264) (lf 972891879123910736) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1155085) (lf 3482023) (lf 1044925280483147812) (lf 1155085)) (node (lf 26941055082509) (lf 86871619387416) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 1071941932861472780) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621353597059760200) (lf 134149546344456) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10035244958226898321416) (lf 878296495806578716) (lf 1044943972181000240) (lf 10035244958226898321416)) (node (lf 93089501971846011145191444) (lf 7896125283639350624284) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308436063486623812) (lf 1130534358420930582) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1684411689229664342) (lf 81373255860236) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 10671562903) (lf 918833285130903604) (lf 9445777909713082318918) (lf 10671562903)) (node (lf 1466523) (lf 8265060173910305767468) (lf 1466523) (lf 1466523)) (node (lf 119311441764505) (lf 1062940781927301158) (lf 119311441764505) (lf 119311441764505)) (node (lf 3358983) (lf 130851816718356) (lf 3358983) (lf 3358983)))) (node (node (node (lf 10000375941) (lf 3440973) (lf 129755526299716) (lf 10000375941)) (node (lf 1400995) (lf 6420178585559972954128) (lf 1400995) (lf 1400995)) (node (lf 126458200121538) (lf 16845438984) (lf 126458200121538) (lf 126458200121538)) (node (lf 1925351) (lf 1062977065811017832) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787531) (lf 3391869) (lf 8707836070477622345764) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 864774696171208728) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 1130511268139532302) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726061) (lf 9445480638052814864392) (lf 15906726061) (lf 15906726061))) (node (node (lf 1543675923) (lf 774706001822973982) (lf 1153052355081388080) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 783713201413275678) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8117540287063797563540) (lf 16845946950) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17249001657) (lf 828739301008605196) (lf 17249001657) (lf 17249001657))) (node (node (lf 48929945346069) (lf 918841539252813888) (lf 48929945346069) (lf 48929945346069)) (node (lf 499741) (lf 954858784151896110) (lf 499741) (lf 499741)) (node (lf 2056413) (lf 127553751547952) (lf 2056413) (lf 2056413)) (node (lf 3162391) (lf 101165136543766) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10134560903) (lf 3473751) (lf 130855843250256) (lf 10134560903)) (node (lf 11745419399) (lf 783705504831881232) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874309) (lf 1130522262853320712) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 8559919828922833928200) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046280383705464964) (lf 810727102260609040) (lf 7674674288259443916838) (lf 7527046280383705464964)) (node (lf 1071952929991475342) (lf 7084261378811794538524) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223377) (lf 1130494775867523092) (lf 6510223377) (lf 6510223377)) (node (lf 16040927441) (lf 7305793433487435923464) (lf 16040927441) (lf 16040927441))) (node (node (lf 83418980840614172431630340) (lf 878297596391964716) (lf 7674737355146901635140) (lf 83418980840614172431630340)) (node (lf 4362543157) (lf 954849988058873886) (lf 4362543157) (lf 4362543157)) (node (lf 119311441748119) (lf 17181139072) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153056760913395896) (lf 9529851918) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 101715094462601) (lf 589891) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564831) (lf 918833285130944564) (lf 1564831) (lf 1564831)) (node (lf 14832803997) (lf 1044936279022436408) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 7305793441184017317910) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 114360350015526) (lf 1138821)) (node (lf 1286173) (lf 14227767363) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 7896161332227578953792) (lf 614467) (lf 614467)) (node (lf 1585337444088873040) (lf 1130517868967493702) (lf 1585337444088873040) (lf 1585337444088873040))) (node (node (lf 79174032212100) (lf 3309923) (lf 140753863966836) (lf 79174032212100)) (node (lf 3825606665) (lf 116557896908816) (lf 3825606665) (lf 3825606665)) (node (lf 59928551710789) (lf 85221546786828) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040927463) (lf 8707538817509052563464) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206245908614) (lf 89620398800920) (lf 936849882931986480) (lf 783713206245908614)) (node (lf 1466515) (lf 98966515908636) (lf 1466515) (lf 1466515)) (node (lf 14430134419) (lf 1130494776001740822) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 9076734907762302648328) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230218758660702340) (lf 13087637548) (lf 9445831951809099235396) (lf 7822230218758660702340)) (node (lf 352283) (lf 7527136367765052981292) (lf 352283) (lf 352283)) (node (lf 53332287348809) (lf 137999849750566) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195139) (lf 82473304375316) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 107764488110136) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 7526956208386795044880) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111747289221) (lf 117661435084876) (lf 117111747289221) (lf 117111747289221)) (node (lf 827459) (lf 1062963871671484496) (lf 827459) (lf 827459))) (node (node (lf 42333143932939) (lf 3309941) (lf 1153011673150652452) (lf 42333143932939)) (node (lf 90671650296583557193433100) (lf 7895981166252251250712) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510062301381) (lf 698140415144149006) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976939) (lf 738665108900970504) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605734408) (lf 864776894858919964) (lf 1044949469739221040) (lf 10035389090457605734408)) (node (lf 101716973740197) (lf 116558702215196) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308436063486509076) (lf 16845668388) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16577880279) (lf 9395634188) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429659287) (lf 1008905283517022260) (lf 8707908152260916215888) (lf 14429659287)) (node (lf 2056347) (lf 116559775957036) (lf 2056347) (lf 2056347)) (node (lf 15101272277) (lf 1098969578946330662) (lf 15101272277) (lf 15101272277)) (node (lf 3326217) (lf 6125057704176870785044) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 140750642741316) (lf 13221666949)) (node (lf 88255274414894044026257412) (lf 7526983229984559317008) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 1130494775062216712) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990891) (lf 1130537662458789992) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720901) (lf 3506557) (lf 8707908128071660404772) (lf 86321394720901)) (node (lf 26941189349391) (lf 954846689523990552) (lf 26941189349391) (lf 26941189349391)) (node (lf 7449747471) (lf 1130522263255973902) (lf 7449747471) (lf 7449747471)) (node (lf 15906480301) (lf 936823494652854280) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 864777994370547742) (lf 7674728341350577111096) (lf 14161207443)) (node (lf 12416508055) (lf 810734799177547806) (lf 12416508055) (lf 12416508055)) (node (lf 9003002018649834291348) (lf 14496784472) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248985321) (lf 8560117989505461846028) (lf 17248985321) (lf 17248985321))) (node (node (lf 31337759285257) (lf 1008911880586788928) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058221) (lf 112161863598126) (lf 12685058221) (lf 12685058221)) (node (lf 2056415) (lf 130852286480432) (lf 2056415) (lf 2056415)) (node (lf 3424537) (lf 118757322850326) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 129756868477016) (lf 11208351879)) (node (lf 3288653861) (lf 95667175669776) (lf 3288653861) (lf 3288653861)) (node (lf 57729259970569) (lf 1071941932593037320) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 7231763262812585050120) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 918813493921603600) (lf 8560172046994641551398) (lf 1171471)) (node (lf 3288719405) (lf 7895918118056491204636) (lf 3288719405) (lf 3288719405)) (node (lf 53331750363153) (lf 1130511268542185492) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248919761) (lf 8707745983091911983112) (lf 17248919761) (lf 17248919761))) (node (node (lf 99516339626131) (lf 864785697394393132) (lf 9002902928456405270596) (lf 99516339626131)) (node (lf 12953526453) (lf 7896125284738862252062) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164807) (lf 90170355744804) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056435) (lf 114358739402766) (lf 2056435) (lf 2056435))) (node (node (lf 119307280490633) (lf 954875284275494988) (lf 119307280490633) (lf 119307280490633)) (node (lf 11806208975238779568176) (lf 7822338320538517733428) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338135) (lf 1130537659237564472) (lf 6510338135) (lf 6510338135)) (node (lf 3326247) (lf 7674737329858134196246) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 135251071254566) (lf 1138823)) (node (lf 1279055281468424204) (lf 14362001475) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1663171) (lf 117660629778496) (lf 1663171) (lf 1663171)) (node (lf 123709890961617) (lf 1130531063107223622) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1006739467) (lf 3309929) (lf 7969741127546529169444) (lf 1006739467)) (node (lf 10920724719606016802824) (lf 7084252369413516525592) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 59928820162573) (lf 891797947766325260) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 101164197019656) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854093) (lf 918817891968114712) (lf 1153022668266995760) (lf 26939175854093)) (node (lf 31339638579221) (lf 7896071240443822080028) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972369477) (lf 1130504671606538262) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662517) (lf 9445705818034183798792) (lf 16443662517) (lf 16443662517))) (node (node (lf 47830836387863) (lf 1008901980485607470) (lf 8781587036667273412678) (lf 47830836387863)) (node (lf 1548459) (lf 105564659515436) (lf 1548459) (lf 1548459)) (node (lf 53332287332377) (lf 1130511269750145062) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293443) (lf 9932505108) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 127555697705016) (lf 4630618117)) (node (lf 999903581552459918) (lf 6420169578360718196752) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026937276495052932) (lf 123159664394326) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942187) (lf 1153035864219058256) (lf 942187) (lf 942187))) (node (node (lf 42334217707533) (lf 3252619) (lf 9445561718239270469668) (lf 42334217707533)) (node (lf 90673421238059478307602444) (lf 783709902878392344) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629957) (lf 738675560569667598) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 9002749773083725561864) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 918841536836894748) (lf 1062968266563715120) (lf 114908697043081)) (node (lf 134702591025317) (lf 6641602572536254922782) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 1269808) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023639) (lf 118756651761676) (lf 2023639) (lf 2023639))) (node (node (lf 10671546503) (lf 12080930868) (lf 10671546503) (lf 10671546503)) (node (lf 4362575917) (lf 7084360467899201519662) (lf 4362575917) (lf 4362575917)) (node (lf 1008925627905638552) (lf 107762541953072) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3375377) (lf 1153002877057630228) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1543577607) (lf 3375445) (lf 129755660517446) (lf 1543577607)) (node (lf 810742502000967812) (lf 6641602564839673528336) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 40136939708425) (lf 1130504670667014152) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 1130534364192292972) (lf 1990819) (lf 1990819))) (node (node (lf 112710479126669) (lf 1597475) (lf 882796790993518630) (lf 112710479126669)) (node (lf 61026184060943) (lf 112160387203096) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920488879407054862) (lf 1071941932995690510) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7449927727) (lf 1098953083654111240) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004465171) (lf 954852741804097566) (lf 7674737348549831868472) (lf 29139004465171)) (node (lf 16577257623) (lf 98966650126366) (lf 16577257623) (lf 16577257623)) (node (lf 48934106488855) (lf 15838961772) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443580601) (lf 8707800028486463782924) (lf 16443580601) (lf 16443580601))) (node (node (lf 10330428896601853558792) (lf 12885450816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564735) (lf 117659421818926) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 135250333057072) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 140747555733526) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 129757942218856) (lf 13356032135)) (node (lf 3825606695) (lf 7822230214356251344912) (lf 3825606695) (lf 3825606695)) (node (lf 57730333745161) (lf 1130538755527983112) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 7231790284410349322248) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603750411) (lf 963849490866397200) (lf 7969930279830390702118) (lf 25840603750411)) (node (lf 3288719377) (lf 7084324429206577840156) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 972862741596012564) (lf 14027432081) (lf 14027432081)) (node (lf 130857723298000) (lf 7674737322161552801800) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 99516339658901) (lf 918828887084204067) (lf 8560226106682844512324) (lf 99516339658901)) (node (lf 1581241) (lf 123155906297886) (lf 1581241) (lf 1581241)) (node (lf 122609976533143) (lf 882795697320525860) (lf 122609976533143) (lf 122609976533143)) (node (lf 208915800162364) (lf 130851414065166) (lf 208915800162364) (lf 208915800162364))) (node (node (lf 972861642219094152) (lf 1008918477656555596) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11806492703664705568816) (lf 7896161325630509187124) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6376054815) (lf 1130517868833275972) (lf 6376054815) (lf 6376054815)) (node (lf 3457325) (lf 11006246948) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 13288128560) (lf 1204363)) (node (lf 990878240020267148) (lf 15033983072) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 963886874261880904) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005191888) (lf 1130534361642156102) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 13624254603) (lf 3260781) (lf 9002758795676143108132) (lf 13624254603)) (node (lf 15772000427) (lf 8264843990133075312664) (lf 15772000427) (lf 15772000427)) (node (lf 12249124497688531386380) (lf 1044920335097200652) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577781927) (lf 118756383326216) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398543) (lf 10939990040) (lf 1044942872669356080) (lf 44533509398543)) (node (lf 31339638464533) (lf 954848888547246108) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 1130522263792844822) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443416757) (lf 9445795890026731372552) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421443301523) (lf 864790095440904244) (lf 8560262136579375169606) (lf 87421443301523)) (node (lf 1564843) (lf 1008900880974020652) (lf 1564843) (lf 1564843)) (node (lf 12691760790363645214744) (lf 1130517866820010022) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3449251) (lf 114359142055956) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3424585) (lf 108864805060676) (lf 9463472261)) (node (lf 352291) (lf 7526974222785304559632) (lf 352291) (lf 352291)) (node (lf 6912925767) (lf 1130481580922486792) (lf 6912925767) (lf 6912925767)) (node (lf 1925349) (lf 1071975468972752984) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 7969885242734605287460) (lf 81000834017446539126980612)) (node (lf 846771849111306380) (lf 7084360455804573614104) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8117504253868195217548) (lf 137998239137806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693645) (lf 7231871349203642138632) (lf 7315693645) (lf 7315693645))) (node (node (lf 114358941237388) (lf 10940022812) (lf 1071984262045827120) (lf 114358941237388)) (node (lf 6936804533563976614036) (lf 7822194193255813709854) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206597) (lf 13153894427) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896681) (lf 135249326424076) (lf 16577896681) (lf 16577896681))) (node (node (lf 7895918115861830975622) (lf 105557948653632) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 7822284274044454305838) (lf 4094074909) (lf 4094074909)) (node (lf 1558297153620230170) (lf 114359611818032) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3522833) (lf 7674728321559367811092) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 140750776959046) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 7822194185559232315408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745223) (lf 1130512367248523272) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 6789032397843495747592) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835717) (lf 711647910458277904) (lf 1044926379994775590) (lf 112711552835717)) (node (lf 131403384971431) (lf 117657945423896) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223437) (lf 10403086356) (lf 6510223437) (lf 6510223437)) (node (lf 16040960233) (lf 7674674271766769500168) (lf 16040960233) (lf 16040960233))) (node (node (lf 46731190542357) (lf 10940039198) (lf 8560226100085774745656) (lf 46731190542357)) (node (lf 1107986675349635222) (lf 7896071241543333707806) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103367511432038939215151174) (lf 16375513115) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248755897) (lf 9003056020057410568204) (lf 17248755897) (lf 17248755897))) (node (node (lf 10330573028832560971784) (lf 112163272884296) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1581247) (lf 7822284277342989189172) (lf 1581247) (lf 1581247)) (node (lf 15101305045) (lf 1130512370469748792) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 828744798566744086) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133852274697) (lf 3408225) (lf 130857722298476) (lf 40133852274697)) (node (lf 7046897703) (lf 7822284257551779889168) (lf 7046897703) (lf 7046897703)) (node (lf 99135754527527676485861384) (lf 1130481581190922252) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 8559955857719852957704) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365063) (lf 9664225296) (lf 8781623047872106397734) (lf 87420906365063)) (node (lf 35737416605713) (lf 94568469331996) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 1071941933398343700) (lf 5839167571) (lf 5839167571)) (node (lf 1990771) (lf 9002902895471056437256) (lf 1990771) (lf 1990771))) (node (node (lf 117110136316053) (lf 954857684640227372) (lf 9076734940747651481668) (lf 117110136316053)) (node (lf 12416622745) (lf 7084360466799689891884) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 1044925283906158628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8657838145) (lf 7969741115451901263886) (lf 8657838145) (lf 8657838145))) (node (node (lf 972878684850651272) (lf 13690830915) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1153027620231151800) (lf 123157382692916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14967038111) (lf 1130531062973005892) (lf 14967038111) (lf 14967038111)) (node (lf 3457327) (lf 127554355527716) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548883) (lf 3277107) (lf 140748495257636) (lf 548883)) (node (lf 1302683) (lf 1008922871206674499) (lf 1302683) (lf 1302683)) (node (lf 1597507) (lf 7896125303430559924288) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 1130537660042870852) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 84122371432581) (lf 3539297) (lf 135255903092846) (lf 84122371432581)) (node (lf 3825508361) (lf 1008885487811231760) (lf 3825508361) (lf 3825508361)) (node (lf 13758980235) (lf 1130493675819008012) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 7305586267904576503816) (lf 7449927751) (lf 7449927751))) (node (node (lf 711647915559436422) (lf 810737553325326360) (lf 9445831935316424818726) (lf 711647915559436422)) (node (lf 1482931) (lf 7527082315773431414812) (lf 1482931) (lf 1482931)) (node (lf 16309199059) (lf 16845553686) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 8707800026287440527368) (lf 2007157) (lf 2007157))) (node (node (lf 6641530511650192507012) (lf 11543085091) (lf 8707908145663846449220) (lf 6641530511650192507012)) (node (lf 516139) (lf 8264952087519248678956) (lf 516139) (lf 516139)) (node (lf 53332287348821) (lf 1107975678689460260) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248821441) (lf 1152999578522746894) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 15972810800) (lf 7158066364012550996100)) (node (lf 10551816850382935736334) (lf 6641512492847125954576) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926681115941660810297348) (lf 15033172040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214430691536) (lf 1130522267685158992) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 15944059559947) (lf 3178869) (lf 1062939679261065252) (lf 15944059559947)) (node (lf 59926672416805) (lf 7084324427007554584600) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 1130534357749841932) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908967) (lf 135249057988616) (lf 1908967) (lf 1908967))) (node (node (lf 10035389073414974177288) (lf 783715955829489692) (lf 1062958370958917680) (lf 10035389073414974177288)) (node (lf 93091568025198314593337364) (lf 112160655638556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544182333624451366932) (lf 1130537656955863062) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 205616661282918) (lf 82472767504396) (lf 205616661282918) (lf 205616661282918))) (node (node (lf 118208171548823) (lf 918841538447507508) (lf 8560262142076933308496) (lf 118208171548823)) (node (lf 2056371) (lf 112161729380396) (lf 2056371) (lf 2056371)) (node (lf 15101272279) (lf 1130533259983028262) (lf 15101272279) (lf 15101272279)) (node (lf 3178761) (lf 134150351650836) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 130855037943876) (lf 11074117765)) (node (lf 1466531) (lf 6641539514444890226704) (lf 1466531) (lf 1466531)) (node (lf 117661100425350) (lf 738675560167014408) (lf 117661100425350) (lf 117661100425350)) (node (lf 1990887) (lf 1130533264412213352) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049483) (lf 3416479) (lf 8781623046772594769956) (lf 95118293049483)) (node (lf 1062952877763625100) (lf 7822284261949826400280) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436432399) (lf 1130512367651176462) (lf 5436432399) (lf 5436432399)) (node (lf 130307900154029) (lf 828737101985349640) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 878296495940796446) (lf 1153055653616320560) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 7895990176750040891422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406036) (lf 13959913552) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577798361) (lf 936825693676109836) (lf 16577798361) (lf 16577798361))) (node (node (lf 31337759301641) (lf 954868679756505152) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559221) (lf 963865983540854830) (lf 12953559221) (lf 12953559221)) (node (lf 1810587) (lf 138004279394352) (lf 1810587) (lf 1810587)) (node (lf 3211543) (lf 107762206408726) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11208302727) (lf 3178841) (lf 135253889826896) (lf 11208302727)) (node (lf 15503581351) (lf 7527055287578597376016) (lf 15503581351) (lf 15503581351)) (node (lf 44535120437257) (lf 1044920334828765192) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 9445363544462503018504) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582794) (lf 864780748316999696) (lf 8560118003799113007142) (lf 7527046286980976582794)) (node (lf 1071961176664260750) (lf 711654507863588892) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395977) (lf 137998641790996) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248936145) (lf 7674728314962298044424) (lf 17248936145) (lf 17248936145))) (node (node (lf 86321931657363) (lf 810742501865848876) (lf 7969885260326791331908) (lf 86321931657363)) (node (lf 35737953542169) (lf 963857187447832606) (lf 35737953542169) (lf 35737953542169)) (node (lf 122610110881991) (lf 17181925504) (lf 122610110881991) (lf 122610110881991)) (node (lf 1108019664322756792) (lf 101164599672846) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 119307280507017) (lf 1597512) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819226783) (lf 954862082686779444) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 1130531062167699512) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 7674728322658879438870) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 127554489745446) (lf 1204357)) (node (lf 33537050976269) (lf 14228676692) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 8265096213702441074752) (lf 680003) (lf 680003)) (node (lf 123710025179345) (lf 972886381565771846) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 83572078723204) (lf 3342691) (lf 140753998184566) (lf 83572078723204)) (node (lf 7046897713) (lf 117657408552976) (lf 7046897713) (lf 7046897713)) (node (lf 59928551710733) (lf 137998104920076) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577798375) (lf 90169080578056) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206178758790) (lf 83567716098072) (lf 972878680487821360) (lf 783713206178758790)) (node (lf 1990835) (lf 864776895194464284) (lf 1990835) (lf 1990835)) (node (lf 16309182611) (lf 85222217875478) (lf 16309182611) (lf 16309182611)) (node (lf 7852433461) (lf 9445669789237164769288) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957683957892) (lf 864786796906020910) (lf 7969930297422576746566) (lf 7822230220957683957892)) (node (lf 11584834534455200006170) (lf 7822284272944942678060) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 53332287348761) (lf 828753601303609382) (lf 53332287348761) (lf 53332287348761)) (node (lf 3219847) (lf 7674521155976508391444) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 108863999754296) (lf 4630585349)) (node (lf 855771350710796430) (lf 7822104113566684741648) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026937276964839618) (lf 123158993305676) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 827427) (lf 1071971070926241872) (lf 827427) (lf 827427))) (node (node (lf 15944059559941) (lf 3342709) (lf 7969822192339821985828) (lf 15944059559941)) (node (lf 90673421238059478307651620) (lf 8264916047727113371672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 1130485979371716622) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742795) (lf 6789140484234552836104) (lf 7315742795) (lf 7315742795))) (node (node (lf 79724190736521) (lf 878307490923020316) (lf 1062963868517138480) (lf 79724190736521)) (node (lf 99517816152213) (lf 117658213859356) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 11141341222) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023667) (lf 101164465455116) (lf 2023667) (lf 2023667))) (node (node (lf 10671546515) (lf 1008905279020490804) (lf 9445777915210640457808) (lf 10671546515)) (node (lf 9224227824150015983770) (lf 8265105209906579554348) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709622493337) (lf 1130537658029604902) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195149) (lf 9002749779680795328532) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3408207) (lf 114362497499206) (lf 13221798021)) (node (lf 99517413499013) (lf 7822131135164449013776) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 85221278351368) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925315) (lf 1130538761970434152) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743109) (lf 3539325) (lf 9445777891021384646692) (lf 95117487743109)) (node (lf 61026184060971) (lf 963853888912949272) (lf 61026184060971) (lf 61026184060971)) (node (lf 7449665551) (lf 1044920335231418382) (lf 7449665551) (lf 7449665551)) (node (lf 1067481769849749676) (lf 972852292208689160) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7748434236364146507923) (lf 878307491057238046) (lf 7969876246530466807864) (lf 7748434236364146507923)) (node (lf 16577405095) (lf 7527082316872943042590) (lf 16577405095) (lf 16577405095)) (node (lf 1761367) (lf 16846094424) (lf 1761367) (lf 1761367)) (node (lf 17248985305) (lf 8707691942095406694412) (lf 17248985305) (lf 17248985305))) (node (node (lf 48929945329673) (lf 1008911876090257472) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058205) (lf 7896161322331974303790) (lf 12685058205) (lf 12685058205)) (node (lf 1826971) (lf 138004682096688) (lf 1826971) (lf 1826971)) (node (lf 3522841) (lf 127553416003606) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 130856380121176) (lf 13355835527)) (node (lf 3825524773) (lf 7084360451406527102992) (lf 3825524773) (lf 3825524773)) (node (lf 57730333810761) (lf 1130534357481406472) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241445) (lf 7969633025762309292040) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603766799) (lf 918841536031588368) (lf 9445615762534310641702) (lf 25840603766799)) (node (lf 35737416622125) (lf 86871887822876) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632368042000) (lf 891797948303196180) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17248886993) (lf 9002893888271801679880) (lf 17248886993) (lf 17248886993))) (node (node (lf 117108525670547) (lf 864785690951942188) (lf 9076689904751377694788) (lf 117108525670547)) (node (lf 12416622745) (lf 112160789856286) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 137999715532836) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056427) (lf 118756785979406) (lf 2056427) (lf 2056427))) (node (node (lf 119309428007061) (lf 963882476215304227) (lf 119309428007061) (lf 119309428007061)) (node (lf 96718788228421268288241712) (lf 7896125296833490157620) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 794719) (lf 891820488761327684) (lf 794719) (lf 794719)) (node (lf 3457321) (lf 8560181045397803286550) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 140748629475366) (lf 1204359)) (node (lf 103914386137229) (lf 14362894422) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 123158187999296) (lf 1728707) (lf 1728707)) (node (lf 141302345474265) (lf 1062958374113345606) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 2885787659) (lf 3178861) (lf 8560036937906308562980) (lf 2885787659)) (node (lf 3154485291) (lf 702645109585575960) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 1130512367516958732) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 107761266884616) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898509) (lf 918841536568459288) (lf 891820483057057840) (lf 44531361898509)) (node (lf 64325255864371) (lf 8265006121918684200988) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158341) (lf 1130511268676403222) (lf 64327135158341) (lf 64327135158341)) (node (lf 134706483601589) (lf 8707908112678497615880) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47830836371475) (lf 11678277678) (lf 9002947965552190685254) (lf 47830836371475)) (node (lf 1548443) (lf 918828887084433452) (lf 1548443) (lf 1548443)) (node (lf 48933972287513) (lf 891803996086911014) (lf 48933972287513) (lf 48933972287513)) (node (lf 3318163) (lf 101165002326036) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 130854232637496) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 6641530507245635469328) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 698134917183275016) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876611) (lf 1153059507275825232) (lf 876611) (lf 876611))) (node (node (lf 24740957888517) (lf 3277175) (lf 7969876235535350530084) (lf 24740957888517)) (node (lf 103915460010125) (lf 7822203197156533583896) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 747682759824424974) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 9445471630853560107016) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724123619464) (lf 954852741669879836) (lf 1071975465952673840) (lf 79724123619464)) (node (lf 103915996881045) (lf 7084324430306089467934) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510599237781) (lf 2056240) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880279) (lf 127552744914956) (lf 16577880279) (lf 16577880279))) (node (node (lf 118208171532423) (lf 12080144436) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575901) (lf 98967723868206) (lf 4362575901) (lf 4362575901)) (node (lf 778323) (lf 138001863180336) (lf 778323) (lf 778323)) (node (lf 3408145) (lf 7231952420594004721684) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 130855172161606) (lf 2617319431)) (node (lf 1026919682631049378) (lf 7084324422609508073488) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852103) (lf 882790748243132424) (lf 48933703852103) (lf 48933703852103)) (node (lf 8929278100447367282850) (lf 1099009161364930670) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552868493) (lf 734170311808974864) (lf 891803990382477350) (lf 112711552868493)) (node (lf 61026049777679) (lf 7896161310237346398232) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879407022094) (lf 1130534357884059662) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16040943791) (lf 1152996279987863560) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190509587) (lf 954849988058832926) (lf 7969885253729721565240) (lf 46731190509587)) (node (lf 855785096216887446) (lf 864777994706092062) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 65426915254295) (lf 16846258284) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443449529) (lf 8560262104693537964044) (lf 16443449529) (lf 16443449529))) (node (node (lf 10330573011789929414664) (lf 13087801408) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592303) (lf 123156980039726) (lf 4362592303) (lf 4362592303)) (node (lf 2056395) (lf 882806692436803640) (lf 2056395) (lf 2056395)) (node (lf 3473693) (lf 7305649325995941199894) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7305658333200028598407) (lf 3539291) (lf 130857453863016) (lf 7305658333200028598407)) (node (lf 3288653833) (lf 98965710602256) (lf 3288653833) (lf 3288653833)) (node (lf 99135754527527676485877828) (lf 1153006725885853704) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 7305577260705321746440) (lf 16443547845) (lf 16443547845))) (node (node (lf 3154370575) (lf 1008885487811190800) (lf 9445669805729839185958) (lf 3154370575)) (node (lf 35737416622097) (lf 774704902646890524) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101206673) (lf 1130522263658627092) (lf 15101206673) (lf 15101206673)) (node (lf 140753462198480) (lf 7969885227341442498568) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 117108525703317) (lf 918828892922937388) (lf 8707800059272789360708) (lf 117108525703317)) (node (lf 1515673) (lf 7084333445201925619756) (lf 1515673) (lf 1515673)) (node (lf 135804116066455) (lf 891802896575283236) (lf 135804116066455) (lf 135804116066455)) (node (lf 208915800096828) (lf 135249460641806) (lf 208915800096828) (lf 208915800096828))) (node (node (lf 972878684850667668) (lf 1008918473160097859) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11806492703664571351088) (lf 8265096207105371308084) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 778271) (lf 972885282054144068) (lf 778271) (lf 778271)) (node (lf 3506477) (lf 101166076067876) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335435) (lf 3506497) (lf 13959299120) (lf 1335435)) (node (lf 990895282651873428) (lf 5756068777307456864272) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 46734412128261) (lf 1008922871206674504) (lf 46734412128261) (lf 46734412128261)) (node (lf 1013431976714764496) (lf 1098987171132375110) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11476787339) (lf 3309933) (lf 9445480653445977653284) (lf 11476787339)) (node (lf 11745452171) (lf 85772107743256) (lf 11745452171) (lf 11745452171)) (node (lf 12249124496039062568972) (lf 1130531059214909452) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15503777959) (lf 127552476479496) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175837705) (lf 10201096216) (lf 1153029265336860720) (lf 26939175837705)) (node (lf 64325255864357) (lf 963856087936204828) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 1044920335768289302) (lf 48933972254741) (lf 48933972254741)) (node (lf 134705544077493) (lf 9445804897225986129928) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10268893331) (lf 864790088998453300) (lf 8707836089169320017990) (lf 10268893331)) (node (lf 1564827) (lf 11543314476) (lf 1564827) (lf 1564827)) (node (lf 12691792317210304249880) (lf 1130522264866586662) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3482023) (lf 118757188632596) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 114362363281476) (lf 10000343173)) (node (lf 417827) (lf 7822122127965194256400) (lf 417827) (lf 417827)) (node (lf 5839052807) (lf 1130484879457419272) (lf 5839052807) (lf 5839052807)) (node (lf 1990885) (lf 1130537661385048152) (lf 1990885) (lf 1990885))) (node (node (lf 81000834017453136398098436) (lf 3187075) (lf 9076689887159191650340) (lf 81000834017453136398098436)) (node (lf 1062952877763674276) (lf 810731500642664472) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707800064226900869260) (lf 828747553117241358) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 7674593206973476683784) (lf 7315497005) (lf 7315497005))) (node (node (lf 114358941237384) (lf 10469531676) (lf 1099005860212703280) (lf 114358941237384)) (node (lf 9002857885867424759972) (lf 7895981169550786134046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 13154607172) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896665) (lf 6789140486433576091660) (lf 16577896665) (lf 16577896665))) (node (node (lf 1253401) (lf 107215269199936) (lf 1253401) (lf 1253401)) (node (lf 499765) (lf 8265006131814288850990) (lf 499765) (lf 499765)) (node (lf 1827037) (lf 138002668585008) (lf 1827037) (lf 1827037)) (node (lf 3195157) (lf 7674737328758622568468) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 118761215164496) (lf 4764917767)) (node (lf 1368103) (lf 8264916043329066860560) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 936833943771676680) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 7231754255613330292744) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552966797) (lf 774698305241579536) (lf 1098969576328527910) (lf 112711552966797)) (node (lf 131403384938639) (lf 123155503644696) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448785) (lf 16845537300) (lf 5436448785) (lf 5436448785)) (node (lf 17248936173) (lf 7969822176946659196936) (lf 17248936173) (lf 17248936173))) (node (node (lf 46732801155093) (lf 10603749406) (lf 9445669815625443835960) (lf 46732801155093)) (node (lf 1107989974287171734) (lf 8265006123018195828766) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103366625961301253300994070) (lf 16846323828) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 15638143161) (lf 9445777877827245113356) (lf 15638143161) (lf 15638143161))) (node (node (lf 84122774184073) (lf 116559171977288) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 7896071253637961613364) (lf 12953575599) (lf 12953575599)) (node (lf 15101305037) (lf 936849887965347896) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 1153003976569258006) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4899086345) (lf 3440993) (lf 134156257230956) (lf 4899086345)) (node (lf 7046750217) (lf 8265006115321614434320) (lf 7046750217) (lf 7046750217)) (node (lf 1663051) (lf 698139315498287116) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 8707529810309797806088) (lf 7986815079) (lf 7986815079))) (node (node (lf 96216999387271) (lf 13087408144) (lf 9445705834526858215462) (lf 96216999387271)) (node (lf 4362477585) (lf 7084333436405832597532) (lf 4362477585) (lf 4362477585)) (node (lf 7718215763) (lf 1130534358286712852) (lf 7718215763) (lf 7718215763)) (node (lf 7986913395) (lf 9076689871766028861448) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626117) (lf 963877534184423468) (lf 9445669822222513602628) (lf 99516339626117)) (node (lf 12953526425) (lf 810742495758942252) (lf 12953526425) (lf 12953526425)) (node (lf 9076770979996205891734) (lf 1062939682415673380) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 211114890362944) (lf 9445480641351349747726) (lf 211114890362944) (lf 211114890362944))) (node (node (lf 1269787) (lf 13691805772) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151800) (lf 918839882200711232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123160269340830) (lf 1062957274601717828) (lf 123160269340830) (lf 123160269340830)) (node (lf 3506479) (lf 129753378816036) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p39110 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c160a281c50a3e00e40b2530383da00fc04553018e6a0d722a6c1df011d15262a485c10a994bfe39a857e886b104421a52fd8bca087297dc3a305c14be601c851f028a109c0cd88250f8b22fc3e244b7882212da97bc6ad0d8112e628485da896f012425c8432895312dc25485daa5eb15b42ed48b980b24baa41bc8c1111618e2395c68908164b6c2ad88370e5621e445c47978f2e20b2458c8bf11614bce204802f084d4bb620892eca5e31f4c3ef528985420eba413d289104d4bbe0178580a5db013421a52eb88161a242a98442a5d314ec0c452e7906e225644a86a4a5cb172c25d489590f222522c0c4090cc61474213457f8afe17242c052e380ea48d2970c5050af94b7e28f8426a5bb19dc29c9280821b104408652db8d12156c22152d983ce112e032808e86bf1a6c034844a86bb0d741cd835ea5af00f409792a2a5ab002c0de4445882611121a3c06f08910d0e1a3839306854b4e2ee85f90c3d4b460d385fd0af94b3e0bb85e50a8d1c9631c87251116230445952cd87720f0c5be52cba5963e5c0e79032a59707340e98f9ea5934b249658ffd050e40d2965c28b05263fda964ce9f1d2a0a247474727917e22c439352c7a11a401c1918faaa58b39cc75283231d1d4b0e120804704a94b061ec85f124c94afe0a38186a57b007406491daa57702d493586bf05664ae646587f5914a1fd23fcc8230ff14ade14b82da84bb19ec12e52b58a6a176a959c3e306ad4ac60a381bca55f1e0431252ad9086231c42752ab828e0632954c78301254a9e31d863d0db61bd2952c09b02114a8e04d80e4a53f05bc94f52a18f0a1892313c4110bba177c21b46258c4e16fc312529f8bca0fd2110c20504414a762fd861ea537026c07152998a0e1c12454c8c111514a5e04d8106a52b091414d8026a5270f7c1fd52918032195a455c8a311554a3e18383aea51b01340c4528b84861a6432b4565829a1594288528991821ea2400c8b5100120c641888bf0f4d4a1e6f6831d1a054a1629292839192216645e8858a50310440218434918b195c3b687030bb50fbe1eb83ee8f3723143cd887d0c1149fe1db83f0884b1024212527d917e20c293dd27b24fa403c1368ffca4fb0a1413c8ff2a4f73fd48118273201149e6032808a8e031db438052778812197423284248e031c042ed5275a4ea048408a8f6ca4eb3c8c08e8f32a4e7051c0c452718902126a075c1a70bfa08da073c0e7001a03aa937c4eb025122261f28888a4cb4994304526d84060f6c07b822c90d70f5c435526b87861afc3bb5269877217b4933c60b24cb0fcc931c883110a207a119c207046510162c9860484271e743f041918402182429082128317062c0078190880709040208679066a096a049c4050722100a048c09300160242930c04d08611e3e2868025002e15f42bd869b08911e36004878f0f191136039844ca4bf21fc3e6c8bd0f99113620985770d36113292ec66d085d496e02c811f203a047c02b8051246a402229ec5330a7a176a92cc30f075d495e2f184c0a4ab1c743b35253860e0d62928c04d031921ae1dc83f28f271e4c435859c888f104c223524f882209040278026a49b14142ed48ad85320af23dfc8c10f7d1e5e3cb88ac99ab335c66a85daa49719ec0278432a49321e441647e990d223043f444478ad6111a923c691247d491628f8acc8f8705241d747998f321f0a051c20b0145490e451886aa483104c223523f8826112291cc6970d3e0b8a91ac41324711e8e3f3860b0f46221a3eed2350fb948f6269923b8f3e1f8a91cc69f089147162f091c4a46f0f4410f484d909a48d6468887aa46706040b78026a46305ac0bd8026a45f0a64173421f8bca087a916c5e30a8948ae209844ca453104c34f844ca433081490c522787961002912c8290f6322d43d85217840a485a911c8d1109948860b2882b0f83228c3e0489b916a226a90fc5df097920363d1880ca43b2304413485f91a2217a428c7d310f91e7e3cf88508fe7231c3f9521ba3a621f2431c85f11a2230a3cec79d10c548662f392178796088290ac827118221a28e3c5e7238d484e40588bd0fa94846103820b020d483e40588bd1191483614c82e2a4171f644665209814a1ae48fc520780f63a4a902c185085a1532901c3c907f548061bc91caa3ff0d841d182eaa3fb036c11051fb848a091c1d751f985320b0a8fbc063011a003408351f5a3c20fc28f9c79f0f7204a28f8c8190fa7231c3e947bba3c20fba3d0c7a10f7547be1e682bc846b041411a4809918e20228f6c415082e176a8e0c3c32381158627e8560a3d7037412782c4a3d305443838546a3cf0c1c8f2c299079a0eba8f1c201042547868e98818a3bf0f3c8eec17507e9476e110821d079e0632444c207034a08ca086c6770869042e0858015021920863d188208f171e2c44486388ffb22943fe47fb91a21fea8ecc147004d475e1038234a3ab14142a351d3918e23128e8c817239f23443ee47e5910a1f928e6c0a50585472e1e383faa3930f3415f51c7840a037c8e2c3d10441470e1eb83b704020bbc1f980b1103e08543ecc7a10fb1470610080b1042a46fe09491bd8fa6231c3db43f78bde182a10fc20502ee087a1fac205043d0e061fb838107e946ee10083b7042546e610185f107b208aa8dbc485097546d635b83a90bb5) (ReplayFast.packedGroup 6 0x4fc63378256a7df178490b53ed84ae095431d800b04d54fae2f08220a7d301cc92053e787ba0dcc1ff526f816a03bc178822d24de4f963dc87e28b3f147c2cf9243007220ac9c453e383be4ac2512ca2501ee28829f0c66f27bf010412c51d980d647629eec06f26394d36291934ca7b71e7c40948798cf621e27edc06d1fb54f661e583faa7af011c12c53c18cf64f029dac04b27694f562fe91d6a7a7011c09d53d18cf6013c9c153cfa3ce09aa9e6c04b0cf20cec12d53cb90c215729e4c04908614f1e2ba922aa78b19ec0278436a787051c199818ca783013c21a45678ace158c2ed53bf8a7649829dec66d10f14eee02793848a8301342a04879809221e29dcc49d276f211c40953b58cde4ece199825aa76301d492353af80e6491a9d6c691068d4b6e33392daa757121435b53a9860e0d6a9d3c69f04d520c64188082a4f3019c04741e783ce49e29d2c04125b14e8e29493a190b221b29cfc67904b54e7618383e306b54e6e2df857ca73318ec91f53978c7609629cac3cd23f14e4e06b84bea72306840a7538f80ca0794047538d8082019c9c2538b8cde09629c4c51f084d4e1e38e8548a70b1a4c337938384d6096c8f38258a70319ec12d537f873a0b0a9bec67b04b14dee98785550f271e4c41a5379808209529bbc04301194dd60ba84c5879e179c1fa44bf897e170c26253738d9a1bd2991c14726464ac27edc2df11793f667ec85551fb514de1f2835a8a6314dc29853578cba4d5a987c05f261d4dc627e936ca6df0dcc1fd536d8c124dae402887ca6d3051c9285367860e0cf29b2c69d04d542fe15086569faf42fc7eb536387c210029b0c71d0a8548963308095006a0aa405e9225084949de2489276a6bf1964973535d8fa646ea9adc39504414d6632c86a4a6af20b4902535591261a929a9c8110fa14d461ef83fea69f05c40a75205806a48129a6c663084d42ae851855721554d2e02193498cda10ca9a3c5cb0c454d161e583f4a1930f841174fdb8ab643227eccfd90aa63f6a9a1c309029d4d06033808ca67f090c013933d861a053a45fc8bf2162424c13c90a0a677179c10e53398a46306299bc5e30a8a47f62e884bca17f15542ab90be90a7214c4144f61a3fa3d8299ac7e70b794cce1bb835ca65717ec11851fda62a47f47fd45418a82043298ac069248122de03488b6a5f3121c0514d799aee35e42ed51ff87c647fa96dc49308494aee01e813ca4e31d4c2a552698d2e48aa902c49324ed47f62658ff886730ce42a151db87c60d628dac0c1004d23462fd91d6918f1e1404948c18bc2087245fc8bf214a09d484b48bf84fa0a3c84848bd8d3209aa3e0c7c1001122de348922a916b071497c4701a3da1c02452c063247d228e3be9268911f08148ed488d840e4c52395c05f0e5522161e192ba91071dbc8da487988224caa43bc40b25b521d626e927090e7178c90242278406089a116c2030459208e2f391fc849b08e4126421584020852108c201042110862048420884710242114429881210a2115c203045508a6101822884c708ec13144438816110a11ac3e704691f9e41187e68fb7208c3ed47cf90461f3a3dec8230f79201e4428806909322144414815910a2122401c81510051eb640a87ac8f2b21e43ca47b390f21eca423c8a5108d20fe452883e8fdf22943f747b9914a1ee241ec8bd1079202e45e880a900b231c40247a5918e1e92421c8c710852046468881080c32344030479191461e42438c8a3116d214e45a88528f5f23043d74305917e0c123c4c8bf0f1118e6447863890df223431c45bd90ee16f2436c8710b79204e43985bc902321b42de480790ea16f2402c86f0b790e3e409838e8f4b20441c74305900a0c123c8c807060901863d2806080131e4400447898f1200223cac79500114bf610292fca6631a5c22252d38b424b4a997c1f1012122e622f88b8868f104c1a3425d8482097294cc76d2531159620b856481d7081c075526d8bee49b2930c41124c1480e1ef9202888f01cc223525d882249728e2c2052389053e104814e8e0b1db4382426b848609aa244c4150911086e102821a843b081410e4223840a088a12dc24104b5095e120825684b3090412c4431882210c221bc411086d1ade3b786b68a23105c288425584820952118c207046108de1038236845f081c117532d878a1dd2219c411086510be208842ea4971044925532b896210ca994c3a3073a0d62993c5050af14c960ce8026a64703e401352df8bca0632163c65d105a4b7a160c2c1072a0b1a990c7350ecd48560a881f68b03160490a859ea63716f41c7931b10e94b7e01c92dea63f01a498ec697247d0d7e209856906bd12de33984b6a3cf0f8c8f3531b910a204a3f6c8150fd94c662e08578a62f0d241d7489580864b62416c89510594c561f2822ea57b179c95e531390fa215e4638856a5bf102432e92dea62347c41f6530f88164c3a380c7010bb6053428852b580ea48a229fc53f2569109e2048426a61f15542215307813a176a97ac06f245522ee0f59306916715cc97a45318a62176a445c5e30a8d1f263488449882601a422440058d0a1ab439488b31176230440a888b0f9218e4002819a9133230444c530d8cc6148c388530b8552198424b92f6a61307b4983c03f011d4bb6336853b25d9203e468880f071d)) (q (ReplayFast.packedGroup 6 0x251e65082090416258c4a38e5305a6369412180270c9209aa4a3c9630416081c08782090416391412180270822251a650cd7f2a423282716cc8d12860e5c1d482c30bb208241cf85c70416130c208802704860b8c6e48e4512c635fc7168ca09aff0a941548d7e9c8b391416a82d11b5139162ec85cf0b8e175465b82d319a937261058207021d32364a1839707520b0c2ec8209073e171c10582071b9232346e68d6d2a460aac2618411004e090c1718d8b12c60b5c0878cba92870e5c1d482c30bb208242e3820b128637246468e451ada548c26084c30822009c1218d8b04e61b946e255239ada0aac104820b2a46125c6da8411004e190c2194e45872e0ea41618e169c5b322463d8c8505a20a9c4b14e178412082ca9449439c2e0e5c1d482c30412082c4a182a7055254a46424dff889e27724a1ce17072e0ea41618dff0bb208242e3820b1c8a130c4a195232a3e38b4625952984b209043208026aa4f0f641f855238412082c4bb8979004d547ea8f84950922324aa8fcc99092e37ca4a1c3a904120e7c105820705c2258c4a380271286547c4bb4947840e25e44a3951f81ee330c24b8c7a9897547c13682831895547e6b48277188d4846908828504f235a2908cd7d04da3682722c39707520b0c10582090822009c3218dff0bb2171c21984c11c8a0a1413686e51b4139161058209249e34aa716c1332421385e1cb83a9058637fc104820b1b4a385c01382411c59385e1cb83a9058637fc6d28e171c5b09b46bf4e178c8209626ffc5d90412171c1058243004e104432084c32a4632846ff82591afd37fe2088dff054a25e42498e2d1c2e1b947224e178826385c208951f1bfd548e2e385d90822130ca9182a712f2549ca948285193954a62e385d90822130c15389792a4e324c24886e51931549e2088497092a37cca92c2850dca37eaa91c6410822548c1548979092e09646ba552384b232124b1c209041625944b18026aa430a9c642551f88a625ca975c19504511e4e2a9879325d5547634f807527a1546e19a8256aa3302ec10a55178db248fa361c6c30d92195aa8ac4dd01760854a0594a4aa2747d43bb55118bfa1cd40dc857caa1f1dbc35a85daaa1b1794050809b0bb60e641105387830a4e1aa85c1b1036e009aa84c29f05cd541e20884150975541617d807b0259540e1f285fd037208caa80c5ed182953fe1f281a5045d53f62fe81a7046153ee269879f10c953e62fe81a7046553de1f281b5045d53d6a7388510c1153ce27285ef29e3539ca77c8510c1553b63de8886a9d7036c11154e98ba2172c2be4383845a0ad63ee860885630ad41c182b0a99f1694a6754e7878202c410a54e58be22d82a71d1751e0a11548c854e1889e119c76d54df8a2e127aa6ec5cb098212f4026947ca9b71c3c3bc928329a51ace3598488a9b317e42d3861ea9a713f42c58528a7ff4ffca555099876a0bbca69464d9d66433413f909885d3193439042e585d20e7417254d782ee4bf2a5ac3cf29695356a1e926aa9a70a5c15954d189fa2042a67c1770a89533699482e2a99717848ef54c981aa0872a63c7810c4153161ef82e2a987029410d54c1852e0bc444254bf8e1e0c9aa5ec03f011952ee1ef83cb06fe1e141ff54b9878e0de41ff549da93a2322a5bc0a5055952d60ba821aa89f0544a2754b387be4802a0bc3c1282e1c3c3ed88cf29550b6e3f282daa9630dec1ff47ff8cea095a3f2c7e50ffd52be3bd8092a81f1774a0754ad81aa4862a55c6bf0ef152a61c28326a94f054429354a589021272a51c5b30c4152862fc8622a93f13dc311549d90b214a2a4dc2652565526636594978d8a195aa4ac08702814dbe1ee936ea92716b4a245491877e1c3c3ba548f87a2034c10d816702e6021494a945ca91b1204408521583264852a44c0cf2911522e2d99448a913030c0135487860e0d02a42c5cb0981520e27b8140a90347843ba547f890e130425e947d8ce610d2403c807119951ee8f08776a8f3151ca3bc5d1098151263c09448a8eb120424c54738ef65122a38c17d0a8d51be2f091c507ea01140638167004d483e1df920f0ee951b633b8432a8d717841fa545f87a2517aa34c509029d519e13890dca8cb099407f82e0a8c72174406832aa8c31f6c42e545f8bc24ff2a2ec0d304360b0c15e817328b719d412d5459878a515e35c8776a8ab05d41a054538792507aa28c5050af5513e3838340a89b034c10d544b8f065102463c37f118d512627b8624a88f17e42d4862089ab120426a544582fa0d02a21c06d004d51061bf8092a87f018c087543d919a2124302543b827a050415e8063281150e636680d7058548ee91d84d4a86f0f74a1ac37507f550ce2fd8888a8630f741ba83fea8270f9ca09542f8d361112a16c15b23c550ae97891e2a41f483c193542987460afaa13c18307e950961bd8092a847216429254218bf2169c310541f87be1002a0ec4fd0ab9506e3c29414a81f17e4a075419a816126aa0bc3bb0176058c10854158b5a5042a09c10111a150462ee8620a81f1684310540d82020b9a0ead3fb03a9502e42387d6a813010404754078d361122a02c8151199500e33c8256a80312242ed53ff9196211c24e53fd81a608829fdc7d30f95472e1ee836d23954fe61ba8092a7ef012c12a53f586ea231a9f9c72306b5) (q (ReplayFast.packedGroup 6 0xa3469a40ab8dba360a02bcd352a3e02ac02c805700aa365c68c834d03370a346ed40ab9a6a0a9401592251b5a36d4a8f8099010609dc14680ab1b2e35dc6ed834d276a34640e08cee815734d41468277054a082410584c9099602ac9278d691b0635fc16f8cb4815734d41528db5244a547c04c80290bb2171c25e86dd015602f66c18de9276a33f2055c1cf02a2081458d815d0dba258c71e40998bb2082410285c7041632746338e291c2600ac6d6845b0816016404c80bd054a35f4120924f097a37ec58d89d913ba02ac013804b19f2066c3d4808304ee0a340e08da11c8a37920cdd21d0f1a055c21140bd993a319c7148e131b5a026402c845b0056176410482050b8e082c1418d7d0482493c25e8dfb16362e5c4ee80270096093c67c8be502b6058c041882708450266104820b092637ec9278c90812f01540a281c101061ea43d387ab243a1ebc3e28801084a108c05e80bf03360664180862b0c5e14640b18099012e083c2fa83d9060a4c6aa8fcdb5248e354293ac669074a175435886570eaa1d2438252718dba3292914c6dd005148966da88a11aa1394e1468de49c8b0d3468f4dc985c63722649c02b005e324a716cd3f08aa350a642c283051a35c2016c02d005632126e0d27d0a9e110a6dacd350522310a6d6c123023e3262680c04d257d110e02c844299eb0824102804b031132a6358928a994309cc6b6483190ee07044184c898412081c2b581bc98af19cc61bc4af086530666e084131b7210446da85cf0b8e17543aa87491ba2150c6ea85790a3a154c50149638b8e17549388c189287191436748a18dd600a60148d34900702cc5cb40299aaa250c1cb83a9058600a440188a118ae17542e38043007e15142ec84c3186e0aa44b184971742328467a8c89263a33ba650c51f1a99258e2ea85c7008600fc2a282a912c637dca928df32a3e04845cb8ba114b6165c0438aa89937025408a80bc991317642e3841908a2130c5cb4c579006310a450c39707520b0c4a180291006310c61b80431a7e171c2ec8043098600fc02082a9092e315c4504c7f8d32545c13548a1892e171c2ec84c3072e0e9498e8b9719de114c67c8753068a228262bd31d172e31fc6a184531aa12be663f8043008200fc62b820515f248447ed8c891552056c0ae8b810e3a2e82644c08724ea296a63fc043008200fc3a98c57840a2be41cb85c7074a17541a2854b1702058c5d04c378bb2171c61b8043008200fc2618ca1190a0a1464e8c570dca547c3a98c7f1926171c2ea8c9b0a8a147c5d04c5798fe321464983970b8e0e942ea8ca9068a152c7164803900632024bac20b040e043c16f82771911200e0148943100625d462b8291199e372416f82771b41315e1488c571bf6013c648c2831af9315e08f8455128d25d698e82911c25200e14188029143171c2ec84c3040a17542a5897517022be45d0870f02c63402401c80300f2312c1548943072e0ea416185d90412171c2ea820b249e012c33784c3051a2284a8d854b04ee364c6718dad092e148c5d049758dca547a450c2771b1d200e14680290d1a0aa44a1839707520b0c13588a10dae200a4a3c497244922861cb83a90586173c2ea8d71069a0d3c6848d870ebe35ec2be855703920ddc556480380260e5c1d2804b0cde4fc494588030e2a0d02401c3a50baa0d3ca90402992860044009839707520b0c2ec85cf073e171c1d285d51106251c1718c5705060a4414688a10052360c72488031bd122861d285d5190a327464888038cde1a4c1a795228053171c2ec89430b9e175444183a9073e251c1718c5705060a441468e4509860b9c014801100260e5c161811f12ea35444018497275a37ba401c2a90b9e175452d88031bae37bc1a6834f24521d7c2be48038552081c59d820515f207fc330930b113e22843d992491006394c214497592ea37ec330930b092e11546bac89f249210924bac68708160aa435686931aea35c46eb866f0cc24c2c24b8657112e25d437e878a9aeb1a4c1d285d5069a0d3c6ba866f2a47195ca90d51b0e0935d62e784390baa160c6ba8d091b0e125c2ad8ba29c8b004400983a50baa013c6be95211ae1315e1d4839f128e0b8c2e385cf0bb2175444189430022004c1d28e4518ae10644b182850502319c62995218d2619b41a786570eaa1c1262bce45186e0aa41cb83a90586250c1cf894705ce356401485d903fe08142e3820b040e130c62b86612616125c44f88a115f22cec3d99249100610a40838e5381da0b2408880bd060202641ec83b70bee08b43ef87d3100a14648f14e4587520e7c4a382e71ab2391409986f5248e351c2648d429c8b082c10383a9073e251c08382e69c5b148c1918b8292c7258c0278043188d258e62b80411ae9251e4a389631a5536962f883829aff311c625829104d61a4c6be496392c6251c6258283050a09ac3498c6692c732042e385d91286010c261839707520b0c4a38ca1008635fc4b18d749aff010c142826d174e125c6fd8c8d1b2533560878cd4991b1a4c13549478b8e17641058209249e130c4a18041072e0ea41618947186e09dc644826b0d260a4464e49478552251c4b1c497174d251e62b82771b2609ac34982911bf5250e1cb83a90586385c4a1839707520b0c104839f041632347168ca1128e0b8c121898d004d) (ReplayFast.packedGroup 6 0x1a4c1b045d584720aec014800b271619a412d801b04820e942ea8963066a1aaa4b1c39f074a0d6a107c963041e362a4b1c27704f636c2355c705292d0aee02382ba847302644b18239189e311c1408c53069a02641408c530eb631dc62085cf0b8e17543af87490afa318c63985570dd6317c30e8603186908e604c89630b9e175411c8d6d190a0d34684875b0ebe1d242be8d7b1b0e155c6bd8d890b9e171c3758ffb0c3a11c43018c2284730a1c1418db1069e173c4ba8dcd069a343c11c8693048619a41d285d51baa4ec43aa86851b72160c6e887050816156c37f86650d5525d6349824324ea1d7c60c46ab8e4a285c355865692c7312c6c58d6d04e2313a477c10f02710b7e02682de8f2f011409c462b8f2e4c32314c1ad03ed0c060ef8088857719d415d8258813318ac6978067060234d40148629013118ae1808d3904ea34d2180c377060223bc031806700d201946858d0f195a346413c862a91df00a4452c03d011d18a615d86288c57347c05e84cf1a450c06180800b007a00a2016c209041600b2180c8a50602023c0c985cf0baa018c033806911de02f43a485831ec2258c1368d9b0c5632da4b1cdbd0c5632ea477d2111b8a32846c548a5860219d412c82bb07520e5ca1d80908603024409a802900ce1bac18048a18ebe0d02429c0ed026d20e609a803d011920c6104820b048601d401348278666151a400c00b021d1f1642984248f8301b408747af878a1dda3d5cdcd04ee36a23d3d1d107e11e3603a93a68c5f1fd440e462b899a132c70d45d9869e15f2180cd351aa209e469742df8412081497442c98592362c1488da0859309dc13f8dc4841f0a346c740bd8032006c346927480af1f040b2402d8c82190c013402b8ce6010c61b4029805234d4015824104864842015c02b00ae01040168d35050a34aa02bc02d1a6a082c10480270c8200ac142828f011e34ac69c836f04b500b66a88029914200a402b802d017a1b7471440bd805600b469a8029017a19d4020825b051e0dc46ef40bd805a34d41428ffa805b083c01680570da200ac12180ab04be02f46f784cb060102f61058209005a090c05e80271a6a015c7ed8c81024217642e3802b015612f4249813d11dd02f61078d35017a00b401580571fb601041428cb5099635da107c02d18fe015a05ec029005a17642e3802b048602ac25e80570dba3f6c69a8c81075208241cb820b1bf6124c05e8413004e010401f82bd1afa33e41528af9172e118c71c40bd999e132c70940579a8e00ac01682430412082c02b8041004e104c10740579a6a00ac01682c900ae090c05583a9072e0af491a85d90b8e12f405e82df09262e5c22784651c250b7e16f8dee8a33190432786ce80af0a8c31480570a3118a60208e1680af18a491a80568c5310e405e82a50992360a28ccc99054a3fea211c377035a1cd41ad42c987520e7c0168693005609ac17388a5041f351c6a184c91ab107fe0af94da817f057466e40999a560a0469c40578bb2173c2e385d5192a0a946bc402d9a6a015c01692110bb2173c2e385d5248e0262055c2090416104402180268133365c1368d7880af015c6a384cb1961015e0168d3500ae48a49084097950628ec05d8a5880af0ea41cf8dc8805b351c1058209249e17642e384bd048200ac0208027005a3204105820904820104013924f1a7e124c6ff402d8826350a015c3a9073e082c10392252a3e00ac70580bf1c5e00b4171810f099e3322016d2250056317ca8f8e0b005a34d46d68db501320164104820b05060a347fd8ddf249e4ed41a6834f1be633cc68d8e3308aa20c2015c1ff005634d46da92252a3e0264014809700ae124c64a80ab0179025e0ff8d35244a36d4a8f80990052176410485cf0b8e1754105924f0dba025c26482831b0502f605e8c94805b0824105802d249e324a015c02b03ff547c62d80bf099231b205fcd35005236d4912951f0dba0262015cd352a3e176410485cf0b8e1754105802b08b6119c6f7924f012f0a0c6bc402b9a6a48946da951f013200ac04b8c94817b132465240ab899625d463d40978052132493840579bde1b7416f402b9a6a0a0c69a92251b6a547c04c80290bb2173c2e385d5005635e426480aa8057015c69a92251b5a36d4a8f8099017a082c104924f1bde00ac0ff8277051a365c6ed869304d60d349da82c91a32025c67740bda44a082c104924f00ae00ac69a8dad1b6a547c04c8059041e20cc41c921d0f5e1eb464d80bf010609dc14681bf09920c04211851302ba33d405e43019c060c0466140bd817a338c7ed8caa841f489402b8d351b5a36d4a8f809900520a3410743019fb6364a107c20f0602132426586dd0bb20ea42e7839f0b8e1754105820705c63352180c20b0412493c01581ff0d2609ac1a682c90dba0b7c26480bd012e348a16fc4c91c05083e02c802b04ee363c16f87a901060c0441487b1041d0c060df820b0412493c6eb8207084a108c3148513088633d42a78ce9037a070468942df8f5e083e64d8cbf1fb613246f44057805634d491280291b6a547c04c866905460a9402b87a90f4e487493e820f05be1b741058209249e385c02583010992376c6f78cef2a364d3470f43019c0602f46f4934d2a36395a16fc5d90b9e171c2ea8d791ae20164625834d069e342443b8d86841f)))) (q (q (ReplayFast.packedGroup 6 0x17946178c330d7e02d4274841b094153ae40b92d7a39e386a8eec175079e0f9c9ba94b523ba21dca7c85bf23ae08cc07692d7032607f42c28c27185e30cc61a84e9090210ec62354db87b2386aa55c5c10ba2130aa38c7f105fe309c5989471176601fc3eb80b10f72138c096548590320fca914c24724511fc617f87f0a8af0f341f394b523ba031c06c85bf0b8a08d4a0280268fe3089c69b87f0a3e7474ca2b4d9ba41634e269ad1d30fa634e43bb8c95814a1ae49ca47fb8b7e52123f8cd3523cd089e1dc8307192a394c5eb8bb307ae0a5c11387d10fe251c46da83cf02ea47cc617422797ae473c3fd822716ea31cc12f8d9a992b0c1c1e694db02ea35c4912833d0cf2090417f8a1d17ae309c61783d700fe13a4a558b7501de32541135481a9020fcaa6dcbd7079a0c1c1dc82f707ae286450e8c271662525ca558b7501de089c3ef87e30fa61ee48f18d39096a05440528c2f067a0d04366824f0e3a10d403f84bf09b204aa113c0ef1bd2089c61a81930e6a533e2d594b786ba1e3497f54ab840e0f940d2835b1b5252963b7829d075d525e1e682510e360cfaa47c6d10de951c65d994e716614c960d19324a8df018c046522581be4892a2ad2ef23c5513e21d904ea3e70cf42f38249296e088a3fbd1f30fc51e8609487a10fed510e0ce9468a877138c21d84d2a85b169428292cea8530f6c1165427a3a61ddaa02c209061247929fec3c5278e478a937c10524dd4f9693594051c054f8e0bf94ea9bd303bc1ed8de8a7a3042c7b253c7a4164cb29d3d09927131fd43eb537d849e4a6a9a6c07104d5484690887dea63705b40bf8026a61b33f419e52efa3e20fca975d1d10459380e35f8e02a5d3542c11952db90d6205c95ed1cf24d94a460528d38a4eb0e8c1ca83a91cad49c61d18395067d49be0818026a48b05a4013523586161c12315c62b1a3d261619f8341009609624c0c981130a195a914c309004d0b6e93683db05b52056178829707861afc05a8db50fee20546ff52258bce088a908c7d329cd42fe0b68026a01b41847fd8273201939161fa8e450441395e8fd90bf075d394e17b82fd16f13926023938a9c8b01140724e3d84420fd402292a29c7347c41c0488585fa2212719c30b075d36f66de83449c5f0ebc8fd8e29853a195a712c2510581387e8e883ec9c3703c42fb822c865b0cb41d74e178306088a709c2f710d5383e07984df025533a62f28ce89c0702d46ffc4df294936d635f8db49bf70a749d54df390420fc26f7c7070a9137a62fa822c9bcb0f641164ddf87a2037c1614885877249ac44288cf070e20841f94ddb87ca0eba6ebc29d0d6d37563f38c7a90ef0f3c43b4dd18ba212ea6e6c17d0a9137261b583809b8b195c6d4826706b136f61d182c49b731c2441b4da98e5e36a26dac0b5056536c640a87f69b5b0544a434537860e14da6d4c7330cad36861e783f49b3703cc16c4d97879a094414c82be9b2702d4a824d8f8dae1b6432b4d8b87b649ba6c4ccab291d059601b8164988311d462045d588d617526c3c2052a19360e1e095149aff003495e4c7f8bda31fa6bec67d26b107fe1df81fe9af71414a674d7989ba52926bbc5f525d5251e08a89469ae30f3ca2a4d6d877a50b2019c03325b5354601c9388860b08fc1824791847e1e426a6c3c12a3134e61e282149a5f01a441c4c8980e63222695c6792a35348e23592ee9a3f00e49a64d1b8d2e4f1a68cc06527c5344e1e194aa9a1f0f449fe48778bca509a02fc05f10ed342e1f088d0904708144114235840e08d2684c3cb043d20c6209883099fb013c9be425d809e097267cc3e129f133d6988951899e7492c677c4b7057933a61fa8221013648ca671c181044533561e287d323a6478ca27932c999f0574664c3c523c5330e25d84bf0ba202942a58151042132fe39787330d8532ee2ef84f10c3932de1da82fd07d932d638e8546995b0f44a374cab81a652d2652c0d529ad32862f68608993b0e741c882be993308b464ad3e50255324e1e7821e80af02540188056992317d40ca822a990b163c3064c7f8b0e158263dc4810b7931de38e947098e706941f2835698db0b8c173809b2885318e1e69429067d317e1ce83910d9a0b0a62dc5e7044112d60598214894f129c25a85da98970f941194c478be613f4a7d855e82cb148419181649883197441692ee986f010c0474c2389ea4d0260cc0670d3a4f4211cc209041608e258dc00b247d2be6035810e93b327647078e0b08c637ba4ecc9d91bee115c6f949d988a2113c71249759a7e35342288d4292c71b3407147ab874a0e7c1ab46ab80364a422eac1cf24890b261648a2702ba28da164c16302be287a11cc241008e009a107c26505c102f66aa8099817a0264164820f057600a403a80bd0132083c15d8029059201b411c8291199e384c26784cb1c921b847144239817a0264164820f057600a40368db91976133c2658dcd0dc236f2107c20f1b8a0a2c6b6420f8522324204cc0991885066e0cd8293052236c20cdce531b8902f636e8099188602f40cd8dcd051a37a20cdc09904720aec62180bd0052083c03a819b00da133c2ea419b833636e22eaccbf051a32ea05ec7490baa026411c82bb188600a4038807300d6083c05e87ab0d56133c6dc82771b2d1aae65d8277196d17562ea83a5073e) (q (ReplayFast.packedGroup 6 0xb0c025945aace333f43ff92c3097d48c62d8923103f959be01483aeac3b0f143e991d31a721ddc052961cacdb06a4132835cacd753ac65b5669a5864fdc10d566782ee088a6bdc5e51af559962f28220acc70364b30c1730435597e7968e9302263d92acdc00d2b3559760208088acb703b4a7f56598ce21c82b1fc5e702e658faa22c71d2889595e0d5806303f54ba62fe92e8acab00f40f9522587a24892b29c1932565594613f90e099c717941e880d919c5593e0778c98ac9b0f24a184b2b82b62caab25c5fd25c15926a0187ff258609749fb95b8ac8f005c0c656458e6a06f2b21c24b1fe959060a88249064958fe06d821cac7b06940fb563b87721ddab1cc049254558de396850b0af158d67678ed108ba3b2ab19c72d0e625262462c69b118958c6274812cac5f057ca69562d852e0eec3d2536387964d8ab15c6cd1bbd58a61df8778ac4f003400e818c86371fcc3d2831b055d589639a85a30ec9588e1b38e391ad958862aa910aac3f056c7cb550daa1a386aaf0d5e123c5575e1de95d72bbd042600e80170211587635c82c0a97f0ef40ad95db1ad9484e1de95df242652faa29c77b28a5586e1878358ac331b84160450f8a1e1c12b0bc5450a8e1c6421956158e1e057c9075515876e5452afbd1e3265a0544afb4b2b82be2caab09d5df24165242b08c3672ade35b2b07d20b2ac55836af18df2ac170a7436d55d782c6575ab04c30d06b5581e1f09605879210020ecc19503b1580e12e8548ac03058c79255ff81e235daafec5f5186957ee3488656abf30f949ea431986320ab2afbc7072b1d578e1e295e2abeb01e40935581a9fe0694ac08c72abe719d4af355f1853247e4af7c2bf008e57b6337825aabd70c3caf4c7132531579e020825aa99f1cd40d694ceabcb19bc16055e38fa6474c8f18321265952fe0b194beabc30c8c99655df877a058c8f15209878a1f4c8e98d3924121ddaaeec7d323c54e060279380abb71f544058324abb3018c08455d7a4260c9aaeac00f002e0222ae9c7190cad555e1e295571a71574616182bf2b9f011c9cf55cd803e0044071488391061aaaae5c4170822150aae4c047008a0cf2ae3c11b1d2557160058188ab8749ccad455c18682012c19f55bf85ce0b8c0369296ab7b005400580e4ab77008400980e0ab73178c26185d10a9556de21d9050ab6b56a4020833c844f0dc48e58227182d56ce14f80c925f156c667e84beab5f06d4a4d55ad82fe094e1298342ab57091412182e2a5730994a4d806b05c91dce95c87729e8b444c85082ab1e8956a619e959704b1569e183871b0e2a3712944c76f2511569626c86f4ab4706d40d78026ab43178cac74e338eda38caacfc045008e0d0a926c5e32499567674f8e9104e63a3aacdc00b02114f8e2f383cf27c556661da83f2a17f1f843e681d8904721dc1e782050bce4dd44118d7f217e3682a98c15129a527e61f2953093eb27d44fc802683071c742f28182a7af565c9eb833ca8e31c1ca385597867a19e41a055939086215c24d85bb0a49376e1838dda9ca7394cac98bbe8307060cac75595867e19d44c242b1816a1afc15854b99ae20e6ca5c559385ee0bc45c95389a7120acaac8c2970559563e2d191d4ab1b17f411b558b8bc612eaac4c7d50f9a075aac3c19304be556a9e3d3c729cd56161f09200a1bb0a2486e55578fb6555a092c0b10249560e183955b2b03551c1ad4ec19d763aac1448ec0aaff174c2e28544aa83550474a900b04fe40d2abec4df28cd55be8f883f0a8cf03cc09453fba37a04b2852d3fb03b9424684890a528ce3b42848d56f04fe0a2c848557b876e55e60ae91e2aaef018c03382e0aaeb06a4a4d557385fe0bd45df55719dae438413890acaadf3ab41398eb8aadb0574a695533879a093ca99556b879a093ca9e5569802600940c443ff87c20ffaab3c5fd036e08daab2c5cb018e028aab1c3c50969319e13a8ebc98a7142c39687152469313e78c82851d6d066e0cd8c67189e0a3c62955618b5615faaafc4531de955767628ed704f23c6269ac3c51a69556e1838356aab3106c8c24f879dae018c7c35557919e1de2769ced51dae1dc4769496392c60af2aaac23300d6475aaa9c3cd02fe036410d55518112552401f821aaa9f40247b282d7204d5536aa58c55051e31a2aa5cc511b660a4c6e35549807a022aaa3c69d00da09aaaa2c07903f1049669c91bd0249550eaa1828704f63fcaaa1ce9104de3a3aaa0d54104fa09ec74f5541a01e0a4c74841d5878a07548f1432f865e0ebaa9fd0e91d8a0a1c84f553d807a0af23e5c8570f9554ee13382e287f70f841fd553980ce4d92a9bc03f068554d62908774a3cb0f9c8f24d978d96365aa99c0d9057915862c58560aa631cd40dc835a9c2f179470b552f892a1ddaa96c4e302555486183949723ce1db4a9054798bc651e2a95c0f10bee3262a94c3712a4b0f341838cd4844f089c0888adf2a4a02441b58e94aa4b2b7c03e8c26aa470ee43ba5521860e479c1f1876f1b89547e38e817d0685546e36682c0aa3303c43fb5515a5de12d2a86d2f1096953ee0588f2ca8e3092419f51dd876e12d2113c37d044d1fc602485448943018c03581f4844f51c43f8822723ba05d41e78c2717662dd427183d901e2386c3ef87e310861ee42508223014a0bf409444a18bce) (ReplayFast.packedGroup 6 0x3b5c78f82a90cbe1ab4360889d11560a0475b82412bda096418983cd0e220b0c37e8e28a1df3c5414691389c6f38dc78a8455230938de228845f1de530663a38741183238dc83990bb88a241327c3cf87230a113c8d54f878872115cba44f7fa176432a721c26f050243bc86d4e4181aa12fa60ccc191c6f1d0482e8735116d38d613790e098331d043a3974d183244e47208e4304ea0a0487f938d2195306622b8c189847294c8154c1998461d0471a8e372e9a3e1c7fd8c191efe43da7c3c28122613dfe13a913098471aa421980792e9a1d0461186e509ea4ddca378f87220a133c7bf4f8784ea3e1c2679144aea3018c045574f839215542ce574d8e821d2481d4d75892e00d46ba930aae974554228914cae9345fc228919aae8f3fdc80582711d295d166648b0eae871cd461250f38b0e3282877d0f308a243baba0cec908a23b2aae9c1510a9152f62e4861c9dc7574ca5e4ed39da63b8c889828321653b8e1468287214d3b4e7598ee305023b4ab9fc5e30a855cf6033826aae771cd495a45818a3a1602ae2c0172b8950ae1e2942aa183214430350bba182114485d57398bda534cb9bd3130c0d4ba61f092e8ae6b178411151d58bba16848ea52a18b664a82b99ccc925e34bc411557319ada4bc4648572f87924dbab96c24b1ff55cae3488444a47703dc91d549da9221c3ca4e5729877a478ab80c06d191952e6b80846d08c2445aa21c82107010de61bc94b89aff08146bf43ff87960ffa287c16b28850c46188850e9a3701cc68d4397875202f435c8397058531b6ad58c6ca8bb0f44a2e532380d64c8a45ac409116933d61e08cf4958b5ca4600859515895ca62cc8593158d55be1db956ea023271480889709dd33ba42328f10ae4f0cfc2a0833cae4b0f0c3ba572387820852b90c1ad25fd5c7e1c8835aae3b139c601571ba4d62bd2a13c3b9284d5c662d5922aaa3f0df4a8f5717802a002c0744a038b1a164c501556faade08529c8d2f12375438e0b4939098cf319c87182771db1319e1468c66ae2b3b2486a827b22115c4e2f885ed16e55c4688c8ecd08aa4482b87c5f114a15c36905926aae170f6464857098fa634e405283cd05860e8c66a570785e621aa8e6ccd51a720e8c8e6527f87b249faa14c0ef28515c1643e860aae07005400580e0ad371a7c32b411d8be21f443e991cf10fa08b408e860aacbf597cb4d8e69023e3c8ab67cab10b322e7ab55c049086559feb67967e9ecb3d94b558e6902463db2b80d11d08aa449276fcedf22663b3c149910e9b7b36f421856d5ad525b52b7fc3b724cd5b5677496d51e215bf60398230adf73b4476484531d955be631d922aadef17442e18546adeb0f048f156f385e22e52b78c2f705fa2deab77cc030b263042b76c2f905fe2982b75c39b07220cfab74c0b527fd5b9e9318380adcb125c79956d7829606229bec2412dad42461e682bf26fa0b0a196d091065a371c628954d84fe3632aa5d54d2a95385e1e78e168613142418456e39d26408c13f90088e2f0c2c38b56e188da45ca6edc2071bb55b7e0c48342acff59fc515554daa9a0a341488de6adbb573415e56dba6360fd2b6cc3b704295aa6b54918108aa4672b6bc245057d5b562298ef6ad5311842369166ad135a2417f96a8ada7443c767828721455b469e084bead9f16642c98a2ead9b2a2c2738a88a547567c95153918a1a4e42578d6cd15ea0bdc57856cd85fa0bc457f5365a6ca4ea27aac2a7054a3d528b0d24b085e498433b83429dbf3b7c146828f1e213b7e76f829122c15b2eb5086f4a1b33b3413d90d88cd719ac337833ead7f5afc21856c98cda10d2b63cb19181602cc54056c5a4361dd2b61ca6114da0bbc5404dbd809e36f2b60c3c105f233d2b5fc3cf02fe012410d5229879e48a41a0833f04824c6ab5ec5e709755aee1dc9526ad730f6c15a56b781662b82b5ac5f10f4608a2b59c4330022195a9a7c0d1004d0c26184934ead63190c32886cead5f19d49ef539186124e424a1c63b12850cee925833a85ab0ccc16a56adab92038ab55cf650232047474d56a994860be4b4447178e2e4a6219dc5450676150ab53c3cd068138be1e68e2ea48b011492256a5a31e469c2308f02ad47004407456a18ce610bab4fc03f248a023ab4ec36307e15a6e08c81151cb55a6603495c780820232858c7dd04553d967b295c7203d0ad62f882b50455425e05a80b115d10cc6020946e865b0cc41964ec183ea0ccc0fd4eb19d6242c484b827305163b02858ceb1052609f476050979d5e09fc8494eb19d62425c13782871d81425e87382711dc13ac6858909704f63ac26dec3cd009201346de56978c8e1442b4ac06b00da556ab3dc26f1fe9404627394d494a7294cb3d42d5a4960cd42a442d185aa0b44808567bacf62ddc17d8a6294a70bfc529548187725202522ca4505fe5a52522ca4505e62922b4ac2f51685316e06a8c5aad275a4c59982f714855a4e17782fd14895a4689a8f492d1f0aac851568d8be20f64b45c60b0fba08b2b44cb3705f62922b43c7a704595a161ed8da4ad0717040a7568185e60be459943838be20f641c14a5385e60be4529567f8b2a2a12b3ec59900fa13b423c53ff8d7e0f0c9ff567b85ea0bb452b56798bca343aae9c0170016063a389c7132ba559de6a691f12b3159d61ec8b74ace7))) (q (ReplayFast.packedGroup 6 0x19bc665c6a70cad209e31c8067005633f49258de1104e018c0328dbf01220e841d38ccb08ae33340f883569b7f209c31c802b19fa3d7c9258de1012210641d0806700ca0e9c26584cf1c621a346a982511b7d209e0a18639005633f47af924b1bc202440318e0d198e209c70a88c58d1a23126f0c3ab073250e2462c4cd1c3907b62648cd68057050c1d5839903da024409a8d45118a114c6a08cfd00560b0a43cc87919f923160a1863900c6019c032801b07421dbc3b683a7048237844628cd09bc335143b7876d0482354c33786570d1a133c6ad41ed874218e403280670036050c3b7876d074e09040f688271c2a231633786570d1e0d82413c63900ca050c03383a1074e09446ee81f1104d09461b1835683db18e4033825108ba114c6df836304fa0e641d38d9f1b2a07b44624dbf87320e9c41381f103da3764462d2dd0681209e0a185c50ba63e1c6f193c10806209a128c63900ca019c1288d530d1e0e841d3836084a30e841d5863900c6019c170808500361dbc3b682410cae19bc1288dc72402294a31cc04102860eac1cc808f118a1044320825904b636fc41c82c30c723e1c3758e3b1c2a11446fe4639811e0e641d386390ea6354c87b84111a8136fe1cc83a71c2243bc31c87531c2a36766fe844f1c552316020808d011e0eac2eb8399074e2314afd8d9d1c4e5a6c9c04d9d8bae0eac020808d118a57ec00e808f02860e641d382411c224c240f88d9d29124f5c12a4d9d8082023c0a185d70756023446295fb1c2207c496c83a1014603ec9cc93651b3a35042278d449b3b36fc6f082751b3957ee41c813301452316020808f074e174c1208027118a389c41c93992d3e067c0a74e278082023c0a185c50ba638449c08c7727813846afd973b1c22113c713573b88c6114470655fb9be237d422b8df8a7330eac1cc825504b619d416148c5a5b24c240a74143828635049cc88c52d320eac1cc95faad374b7431c55fb99fa50e4925539982864f0c9cc8dfd2b9f4f0c120867b26f6571e6d182771b8d4e660a1829104fe4e649718d94a733090433d937b1b192316120814318b219ec3f6d37b189a4f0c634826384f231420a1c4130ede175c1d685cd074217141d3824104c64dec462814300e60d820a1c14308da0904131937b08d211943f6876f082617342e285d7075a231463283a1074e111c1b047ed8482104c9bd83ab0bae0e9c2e980412d3209643f692d92612053c0139489014604cc6df82791b391fb66e182791b3d18e698481f10681098e0a1846908da014633c86750c76197420483a1074e0d1c9cc805100e601d40348c4d18ca31ac6388c3d0d06461463786ad05ae098c63a874b06ad098e11d86ff0c721fb4131553f88260eac2eb8399048234bc04780a30586009c871825482874f0c6a9405d84760c4c04781bf08120eac2eb83a70ba604cc09a8cd1193e028c02e80272d3e050c0a78cfb00ae4b6428f8e3aa787090433791448e4b1ab4392537b8ede1db4209969a906f1aec0008836a3fb012c9e151ab88a6347a8d0c65d08da4bca43cc04f07560e6443c51858ede0eac1d0869727ba0b8436d487990f2315c16151458ede1db420995faa20b11842368df09bc7378c22e8ddca1ff0e9c1d08356a1ef114c6a250efa1de11642328df0a1df38342298df49f0f3e1c229845d1bf13e1e70884691be13dfe0ef92aa9ebf1dbc3b68241082219ec32b4f5d8cbe147424884209e9738546fe845518d11f1632e865b1c0d13be24886610f8a13ba695c6e51a5613dc2788f4a9a5734ac27b84f101ce396c7ae84f709e2039c79684f709e2039c13c8f2a9ebb13dc27880e71e5a3d6c1428f289eb7019cae34f4da5ce4c3a7a5c0e71e6d3d0630a85669e4319dc8ea4d2b89e213dc37386e10dca039c7908f5f1eb63d2c141828d1e823d3469587711eb93c861488f2c9e3f1e0c1bd93509e2b0f2c10d4ec58aa61a243944eb78bc647f42a54e67ab3a0a2c13f8ff28f2f00fc3cb4e4389ea38de36686f69c530f642f89266983303c4272968c9157206440f87d323a62124454c191265922760ae8cc910a243ca126c5fb07c208ca01bc0370cca0932434c3352b9d1bf69bd85550c66167438888a910d11536032803f0a9915ce2b9942e8adb1aa439e868f0e8e1d042b680130016004437e804d00862274b9d826b115636a437586e505424eac35b96f724b922763a0974d0ada1bf40218749009e2272455c8ab1832468422d91aa9833117c238919a91573c5478784571e012276a9f827b04de3ada441cf87233645c423191a08dfb15b4ba687470e821bf402088832e763dfc140889c910715b437e80410e8e002cba687411106390c7bf489da27244a4228911e91071a3c91f46fd8d1e15b400587470e8238dc44e923f115515b6354868f0e821d1c60c856d0e7a5d3437e889d110622ae8b8846b2341220e39a942e8adb1d043a3868f0e7a1aa4ba68c190dfa15b478a91a1276209ec87f456d8d5210cc3a087470d1e1cf4ba68c190dfa2274238856d095e466c89893b104ee43da2b6c6a9086a10cc2f1974d0e8222ac37284a30ada0a34894456d8d521a3ca1792470e5a15b42b9888291570a34898489d8e823c043a093b11d8a5d3413a8ed68dfb38dc20884350866144c24590ef08ae117c7908f0f277a315c3728e671e3a) (q (ReplayFast.packedGroup 6 0x104034969900ba096a163d2e3230909ee9718d3704f234c2128c757058d08ee32e8d1f0c564874319935483d309ec22181e9114200ac3b7876d04821e4c11d866f0d1a1aac32b80132716096c36e83ab07320b0c128849113b9094600985c51b9609447ed8da704ee31ac097954923be4a6a11dc44306621244249823b1c8e0aec64f423b8f26110c198849310e21a0415d823a8d031e4c221833109261a02198c793104a0cc415d8c9f099621c463e4331904a1e4c45c8dc7193e132c6688fdb1b4609dc634812f066122e63c988250d0321c426586810056334c3e28cbd051e33041a7834d19b232bc9af805e90e33f6c41b8047117236341488871189922e6023827f04f23144438c063025e023241bcc8f04f2322a412c443106e00ac4128dc6906f20dc22181e9114200ac05283ab07320b0c4128e4705522e5a41bc44309961e4c0158675104a371c41b8cd11fb6368a41bc44303d222842e285d304ee09d46348de708063674726854b19f6148c61447c599a232f413c8cb88f27110c0f488a100561dbc12084c90f26395415d86750d9e329c24987c51c96209634093568f8b1db44ee86a729311e4e264844300561984248879318de01640178425105e48743d688930f8a373c091828d04ee020c6f58dab276a0d3467f81c11a491f16725868126b11e4e35c84c903d2228437a804107560e649f095ed0996335c16185d580c601042e2812f2536477cb2e444383d237d43c98dfd0baa380436e84428bab07a46fa84430baa1ae43c98dfd0cde1dbc1d5876d0732090434686570026096416187931bfa19bc120876d0ede1a3432b801304b609647ed8d950d5607a445083ab0b8a36dc13b8c59025e59748ef90908bab07a42ea8df48f2707a46fa84c9099638146628fdb106917562658cc488871324702427b83d23522128c4cb19a508ee2658c7c83d713f49d094d283d307a42c28c6100561db40f5823b1bfa31a402c82510cf24f34abf8cfb0e4217540e7851f066a07e43c98de71c9e09ec1aa8da284a3318411d8dfd03d631a40f4802b1c9a14746918825105649f492188b92e9e393c69083552b8d08ee0f5825104763162128cc6103d216140f5876d2a96094433c93cd058f0cd4abf872084a331840f481eb0d02552c32e802b04a219d46ce8dc1052231046e9425183d231840f586812a96102c015825118e20a446e9425184a214743b88c4118f21d142138c7484a331ac1488dca83d731840f593cd0806354c163825119d60a3c67342c798c207ac2018dbe84a300ac63081e91aa61a0416341eb98c2354c0f485850ba617142a1802b0d021f141288e0708864c3c69381eb069a36bc13c8dd283d709440f54443805620cc90e8d511a06110c0f5c1eb1bd9110e6ce8333088619d446293f684a31f1434081e900563d34128883710e236441478d8c90e309f413c8db2906f20dc68682791a2120de020938e906b365413c8db684a307a43e286810b0a174c2e28543005620dc128930f106a21c467b851d1c121bfc7624cf78aaa173421c85850ba615e40158c1c84a3173421c81e90b0a174c2e285430f8a20dc2bc802b19ee0d3469482511a2d33de0f485850f8a20dc6308766906f1a040f4802b069e0d5441b930f1a2a0a3c68848378d0200ac97341e983d23784356cd3b051e34da0f5c28f1ba507a60f48d630e96318471d86811c7637646fc802b0b8a174c02084030a8638fc3568cf711760ccc0f596468d5b197441b444380820ccc0f595d5031908ee1488db683d3353c68e8d410eae318468381e90476144c8fe8d5f0a46337a11dc23b0cba318468381e9274a1d5c344840b005617142e984431b3a152c3568dc198e230fc41bc82d1a3d1ab69798e311b822092221c02b0cea0d342138c7104fe36ba213c65d0dfe1a94449921d2342109c210883718d508ee6308d0703d24e943ab8689081600ac2e285d31c9a31a433186ff1c4e209493e84430a9e38ac718854b1b3a19d41a68e471b4608ec3c586ad1c961b9c3b88e509c632b342da807b09ee2a12715c5130a4647f467d4e278cc600ac68f92f319f6144c8fe4d079aa600ac344865d0d4a224493e805f1a0d34766308e3b1a9e34746eccc650522370a6a7cdd91a9d378e6ba8c9e9bb337646f0cc611aa537666ec865d0d12318401586a5112249f402f954b274a341a6eccc611b7f37f46ec828f1b6d34760208df90cba1a2401585c50ba6100c2a18e3f0d4a224c448921d24fa46ac02f8cf71a3a0ccc7bf4d9d80964eca630c6a70cde00ac3b7876d0482279c32b48c587560e6446242518a3a154c60e41438286116c22a8df4828731842278c58805709446ce9381278200ac0a1882725da3514622845f1a9d36760158143199b351462284551a8122862eb85c5097a0aec25d4827873217141d385d30e3a22842a3425184a2354a31cd10518ba114c62c4251828600ac6a28461188900ae0a183ab0732010431c802b2bda09549c0825b0cea209c70a90ef1f0e094404888c5826a0b0a128c06700ca0e841d381f104a23772413c02b27020104af6863900ca019c0a18827273204d40488d4108a6114471d81f121fd209e8778d9c805718e403181430056006c3b7876d0482209c8778ccd1c1a331c70a866f118a195a666c639028600ac41390ef00361dbc3b682411b3a) (ReplayFast.packedGroup 6 0x19f46644879ae1a3532438c8272ac521a611e823f0f4920de1e38f1e906b23fc70989d68c6718cc6a38d49104a41a2352c3d90d4920c61f38232905b03b46bb482781665062315c8270c56104430986191a8234fc8f64827882240fa412c6170c2247b23f6c7d510b2149a3e2c87d0d551e4e1e384008d5717bc30446a586d60fc2341c8f9044e26c2340c3c50fa6474ca978d388cff124c24886308cfb482c3d746798fa6474c664852326591976383815127f918d664191ec8c67186c6b2861b0c1e18546b391ec8c63366c3d7462b882241322eccc672e29175622a91228ad3148c21445559ea63fec152912a8a3f4e3437582c086970d2c98b444380ce22ea213c5231a3e0c8491044218796507a1afc5fb0c410ccea5c96fa84c7098c835905f08b24142198d053050a4072196c32d1f92155c82d432d8aaa154c7e942eb85d63e6428e8fa685d7148428f904885af132c7bb423b850a08ea163c37703ed09f62d8854884f7492c06b8cfc84c7098c830845d209d098e237845720a509462ee861e847707b4144910c83db4574140912c80bb013c00088312a3900ae9c0871d27810006000802b1a91000643c800080a30f148fa87ae805700ac000938119fa492c9e0805d07560e640f6817d00a107b61cc83a70e3a0d0202ec0012782492c015867b19fa0eac1cc85d30806367444581f100a350e4048402b800200ac028805d2b9e00047af8e150d2636ec13b8d9880bb0144015827b00024e0402882410cf64dec351805c80a30004015867b04821fb462e402b80023d7c33d84110ede1db401586932516000467e84d926e6492a015c0011ebe01440158cfd04761a340f68e46847700ac0008cfd099239540f6c6cd24950146351800127020174131402b89b200047af86b9005609440f6805118ba00ac12881ed18d2314413e802b03da000433d84110ede1db4945823a83db09440008cfd0d720eac1cc82c31ebe0bac0f68699058e38546dd82791b310b1e0f6800119fa1ae41d5839905860b5c7af869904a2132c3e241ed800233f435c83ab07320b0c16381ed05af00049c0804f08220e9c2e9824105ad0b1e0008cfd0d720eac1cc82c305d60b1c70e42eb800233f4b4c80d724950b1e35c800119fa0eac1cc82c705850b5e031812f01364a5c044924f264a49140a742c7800233f492580d72d320b5a128c00119fa1ae41d58399058600ac7af938127861a34128934b2782035c048817d104d07b626581ec84a3317411dc4c918dd07a66ce888a80bb01e41d583ad0742552c148832c80571ae426c80011ebe00ac9e180518d2e1bd2015c02b1ab613246a2402b80023d7c34c868d0055000611d92e3000208ec9e1802b85d6571a000c05109b222840f4802b07560e6412080010cde4f0c6f88c5d00824f84af682511c320b0c24882c71c3a175402e42c78ede1db434689dd0cad09460f493c31be2014426c88a100560aec64b849318350006000823a80bb133466340018482000402e825118d619d49bd826284fb09e4626425184a2355c209876f0eda090433a937b0cae1a5c6e782791b55094612082511c0219d49bd883484a300ac33e80510cba1a94449921d240a01a4020841309b222841208251057619d49bd883684a30e642e28ca3058e1334669405d8002104c02884d9114200ac3b783ab0eda0e841208e471bfa0aec33a8c9f26f6195c6e384931b461a5c72582e305a62f0a000c0011aa6350402083a1074e0174034835f011e4b640f8835a80bb0174034824126f619e434f922b264217342e9834d0bb1017602884910cb2010435c841309b22284015876f0eda17142e982410dea1a5c32b867904a236346d7827d1b3e150c7ae851d00ba20a4318889b0df61e0c36082f9180909f66d780690b8a174c9848ce50a964ce2128c0690d0609e413e8dd31b6601746e1807583e2023a02ec2511eb9000602e841300a200ac3b7876d048231a46378c590cb21a5c20484910cae19e4638833126b2224c448921d116249dc7ae8421000231946dc863500ea098e1318c4c80eb1a5c03a922b0a9e15a43948c74866331a4341867f189a31d41a7954a858f04bc04d929b0112009c0b383f484a34874449935880bb1ae436895a500a307a40158d4900ba1ae40288251058e38546fe8c690cc234dc6978de306650b1e9e18c5d27c21b9446282d71c3909460288d4900ba07a41638e150662094471087710eb6388a198c1e91bba07a41468dba858f01449e18dc704ee4b8c6d1405180a20cc4163430180ca0c02163c1e91a8a0ccc1638c6e86674c7c6ad433180a2352402e81e90662387419982511c421dc43738e22866707a41498ddc86634b8c175c2912a9901460288d3684a31db433c93cd04a10b5e02086d100560eac2e683a11eb651bc0468d99198e0bac03282d714ca08dc0788b4480a3352402e86b90476014402080692d3204cc462953f2df20962028c05105223162028cd49047619f402e86590d7200ac6ba8331052230e44348c71105a102433e802b1a3e30fc6ce80510a3a109c63a8279069e3132198c6a32a9508ee0f48d4480bb07a4015805d1be2386433a8dbb0dd638541988c5d0082096c189828f1bba100c1998e21047633c2198c6eb1c2a09ee1488dba80bb090420993c304f637f4723867526f6371c6d1827718d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2592697c60710a235b2694d0d1228e09b48834d278fba181a692c4dd09c22772690c3db2c9d347e2f285a30a85347600093829a2f0f940d293a89a2b1c742d88dcc9a23034c8fc4d0d87ae0fb2683c24b05f24282681d5df19ff51842944cf781020772673c41b1f31339690788cf070a37ca66cce991d2e114c74f4cd78e1e3e9a16dc0f705b5334e20a84110bce13d4668c0d50979331e3879002998b16c44fa4cc185d63e7a65ec37525510fee1e3837b07f532e62fb820309fa3754b854caf86e20d0a653c3c718f9327e2f394c8992f115474f4c8ba152427413b8eb48f770efc3dd949098fb0c1c1b6834098f31f4c3e24c7587ba0d5a638c5ef18df1374a6a4c6987c252c2633c41320ba0014229907a98cb214430649739266277405d897293db27b40ae891698c321f4421947498b3550cba34c4d8ef65102620c6bf1b0530fe43e91d3292120d61f4803512820c1c0098205079e05d4ad4833d0002479c41a899a94cb1364b5e4a0393fe49ac4c649f58a3e279a47cc4812dd11a0e142826d21f1147e28f86830f0651040f3488387c24f5228fc9d711061dec28f89f508ae23e453280051405299628f89f508ba23e444184110dde410a4fac41111f2104c81e48f991061dec28f845108d2118c209800520a5220e28f888314ca23e44fa4bc387d640725a2d02d07d6406a532cb4514c923e6341801b1176004c9c7808d0a3e104c20887550e9213dc2a4857f11f12d1623484510826414a532c4130822410c22e903c93eb27d428f841320ba104485d4a118bf628262f0862093eb147c20989f5205e1044228902c93eb0fac20889f508a2406a4fac4132039220e28f888308261144231904e9107104c20888830a3e280c4fa801300361a0c28f841308224e3c45d87550e9215fc2a4862511f127d64fa83eb222e115c88c4a0388261044501916908de4592501c45d08ae45d24fac41308225d2c22b914a93b30f9ca7c497f938a106c4e449798b7e0fd228fc9f50c82004c4bc825b00361a0c0478a0306fa25fc12c8001011a276441c81330dca00a428f8a0904ea40ca504d0fd099e3df24ecc01300361a0c047897912fe190412d864906fa28242278001082610444ec915b270609d487a4a098c82004c3248001003610446fb914f270609d48754a03882241044fa845320d527d6209905092ff104c208897f1406448a4bfc01300361a0c04684130822448c4fa81330dca3e14267913692f3104c828841112fe25e4501d13308a6446a4bcc97f0822280c4fa801300361a0c046841110721bac27a82c11e92446c4bc9134940725fc00d8683140620e43759690940710444fad12b089e446a4bfc97f13ea1bac50149f5882241ac229904092ff10444bf89f520d525fe4bf86e51407004c00d8683011e1044501844f06ee2822501cffb05020ddc8ad497f8d06006c20889f51406284441c82c112fd284637b875b1412113c7fd828122b5282685b8281229d25fe009801b0d060234099897f218e133c7bd497f92fe0a9c1528f5892ff004c00d8683011e104c21d972112fd280e009801b0d06023420886f52302430c8d8883909ea0a9c1608f5712f3125c4bc49f588a60a1485b45d58baa446a4d8d6a908be11d423591689303114422e8eea92eb5bac92948f9940628442c48a08904b10ec60a468388221a0c412845f118b114474b489188d23be2412c683104a104c208846b207920962098e988d07104c2088679a082414422a8e9c8c670f9c8eb462b8992421a30bc26313cd184e2ef9506885308144994263882610441314035882610444f3803504c710a4309826312ea350c22786328c27104c6a28453089e00146a942638c5610a420a84170c26098c30886170bb5098e20988c5000a098a309c415082e184c30c85da8c5710a4209905d114211443199072885318ac20984111a82413481e8d3f08ae209482041e78036004c0474035806a1044209903d13ce2604002904308ba41042308e970036004c80d808f082207c4147902c806b279c4c08005003626c422a845108a641848358e9f14ca40d401a80a5026a34e498187d30fb63e8443e88cf0c1a4cb41908682806b279c4d8845313020014830845120d6115474f8a65206a41ec012801b0026008479b803517862d1498181e701163e847e781bf028a10a443e860d0d0623e44fa961311222822214c6792bc648842144b4593ce260400289b108a63cdc83d9061204630fc1548b44987f279c4d884531302001422a8e9f20c204cc7b8902320f63cdc5e1803508a2009400d80130042326c3d88829085221f430684f513e910a68e98679265a198c2144bc3892e2d16376907494cb006c00980749363279c2098981000a414c82e846920a2104c3ae902f051e4072002c413000a413c377905c800b26c4203801b002611542288a6520d241cc754856d0ea6423c84686630dfe1b94375808d011e4b648449083026606fc7ea8f7900b6156c0024a65936211443ac86ef20bd26c6208904d0dde40fa4c0c9e70826104445088b90eb2231481e845720812316231844f20a122e62098411117240f422c90429173113c23290529143104c208904d089e417244dc46d2abd22462f1864f0c92190420a8653082222442618707278e1b344c04891882a104420b85e30a96130c0a886b90cfb) (q (ReplayFast.packedGroup 6 0x13362669065099e3db2265c333099a13242658f74882b079c50e83330c82006c00989e70a3e10543bd94410df224843af8259011e0204270841308225c444b98ffa882b0ccc49989e703ce287427086b9082a279c28f858503ce28742f7860510fa474c3bb87af0786249220ac9e70a3e14642f383cb19a2105431a896511fd18d600d863492cb079c50e84ed0ef6147c20984111b2a1d7cb88935112c9105628c89e7082a1044b5e8cd10796179c28f81e7143a006c1fa930309c2104c2088d950dd2318a69dc4e50c15339e1e5936e8a330ccc28c8932999b0aac152912e98bb25044ff8d4d131925ce1408edc926b19846ba49338f061bda324c78326c518d698183f483cf1e140f389f50c2a1922309c9f50c2a17842ef8933126912f622c84731dc9079e4fa86130c1e13dc25e8021002613c40718ce709b216cc0f3863512c225ca266c3330826413c7b584cd20ad184e199861313e9050e0a18e0d18ba119c6f84961882610446668d4323d924ee4fa8025002616cc2d68188897b081425e91ed13ea183c324c3330c271be43af8092897b0f2c1d084008667193c3248333143a12f430987871be5184e25e8333143a1784102893b23da37d44b0877b0c46184c4f349f38f02188a4b0c3330c2f185c50e493b92760ccc50e85f91bea009400d85fb037a27d430784bd082610442d689e712c2253c4858d3b032a3f947f6846512fe36447f74961866628744fa89e70b5a17ec30785f91bea12f47048d911b7124ee1998a1d0bf2285a31cc4fd02be5272309c333143a104c00d801308221b9427b808b0c7112f61998a1d13ea16cc49d89f30666287427886130d9a250420884150bbe12f4add8e07082210542ef84bd014a27d469c87d1239e275c49089612e16169c50b493b93e60ccc50e84f10c261b7c9fc49398b5a27d2499c9f5082610442d385ad126624ec49c841b0876136c8b24e15a52204f2704c9ff142e283c4908cb912c1381e1998a1d0c9e1924a0986da99cf006c01491ed07320eac00082bc93e70ccc50e8df513ea10442d6956913fe250450789e719ce24824f6c9ff09b6279a4eed569082624d44f989dd13da10ec7cd4e05a126428413b8eae9bfb434c13991109bf31d7c37d4df586662874640c5b313e918d64fa8f330c2a183c64086349bd70f2c3bd941e9b7f1e0c21049bf820257e24cdc1631f7925fe4bf89be8ca70dcc90143338ca60ccc4ff899b1b7e13743bd86fb0036004c4f3851f0ea637b4a208921011e02046fa4dbf933636fc6f64dd99c3e5c2a6dfc33313fe1374199899b1b7e37ac4a0877b13fe376405d964d131937ae3bd864f0c82004c1e592270d9e0e7404980d3057a0dec12d4dd993361dec199801300423764b2680e89bb3194c7994dd5879650c26dfc333133636fc6f6877b0c9e1904b2686ce9b7f266c6f6833313fe23fc275899b0ca6004c20880211b7e038c6ec4dbf87961deca184c63a2fe466c22a8f0e9337194c4cd86e31b72279a4cdc33313fe137483486538bde0ccc6f589d70ca61b9c3708df90dca13646df887d110e474c4108a03079a318c1ec83d712c2266c10382991baa479a631c9d70c92006c6e6820507721dd493383f10e0e0d8c6318001279e0a3c13a91029b7f13643054cc5a15a433c13c909e937326e4a488a0e8ca736fc6fc86e706661904329841113fe26e466289e70e42283c20d870f231937de43e83f69b7f37f44908df90dc21364199864100260ee46e689b906ce36fc1f883d7133617bc305887d23a6280c1e882991bed36fe40c881f23a62124a9194910c1a1c1c50785851b7d37f66fc86e70c9e19244eb86db283e0f2c6e64c6598ca35b26fccded1bd71b84373833313fe1904009802128620f241e583c701d209644c6894113721afc05d824b1e85378e30084f88667193c3248deb1bc613d437286e10db637b44f388ff0c82104c00d80130822023419982fb131a0f2414c8f1f1bef096c15f4de39bd637b43bd94411bd6279c28f8de30036004c490808f0102365436e87531beb3c1c3b88f0a9be7108436d4deb9bc610542088dcd1b22179c6f596bd097a1b7c89891af050a0aec7fd4deb9bc61b9c63389e69bc33bcc6f08f009bc7105420884d91bc65af46f5803509c224ca319c1010c6537ae6f5877b082a13642088de32d7a562c320801b00264e4c4a08a0f0efa275c37d944113ce2484ab4851f0ea60964047815d0ebe3b4c04087711d0137b63be89d69bd7139447f4de7814a04f26f1c6dd1172279a668c41508223342673c15d19cd37862298f189bbb0f5c1f94dd9a07e5b948314dd580020afa6a1c4130822350a31cc6391e95373e1e082a90429373601a89409b8f00041d58399057d37063fb822c99a3179c6684dbf8bca572a6ddd70b23a2549a6dcc8b90826104481f904f08a641826d7c15d1f1936ae3be8c189b4f0edc7144da3877238a26cfd0c12bbd319e2088c67209934461e88d109b2b104c2088d9529c6114c6cdc4611dcd36662098411209e40fc22a8e9a9b2b104c2089165113646426c8c41508221b9436e96bc9b1b4dac3034d83aaf205748524d5f908e22026abc43b09a135468e98d4f8efa548a6a4d26307e1351626e860a9a8738b4621423b8b2a181c428957883db08ec0f64d3f9a4e49b269dc9cb087626fa4b2c2fb05ea) (ReplayFast.packedGroup 6 0x151c68085429b5f473c8dc4da98bf6234400282329b330f6485f822a9b2b1784a104d918fa6474c66491e90ee933fe0ae8cfe9b1f48ec9364d0382c6340a6c4c735035a55826c2c09b008a00126c0d1d71aeb0e441104d738c8a0dc418386470c76275a6b7c2fd1c72539a6a1c06f2481046e8338f7702363a9a69bc4bf04ba3fea02bccc900ae34e2696c4fd0bda157a692c3a70732000419e872099d717e49934ce98bbe13cc3114ce1833e06a43434cd38be242c43034005800a4762668c00525d1332e00296b2997f0014b6d4cad800a48a2654c0051c5d328e0029230991f00149224c87800a5a7a640c00526351c4e002871298db0014ad14c67800a4c92631c0052c65315600295a6904700144114c51800a49ba624c0051cad28760029274941f0014a2b4a03800a54824ffc00519d127d60028c6c93db001465f49e7800a32a24f0c00519592776002949893af00146e249cb800a363a4e4c0051b512716002950a8d87001436149b9800a48ca4d3c005291125fe0028d8892e30014991496b800a4cfa4b0c0052529253e002928a8caf001432b4027800a009a4a0d23f0c8a122249dd24700164d2249cc13328dd24be1b89252924b012c9c248c59242231474c492188d6117c81e49118a76078c9b448ff89fa527246ac04308611ab646a88ff0d5923566a98d6711aa1d646b388ff12221d342e285d3124a19b42a189211b86374c4978c511b6e14742358be6924300044908c5505023122492c74107420e9c492824306b12496002876d0ede332a490c00105060a346b9491180020e641d3891091ab354c47f8d6700020e641d388d512231d3419f48d59ace23fc6a989250eb201943a683990b8a174c46a866d00864d2c21a854703be022c62d92be91ab00141cc876d122200043b783ab0bae171437486ef0d521a9c15f84bb1242153432b88d507ea007cb5149259ace23fc3a0892492231d64189874d122200fc1cc85c50ba61d04492806503be051c95f808b031a316c9a58542925f00046d98d6f063e374a492c3a707420d6a488c001122235cc6c2832119c124865bf8967228a3842488d287063e0c8c67548d5800223546b78c8f0556372a485cb2117d6584c61048b180ce4c22394c8b10e5123fe47f8d36920b019c31d826a91ab000448288d51b01241615382a5194523fe47f8d53050a000469648ff8eb6359a46ac2a9190d22e62da87570a95228627283f6823b0f641db82150fa60474a42483586ce36ea3cbc5050b42150a107c00507c60a6418391e7280a082c1cb95c9004e5a54107472587460e5419e4687800a03149a7464f800a03348da46419f8a3a540e08f968c2f00143cb80270182061a309c0050cea32a211cc005047200a228fc00f25a914665d6859515611336822852320fd132eb7184cb1d3e09dc80744cb852209e4748442986ca0be41c041e786de4e7205fc2ff0701004e17e9598800b004c50e81e71bda02fc4f3851f0b0a004c50e80050b621aac43e91d31b9a26e46698cab140502fe00289e70a3e16140098a1d017e16c41bb86ab110e208443e91d3106a26e220bc4e524cd104e1f281a506de4ea205fc1e713ad008608094fe803721644224013990200160f38413000a37b450e4005800a006c00980210b8a1734045896113cd00864fa80050036004c01080bf0bba177c30a85e10b4e279c04589dd09b63662010c9f5000a006c010860f0bf6041c26540bf800a47b410289251272258449d89e1085202fc48844138c2e104c2c289f48827079c4eb800511fe248417f86ab110e20846e444118e4631fa203c0b31e490cce9ae887c84c704041f3922e82870ecc1b383f0806b0f9ca06402587724b02002c9e7004a287428f82630b6a00d46698d250286153c1998413080e104446a8a0f13fe106c2668005207a411c81f87430e9e410c34386ed2096412432d90450dfe1c92131c025143a079c6f689e7099a279c28f85a3006a59e42f28877004a287428c8411082e1d3c2a5815119a6098c28f858503ce4042131c025143a279c28f85850eb222e4306887f0f9a334c482808103ba0d9c4b594d5134d00d601a89408287079c6f64035804a28740f38ded006900964f3851f0b5a009449d81430bbe1854309826313da3e72131c92102ba283a0a1c9e704c617ec631402584c617ec10389e70a3e16b401280130bc2223c8f683a111a204c4097814284c7279c28f85ad0b4e079c012801b037a098c48589cb1392253c0ca8641127636bc497464183ce098c48589e70a3e169c4e5894f032a009400d81bd0b5a193c320801308221784a2f888f12e203544e2897f0d9e1afc7f5426393ce147c2d385ad04c62284631860f1b721d7c209801b002610440478b451b32119c2278e9898c7098c3bd949e9143177c70444cd9142319a0a1c4130822050a265c4cb0666133262ec5c50b9a188a168c0ed05a1285e03d812a922f0f7448b498d87be4832168c2d12a9d25ce06982bc83cf079c20ac3c9286d079e0f388ff28962484499841509b225044c694e701621f5c3dc950483cf24cc20a84d903ce287427a85ef13ce147c2c2860710fa1f4c62e4965878255e248bc36d2751241648b94d5120924ce1e59436924b006c009808a917f22fc4928281050a09b487349259bfa09bc86e46358f060ffa28cc5ed142d))) (q (ReplayFast.packedGroup 6 0x26862fd80110046090427985df1c52187c3ae85ad0e9e5b7a4bdc7811975258e35c963a926f0f6412182470c120ad443e819323a60d5cb1d83910d724df2494cf191e723b9479482a71e59248e7bd83852c29244e17783ec8c3b17e42d0861c920705448ea4901848609141f388d691e3165430448e3879e5cd246dc81f10922282071c8db01c6246246dcf5b199626a2266c243048242b471a911487f317c4a1440e587ba03941fc80190022023a1fcd2a9286a0fe4a2044378486090469440e5899a1e0ca1a809307960f1c46d82430482039421b48db91c6510449187710482236a471c7070022008c1209441030e238c4b38771258d238e12087711f620a9c7da48dba0560a9c8034437886e322a46bc10105c119e684a82792185194612182411989192e8599113054a3d3a313cec704e2434a266c24300220064266862720123abc138837f011e3a4a313c24300220064136828105063a44805837f011d1336120824324f6004400c8ff31ffe3fd413b86e91d1e51040474099848a091c1e4937d01320eba071c0e3120d10de80982711d49038e0b1890081c3041c07180110046038421b85e1268a524c0c64437820e038421b80e30c86004401186550482061c3138721099a241c4818cc71231189e3c28643002217742d6941b0c4a1724279852388661512266c0230022061c32186550e4219e432180110032020404784350a45038621b810701c6190c00880190046195426683cb030e189c2d68721011619e421a852301c201f446d40e18022007c0708023030e241c46b89011cae580448c46278046038c0088107099a0f2c0c384370f0a1944321865511c617ec715941b0c42177c31386cf11e2241c480891902c6192a478ccc1135224dc0ad864a91c7041c071837518e913360838785286110de083878501c6090c008802304820f2421b85e107ea06342d6862526fa1bac93d4437820e10dc1e48011048a090400f896326f910de083878501c6090c00880190482024ca24808f0ebe399a083c0e30ca2190c00880230caa090408385e1086e2684390818d07ea0f442668c9f0d9e192c47188f10d7e240c0af897a91e3244c0af89e891c73ffc191907e8c973e8c7d3870f1da61afc4bd44cd8022008c07189a1031a190c32a8721086e192c46b88f102be3a0221bc1070c96038c471945f2926259c32886430022008c32a8721031a26a464f89a3086e1b3c35f84cd1f45041e07186430022008c32a818713421c840838a0b125226a40ae8f5c9417282c0af8ccb82b624da505cfa70e1e282a46dc8e311b623c40ad8cd69343192ca4988fa921b1afc0ff48c58f022842325c6430022038c32585ad086a008c0c686550e42044400c808b0cf2148c03e81068a47090474b8e73258a3a9429189a88cf30044011818d0c861954390890d1342277c0af8cd68c970444008801901161e04328864b0c86195431284f11f0e332c33c890d13760bfc9034679918a19e27d9d047207a3c7e2678f6899833d6c6604107923a038e1bb80e281cb1d5473340e381ca16cc7ea877b0c4a3c7c08880110032007c7d9835f09e2041c04680e32cbd3ece2d98f1f0222004400c8fb3011a07f2072cf1f0222006400f8fd50ef616cc2f0835f020e18941218011048213c40468e670dd6597c07283d126f93f563c08fd49ccf399cace900f04e23ff27eac2430482401c80b826d20553f163e991d32bc657847fb4fbd8486091c8ed4fb38022008c2ee85e1031d3c7ea4588fa98eb090c00c8023048e0f7478f8c749f5f3d840fc4f8f8d9a13027abc5df197613c42e58f8f0982029469c87d1239e3d5a7c7c6cd1eae48444c44c758486091c63a4f878c96006491f4f7f87b225727bec243048e0f940dc873506c13a063878e809ef752448f081429d0306fc008801911f601ec0448e809ebf17742d6861c9ebb24740118011030e24f44da870f0c861954289872113a6090c7d982411f5e577c3e98819077a0d9caeb838504da0fb27adc15d02be24a26ccc5f5032a36627accfd91fae42f27abce1b11f53d4e0d693009e9b0ef4b084f4b8022008c1238241067e0cf438e81889e9303847974ec592ba46e450c492392ce240c0ad89229d5f3abc7624f2b848609047948f2b04de3cba7a1c3d92cd53c7eb2283589e333b947ff82a520493b9615582a91fe93b4e4d1870f13d1331e1258cc69d8b090c1208eb59fee402c13690189d5f090c120967b2011395e48080b11205395605a80b315f939467288e891fc607347c74e519ca239e40e38fba9ca3070c0e08edc9c9f0b9c4f382e09c9b13745264e4b93023b9271fc2e72b56314271dc0150016038a3d3c7a7045538e668a924b2a3d38c6183949a9c5f17c42cc8d2e9beb00540058df49c5b0c1c1b783409c57506c39045bb893616ec2934e298bf633a2713c3d705de59da711c3e711a1135e2f984e30876135a710d2bd0fa1387670d84e52a313866276860c9c2306542c782b49c1b0f9c080822e9c131df4703c6bf1b8937f61f38da89beb17ec63380fd046137ce3ee88a09be353b40954deda3ae55544ff4dd3803a005c6564dcd8b1e32826e5c4e1087611e218dc31b2c5137161dc947b07e51e6e3cd94909b87161c27e8607262614a26dcc299245e0b848fc8613057936de1be81f69b671f4c8e995f69a03) (q (ReplayFast.packedGroup 6 0x35ae3af90709ad31d4c8454d678992133c83381331eed356e2648d49a48e416a698c72f061e0d6a696c00b248115b63b2856d0ed534a627892ae9a4b1414a884ceb846208bc2df8d7499af10cc21a84ad094614bc2ed4ccd808249e20f4c40303d1332ea488aea998f08244d38396831f063c6b64cc58582330e9c084be929f0f8c14c82e1245e1db43b78dc70d96253a0f6c1ed1ff533061f18393061a0c3c4d38db8997f0edc9324c8b9b1231de97189de98eb0edc63a9527039607449c891b898eb0edc40b8819239e1f4c8dc81c523c531a66668f4698ab13d4720499386e2264a50eccab28b92476272891c94271db46924a0b8b0e34b241ac3b3106924960008924940b0f1c6344a03840e47922b4c0390ad1260622f89808cb3196497b489b88ca226a500c5f11b1527ee00093ba93d300049c2461d8bba18724efc3771ea50c0601f830093af168467549cd801e374a3cbc5dd0f2d00de19180368fb30e743ec49c180024e324dac66f2bcd26b6121937a8d8f1b1c6fd49a98bc6330a4d1c3e313ad26761de95e093270f8c62a4991ad4236f24c6c3cf197d26262f9943a927b0f0c6da492b86e2280a493c5b118ed240643b96be91c30df4a2247d98756287232ec30f0e09190e0bb92248c630a64b15431785e2190a18ad51f19fa3452167cd490c110b2e95e887a81330c340cf92b280a31e1c9b1402381ae546a00fc989082a02644c482450482008c9be82c123920ec41e8801f131e014417a88e680a30904160937d07a224ac12291c901ae270407089cd2c3a21f4480401f936a029449e801f07ae55bc10080a50486090469c87d10fb6233c9968317063e203c1658ff2803f007c1674023813226244c680230722091412082bd014a1ae402882f305fe2382028c245048225cc318893c80471ae41228241062a25cc49e801f00a2264c31880a5057a0f340114051848a09044b98050862b1ae4366831513460f440284315848e091405e89910d5a26741d783d1124d0b3e011899280a30f5c49e83b704021ae412182410f5e014446188cd06c61f6432e8cc9136a0c5418e880f05960b3c84f86df2135267647080b30c61263635c80991312263405286311256034c4ce49a38d7202f48fd82431a62359c16986df1345267647382f5131d263635c8989048a090415e83d1079a24ac4ce961d0f5e21f446687d91ada242436689c1131a239ca4589cd120326ec27383f68133240404c89d2931b0ec41e887772c1e24aa04cc9890486263404c89a91b8d26ae4d58011003202244cb49ab8486004400c824104ea0a0414680891d5526a636f8d66920324044c4495da84e2062480c2ff11f60914120897312020edc49e490192022574120824512e609044d4893d2a4e587440c497387a225ca4d4c243048209d414083651ad635a48f389b485a30b44aa78f7505a63d8a328c2430ca226a48708273228126a613682852205265e12182411c0a09b41418eba92ef1f4c4b6c87d1141259e2f79266822f0edc1ec85f11b4e0fcc08b92ea92ab0bf4a7d409987be02624a4c3b728a924de2729466923b0bc407991c092330ef425a490785fe0bec4b6489d8a2250023fbc52f0ac91b861f183608cab1b84172464387f203bc3fb40e386ee533a011c77d127a26d412180110046090407181bf02b6588c0c38f9104da3e4a071c24301c6190c7a9891c8c870ddc48e40e38c861df449e89b501c6007c1db8f7f123a16c41bb865506ca0fc232ac95d2e263dfc3be83b70482205c40c881f239e1f4c8e988491d8a08b48dd95e10c16064c076815109b23eba321c9b5127a25547be891d0efa35b4509818f8fa621f46e641078b1a3282071c1070c861954390893d12ee008c008818f123226a449b80e3120e46ec44e87d3135621f447885f11efa252249bc93712aa252249bc3b7048609041ec85f111560fc41f9836304ea0a0417c909d1f5a259c29089369233584c4cb891892ab090c123837718e52466071891923763d343e983d910fa25546e68f7d1401265eb09824306ee265caf1887d1ea62804650858d13bd265eb0983b70486091c4cb952718e625524cbc3b704823f1440c4977820e007c49e89ad2c262812083c77d1432007e4cb85a707d2041c50589771e960f344c4893d132e282c4bb83e9020e3d2c1e6801f0bf225ec4f4401f98ea0fa40838a0b12ee3d2c1e689970bf224f4008801f0ef632ec4fd80e92d621afc05d836b1e9d31d64bb891c92071c1c4814a0b87d20dc408349e993f621e44c44977932e0fa4083837d048216a42fc893d048a51243c08cbb2b9a47bcae688fb1e5602c40598976934709141238d591ab60eba33fc67f209919761e6865c868b0d143ab833c93431d2c39f8342932f26844cb836b1239265e4d08363127a0edc12182470b66284ca4588fb28663dfc4ae85f50f023d5c4fd84b50fa2473c6f4822b2ca6265a32ec24704820cfc32e833c934324f44d083e9020e0df4123824128663dfc509895d0bea268c0c9822b2e661f7c0a8948b0fa60cf447d83cd29ce26224d1c24107d2041c1be8243048e556c9598391132e0cf40a88cc90fa2522c8e78de911f526861f48107127a090c00880190046091c00f83711e960e441e68357037a26244d180b1017623ec4d089fa93473d247a583cd0022007c4d080e91e5d) (ReplayFast.packedGroup 6 0x90c12090b504da43a2008c1e9048609040b28019086e038448480111376046c040827505023aaa070c01902ca07a4a458437048a0904473890713560384a6591c9079a1b34b6e4437848609041f58eb483d300644e982f903d2007a0b2c9d30032090c12082ff05f2007c0f488fb09ee14cc93d40199d5e00641b880e080333abc0b282430032090445d81e92ae100460088019011e522c04642478aa644a20b2c16503d203841b880e10486091c12088bf067a0d0c1c8873d06b105961218011003209047da90ad0ca21334ab887550e921d7c21b914922720c8c29086650dfe1c444578799011e4e3c0df8fdf028a0592299c1e90ebe1892138c64d0a6644041388f168a670a2c1398ec28a3b0f3c62d449186ca5b02213c0bb274e3532212d2df04350d4e2fc85a712f50ce63be8da283d307a450c432da87a524216bc5650bb509e62fd84f113e507a63be89d28237090c1208e05132e189a08cccfd00961522041c6f90d621bea02cc781284101561a98351075d013e1208027053e25849cb826a8073051402d8788806740a40199079009e412c01c846d1d4e114c82d806908d20154838405392f208ca01cc03320f200e434f8ea6807300cc83c8039200a0a14814403980a600e480a8067006641e4027804120520a3c299903920e2100c9c78443065a1524175857f18390156142853300824012029c03903d100ee01f854d004e052c2be4039806641e413c9028806700cc80a865b00aa41c43af80531d4e015483893a51fa601647d48145009e412c01c803b2072070c2138d6880b3014c753805520e24e94019805880ab00cc80a80531d4e1f2482d868b136a0c4c01d804f209601540328fd3261e20cc3df93051f5201669da835c80ab014c75389b5008200cc80a808f06fa36f4814403b80a63a9c027904b007641c422887c920b500ee0298ea700764014020805520b601a43489719011d01560298ea700764014020804f2096113c83386e5127218aa029c03313f500ee16b8033a05200ec80280331b1500ee01d80331d4e3584814811f02323cf47bb804700da27a201dc05500663a9c027904b00763ea401c902900b23ddc029811b105e1eb4041828d08d635aa08dc11b2051016602a80331d4e013c825803b1f5200e49d6905b08aa016404187a9243a046e0198ea719820a3481c405580663a9c01d8fa9039a070437e4033809e412c01d8fa9007235844e0900500aa3cf408d8f77067240a47bb8f3d20ce013c8258493054a326c09e87b1050220a481c8033265e118c8384339809e412c01c86eb2102125c155902919360ce43d9905b113e4c7c985908686730aac027904b092e00e44a38c9b08a21ecc83887eb0ea600dc845411b80aa3cf4027904b1ac22704802866700ce00ec7d48fdb2052421c6ad9067275a1bac82d9081092e24d49858451113e41c492487530ad2422a02ac067007a20e402a812f268101567bb803d00ce419c08d8d491fa6016c027904b1ac22704802866700ce00ec7d48439089e0ce4838807500a90ce619688b480ab35844e080552009046e6b089c1200a0d3402ad039050240a201dc243009e35846b1851d0a9e160401d8ea71162019c01f88b720e232341f1832d028e077c1808d1906a2009c4b891d7053e17242df85cb075e028c10b8617067249ca01dc58120ce013c8258d6100f200bc233859d1fa6015401d9005276a24949e6903900da422c0e3811b0cc6020c3d4921d084a1244249908105763cf201dc58120ce0a1c01d90388c57359c7bb45818b0241c43a9908b0dd642043ac862a8b031604753851d0a9e4ad4196859d869a369a2c0c51d0a9e22c445b90710a9a0cb228ecbe90b02013c825834d1fa6330441592430ebe1d54838908b08d6072428e859c9983013c825875f0eaa41c4691908a8b03110c753403b809e412c233803b069a3f4c3ad875f211e1d548388603211607242c04be997d2369c7534be98a9a019c64683e3273a0d6c01f824300ce0c340138c8d1ac2270480288b120e2013c825934101f6330468e843908a215fc5f4824b1735369e81c828d205135d602693488dfb374c81c469f852240a232dcd75200918ae3b8908e85af35d480a404f809e40a20f4d2e32029013e16b90791bf640140278da70c563ddc03181e90a670a3c6da41e985ae369c6fd90050cf6013c9e0924b0a6607a492a825a8a6737ec80293c10a261a7c82d82d720f241c422e862b1eee369c031867b009e14cc845865b0ece4e3c12d808f1fa60c4c0df86fc8d3f369c16b907908921a7c6dc4da79b4e3a9a315c62b200a37ee16b828520f1374e1a68fd29a3b4b8c82d462b8cf6013c6b08da71d4e374c033805d0c5634726e9c2d720f236e613c90149b4f0b5c14890788c57416c34c8d6685af40a416b905b0f923a9c9d88da685af18ac7bb82d71b72419a16bc62b05ad36e63728d67899e421a315c62b00c601b475389fba02a09dc814462b8c5640140278d6720e240a46b089fb202a09d413b8db89b7b09d481c4db99d4e36d603a90389acf40a431590051ace3a9c6b089fb1b4f09dc80a4d678b0a013c04789b528de4f041be87c920b6359c84386e30e3a1d92315d0290c56419c1418ea7008624e2315cd75202a40a41418ea70f923f6c315905a9b170a0c7534d6b9ad640e26bac26d2051)))) (q (q (ReplayFast.packedGroup 6 0x27fe2ef84db13f927263918978936b2724950891e92b3064c0768c4690cb2194109c21313a921964328a0d127e2564463891e92b308044f284ad142a1644a0d85eb0bf625644af4979881e102c4bc486593c228343c28d0907961784106840b081a16b4310862500a2247c4f285eb09b216444da88650f3e134c07b89f1a83e26624f0c4ad142926ae3c28dd492b3065441d435f8f020d7a496c5ad0bf625ea256c5a70959006e24d801b0a4d21c62788622895b12b42fc821312b212b42fc94c7042626f42f0892d289223a4274887092b325ec4e144ad881212b4245895913ca1e14839904d281e4974218907b008611d475449598bf21dec50489ab12b251cc47e4959895a24fc438c409081a21c2256c5f9095a1dec31085df13f9240e24280e4895b1e1425648f5a6a63322256c5f9081241cc8268621281e1894256842f24c227ac33b8fab0a42423241dc40f081627fa413c0f90482327a13cd1d30fa63324481932c842709e4a4582790426247c47a88270bbe13cca6c8a1513ca20ec4af4827904e27f247ac82713fa17ec2ef84f3253a09442c28a19127d09462d682508427247c10985852891084ea4985e109ee536441388d911d627c4109895291d7178427b80d5193e1e04a6e8ce891b313dc6334279904e27f42ef827911d6169c47585850b66256446c88dd042623d24acc9e509c62b3248ac049021923ae47589590f0224544edc4f10c49245641389db11da24544f889e10bba27ac2c48ca293c3209c4ed878106be27844a949598bf22562475ca9711d525664138958952f209c2fd895992f627f2475c82712b223ac47688dd12f617e441d88f492b3209c4ac8d2913b525660df882700fa138c54b895309e225ec5f485f90b2225625f4c40908162fa250cca191419330635685da93c30f6427189e097d33c0c8c78be922e5328e204840b20a2410464dc445248218ec0058432991f10cc3cb4c8180e648fa636d26127925cd241dc5910425209e413883b0f02189426c84f7159a23f2628c36324292b364af8a9787b22782471c69b068d209e2fd88270bba20eca6348279076238c54b87812892209c47547b387a2471406383f501b21eca54bc8e310761e04a248a1111fa320449f49318812103ca48870f250915ee968857b0e620d1a413c83b1422189449884d9104d278607889e091c72794506895f11c624fc64088fd159a286454b4acd93ca165c54bd48b123d238e50689e50bc2238c2c480591429238e1018a0d13ca1024207840d0bee136c408884110aa126c2928527014a1c3c0a888e3136d20ee2c285a7142a20ec4af8213159920ee2d68a0d152e24fc2f089e50b4e16142fd85b30f02247c311883b09ee23f241dc48b0812103c20684e918da314441d884310ae12643b88524952f16b454b4c878e4615724bcc97927953206274882698db1024205807d08f131a6911885498cf1e044f94c63a742149a628c4090816417455f904c97d3010c5f3c0690115084e2fa89b504265c2a566c5b3123d2afe6968430952f28342c285b3123e2866204840f141f05743f6957a93f30c1c4fc49ff92f221842af405192be014449f49fb8bbe09e24f9c5fb0bc2188a4f6c55d10be2152413c409081a209c8ee49e1881610342fb923d04592776421849893a74edc24d49c98bea080c207840d0b1620144e449cb8406103c20685bd0fce08aa4e4c8611369187e2f0861e938b0bdca8a49bb927e27f465288fc9373508c43649b5881e102c0ca855e9357136431249a78bfa5142341c07b06d2077233cc6830cf1268e90d8d4e932f1c1c6a8404785320e4c18682bf23f2011c01349939326462422a91a4932711b42309170931f30cc598961317f926366658ae29313214448c4979881a103c40249718b2a5244a4e88cd0b6e21244784947890208b43ef87e310861ee43cf849b024e11542694939add6556a49ac64f26b6028a495cf5518d124960b3864e921317ec483c65b046512be25796a091f717c45b848e7a5de085245dc2f724cd1e8605a829705e21e8449e48b5860e5a9a457c027030e06340639664913f012caf6483387a20882417c10105c90d7e2d9835e905720ac4178a9702c62b32417c15b02be2c72415cb05157e05745f3412f8e0a4a642e085d109824f1201dc12f2a910046008803a905300446634823802236123f5c0111be91efe0088ce08f6700446fe47b1802236a23d6c0111ae51ea60088dec841f0044107464f8022193a343c0110d0d001600880048f33004466847138022451237ec01113191b0e0088ca28d3f0044647468b8022321a333c0111901198e00887128cb7004463646578022319a328c01118c5193600889928c57004441146278022314230bc011141d1676008892a8b0300444ff4569802227b22a6c01113b914ce00889a2899b00444e5443780222722055c0110155091600889c4848700443614241802226e20f4c011134d059600889e081cb004432b40278022009a00fc24b217900662408988802300640b280108033007c00c8eae803f3ef41218241117e1d04008401980221dec00f80190546039200cc0110ef600644c780110ef60bb400f4165848609043ad927a8237086c10e839101c316fc119401985f2007a008c0112c9a0392008c243048200640b2801101c209d4140909e81c3) (q (ReplayFast.packedGroup 6 0x471c4c5410d8bfa2222070c5f11431004e205840d000f17bc2694003927e2194009883b021a03844da85ed000623a4476877d09ba1024206860529aa21f400388de800717b40df8409081a000c4e184eb12f21814a6a887d12de001e42183d12986126a001c5ed000e000c207862d0c6e102c20683b914321df467489ff26da21ec43e83892446217c8e992650abe1ddc0cc87c711321b042758acd022a134a070c10d00a210242068f15014a038447b89f703c2086626f849a83c301446848a070812103c42288590a4a1c1c3878ca7135d03860868f151a12078447e821909ca17b4207840d01c225144a940e1a68a16fc205840d01c20f844ac91d6843317b478a80a50812103c205840d09d6126c42088451086217c408885910fa282c10185250c0a064c383870f0ef603841bc894a83c317b40528409081e102c20688f313d613ac24d884110be20442af82030326311a086c409081e10340a8817302ee05d447288fd03c2029410c89310bda04344f584eb09362104421881110fa080c3028c6712ad043649885ed07d20432498c051140e27dc26f89c891cb014450d817702ea25340b981510812103c20685ed11ca271c3be936d086234f2472c5ed0812103c293885710fa25e4498860509d623924a6c05113ee270c4f5899f134907860ba817702a2014447e81e113ee27ac4d285ed1262318c3bd820326c6254a0f0c3cb02ea05dc0a880510812103c0f08a07135e149c498870f10b21dec4648d132c52260c35c8a9683c3485c2df840f081a17b427581e112be25161018d8c83c30f8411981e127b120ee00988651076342491b821f29ae0e4c1c880cd0182218c05280510812103c20689bd13ee256c4c182030bea1afc4088841093d23760cf81a90c9d218e2878ce10cae08ba41dc865002620ec431816702e60544204840f081a2374293885510b6217c423897d014a034c4a6895317d225124a6c0d3018202940288ce10cae43244de89b9129a27da4bec16702e601444be8d1d12b525f60b381730816282c0c9895f122f338467548dd9a3a255a431c051081e102c48b8a0712ae27ac2f688dd1e2a086c08d89c707a2064c3be897d0abe218c93548dd819a030446e89bc922f014448b89f712b6265406680c1129a23744e7499580a2102420794b5043626bc1e8870f130625a629292831a2525360288409081a029406680c101a6195c4c18e0d0d7e265424f8db12131245e48b85ed081e102c4de94b504360f444b488610abe064c08d894d1296267e3be893092d31024207885723a6149438789a5133e25a43be926a937b029406989fd1316102420686bf093e211c465926b12f31df44ea49179e2a0334060895f11bb195c070483b802621942fa820300a21024207840d11ba52d465580a5102225e441d88410e46064c48b89b91432260c5f489f693731024206896f17d2270a46ec5f5040626e4a2588dc9373014450389b9135d004e43280510bce004c65294ad01aa477c64f963f02ce243c4de895b0be6281c4d78203137126f60a889bd129a1df4651490f84420e44670822f1b02068c48786569a3b53fc670ccc701f2009a651c40f12ae52744a549bd8bda23761018a1919c1004e43289b50bda004c68488dd137a23a450cc77d194526f6101840d081e201443e8d0913fe181c27689bc91bb004c3218d09136a17b446e84a1129a25141dc8ce8894305dc25048dd82ee2374250c21f2c7e1282009c9b51432004c47988dd26ea2394498877b0efa4d8c474401380262832674c40f081a1df417e936d07124992009c9b50bda179c8e393752c7e004c086c40919d226e43878d3d021a3572674c409081e267c9a281510a4e1394b9b4013881e10343be89ff12624db44438969071220840094a19936a080c2f69375081a103c402887d13fe18243bd8a1919c3271c4dc899e99b70bf41ec94eb2b311286a6b83930192143c32b8027072216c4250822e99a30f9c313822e93731024207840d0e1e26e2631c409081e1034631486590ca247a665ccc707ca179411791d7035e172c327893512a1331e07e94f69947103c206820326d92196432893e93c30ee465148658a9e26d42f689e112662754204840f081a1df41dc936d1946219469e8d4b038614ec66d4ca3881e1034167838926d9311e0708956959b102420684eb0c12357c24d49e1936a278449f8acd0ef6311c9b1895e98cf1dec9b14c47936a102c20785ed0abe1e7443f89ff13a92fa635f849e959b26d4205840f0bda157c3ce887f0c1127fe3be860893c317b4101883a936b014450d495184824bf2487c5cb1269209e07e88268f530f2c1f087a890cb01442da8d4a81c30f840709344895b215ca53421386e24ea2028c4ad142a254448789ff136a084c432840b081a24fc02885e127de4d141e580a502a227244fe8c5b11fa03c4623819527ce247a4e4c409081e103400d495190ca25444f0490f895a285448785f5159a2fa44e48195123d2726109890f159a17d45f483dd032608044ff837327ce0e4c4e4835a97d3080441d4acd90ca25462c489e4921f084c4328be912a22b342c588c7121d2fa6432858912be2b364da821310ca102c2068d0b12b2093254bd37f2c0927fe3c28212936b084c3c289e509b2084c43284ad13fe188c2fd8a15136a257a50cc3cb27cd) (ReplayFast.packedGroup 6 0xe44e78a8f12ce04946168b2f23ba02cc3eb87b905fe26ee4dd8c248f673d342ce8bfa824b17843d94039939e259c01c89e117aa2a3c1eb82f7024a03cc5b989e51c35049654782f709e227243bd89f317622cbc07981249393384c40c87d30bf613c43c0893113e6272459749e18072273c4b38bd513c22a3c17b80f316e649b44f2c7e30f72272c61249e197aa471c2fd8a8f05ee2cbc079893118623094abd91bd139701f4a96403992ce272c4e74003800600e202bc00300ad002600180088f13000c3c4486f800621ba3c5c0030f151e5600187949397272c5478c2d17aa20545d849cb93962a3c61691dd01661f5c3dc8bd505ee55f24eac29b0cb5272e61689e117aa275454782f716e603c426f85f7139632624f0c959165d27561ec83d7168d273e60a93f512cd049609289cb80fa30924e4d4e7199e2ea24e3c15b02ba2fd24e2c70f2c51270e8de8126937b0f9c10386cd079a0a646cb93951c66371c06e84cd280a38fa4ddc07d2c6126e60ae9732936f024474e499fa37e34e24ccc0a51065260e9e49261118125661e8895892cf30d44b38adc92fb2b3c2c98ad692cf26644c18a8f12fa13943be8a8f133e0bf44428967114230b443e888723a620846a783810e0e0d9c4d78bfa92cf0bf43be83b912cd267e547899f05fe1df45d889a7136e2fea4cfc77d07722a3c4cf896797aa0f5c4b349b791420d9cb7349b587ae2f524d3c29907a20f9c1038d971c6654cc26682e71c7e041408189a7280926be9f183cf060e0dc4a4395af139a199c31395b281bf037ca8d49a78b8a1bf24d2c87d110e578ca21499995ba32f4547899912f22cbc4d288a110fa1f4c9048d6d079a2fea4d2c979182a047608e8bd4933f0bdc5ea499992f22cbc4cad4f3176125b6904896c9307260c61a498ba9d6050a4c1c97d197a25e45478c1916e525f665e8c1482431df408ec8db1c25045e07782f727a1045608e8117022a0484b4649798efa30524b7c2fb2c85257e904887c92bb37cc1fc495b872656024acc5e127d60fd4022895292af1e04a0a417f879e4fac2f08da102fe254e1f28909013623424a6c3e7034a0ddc698826706b6252e2a68046928b1afc213493f8bc20d7a498c5ad12f5247e1eb9266921f133417348fda4d6486c6a248f39a9a220e4288d44909f0bbc96d411984aa500c08c440f8fa2230c6e787ae881b193cb3040039106000c4da8201081e10342f7884f10224db443d85851a8a23cc4fe484f936a17bc5068883000626d4100840f081a213c408936d1186148499648f786e2064c9d448f58fa221ec4618d392a5e182a479c003078a220c4da8201081e1034408884f0fa221ec46181511a72182c9968777014a136438386b928f123b63c1960691d321f46a2488391060dd4a57888391062752472c7630d52197407248df8cc61d8c35495eb01c9220e3be89b490db1cc439680e490cb0a7c32d486389ea04f2427c0030402103c20688f490771c1c716481399c2475a3e3c3d71389004e1f085fd0026220a3d4c3671e85085e10b818106f6208c2c0806f134d18de2fe8245046d18b64ae8142800726d4001893e81b7032406d8026895b357c43a4003800612b448f859913c9157e3be83b919ca353a256c4ad000514361be8342895b12b4506859313c912b668489d5043e0ec40bb8585081e10343be84ad040617c41ec89cb1022064c40b969d03ed12b610f8391095a53e44af44ad942a16344f2449f843e535c1c98391019a0304431440b993e03542f3963f02ce243a204c17521c652d432781ab010a07d21ffc37703f906660cc94fd02e6059c670438989c2182a1bdc5fd0a0a1794102823123ae360412283a1260d07861e8944c8333069ca7c94fd02360e6c1c880fd07ea5a0c32740e18f06489a028c5050b465442009c8230465000e001893f142a06644fe80511436004c47e84eb0812103c20680e1014a126c422884310b221f41bd89d50796078450685270a4a0544383870f18fa26da1bdc77d0c19038600988fd00a2286c070815104363c541e889d513161df444240e180a2286c00988fd09d61024207840d01c21264422884710b2232c2938a0d03c227541bcc77d2c7503860288a1b0812103c35c86bf13160f4441991f90bca2664506852710aa21748e7882107f2257c32489d50efa384a009c05114361024207840d01c22754009895f040617c4409886d108e21641bc92171e2a17940a8852714190de6204840d014a034c24f86bf1315004e0288a1b0812103c2fe83e111061ea4119955501da28340d8864f09ba004c78a84ad109d03860288a1b01c2540c4af4199800628540288a1b127e122c0cc8183136e0dec47e89bb295a247c4ea83670efa0de21bdc1990b4614140288a1b03c22754070951112bd0de62f789e083c30f2c0f0895f0bfa1ea20f0c0511436103c20682030be216f49b687e70ef60fe44f84199941a066438789b706f227543c181e086f34f8c1e78051143603844af837b06f2316c47e437b8a1a06c40b6934286f3014450d80e112be1df446d805114361df470989990c4e57e20f0c0511436103c20694ad06f620dc47e83ff1332257c10185f1266a0fe20ccca0d00a2286c204840f0a4a216c42c883f1192353c4ea8199295a23f40288a1b0812102ca20891f2cfa27920ccc77b2e4a))) (q (ReplayFast.packedGroup 6 0x540c6cd85ab1b5216ac60c8d8c9b370434a818d9b1bea242c2c98c1916e137d617f90209be7121c1228ce58b46592c398c5a30e62339206ec42d01ba12fa6f6cc1117c6577c58c4de1a7820b026e9cc01161e577c5ec457b834e17f42bd4dbd98162f8c48c8b189b732d846058bc10f4713ac3d14db590fa221c41089989b53300c5658be3163216646324da79816558c58c4da3ac262f626cdcc1117c6584c58c4d8b9b162a326c6cb7116aa348c5524cc581ba33126c5ca412c2629da542ca3b150a584c5384c979b1636342298c969b1b414c2368e989b1740f482184611d2d1f1e6018bc918361f1c5904a2f97d62c840b18c20917722ec065802685930b2451f8a2f02b629d26c4c3d1004e108c0b982229b0b3b748728277221935ce37795409ad703dc1c14d6985860b04025896092e317c4b4546b58d6a0284244421f837606cc013410da38e087c6b48a8115162a2453b83b909ce04342828ce30b463584518859906ce183444388212a4e5444528410d94ee2a344b88593021a5c3c1964d69843e471c0c18a8115162a3454483b90836164c273860d1102221c41f882113f229449609527051a0a3c23e49f986e227e26b3c4dd145935962bf8d6500de108c4194d619ac235ea6b2c5c12735358e35b80e49ac351b4a16497194622a3453b815f14622a344b88a769abb0c1c1b048bb9176009a6adc2ff05ea2f026a8c0f31781352e6f8860c8e9f1d3c3ae83409953525c654432f80020cba6a4d4e31136366c8b24d3d8b32165461047218e421a9c3b04d2d8a1615f2691c15f12e1264e4c98de099d718ec3904ce9aa1e1b1a672c5050cc621b44f2c42b2e7d22ee4b092f8915f1614b25455f8b86028a0f3c50b0e0906b60d681e6895b03c424084d3087236220d5c3b3117506860d581a08847031c4f2421f8846087c60c85f1238e0f441028c0b09d6182c43d887d239e488c8e983f917821cd42ce84ad0bca4a7c67185a307ea22bc0dd80f10902134c21c857e895b2f8ca488c10843f108c60c8b4707a2087c21185f1238e2f8c6058c1109d6328a211cc990846540c8e383d1040a2a945b784eb19ca2dc428285e510ee168c41983f516aa02940a883670abe1c1c2a18419095a2282672c5950c1a21f444391d3104252447098b550b3a2d22653c3e32b7d3266a818b6097eb17f41f391d7046606c4313442387a2087c5a3950319320a642d58acd16c22dc45aa83b929221c3c464880b0e6a0f8c1bb966d08462fd43144ca3987e182a64ccb5516c22d245b883d705ee318a63ec70f16d5318e3879480988f14142f1892697eb0c0c5fa41a18342009a5fac3d102a2059c19480270492031c15e4b47aaa605d487194b5018e009c0d585ab1b6d085e1e885e50b4620cc10b83f495af1df45404a1b80de009a3d1c5f10f460fe21a5c34b0f661334171418d802e002c0c64a15a4be1a0a503c4cd0ded1b8613386e093fb0bf470e49f193d20b92473c3b711cd0c663f983b307ae0a5c18c962c93cb036401349db853e56bc65647038e060534288499f86e24e724b6ca0712d926661dc95e32a4d26564218e0292db00e454782ff1829185e1e6896c80a70f9c14c83d1159a014c66886270cae55948eb4053833a059c0294321877a085208ec6b9295500e608e8039118e00e408e83210c2e30523f0c4f10ff5185e30b85b3151e27dc3bd8c2d132a2cbc05991dd0fa2473c4cc89e10fc126662fd83e723ae189407684d9133d26562d98a1113c22dcc4f880a5016a47145d846178b6634a2190c11d0072185c54785b30f0226544ed89fd064230b24cac7810b6617ec312897b09b22f544f28c2c8c2f305408e8039165e24fc2f089b5151e16cc3c0862509e22f546168b73102a27c44cc8bb08937106c24d432189be26ea0bdc17b03ed047661a8a1507722a3c3be811d2e26278420b411d942a1df4547811d0072185c59783211329185e3be861714362b3e0d288892c7e268e66885c902ce4cf230bc77d0c2e48dc45089a317f61c3c61843218efa2cbc450887d110e1f4c8e99209104233246a783cd07020c845fd411d986a2854547877d02392b361e89662952f13642604a1b97624f94616463586fe18d2437c3cb06fe4a4a3cac79510dd03262f392192c7e4d1406481670cae334250cc60b243649aa50aca07182928363e991cc940f512c01c49fd81e203cc5a349e5816603cc4cf49cf81da388a4e4c0911d6100e601c8adc937702cc4cf4039939e259c5478039137627244fe89e117622dcc17e87e101e227924fec77b176213c417e89f3165e3094a7380b100fa138c9fd49c98072273c4fe8bb1151e0bf44f095991392205a4fec96713f626ee01c89cf151e2ec417e8c2d176202d4701884b0f7a26ea4fbc781205500e64e78a8f0772259c01c91c7165e34a42c285ad184a30c403e836b1b0527268e787e19c362dca3d9c76d24b100e601c89cf151e259c4e489e10f6630b45b987e1165e02cc4f847e196e630b44f08a8f07a203c42fb848109be386c3ef87e30fc2210c3dc879f0f9a134c4f88c25014a01f44e591f92e6a0fac35c8151093211440ee47b3939e27244b3803913ee27843c08d650f662cba4fbca8f185a0f444f08b7325ae230cb1d86b923f202944f849eb81e227aa4f8cc2501e217dc4f5c4df128d27861ec8b729393) (q (ReplayFast.packedGroup 6 0x1b1e6c290d9051a1b1a50ad3af0af126de0e38e7291ef1e0c01441d1a59639cc74a81d11d39023614c9577011a0104a9e48e98fa6474c43d88a88f8708243e145238e32148a449ce3b2a9121d637c80830db521ce2f88d2707f11cae55b859315691b1e13a8ebe895b0b0c33a82bc867709940dd9300842f009c21180a28053085c56b8028842f085c36384ad0676168c6238c0301222b2c2cc807f1d390cee2568c530d8e17bc272821700521dec60891c716320f1411d8acb06fa16ac19d89f90e565bbc4db44ad8d8e139410b8be3095a471c58c805116c2300c7178c8b15951cae2668d24895b1b1c27284ad238e085a28ac5931b3d12b65f18b191bda3044b7787d30e1e340c43e85b70c0d085e25686c7042e53946058b6101e2145458c80cb078a1f44a8691cf07aa08a439a88f68a2b1b1c10b8c0b095a13ac5a38514895b085c3638c0b17c61caca7284eb1b7a5b1c5b087d10fae1f4c07891cf24461ee443e8229095a049c30381c915951cae363821718161cac2f285a307a21b1c110929f084621cc14c873507c609940dd8d6505c121ce275860109f23632395c6c716c203c42758c110e1e322c5b0820309025394565815f0b2a181c43d887d0e6a473c911881110ae00cc11484d309fe14b420d872a8a2b08140c194e516c22b2c60885950c0e21ec8e783f90b3a2f0210bc873042e1b1c60584eb2d8e2c6406585ef090208043e887d70fa620443dc884710fa21d430384190b0a14546088d15270e2b2c5fa8d5110d921ce10b86c7181613ac6de8b190bde12043e987db040216f443e84fb0c0e1614a88421793f2085a436cd5b142d085e10b84e50d8e17f46088be30bde1f1c4448aca8f8f057c2ca8a150c0d1d3e23a84691dcd1b1e3be80288cb3166466945678b2a057c3038325101a221a065cb192d8e34e202ec4cd13e100a602e8a2118a600a46cb84cd1a4a33ba014c029150201740148a85019506864289562822b03dc4b8410d98222c646678aca8197042c6b18f7880bb01745108d9701961414629871d0b4613345158a210196017401483cd021a0454a7281a1147229ec259d20911d10686a7284e50c16257c58c41158b460a642fe83e723ae2fd46749090819700a45408029144201743e389bd29ca04343668dc7053204549ca8d97079a314c26686c72b7e03941cd839f0d4e1bd4272843509661294305887d0fa6032c51285670e9e325c0a89744819700a43e3805d1442365c62984cd0d8e139443686cd272a032c14c91c9022a122c151865903423b04b4c857e8cb32b1432c47c789ca288402e86010d5a13e46a391e68c2f05f41e6871d1c590176645805d00522a0202eca2111261f1c28283cd0e3a168c30b888b2e7e21cc085805c8f8f00a444984e5021a18042d18acb09f21f1c2cc905e912700a44498a80936f042c6b18f6e913323c44288cce9127366c366848b00520a8c5628c0309da19643ae8759144a5504964807f0f1a4f0466c4659a0be41b437386ef20de41ac32c8899112635f403f89b69b3700a4a818db89b1b042c7b68d6381e203cc5a149f185320f349ca82bf21221bcc71d824f13e1349636686c70de61a9c0724cef98a6365c2668de3194f1be437b86a70a9904561e691ea805304545108d970532314c26680290d9a26f46539394805304545108d9718a613341e6810d0b3a0c1c1b892b904165ab40144ce9879a093c677938694670c1c39a83e306e206b49d483412b8249ca16ac5c11ba1045616a8585021a045451083cd2a065c3c304887b10fa473c5198c59860e0dc466a4a33946a49b45194a258b56024219dc71b0d521daa16acc8b05aa28841e6950302160cec28285e30e3a222c9b0887300bb05c445d83070e6a0dc40dd833f0afe0174980499185e6252219dc115021a540c085970f2cfe18247b7887d144a1f4c5208ccf15190b566458a2105aa0cec39a871d06e21d9219dc2d520e60454b3f42d58e6a28844c8871d0a0a314c1e6809105aa1e3418383710af20cfc2df833a85ab0b5435486a70eb61b8c0728c59053a0cec2e18ce893230454300967f09f25b3482f42d5a4aa0b547334677885e19dc4c84ce98dd21a9c6b149e58e3e2792039c5050af201cc9704a2b8d9a5cfc363939501ca12c435386f48c2f17f410385a30e3a141444585e32e7e21cc356853f19d237ca08ac1151a4a185c5104115950a349408a83b711b628ac5a44d25821a30645778a8593f2288251dc5ef090213742694a2b85ee37724c6d21b1319288608686011b1a288453c8a6f147213842f7860b10fa1f4caef8d6d14fa28a42d287d32bbe29f4b94815123a60ef44ce87751b661c1c2f1854909f2492c7fd4a21821a36345108a3b144e2a1463b83d91e9a13846458a2a98ef13845254a859b1a288408684e100a22a1251dc4e11475289e2708a70944304346c68a210be2182c43d91cf2372221c410887d0fa6289c1d98a3786ca549a513c193146e0edc8dd952702a234941b181c303ee289a510c10d1b1a29dc6cd85ef0c1621f43e991bb1ada05446928c7714420ddc3144d258b4616ac1644c779a4a0b240d38c7725fd36a62a48da7a4960b026cdd503146536366c6810d2a06366c5f18b1911420efc43e8db30fa6178c6d34d9b98322bbc1dc88a110fa1f4c6d991dd0bc62dba6c6c4e5021a) (ReplayFast.packedGroup 6 0x25ce14c89728d4b370c43e91d30d4a072c0398ec104b708141e8829901a616744b984ad0436012c12d4f4b830205be0b78d9b81f603fc01346a58396038403986a51b353afe20d94748d4b17c439a86a51a8937f600082388d4b0f642f8887b110e473c41091b9045a050c0c980ed133e34d496686a49b3717c46a2887d23a608146cd859d1bf749ac5ca4d9b90fa474c5f1926b077e2e543bb86b91a2134d61f1820507a20a640698d110f6612b47274c9987c60b94a8482650481072e08a80e103962f163be8b6083971df458c8d9b0efa17c458c81cb042713747028606839721f43e98d6d17c60f340868cc90e3a0dc46d6411581c2084c08a8dc310fa1f4c75741158be2351443d8887239e20845e291b90772549c0e58114978b21f43e98566841f0dc4107421380e603841098dc310fa326457791d30fa655ec6b696d9237602940a883970b3a2f145a8961d0e0e168c925854899331f4c5728d351bf5084e2f887351a8a0f8c43d887d110e473c3e988211bfa0f648dc8143032632641098b0c9bfb1f4c58c8d6d24120f345f145679bfa2c6208ac5f10c1221ec43e91cf0fa604541e291e31a9a070c8dc8b9481c301cc1ef80e10acd31060a88cf691eb13746694659878a23d2259c3c90965159e039883718822bbc58683bf082a2bf441b8b0d0f060dd432c838509ba0da412585670b465894a018b210b3242ba620cebf082a31045a04ebf906e10547a487d10fa6473c43e85f10f060f7c39a8375286e0e4c1ca835906b6099c0c9822901da0b9c36b88df09ba3afc3034f499ada35345c44f43a4d62bf279cc13d027e00f4074441f8b260cb21eec599164104566388afc80e701cc5e68073022a1dec20f83dd1baa2c021eec41518822dea039c073022a107c3bd8ad5082a3ce459383dd2a062dba1eec3db07b93ce65d383cb23963d245f943dd8be20f7439a8375286e50941c98f3917e53c56913839d23963c5279ecd4d01764e22039c41f022a1dec79e8073154a581c9b18ab118822a7a039cf3d083e04543bd841523963d0c7a5950316d238945aa8aef09ce505c6978b710bd601ca7a5c3cb26c62d547a4d6691e8f0bb4b214f4396820f849b196cf173e1e4c57e84e7171217bc6974f3d883e04543bd85f107b63cf47a18ab107ba1cd41ba9437244e0e4c54f835b1a9a064c9784f43882a107a79ec3db1e7a19662f883dd0e6a0dd4a1b922707260d6c0c9822b0cb21f7c3e98d4d16413cf61ed85f107ba105439a8375286e5094913839317122bf479cc35b02b6064cb994f2b89ba430278cc4dd1a5d196627386589e2b0f2c06989732ce63c52772c4e709d62962039c5a307ba1cd41ba94370ed201cc1c98c8d06b13b4e1ba835a822b04545e68ed3083e1e0c176902a9da7107c08a8415174d045626e81149d8b49ac5304ec3816a5ada760d26b1681220e2f788829d7749ac5bd43fd8e6a0dd4a5b4115883e04541fe4b338b322f221fecdf707fa474c9359503082a2cca1fec5f10c1621f48e9926b082a2dea08ac3fd022a540c712caa50b322da2550cebb15490ff620f87352a060dd41ee860d10fa474c3c18415284a489c1fe839306b6064cb5c926b15411c7e3658e2484a71c7c0c28252978b4cb43ba83bf15c52a8659a8ae118ca2a82395c72b0b3216545e24ebf9a7a2b442c98ada9d772bbc6328b549d6b2b4420d8ada9d6349b45774eaf968235345774eab957649b45524dc38bde3512199c1c3066534965128d24842f258410b440d801e1032491c367124513562f68dc2866f137426a432f866e0cba753c5e1294524261f289088c73162c31c407580ce01d2752c02912d900ee031803a8f5b0f8c3d64db3878a36ca3d3c3d90f4d22ae1e288aa9d03163cb9c4e3f87ce38fa107c3cd041d395e1eb83d9169138261eb8a6c883f382420f84e11835390627296cc9c6b0f5c5e64e2f876e0b3a715c4dd09c22ffa704c4dd083f107c3be8bc1083e1df47044e1d8bde181a704d503159653945b08d3f1c0b16646014dfd9a9a2e5220fd503083e37f455d8b490be2182c443882106d65aea6fec41f178102e669c87af017202b435d86bd0f29107e20f85ef07ae0ee4179926699330edc8dd81c32a4d107e64c950329ca0b2c305441d883e10743ca4ddd87ae37726fdcae51ada2d2a08ac3db022937d65e6888516f537ce5ca8b1910f2302a6eec2ef1c1137461b188f69b7b0bcc6e44db987ae0bbcacc4d9f902a2e526cdcc41172936360ae8bdc848b0914119437b8bca17f41bd80cd1b01361601f81369afb2ddc05a8bba9ae75bcc5e0455fa3ae0e742af8d809acb0efc966457f8e8a1d742bf4d4787720b3a11cc2990471349653680f714a133ce2cc8a88941b21f447bd1d314191b1e6b986c6805300a447b964c99b333645364cef808200fc392956a99d70a2c8564ce999d61d8a66cd26d14a12836a2c8a0c968f492c67982be958b0a4413b910292970a4414190ce8acf52fc59685ef0acd13562f784d4847309944a58239075d252e1878267129519a633495e4950b16fc97247378c1a53b4093408b8a0a2a1439b808a950b010c01f85448e6f019403494508a17142c39b46798cf230a2515d2e3280e0d7239bc7370cb919e65f98d2315a909ce33c90a321b609cc8994a2581e203cc5a44a21942a15f250bd5ef0585)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20846de8eba82a7054c5d8426180e6032c030800504c217b42c7860910f621f444391cf23a62084b85832514ee0e3e2148a60864b0c947268ec0864b3aec1eb8db902862e22182cb411b722d22130c005176205662f788fc82a737745ea400582a617b42c7860910f6221c8e788212e1600140ac8a511b7a269c5364159840a075c2ce815883af034c1e895531066086c66385c502da25846ed41599b7a2d22002c1530bda163c304887b239e5c2c43e91d3000a096c5288a770766075c3bb400582a617b42c7860910f6473cb8588871042001453b8e0902850016002814307ae59e44918bd2800b034c1e88601000a2d520a9ca8f01a617bc0ac815317f6385c61888f1110e20846de825b17a905664da89e1020234d20a9c32502850186065807300c202e6088896d09d63214056c887104220b2030c073019602e413085ed0b1e182443e91d31e86032c03980b904c217b42c7860910fa1f4c6a68a6101960edc2f6858f0c1221f43e98215015a46ec0ac815302a235344c395791ada3d24100887b239e5c2c75791d30d02353c3bb87070d761af4247849726da140c0308b7b06d60c1c1b8834106860e5467e803522a61b9c8a640618bda163c304887d23a6353c4438821109221ec1eb886b07e207340e1806084c31a9459740b9817209842f6858f0c1221ec8e7970b060a21f48e98307071e2bbc5808a0307721ddc35c8dc6871f17b42c786092a5221f2182c609059b221c4108dbc84c30c1c5478b2f06662dcc1308bd5140604044a74261860e0f341b88cd5103236f205cc2cd0bda163c304887d0fa60e3c26e82610bda163c304887d0fa60c1443d91cf2e1602e4550438f94ee35b452040b98bda163c304887b2446098c36880b90902134421d8b20817317b42c7860910fa474c3e9887b244608046b691bb1366054c24084d126da10fc21e850301710c165db8d6d16010b365fd8b2f110635b2130c3d710ca17b42c7860910f621f444388490fa6474c4108143161a26cc10083b723760854abc83f107e6054c0ac81cd038602b46a787770d761af4247936d0a06018638888a70f160c143c4838f08820984166806090cb2fec7a68b2e905b0dac05f453790ca376a1c5c9d50a6d075e35c81d6864b207c4248d4484730e2c19240cb80e622d465e896d0b1e540454084eb0c0e21fc3e6887d0fa6032ca6a8205172a08e42ce804f155108e6a80858f09d653545ca860710fa474c43d91cf17c60efc3bb86b914260f448fc80c71b8e0a6415f83e303ae08e45b0882d05c1284ea8083af8b1e13ac303887b2446354400c8c02849f0a640eb87b30d961534266953a83af0a641f283d1040a47e415f8dc7018e08e41d782e1020a011a027c3e506e20c1ca4b83cd040e529421b93a9035e06d40c9925300f6075c0a89487067a1c74509824f009e376a0ecc58f03b132661f291d71c2208ba45ac073116a37cc6df95011932163c304887d23a637ea726c1010c663834708c5bf198e332c0d7864f111e04dc01f821c9bf736fc12d8dfa993336fca808dbf04b632626f9c8b500e624cca808aa9182a163c304887d23a637ec2c7860107a2034c002d6791a1e086c2df83e5198e475c11980f9000a06bc01f8d6902821bb42da9072993323f45c84c759c66133245ac8b5197a2c6245ac073197a30546e683c51be621f43e991d31ada33243ba8be302a21c1c1b888b495532d845e080e1182928b63b4835b06b21a9c9a649fd978226560708b608d4b21e45d840e187b63842039c0e100e62b52207c817081e5662107c59d075a083a039c99500e515ae3838d4e80e71a9407080730ad60cec33c46a581c21a944fe85050b4654445b78c19151527f603980e10d4a15ac4df8a2d067627f2516c3d916dd0cee39a83e3040a0f3c1b887ad060e314c4cf833b251203940d9864d2b2e56b4013833f053e0cba4fec0e10d4a01cc4df8b6f17e617c41b38d470b32306a2b5c0e10ad62c9a4aac817239e536a2b5c0e10ad600a435280e7151625545d3456b8ad626563be86a581c215de65e8c0a86670edc2f883d918ea18241678333056915ae03989bf197a01cc070873516de302c59383d918ea3d3415a8bf30326267a28bc24b05f642b2259caa9145a53c454c42298aee15ac3b04115932a21f2070d50301c20454552416f830205bc64c4115822a038411483df8efa2b2a114c0730ef60f7c9138a9f28a62ac405d8d4d0fae211c55886bf1af104560708115045200a45658a31110a2ac2114c11501c201cc56584dd0be2182c50c887d110e2ac48e988212c765aec35c83631a222a7c4cc97091585072e2758a18822b038403983df0f06489c2f88a9f10f212cc55840e1839604540708bc48397072c07086a5022a393405a80291ea608a41ec89fc845302d427585f10a2e03c43db87df10fa08a409381c90c0d3d4e7a794e70fae211c7014f4f8efa2c62726c0291a3f1df45ca46a5822a072c0708ad687ef1dec9fc41158396045468f86a507ed347e08a81cb005221f48e98ec0822b17c46a28115039600a4039887d23a636fc76284eb24d62e5417f83388d4b13ac726421387c64a3a0e5c1cb0d4a03845e2877d0be2084a0e5c6a5039603845e2877d00e6137412d887d0a2f12042f8820323a6210c5ca86bf1a262014a3a870709f6106428b8d1f1821) (q (ReplayFast.packedGroup 6 0x17042df823304620e6c07e8ce10d3e053a511d5b503e5287e1b28d06942f15dc91f4a1381f65422501c30d02d651a24f0c4f513a9277634389cc93ab0f94663822f13aa04f24edd2c326f204da4eac1af0d0d273e88893f12141273625f84c1085a121c01343198fa60c6410847e58fca4ada4e3d2fb06c115ee2bd94fc936b10ec613499b890221924b0c3e52b01013e027926c922f0a6450e421781a6338448b81a3042d25460b9821c916b0edc45a494f8b62535c0bb88dd03ed251e042802682d305a40bc8026847f2e4c05d8b16847b08f411f880e8f0f1e1c6ca47f9a55a380a3f8c3c507862a4a3c8c5a128a101662f0805880131e44004438d89021afc17e80b51c064ee4425838d0ff224f211ac5050b4217742fd82351c46040c5fa82410fe22542432c5f329a1126e24084db09351946353854d142d109e35484cc848b17cc24084db1aad04b62fe8244825304a49fa8ade82532b7c094842715962b544a78a3109be19445528125153e02cc8ee87d70f720bfc432812c8ca328c426f84810772080c1ec85f701e2536ca8687df0fc62a7c402879f07a213ec269843915a2251c21d80a512da47e42fc85a70ca215e24a7c78109ee517ca098aa50bee0f641018481153e0ee448983e3041e2b0c1b2894f0dae133421b830f2bd22b6c0c595df0e1e058c3e887d50fb65ccc408880b119e064c27d832b0ef20d840a782490d7209940f482c0929f2b0c54f8913194e2b44397830f09b657a456d8eb5031610bc4cd4427884e2b52489c6a90d961bea213c42715951ede3878d028f6b0f146c8442795be109c55d89130f0228c417b8aa515a203cc03f8e0f0f6a1edc91187d30032558c4b68a9f0b4e2842489cabb14620bdc26f85f710ca3482213cadf09ee2aec179901f09b62b42094cadf084e2b540948aca8f7b0e5414f8e4482532ac4489812905fa28c2094c913146202d426f8e031082212c8e787bd29b604a44e78aa492272b544898ab08d4b1a942224923ad42497437d49138d7e13dc3c086250b5a2b4475a84db207e5a84831490d879e36840b688f58c9e0882213c42715aa2aec55888151461109e56a8adf15762ac447a84f70f0227cc56586bf084e2a7a47acab10d7e512475585ad15a23ad424087df09b6277245ad5df06ca4c42432c07f15a10b169e282c48f2b45d48d3846b1e091a966a185768d2f5b544d88e4a8d031624aac4679952a2b1c0b18abc8aef1a5c97182e48927454c7a8849322bd157e5588879153d05160a280b501662a4a0a2ca1f0176288a02bc14500ad110617783d71c0d10fe2f789fe887b01ec17a8d4a87ab0efc1b38440875f0ebc583815f16450ebe0ad815d17d90cbe21e843f0f29038600280e10efa302c49983ae81c30ebc102800500e603846168dcd10f621f444391cf23a62084b858d4f16de1c1c1f283d5079e0dc4183838b290e570419f8ba7065e36e44ed8bcc87ab00141d78bf30cf20d9c0a18581070238d4545824f05fa2e9a070c00518160ebc3c193630f060ebc1e58073000a30b45b780e106ea4d445e643af875e1df41d7800500e62c9c6168dcd10fa221c3e991d310425b646b68bf32c7654a45d382a91b910ebe0028576822b0d9c1d983ec809f47441da83d712250016002877d009d043626e8d3e809f0014039804f021a0ebc1ea95011a3e25e42c78115000a013c08683af07aa1a0443b8c1100e625e468f83cf060e0dc4663848109ba157c3838d1327fe232405288592a62086a2afc3cf2b822734656864f19c208842df855e822b045456b468180e60014027810d075e0f544bc858f2a02347c5f1868115ae13ac30388810f72364a340c005009e04341d783d51a3e01cc4bc8581121a30422c0ccc7199603e42c0895104820e4c066864f0cb651a21eacc6700090ebe086804f000a01cc49983af1a3e25e45e283cf10ee0dc460884dd032a163cb89860719a621ec43e83d507b6217c8e98bc10ac2344c39187072752494ca43826525610ebe0398005021a24cc4bc8bc517c65c4c1b4971d032a163c303887f0f9a076c0408c02821b013c0028073197a5404086411589d60454303410d9a3e2c644bc8d4d0b1e3caa027c681000a01cc352950112f2163c08683af17c6075c56b84eb0c0e21fc3e6804e8dfb1c3cb1743af849e1bf41d78ad68dfb0f440699679043630440a8870f2e3a3a02086c073000a1a0435289792a022c6437e8be307162c642c787070e3a304408684fd19fd093e1f283d1040e093a1c5c3cd040e0f941b88307290e570419f94a5292e0cbc21b838a8dfb163c78c46a58ef6581a340c073000a5c4c3bd86010d021a9420a8bc5032a163c26e860719a621ec1ed91cf178257fc12d8ad68d4b305478a89668d035c4c340858f0d4a105458c84dd1a5e083c5f146a58b1e10545e28bc1032a0f6c47a4681882a3052281cddd167d123e46688491b8511061eb82ce859712049b84261938e2c240af8b28819717c41658d44817303dcb4240058196001403980b882a7395c0a14061876a0ecc5c4400580c2032c039800504c2054c22085ed0b1e182443d887d239e474cb858ec5091e3b02220ca8f176217bc2478441103e212443b88f11861123e0808633198e38342df85cb035e24d437e444193c20c9617c959882a700140a985ed0b1e182443e888723a6) (ReplayFast.packedGroup 6 0x27e44b6858f1aa213946f988810f7221b20d0c3fb15960fec30081a113f2259a0d0ca810b1e3544272843c8027179c9a28013044105e609081a114521dec5028acb0ef6281407081791a3e0f1455a4bcf8e0e2f3a55ac77b140a13d455a8ce589c2300a5e7c3710ec52ad62f7877b156a25e4286823b182114362fe82070a1a1dbc242924c956b17bc2c7860710fa22043e9883f199e5c8c8f18c11014a054438e8c0308763adc20c808108f128a60d08121156a03841fd85ef1132304438e8e0508ef13d42f183c50bde182443d887d1102488c3e991d31b6620fc69c8cc90eee305405281510d72300c26095b909c210ec23f841908ee1344351948e834304840d08a2907f62b5a514ca29156b0fec5654a2981e6139448e81a10ef617bc51486070b1e16647528b9e945322043dc8a0510d9068655a80e11452038445081a115a92ad655a8bce94530fec5144bcf8bde28c454083c7156e2b366798608956f316443e4ab5923a139407988a110fa22043dc8ab507f621b255acab115961b341b69708952b1c741c549978b1e258e2c38ada91cf163c2c68ad0825f13b4a784121824204bc5db41218efa265c473812f0242258c54a85ef161a2fcc5fd821709ba2e24a6a858d17d52a560cc8b0c842f07846878acd02ce170c10b49978efa0484473840b025e2c344b1c12f05e617bc1eb96ff09c22faa473c12f12c61df4473812f07ae540c5868ac317f6471c2f6858f07722e24177926491cf04bc473896381c22b0a473c77d025e258c47383b707ae17bc5618bfb1b9a163c43e8881059e1f4c8e9883f042a46ec6a7963b014a05440e687070d7256e45f584191b95258e097805111cf17bc561889917f1222e06b86cd2da2008a118c7d323a608c2097c12f11161c7c0708aba91171c7c090812f11161474580488b825e04844fc84f50efa222c47386ab10fa1f4c8dd8bd302ba2aea445c77d076e222c355887d0fa6474c10a80a50cb2258c32c85e307ca1df4b1d86b90ff627740da823692c70edc3be86ab10fa1f4c10a80a523a6178c07e89631399239e473858f0b2a2f3a445c88b156a2ae2445c58f0b322f1a184c30902e2053444548e7956e161c55c47318856562a38fc3e5060e0dbcac0469f89c2309234ac5991a8d19660d78308892b0ed41779590825f1df40974179879a1b3427a94391c861bec14e86a70db504be0bc8d1702f20484097849501c2075c54f4495a38e2a7c4fc8b2f1b9a265c43e412f87ae04bc03980e115aa2b742f682f3076e239c6e2849524cd04be0bc812f024114362fe871d0b46339428287310ec206dc9238578825f035c1e694390e3e0e8c1ce829d025e1b6c34a8699125d04be06b84f50d9a12fc0118e4326e61a9c3a0874d025e03920bcc77d02f11106270901e82f3048422081790323477ca5a80cd01821a7a0bcc441077205e40c885ef15fa2e9c1008dc30902196443e88110fa6474c8dd8d4f0a3638e45d641919b72207c42481911b862c9a0c8cdb9103e212440c87d305de0f5c71394810bde064471c8c2882f3048422083d70a1a17bc57e817905e632fa0bcc58502f22ec42c68b9e82f32a540bc8da08a1b048422083b907ae0bbc6dc88190fa614342f792671c1f1384590450d92925b640a880a52902371438386b90a1a37d627a95b09b432a540d3808703e911060908da1079e316c0708ab101c2110456a4da182420ee46d08dd995fa0f5c1778a9f0bde0f749324da1877236840708ab11c4e2b526d0c4f51b4217bc1eb82f32d9e49926d0c3d705de36e44a4881902a21f4cb6c80a51b4217bca408dc51156499438386b915b61614a3c4da19b72207c4248dcd05de27e41eb85ef184a166493242319b9e58ea090c1211bb22edc1188d17879a0df410383e5060e345ca4b94a5086d08c63be8a6d13f225b42f68df516f64dd458094f50b1a2f22090c1211d4a08c46d08a769c131cbcaf54da185ee0f5c45184ed17d508c66d08dd902420df411883cd1d4a0fa456b8a410c2e2a3450690f29b4304847048ea4846305d4a5a8da101b2031c2df8657046257640f94e0987ae0bdc27288a2824304843be83e92d860f5c1dc85ef24ce381e2708a88909b37cc42684d6932f265c1c54dfb8e3a56826f9c4e51c3937666ec8df315752ad62c68ab49be704845184dd99bb229b46ec8bb70efa18044fc8967015a37326edd6f124c937666ec8a7707ae1df41dc860113f2259c2f68dcd0b1e21f493291d305de353c383838b14c137663be86011c26207c4248dcd2a06259a6e4c4ed15a136f62cc8e18998713d406b86cd1986008a6cad2bf1b0b01146c24d93ac06428a6c8c3d91bb132b6b1f8c9f18b6059c1c99575195903a609f813709ea03a26abc4f501aa04f26a5c7d905c518a62d286289a8b13d4b3849cf939e4284351937927da550269fcffb0ffe34da67fc19f2c110c6e1df91d30635332e2d8837703f132b601380fb2b65319e413837a920f0f9448347738ee60aba481c4bf24ae10ac4814bcd979a1d3e633874f0f29319e231846f08e23baa5facf9f1f1a07247394bed9e0a5a9422e8ef4979b3ba47814abd809a10ca477cf13236209fc87d4801801a002c47746cf801a2002174c67105d21b3a554c14725190b16b5082c48937210c24d4aa18352067c0f44a95a9fa438c670469f8cae))) (q (ReplayFast.packedGroup 6 0x5c62f1850902e20c244c0854a8e630dc418982cd0e6212ca4d8cdfb14191cc638e83e7060e1eb432c81850c4e475c2e48cd107ce196c14f84872a120b8436b83550cba239412185330dce1cc20c2c5e3085a0614675854b0a0e090a4c0ccfd0a760d0a448d5dd10f91a5eb6a8697136226044484a0d82020c1c32c95af141a009a6fdc5e3085a0614129898519d6152c2838e4e99d710b40c2959f2b710516070814489670c4c16684b319d631d42f78a9b01c2378e26e8ad4953703846f18ab09153038403988a91535378e0708a1915a912ce67580e11a4e0dc46fd8de306260b341f38089020a12ccabb4de386e233ac039896d01c218046938de30b6a258c8ad912b051a3c0a6fdcceb06260b3407082070e0e37ec2ce8ab09bf701cc4b685ed0c1621f48e997248967261418982cd07ce0e8c1ca8299053e12ccae1822e99d70c4c1668ceb1bbb04044f04da188b64672542c3a3072a49c468b959519fa2a12675c37119d6024481d902b051a3aa2675c313059a26f4183837119d61aa43a086e30dd21bbc3a6899f1b4206bc9d58e3f0a66567c32e8dd98b8251da675c9f906e225b40488c4f8c0216d44cb8ede935f0c1c1f38207079e26bc562d2890c99252e3a983428c6f18dc4a58c4e8c6f45046758ed6836f55745629651228106c608083e72b1a06dc0d88637141b1a1c5064da187460e54335498587460e54ae0466b8cd62612044c0892cba54da4dbc1c3136d345eae095c2950b2a1411b4c7587ce081c14c8d97079a31d413144b3860e0f3cad78d16828b039c25981451e65359e02093d29a4f13946b34d178cce56a2623c63f1309091e89c824722912ab65568a9a941b0a7c97c49918cce086a445c3c11e790b368e5888b0efa222c1668005146a311c68b871d06e221dc50683cd290e05441eb8991153d283648d8ab1141a2a7a68bc9971ad5311e166899582422a92445cacb059b001451a8121059a1df44ca858f11150766391854f0c020764a6983630e0e2c962da8764932b2f14166c995059a3732454c8a901c22ab643c8aac95db52b44b64aa3827e04f4042868693df17c493684e11a4d23de2d18f6e91d34eac072486b810e251a3e2c82303f500168e580048a331bdc37c85038d4e090a220cdb30f89060e6e7844116d1001651a8121030614644b6886b11d200143be80ca800b00141be850315da1df46ee88f7167d140e6558502800b001455148e9824228d40c1851910d625b45b689ef115206fc1be88e9164a1df45068ba311ef0f3447b88192e0d28363be83b70be20f5c6dc840f103222ac8e787d31a2e46e2474c8a919562e8c3be884e91530384569486b96ba301c4bc80ca8a33060c28c460387ae387457783b705e60fca28cc0e300e510261e285f11b4a0ad4304885100ad0c5e71783631419060e51a886b030630543be83db01ee1a7c4b8418390d628d428c877d03062c6493683c50fbe1f4c8f181511bf63044abc80e31595060e70c877d0306179c1e78d1f1822222c3018595159610240ba831715ad222e93691cf10f617c46728606862f088c05283168a33389c474886b146a1464623888b077217c493692db0fbe473c17787d323a621ec57e88a91759146671a8e2711d228d443583db0242368428c8dfb02a237644a482ef2d9d37661dc8dd89c6b23a44358d6b1469389e70c818311d221ac51a85190812294c96d45199ad64b6c17785189c33060c44548e9946a21ac70c8e27188e3044474888b9d4a13d444548e98be249b45ca8b190fbe473c1e188e89c4f2b2c70280b89c3328d40c18c110172164c601486b82422f1451a812110d62d7417983d7077217bc93384e116cd21ae090886b1bf605440c18c4716c238942f7860910fa1f4c8dd8aee978f2cf42c98b389117222c752486b824228d45b0886b178e13d470c8e1d96e2205c8e785ef11563ac270cc88b06092f1e0148bc690d714744354e1189ea222a435cb6100525a4c435881f109217bc5b88a51156a2da26d0c3cd1d4a50e406b84f5053604f4a1f81409ae3029424a4bc794a22bbc8e18b40946b2edc395c72b289628d255ac59309da181a51ac72b144e38441e68bc11b4228d418388e117a528d651a8cab16022ad42c3859301c62f1a51ac3b906fa3a942c390f3060e2ad4960887d23a6353c3838d7105fe28d2506c3cd141a27fa708c72b062a36843958bc101c638445e94a23860e0f3c0ba94b511bb23745114e1196f62f546f8c3b90b0e374617c92c09b972f0460c8a6c9b4304845a4483b90765c92204c5ab0811345e02b822c956b0f341ec85f10c1238bc6e8887c80af016c02b91e2945305a40fe47dd8b1e1f72395c72b176d1f763ee95fe8e57472c3958a278efa2f02395cabb02421cac5a48bc106662c02395c8770e5603848e38b490be2038443b860910fa474c1e78bc127c60c1c1b883b92c76353c96086b90e0e0cfc5298c550cf610d23eec7dd1be505e642894e6824332f40bc81211781256e4ad936e825b01340964967ab365d4221ec43b231d0dd645f93792a8105e6090817917c60dd40bc812125522f8a036c06d29ed0fee2728a26823b34e43d780a5023905e638f8178834316346004179824205e40d083fb1596038428e8b18834304840d0877b140a10f2436c4e501e637c46f9443d82422b2c09081a115ae) (q (ReplayFast.packedGroup 6 0x22418a805b06de022221fc43f1501120e5458e41143110fe0e58c0a87073064530436f82ea0f3c102830707c62b1471641ad86de288a0a7cbad0b0e2ec202dc14f00b62d0402d8afd00b60c4c04481bf0706000c21f8b990b1a06b45d4443f862602240df805b07060f060018593173d0e0e04494b3172905861e287d323a654d48f1400387b20f142f882030c120e0c15a887d0fa6474c43491e3042a015c3ba877702c2025432f851b0006201444b848309021b0202dc14f00b62bbc02d85950a72199c21f808906fa21e41e0814f10fa1f4c8e997232dea14343bb80a502a21c1c35c83431bea2dba333c0892966016c0a78b608a73016c29c814f14a1016e2ca808900b60f0ca598dd11631016e2ca85f10c1221f48e987d301120f04b9196f51a9a02940a897250eee1c1c35c8dcf2582199ca59837d068637d460540098be2182443e887b04060ad46d28869101e016c00446678b2a0f042f8860910fa1f4c8e987771b9e4b0429c8837150116562ca814f16e2164c5b44595811216543338b1d0b1a06b45944667811216542c38593035a2c7a315c1ad12d916562ca8089184216340d68c308b2b17c42c988ab0b2a0f641924595906e300a29cc5390b2a306441b8b948b2b53cc29c88370ac3306458c41ad8e6a06b229cc5610a72053ca79856795d6164c5734561829e2f1c29cc14f15de14e42afc5ef29e914e60a78b408a670bf4960450da65a5c9457044139d86425c59d44098e0e5b1213fc5391301076608181051451053e0448307034a104c1b79575111253fc2e4810302d207dc0f9814f19a201044d041718ace302a0b6d0df1daa09fc89f408981120c4c10782cc811302240b680e1062614341664089811205b407088770abe2b52044c16d01c201cc0448313059a20dc204416d82e205b40ec88e715b9076618982cd03b205c42c28c530a0a2794262c4cd060e0dc43d68533048611de3ec93aa83b305c40b681d912c625f20ecc313059a0cec0b8858506260b3462983710f5a094c39a8a3304861d943b383950d521b8c474417186260b3441b816d07be0c4c1668089106e05b40ec88770a2605c455241d986260b34044883703b205b4204caa515b62b2c56e8df1156107660b68313059a20dc044833b0fe22a942f8860910fa1f4c8e98777153e2b2c55883d91b9e49920b8cacb12362a7c1ec840882db0c4c166816d02e2166441b84b2830b1df4608417182da05c43be8313059a1804044883710ee13140a8877b178a0cec2f88203182225e427e862b10c21e74402837104a6215c43f847f164a149c3038569083229920b8c313059a20dc0b684770be2076438e8f4f1a3e0dc43d681850966158456b80a302e2009c07f8e3100ca03a22b0c4ed02f107660b6877d06260b340b684770b2a20dc33381950be21dec7a78d1f182205744b287d10faa217c3e6885903b21582333c313059a20dc4bc4595906e347c3be877b106e3d3c62985f1182225943e9887d0c0e13641b887ad04a61cd412187630d52281a23bc08906260b3441b8bc502db0c4c166816d0b1e16542cc847710ee0cec60e447788ee05b42cc866706662c82333c0891c4911de38b8e0502db05b42f8847707b20dac6a3465986d636ea23bc16d0be21c5c18982cd0c1221ec42f847710ee1314315c3cf040a30441b8833b04a60f8c3158c15053e06543338c7f04ca1c8c497447782da17c438b8313059a19645ca8b1904a653d423b8a808cb32c6444c8c1088230294431418384ce35720b6c089030613140b6887727c62dc4355808916820f3c1028313059a21ec43e885f23a65c9438383e3060e0dc419d862b16e60a7c208802683071c5c0448b6115de2d042f7860929ea21f452887d323a613d40c1963a88230994a4d892f03261042243caef14a2539c5a0423b955a2b4a051c29f01f6121c06280a2828b442c76582932249022618982cd028a022441b89bd061102261b8814501120c4c166823b106e0f7c07081010e3a0f9c4d844b38efa300a11dc1450966038411d450d906e0f7a259c1450ef6022418982cd106e2b5c1ef8d1f0a1a17bc272896d0b1e05e443b8f4e82f305e43034089828a0c4c166883706120c4c16681450ef602244df851d09ea0404300837109660f9c54282e70dae2c942b484370d521bea315c3070426000419f44b38e361c542668518811305143bd80890cb108ee25983de81130c4c1668089020a18ac0a2808901da1c5c1ef8d1f15ae17bc2728f4f078a470411d82fd18211c5e1898837059919665028308896705143bd8313059a0f9c3c94089828a1dec18982cd07ce1e4c044830981c20f7a044c37106260b344d781450ef60c4c16683e70f2608bc8eb8ad70bfa25b418395af035e094c0448d172cbe3d941ca959f13ea1b9462742538f5a1c6c38a864d0fb2090c26693aa828b0c4c1668145040e16720a2c37109661cc40708313059a1c74300825302024a8c2f78d271c2e13e40a2425386260b3438b8e0d060e0c4c16695af096619643d687310e2e21dc45485ed01c21c741f3820704a6009c14f8a1305c21b5c1aa88df0dc61b9c92a858525b21824356813b10fa084c05287d30762085454c8c6f1525094e129898505c20b9c1aa83088e2f12cc39880e106260b3438e830710ee56bc07380892cbe28c2184c7170999) (ReplayFast.packedGroup 6 0x203c2b685f10c1221f43e987ba8adb16145a5856d0fa621f42d58ca116b9203e167831d162216140308ae50be2182443e87f1a3a65c6a3ddc79b171e1e76aef8b7c8f373534b7a8c0502c62f6a167c31d0f361e741ec85f10b0a0ecc1b282ce8f3b16142f8860910fa474c1ec81bf0f3a32fc00183b70c67182443e91d30fa618ca3cec009160e49ac579479b863a01843cd858500c218343ce88fb16d6182444387db1a9a2cf23cec5852bbe1f4c43e8ca10b562dca3cdc009166a2d3c43c8ae28a8b379cb914411a4da28d218ec58500c2002418e94e50c1221f43e98dec863b0c7426c858508221dcc2f885450b0a0c7426c84110ee617c4304878990fa474ca488b2c8ee701843068719ac262dc2306c06115dd10462c280610afe17c420886668a8b182443e87d30a891046304887d0fa61c5a18ec585001213d4306887d0fa6104418e87192bbe0c840528b8f0e63092c69f471980122bd427a8d452e5915166f38320863b0ecc2c2860d110e208451b85850c1a221c410887d00c2151418e44118b0a0024306887d0fa613d438c8b0316fa1044b9147198b0a183443e87d30cce1c5e6f396d88ccf0024586457f80122d522b6cae52bbe2d6a2a2c7d32bbe2dc218ec42915c1072e1bb966d07c633fc01340afa95648b2030c061015e15fc18a896c819316c40bb85e5259e151438c96aa815f018405781770b620322057c0af03960c74272857f09ba296a18ec56d29e6072c05784dd0afe0c722b6c1cb09ca15fc05781cb09ba28f20e5c56d039602bc2f6857f001229845d38b890b4b2624305456d95fa072e2f681cb29e202bc2bf860b10fa1f4c6a68a8a839702bc2f6856d03962c9a2b6c57f148102be2d284e52896199c2f685a50c16220441f887d23a61f4c43d82010ada01842f1848b001216c46b28d3923c6029405380af0f5e1dd43da86b90cbe13eca55881108321abc3608897171205543858987173e1e24197858d24b611e2333cafd0adb512c33344098bda16342b684090c09199e2d284e50b4a002433385ed29e22c642f686b78c161aae44388210851199e2f694f1161916962bf85a500c118ce6e787768b4b178c52085a50c5f041c54445a58b6221f43da85c9111105ae668816b03ed0f1e1eb83c68aff01842bdc5b10569143624093fe862b169418a42b580420ad220bc9bf17f50ad61bb82b487d3198c3b543c785de32fa18ac5050af5068e65f8e0f0c0901860d18315078e04840308bad17a60efc17885ef09ca18d448f8c10834701840d18a8c878f0c54186c889034a0ddc18685bf02e6595410e431d89c22a0a064c3772c7901860d1806101920c7467c89d918162a045ca94c117810c7603081a312da161c2f68e41065a069e0048b8918e22fca064c1a3090e01840d184fd0b0e17b4720832d1c82002453b8b89071a2fca030c1a3062a179c0308cf929fa069ca7c89d90b5604241c8822101b6595c037857f18450186004896d0bde161c03080c90bde25b42c3812109fa179c196949d09ca05449a28a808193032454083c717c501864b684fd0b0e17bcb1f85e700120fa40308889061a172c090841707ae1434b618a610f760a5ca48870f065a527418e88cb0ee613643fa86b91ae21302286c00900c2376a20bc3c714d90c3644481a51345068e18a819d1112331c1f283770b7e56041c9830d11e906763198e0d020216fc2e581a3033a193c49a8951004d0e3e17b841686e70ddc9f94315871e0c541b994f317590dce18a837315190e3e596831586e60c541c780090a1a1f4c43e90f32c262f8c67c8bfa871f0c541b980090a1a18bc3e9881910fa22841c7462f801229dca798b888a1b577c53b94e717110c56317850d02420dcc2f78b1919f20c543cd462f8a1a165409083b307d20dcc2f78a4115e2105a2cac3d7160114364ec85ef06e60c54304887d23a60024a488b0c86e700841f2850d06e6256a15ac3e50569143644485eb0b2a0084286800917a62eb460882ef07ae5bfc4a484e1145d1656596850d80421434b0981208a1b143429cd503165d14360108121093730fc879449580420482243d50312d90f1e272832c862b161c4b642b5834a07ecac08087061a34720d6c30d19c1065e2c388fe829f10649b040f58fb21ada05cc6e71425016e24d887c80af028c55180ff0d0e525401340098a1a015c00483130112016c00281210e5603d418a8587017103d62f68609110e20846dc8b60817316345b240b790fa1f4c243405780120c4c02d81211681002602b850d062602240048175079e016c002872b0172163407a81ad016d03d6a8f8e170492029424a8c02816f161c0448a8d1bd21f7c8e9883a80af0024189808900b6001405c858d0b0e324c5cc4009829e0c4c02d872b000a02240df850d00121634590831300b600142c3858d0e5602240df83c5078e300a004c5ed0c12221c4108db9163217b4304887d23a61f4c43d83db056a065c6d280f5052e0f1469c8057016e4cb43848008878f36e48f8823c829f0c4c02d8089000a053c2c68587062a2e620a7c14f0626016c3958d6b1729053e18383130112016c002854f078e238429c814f194114e61e3887d18b22bf2286d44b011102e6189805b01721caa02bc3c500ad12566dc862f092908f61ec85f1081e36bc02bd1cf040608b411e805680b7)))) (q (q (ReplayFast.packedGroup 6 0x69c18f80b6834f0184b898107034e0ca447e8c2c865323f46f88c28834f0184b8981070012069c30583291b862db2194c32921e6139c5b24329969e126c5b5431f86ee253a0d3c87d23a649ac6a78c7d169d041e0d38b95016e069c0048061020e2a044508881107e21f48e98a8116c22f8ca48972518221c1c0bb85b1285a1524601896d08320ddc2c684ed01e210ecb5a8479032655120d3c1a711420c7a0d3c87b239e0c7c0d3806129b62d0218fc1a7020e29820d3c1a719b6069c08383d90be20ed454484e105f2499a0d3c107034e13940048061016e041c0d38b55065217bc18f83b1991625b218fc2fd076a0184004860b16e221f444381770b62474c4108b690eea0e042c68707063e364a194c4e500122d54116c5ef1945069e03080090bde291c63b86b682e3138420f4107816e01840048ca5193e059c0b885ef020e2cdc5be8b8f2922230c46691cf109249b43058b7709b2015a083c0b7194a05c403085ef18b60e541d88c9f02ce0544b1f80d5001213d40838d4501da366c5f181a718221c3ca4888c31192473c405822d070a092c19441a79e8e2d0a0d0cc5b072a327c0b3963f01aa366c0d04171816e316c1ca8c9f02ce58fc06a8ca50bce01840b883d9034203b46cd897109b20504042947f021d068697c8027010a04da0b8c061016e329462d8395193e059cb1f80d5001213d40838d9b2d02395c5aa8c6316e1041e97c8947027102de05b8171034202dc1fd8106834302dc0d382cf0012068405b85ef081e359427a80ff0bc63394305855110fa47cc4ee440f801202dc08383259822584c5f141a7816e01842f7810700122d2c59b81a7077a13d45ab84e10c1621f43e991d32e461ddc4ce80a50d7234da182c3db178108c651a95df1779041e58c80b7834203b419280b70be20f6411691cf081e0c9405b85f1034203b41ec822d239e205c93f83630fbe1f4c8dd815110f63064118800914aa577c52e8629020e296205bc30500c208c452180b709da2ce205bc061046217bc05b860a820f041c4b6430580c208c4192830500c253cc63b43059bee1f4ca738a5084630c940d083050be203b41ec822d0fbe473c40b968d0462266400484e116fd08c61ec83b70be203b411691cf102e0fcc11887de860b0c94182854700c2131a2a2c4e109ba2d8a182c061064a15142bf83050e31151619281a10a8a151e0308b408a8b03fc07d854500c217bc214881f109218242c288190fa65b6405291bb02a213d400487190bc64cdc12e842d004e142417c824b06ca341c2a38751215915460cf8a028a8b01842bf43838b1a31c2192c1a10c1a03b457e85f107b208b48e78817064908f627585a4834301840d0823d07060fee54094f317290e0e51c856115c908f603081a1047a0e0c5a0423d8a8a15440d080090aaa06fc11e8c190be236d4703860a847b144c2f883b707f6182c428823c8aab30640048d8a8aa31514a798061034229422a2cafd0c1a336c0d08a40834f2cdca798a48834306840d3817182e2220c60542cf9782124460141a78342069c5ca84f500c25394672860b10fa1f4c2a241a7963206860d085510aaa069c2b682cf0c6736d46e142cf8be20b3c5cb456d8be223cc2b68c1a834f00245c485f10012069c4798be50b1a322c5f74555834215442f886330aaa1aac57e45558be21554304463380122bcc47e8b068aa301843068b41098f17bc26384e110f22d8a263c60b10fa1f4c6a68b6e863b03dc7c541a1863a06842a884c68adb17c416745518aa212444278b9e8aa317c451a82cf1791131e0d0831d087b2c042488b208343018418e81a10c1a0c162f1843d060a2dcc6d98818887b17bc5a08b4916d216341e3431d863a10f42f884f50e2e1f4c43e860b07b21f448e7822d2372080c2638c8b0d3d131e30586090aa2131c408456789c2513a21ec1a1063a13d42d8843d0aab15546458b2e8aab1634590443d887a17c40048609110e20846458afb08522c2221ec54f0d4a17c40048609110e20841e08af708522c121e0c4e108790c7627a80610bde183438b87d310fa182c18e84e119162d9a18ec10716d107e61bb81a903f10b3e6da838883430c7416783c1034112461ed80f709c225c20d0c1a1191630321e0c2cf063a164c1e080091b450f061678593063a2c3a167c31d092217c416780090c1221f43e991d307822f745898b8f077a1e6c6a2824b0eee373c85143c1863a155400484910be2182443e87d307821fc45884555863a12442f8860910fa1f4c00485672bbe2df4b9180a5001213d46a2831d16fa12442f8860910fa1f4c167855509c2374a2b3c5f10c1221f48e9800929222c0a248c06100122b945a5961316b50f063cd879c863b0c742b384910782584c5d643c180122e0c0df83c08923159c2b696130c660f642488c288c6700241bb8d45143d15b62b3800917f215b42c9800917d515b61db83d90be218cc65f45678ace17c4305856d09c22c722b6c5f10ace18242c98b208acf1e24333431d863a159c030856d167a21e45b5456dac2601840048b3510f22d3a2b3c31d00c22ba4004898d1b850c76167831d0ada018438c80610acd15b6030800916a2164c5a6431d89ea1dcc0308009166a2b8c1da85ef0c1221f43e991d32e46029409d877726f2373cb4742cf80c200242c2831d059e) (q (ReplayFast.packedGroup 6 0xd94856875d0e8a42ac3d34197800602240158aa51576330c4278ab08273032c2f68003154a2a7c473822c819700ac27a80cb027105560808d56827300ac6ee85ed000604e40aa8acb15762a7c47383c682ab000c55841398006022401584f501ae1b34662813d0ff6317c67081af0465032e0158c5b072a0e4464f815101aa000c0cb80cb25f208bc09c803f0cb5032e4138ada805700ac499802b01c2000c56a8a9f10f21054558409581ee5a1a015c00301c20254565800301c201cc56e8ad500562ac41c18ad08057000c070802b01122b0c56a825b0c662a7a04ac0030056038456a80cb157500ae65e8155012a123c04a85810055025604a815581c2000c55240fd862e370a04ac00301c203f404a80891585025604a800300e6038411d85ed1bc62a6a04ac00304c61b441df80e1153e378c03980e10bde182c43d887d15aa2b7448d92230fa6474c2408337042a478c3bb932d09a2025401881550d761af4385832e81fb000c07089950006038407e8dc315a903f655d8acb03e62a7a015c00301c201cc56e800301c22654015800301c22b5400180e10bde06b426e80fc835b000c4cb40fd865a5354555402b80060b3403981e101a6343c1e885bf0006063430083e504664aac0d7804b007e35a40a086cb0d8a1bb43758437132e16d49f491b3048e0a14865401b81fa4324032813e8007512c03084050c0a101403081ad0006006c2f8802b1c56182c43e9209079a0c920d6c061080a18140d64405883e1044202441f80c2101427a8544880b000c00d85f1005638ac305887b10fa473c3e981ad24da08c20d6c01b0be200ac0018e2b0c1621f48e987d300c216c41e2932d0eee332469c87070d7205440528da8800710140d6801b00c2083c0158003041a13844854003805617c43058887104249fc1b1887d0fa646ec0a8887b239e46e40c983fb037e07dc2c283d9062e000a202c01b035a1014208ce1100c11016202802b0be2182c43d91cf1b6a10420d6c01b083e13640d680610a8b178c06b86cd1986495c2e88926883f16c42f8802b0c1621ec43e8887239e1f4c41091b92376314493f41ad803606b4202c4e109ba306a0d6c5f1005606b430543ef879a23820d6c3ef10f9006e03081ad004218142028b5909ba12042f7802b04022d5c2a28b5b083e183400d8c951695151603081ad0c0a00842028b59005638e45a58dc310fa1f4c8e9961d2e524cb492581510e0e09f2202c1ad0056018401085ef0a8a182c43e840524120f3438c8b54880b00ac1f7c7d3237605448e980610b625874996924b1bdd07ce1eb8316835b01840d683cd03e650e41d188e11c2107ce1898495065200ac71c8b61041a180a0d6c061198606b42f78e2b16c20ad42c285b118220cb424a41ad805617bc0d683ef16a906b60158377056a53fc0d285850c1221f43e991bb02a207cc04381ad12c10fbe2a28e570c160c5e1de887d2c1a221a18ac65715f108b66da89fe83472d540d185ed0009068e5b08b551cae0c5a0b8c825147500ae030802b122e068c0b88483059d05c6030802b12fe034c0a084d9246e32ac10b817116ca08b45a641718346018401592371956085c2418b4b02e22d6a0d1c0610056085c65580d3246e25fc0a084d9026e03b4b468b6916aa17bc20f8b7082fb38e433b402b8b7600ac21e8aee8057512c58c8495077e16ec2ca84950bde2c04590817105e60d9459683ef062a207c59788490b1a068a011c6cd0046131c70880d709ea4e4c92b802b02fa16c4b7b401b89ce164c202841b003621f4ac9851b13a51836273840508363182302c6cd0046131c06b93948b77018401085ef28962c645908aef09c2182c44388212d7616e61b2820f16190f062c683c082e317bc0b845b78bc627322d2c5e313b90b169e482c48aff0f8ca66456d87b20fb22b0c5f71b1d1556b788d72804b1df401245478b0a1d3a263ccc31a89123e0108e4c89071e0c78a430587b20c12009c3cb002510fe010871e881f17c4afe43fb854601821a5c1bf01110b3618982cc800b0c4c002432986261caa070c1bf01c10b2e1f1834a80234c2400842ad89d653bcab141a789d653ba0acc3bd02c602da030d44b00c1041e3e281fc816f17c44488608803303c400c4061834e041c05b8061001205645c68b3716fa080c2f882ad14ae13ac305887b10fa474c1df94910eea2e3c38385b1259e13eca4642ad834e05640838b8d00122df405b82ad07f62e3c2479490855b069c0ac800916fa02dc5c8849b063e2e3a0acc159034e041c0308b59055a17c421f42ad8012069c0838bdb016e322c603849b063e30120d3c1a7055a0b2c08383290be2103c772860a881f0ee415681a70596103c4438821146d103e0048c1914a90ca660c8a5a8597322c05b81a7055a0ca416585f1081e2e6c273841f063e2ea2207c0b7034e0ab419482cb063e126c5d642cb80122e145bf80090be2080c2c6831f05962e0a194c009034e041c05b8b811746126c18f8ba0855b069c2a3423984720ab20d3c159034d006e273841b0b260ca443e86050b7216dc00d43299086215c2dd41a7834e041c05b83fb020e01845b7840f185217c460d94910b260ca4466440f80122fca1fdc1771af64bf40248d60865321244ff41a7834e01840838cdb110a2dba0d3c0612e26069c0838482834f) (ReplayFast.packedGroup 6 0x1014131c3f704c510161ef83f7015e067404485f102f20dbc7a743df87ee043456b426986ce208440694a90229036e27e83f50442054406d852900da21541ae885f190d016e02d8ab4823335e46af8df2819317b456e40af815e0fdc0c280c907be043456b84e50bde1f1a064c42107ee02bc0c284b3019204343008119178a0f9c56794f902a613e42b3896c823304341fb8ad7015e06142c98df311021ee443e91d300fe108406484ed01e2049c09580a505f6271468f86b907a247e2064c10d15ae13b47a785ef0a2902be20280c907be02bc07084b3021a2b5c03e84210c62347c2f283130122092c12e8e8e819310140578421021a046475283d1083e031c6718631053205dc2d885e5062612cc0648b470b1a141c28485490ca236249cf95d104e609a42a64119880a347c2d8810d15ae0c4c08c896e880b10846f580af8efa043426a8ea50b762b5c7a780af080a0f7a057c10d15ae3a942d88545021a2b5c2108ea500521b3425984e50d4a163421d8495224621f444087d3107e0c84b9480a5023e054423c8419015d16eea29842089ab04341fb8ad71e9e347ca7387d310fa13541ef8df30b3212ca26ac10d07620fdc7a7810d15ae347c26a94e68b2b02d44f5457b9c06306a210c3f70842289a2a2cc0b123213563e9887d0a8910861fb84211ab60fdc08684d51d4a1084259858d00fe21b226ac3f7144e0fdc68f83f709aa0f7c21082f107ee108425984e780fa166443644d58efa10841fb84d5181613ac50087a12cb62d8226ac3f708420bc4273810d0af62d84250818509ca1c3c26a80a52dde134226ac5e704424cec1c8815129f213544b6457b88420fdc08683f9239e21ec071896d0a8b125425944e788420fdc68f891d1e9d13763be8c0a89a324dca768df284474b0c9fb8222892b16346f94421821a2b5c49984dd092a108408685ef1482134469744218b32108226ec10d189a2b5a268c4e1084112560868a3088430434544441f8bca599a208c7d50f9a1a0a202c4e50b1e17b46974247877a0c4c12493812ba6091a1e3c58f05ea01ec43643c18b1a21321c1c3b306ca0cde17f83ec865b1114a17864719d10ca61d983651a19097696193f7043904361fb810c835b0eec125836906550436086819d04ba0222086c25d021a06b44bc425d821a322c4bc4247abb65ca20d6c073062606b211dc3932e3d043665e810c845f19e41168d8c82a749049f4806f045d0436086808902a606763be8be282a717b40a98f4f021a0f7c2c7819d1a5d04363be823b021a08c668a951f0c2e33f2086c1850b0e12cc11d810d09ea08c45e2854f13de0ca435285668477097408641ad9986091a086c1531e9e08c45e285ed1816043471c81850b0e08ec6a68d1f0966139c303820f035908ee3e9887d0bda161c11d410d84c6054c7a78231178a2f8c18481850b6217b4086854f09661a94adb410d821a2f02184c58703e5098e2c684b28477181c27384b2846308c411d825d99862f8c123cd1f033a13d4263972c846308c411dc313092908c65f1857b030a161c0a98f4f030a058c27e8c0b040217b42408170845b056c0af8b1283e713f43db41ad90f621f48e787d324da08c457f41718e1e4e8a0a9c15302e206b4a5683df0b1e12cc0f98581178a0c140ca84e119a507ce0a98171059a06b4a5684f50a9e18042da84b30a9e1dec0f983c0835b03840b8877b1baa0f7a0b8c77d289605c427a9375238e131c5f18d1f04963fec0cec4e1096505c6a2584b302e20c4c43b8191030a2f1410181ac82e30c7ca2584b30b1a302c2a7818509fa106c0ce897f01a60f4409b821b01da05442938c6902e10676a2584b3030a2f8c1168bc50406067468f422d8b1a302c24f8217030a347c27e821588361c3c4b441f3888a50bc323863b0e410686240886510823afa0cbc0c929ad054e0a981970ef610842a783df122e347c35284b308760be480e41538342065c0a9877b08422f141ef820309662f8c43b9375030a06b6605848109c217b427e841b17c652d405289d28343065c3bd842107be06843bd8421032e0f7c48b8d1f02a62f14101819d063e06120cecc0b090217b427e86bf100e27120cbc77d032e1dec210834b17c5065e3be80e10ef6108418984f51986347c263824b19ca3fea0a9c77b084206740aa8308827304044ea40cb819604e40cb834b0056054ca5681ad17c5054e0658139032e163c2f6860910fa474c3e9887b239e0d2c01584f50a9e2c345aa8899078a34e499687af1aee330c5fc80a50e0e1ae40768b89135204ec1558152835b163c2f6860910f6473c1a5970b16a9065e01581390242032c2c785ed0c1221f43e9810109ea385409c802b02420554302866682a709747b04139877e032c31c83130b1e00ac27a85ed0c1221f444391d310421ddc35c819701aa52b409c81530c6207cc5ca8ce5035907ce3188367106a0e0417c8b4082a7163c2f68609110e20840a989fc835b24ac69b4139805605542c0813902860f5c5e94197877e032c2c785ed0c1221f48e987770d7200ac27a81970f0641cc6fc8092832f032c2c785ed0c12221c410818f0056065c3028b1908522bf20cbcb190b2a050a09cc02b295a160460840cb997a000c0448ac300062b2c0658003011217b401583b30272065c3188aa51562131c17c824b143e))) (q (ReplayFast.packedGroup 6 0x4bc55d40fd80260014090805b09362f4a057c013000a04845e983091601025600980050242016c6918bd2803706949994013800a048402d80af0036044400983c71d4a02544bb8d6c812b016c4508afd110203cc17887b913962c82009c01b000a02bc070805b012a004c8e3921915da02942c784e501e6134439b82f100fa2e7a04ac01b0222001409083bf015e03f47528555012a139c60140fd8036001409083bf015e016c2f6858f1b9a0f5443d887d110227446a8922323a61ee441f84e50eea1ddc601870b0e1a01f4273843b09ae59f4093930b0da603f200dc00502420efc02d80af01c204b40d5819d03b2032c27a801b0a7235b43e987db10fa233c3bb86b90b4a007400787990bde0ab634f860a83b3016c2f78a411ada1f4c43e8acc833b016c0028121037e0c4c0c5819d03b106ae09680050242016c05781ab07ae3d342f783dd07a906ae02d85ef163235b43e98ce52e0904b649980af000a0484096858100b62a042f78cf307a904b602d8005024202bc69180e1037e2a3460883d70c5a316c64f8d7f0d72032c1c88c55025a30c20cec15f02b62cb2057c05b033a02bc0d58a9f064228c41568ea529e62ac2156c1ab015e067454f83211462016c2f682ad1562239ca7a42ad83560ab41bdc41515950c86002812100b6584c56d85e301960b3e56e85ef1b6621f41c48ad0855b06ac002812100b6067454f961315b60f5c18b82ad15ba239c65042ad80a200120d5d44b000a04840ce81ab07ae0ab41df8094855b016c00180611d4a290418b862e83570014090805b00060184752849b0bda0fec057848b077e067458c8a8113a2304410085b10bc63544450887d23a61ed43ba877709f61c2c38688050d5e300c36083c101fb225c36a878a815f001409083bf033a016c0158073035625b42f680af034e02540028121033a016c015807312da17b40d580af034e0f5c54580fd148102be0028783015d069e02d802b034e2a0211ec05b005601cc4b685ed1852362c1568b2c8357016c0158073153e2b5451880c90479069e02d802b16325b1c60581a706410676002812100b60efc0d5812f033a0b3c1bf80cb104e0dec56e437f812a28c2167c05b1596471ca569219156228c405282f1114253b449b419d800a06ac097812100b600ac0398ad514620324275819d059b192456541ab800a048402d81ab021a2b6ca4888cf197a20845658db9238e2ac20d5c0050242016c015807312da17b424d8adb18522a34275819d0c6a30420cec05b07ae06aa04ac5ef07ae016c1c74005812a2d2404a805b000a000c1668aa516aa17bc0ce8aef1ada1f4c43e8e250c11067604a85ef00b6001400182cd16aa2a940758b611c4a0f520bcc05b0195025604a8a3500b600140018abb077e05e4580815b166602da0bcc09500b628d40028003157617c4075830517820d9c5998d46812b016c0028003059a02540ce817906fd025602d8005033a10f402d8003059a0b3c04a837f89222faa04ac3db0be2016c1df8094859f03ac02d82ce833b016c001849115a105e67108d6c812b0d9c04a4005800a2d240028179033a0b34577826380b629445528b551ada1f4c43e81a39b7a2da20cec05b00c23a940bc800514a22bbc1e2819d16e216c40d18b6106fe1e0c2048b688347395c17b88a309da2da20cec05b00c23a9400290f30b0e126c43e81a316aa0dfca92417982f200140ce8aa5092a2d0417884e716d106760bc800500b60184752826316e206746848b6f16c213ac72b82f71145098e02d80611d4a05e400290f3110e2084709944b16c105e60028a50825f016c0bc40058be20fe400283df04c60fdc752805b16022dec0978bc887ef28d402d8b01031e2aea131c26307bf0fe400282cd00b628c45208a77077e056c67980b6800b0fe4002805b00c23a941fb83fd00b62c041ef83c50b621e0c1bf8bc9081313b420443fd84c60fde1fb8a6c87f300141fc842109aa29b4259896d00b628d455d8b7b1a4a1ea42728bc12d6a168c0c983fc89ab00141fc84211d4a29b4259c7dd157512568e380e08843016c6848dca87f317c41fb83f9239e21ec202c05b1a750fde02d849115110f7e02d8c19178107663c18faa800b0f7c0ec805b1b162a345208009079a001455b90f283b307641efc05b04c628d45e9849b1a463a940308aba84c7016c4ae41d983b2016c546810d059a28c46918a7683b301cc4b6805b03b22a34030849b21e60f4453b887d02ea474c6738e2d0ad62a020ecc05b01c22b5455d87a31461067602d864300c106161b383b300b617c41ec95270f4e18b46a3881f03261ae42c2884929d22a5c3054179a46e018208cc8db0701043602d91c700c101ce02d807300520182075c05b295a00aa057c05b2c0e018202dc3f701d61374057819d021a0f7c5e2812107ce081c56b877b00b60f3475282991b2e269c1318e331e9e1334059811913e1016e1fb85ef015e0674086808901d638e40c28ad709ba347c05a805b096503ae1fb80af033a0434044837d07be2f1409083e715ae26f45678d1f1e9e17bca7380b109ca1f5c0bc87b90b0a098c4b680eb01da57d40ec41198d7204621efc40509ca0f7a202c3f7015e04340ce8089092a18ac24a83f7015e06742028420892b0fdc057819d07be28d4002826310e510861078d1e880b) (q (ReplayFast.packedGroup 6 0x18401480fd002629dc5f18c1916aa0f9c27288a110f621f444087d323a620fcb6c91bb23ba029401880a702a22fcc36691f9265a0e4c383802517f2143cadc8beb0d4a1064216858d087611e43138113023e3e0a012c05b23a61ebc996865f10be004c4d9820101fa17b40ab851b0e12058443286af065e282c2ae819306e5001e00980071619004e012805b0056014c009858500e6178c0658003000e001404485991ada056c61287d327fa141443e87072b1e150c68085ef009a182c0d881871c4a05241998ce52e860f8c769408980b600ac2f180cb00060b3a039c0731a7a004a039c05b004a014cb09800315b5014e009800707ba009402d8003000e2a7a012c0250026016c029807311ce3a94a7996ce80e7004c0128cf31461014e00383dd153d009602d8061000a194c0398053004a004c07e858d000a016c03082990b0a02242f18c0318322da41f388a110fa1f4c8e987b5023a1424283842d0856189c4874089802603f42c6805b000e242a039c01301fa1634544405381fa0094009858700a6016c0308585000a194c02d85ed077a001c0d38e410c1621f418b91d32bc658741c287750e0e091a029c0070479009600980fd0b1a009201cc377007100960038b208027016c01280530026022402d802b0bc6000c0bc844115b9004e02983bd00b600940158003000a004c039815b18ca02dc26c8139018d022663c8d6c80e7016c0018adb15ba05644df8aa480a7016c012802b0006001c54f80890bc60efc0bc8b2f0bde182443e887f23a61f343ba870706d2563c6208b20804b32f40124039834a05ec0b5402580b600e40298073012a3a944b680252a063064131409580b6063c65080df159501ce02d8a31150203240c7848680a701cc01c805b01fa328443e83770b62016caf190328073001c1df8a411632038454f80bf15fa014c17e9503012a00e205fc0071632290402d8ea5017e3732070c0071632290402d806101fa17b44ff80bf910e2084003800500b616e405f40c980b628c41998a5080e7001c02d8d8b011201cc07e80c919420c9406fc2ff134901ce04480130bde01ca064c089000a016c03080fd0792257c6504089800e016c5968d23093603f454f40739d4a03f4003805b0c1221f43e98d6d2e52577c16494f51555014e02d8a4115fa14cc577401380b6063c0094025800e016c58c8a810abe2e52009c30915b5001e003834b002600942cc8bea804b001c0708073000a014c0aa80070696004c0448b8916aa0be40124073800e004c1a5805b14ee01cc5f180ad815a2282039c6490026001c1a58b5500e60014003801306960224070863100b6336c5c44089800e004c1a5893317c501ce0038013069629da009c005000e03840398155011218c4009809500a225b204ac36700b6373444388212dda0e02039c073000a001c070809509ea0354318834b16822da42708730812b001400380e10c6201cc009836700b62d0452882fd0702207c42481a28113001400380e10c62004c064815506ce016c0448d23012a2eb2044c05b011103260398007018f016c6918b70812b0bf408c40899a462a32039c00701c201cc06a805b00260d9c2f883d9106a179c04480950b325d0c0c2409580b6351a044c00700b6004c1b383b32a4e207c42488350be20ab2039c05b000e004c1b383b32a4e207c42483d90be2101434a8a8880a712540034013800a36fc00280070696016c6918c1100262a040708631172a06fc601807d2c92024412582fb1d59004e0708631172a035427a8ce50e61001e00380890026001402d8ac300e6014c3188ab10d562282029c00700a60b345524073800e014c55282cd000e2b5402d8013022201cc06484eb0c16221c4108053154a02245618005049e10a45584053800e004c02980951596471c55882fd1b920ce204ac013000e014c2f380891586016c1e5809515621e0c1118516812b014c318800480a717c4003801300b62b542758a9b1b560dea003c007000a016c0308053012a471c5b74095800e03f42f6800500b60184029829907a2004c10284eb0c1621f48e9809516c20de4a9186b90e0e47e40638dc7057e037c8f38b5481bf001402d806100a60f4407e820509362dc405781770cf609f2003c10d000e004a057c29907c61ecc26680ae800f016c60c8006815f0a641f187b3241a099c6fe854d057d025602d865300c1001e10180fd00b6139407888a12d6a21ec003848119ce302a003d2230bda20442ac80068027016c009800301d60014565809515ba26fc55280af15622b4427082f9067102be02d80050c6200aa04ac05b0196004e518800500b6018400982050b3a29da009c0fd000a016c030829907a2126c54685e502ee107c2d880c707c615446c4957703f1001665e8095015e06fc00980050242016c1fb8bd5160235b42f787d310fa06e447886090e6a22bc5e9409581be02bc0708013000a048402d8bc117aa0d9c04a8c671d4a29b445085552dcd037e02d80cb015e0384009800502422f0453683b306ce1394642887d110e2024410814307020e142aa80df2c824892057c013015e03f455c9503000903f602d806100063a92057c0af01fa016c00280cb0026048455d8b0114da228443e87d32e5205440d28bc90b1a10ecaf185b106ee332c5159156815f02bc07ec01301fa) (ReplayFast.packedGroup 6 0x41f408f82a90272117c97190568273050ca2484f51b4e04e20a1ca5902860b04278924a8247409c751906f20ca11c4091823d255e050a11ecea3204e050413d830880af1a4c033826b047a411c336804326964ddc0478057086908f683790650832118c81392af1ab22704800906f050240dc22187550a920bac11e402f9d4600bc83290270246050c162814120fa0aec184c2832001060e1f1873903050b3e2fa81951371000e0018b2a8253000c094423f800608fa166c003131d0b1600184ee857f000cb3a42b1800655ca156c0030b3d09f60018aae84c7000c5bc424f8006166a123c0030efd08f60018c1e844f000c56c42238006303a10ac00317a107e60018bae83d3000c61541d98006304a0d8c003186906ae0018b528353000c5af41a780062b220d1c003181106860018b86833b000c5f8419780062b020c7c00317ed061e0018be0830b000c56f417b80062a720bcc003174905de0018b9282e3000c5d5416b80062c5a0b2c003166105860018b0a82b3000c5e5415780062efa0aac003185d05260018c268287000c543413980062e72097c425106504b62c58d828243040c48440af8d721b2c05e80ae823b38ec41c40578aa2015a08dc4cd0fb20b9a08cc5fb11a2361c3d841178eda1dbc072411387720bcc1b5856c821b0edc988957a82130e449bf40e18222007a06dc64b054e0aa479f405b8056008e001802329162ff45988c35186613f4387805b1a05008e001948b01b62ff46178023098e03845d940dba91616c415a803906ee000c0368c350006309c1b2843b01b640bc3528bd681fb000c5eb40eb99fe015a070c2f92c85037e037926881b717d493684810876136c07b923c819707a40a04029802625b4a7e802929f103260018bfd292230ca063c5f71bc902de25893c8816b2f342a380b50f2a119c8c040b588e65b82056c0031726092c5f0407380e6000c729408d80062e4c17d8a7e80e7000c53f8a5f05de29aa00fc013076100666eb80e4802700641b780128033004c05694bb015a16cc69480ad0b66007c2f08019011a0d7c3c08ea70c4a17242f584d9032e02dc5aa83d917e62e2405a8072816f29cc52a8a4714e2032453a4019815a007c2f0801314de2f6c05b8b7d06be2d2c00c8bd8816f2f6c2d9854f07a20a6491b8bdd058a2f6435280c680e72fcc4f58bea803f02b400994bb011a007c05687811d4e17242d9862509e2065c2f585e106be153c1bb8073016e032c5b883d9184230a42ca8bac8197189426c84fd01961624adb40cb973e0e3460d40b7951a13f4544858914c20854545401f811a02b43c08ea70b9216cc31284f1032e13642f585e106be153c1bb80730196097400f9689166e2d6412580b6803f007c6028c01171e00663fc8018803f13f438780db01be162421d801e81bf23e45ff40db84062e345c5848127b60062065ca7b14ae292453e8a7901931afc10181a0811b02b42d9801307a202340b240c78836162421d9166811b0f8c1bb81a9011a07ea05fc72f0cb902b6036801310de02b205bce031b620ac2056c0030056004c18680312cea02545ba40a780062eca04ac955070501ce22286910659004e03994cb00262edca2580730bc2532c0098be306be01cc00994cb14ee045c5aa40898006089a039c003002601b4113803080db000c5fe4053a65608cc014c3911c79004e009893f00062f5c0018013034a53fc44481090b7e172c2f58053094200a43918569186613f4387806d254a046c26181510832309c2958589087627b2036c003094230cc44485eb0b7e0ddca7f81a500da018c63981fb072616144da80da805322242df837729fe06941f2802880a7000c0098053006230bc40a8bb280c3000c619405b8b12309a029c8890b7e53fc0848377034a471c419842300da018c00d81fb0e661d0c3a384f910e900a600d835b00da0e4c9528220802700a402d85b30f023a9c312810b0b9213c40cb898300a62dc45b48a2500262dba029cea70b92065c4c185b3149e014c52586811499016e014803980062dd2014c0390b6201840018bd7007216c4014805b00c31e0475386250b9213c40cb405b877e00c41b28024807300a401c805b0b66045c0858bd317922894030405b80062f5c0148117007317d410180310b66014c01c8a6909fa524446188110f02120431284f114cd014e2d9877b0c4a2a34278810b1a4a2a2c4c18013151100e60188a8d0b661e040858a890b120c72018c003152100a601888c700621e042d98ea70c4a042c2e485eb09e2065c4c1805300b600a460884d90e1e00e45bb8bbb1afa1432014c4f11306014c2f083d107ea0544014405b94c629e453d8a7d0b12106c07b8f8880a7042c5248b5716b22d6c6b180128053042c101805b1ac600a45de8bb900a62eea014cc1100522ffc030c5891edd00a627e820300521f7c6f4405b94f229ec53e80538b12120427e81708073367c6054031a89600ae0018c1680531c3c42b91d3100a14ac24689c4804b0bdc1eb8e1f1bd1004e20d85891f1100262d88038800b0e4411940038006016c002820f0011000e65e8002800f090c07286a90de9000e01280050006016c0658013082d000e02d8025000e000c009805b17c62b0c1998b54804b32f4012801300b629dc5f180ad15850096002805b00c2194c003800500b6))))) (q (q (q (ReplayFast.packedGroup 6 0x162c0a485e1079e0c1c1b8817f16d2080c2fa970b0fbe215c8e9880508fe0e2c0a8936706824f0438387790a4a1ae42468c1b09e212ea1c5c58b06d63662193c0cb164226ac0a440cb81960ace65e8c02829f162c0ae95892af1032e1e2835f15a230940a480cb15120efc0a78beb02b60d9c6b687d10fae1f543e991cf108e202c42c88192e161bf45b48c210bf624c460d80b31bfe1dc410cc327070a0e0a0a7c3c5029e3084abc87d10fae1f543e991cf0fea216440c970b2ada2da4383877107162e7c17e80b105660dac1c38cb6829f08040a485dd0b5a0f042fd85f31262306cab180b309021f443eb8811108e13ec0a78218877f2b4454483bf17d60dc4048836b05fe01ec76343bf85fe588a167cc590fbd032e1e2835f15a230941df8b9f01960b3c5b4970b1b7620d43ef83632a4a2faa167c1490bf613dc3c0891313f609448348c1b085e19fa065cc2506be2b441df820102921dec27b82cf16d217ec7148f5f0196306c61083c919910efe0a483bf0ef613dc1678b69282638a45e4894518350b3e0a483d90bea065416797312e6630845f581510bba16b41138cb4877f0f1443c8c1b02921e04714865916d10d7e61283bf078e300c0a483b929160d7c4fd80131512177460d8b21184212d410083c989fa1f6c1c643c7877e300c6128149291605242d9801315122c841e0cb6907820edc1ec81490f02543460d85df1976172ca6d87df0fa634e4a7380a51f1e2e7a1e0c3b707b20524278950d18350efe4638148819717ec0df88d9164205741df836307ca331c11991d7035e03e401383c10bf613dc065825119de20aa1e0d49317310efe1df81bf0bf613dc3c089f304a240ec1b8882a877f17ec3bd9415173e3084a45945f0252057459043bd996e2e7a19bc3d909160ee4a2f838f12da04a464891cf102e2a241b58336844f1704a5e418f888a191c322818e838b395459180b11741063e9208015002e22720bdc1c5025104e632089b70271058e2e5862082c30dac1b481868007000c0bd819702c6089a001c003031e05821ddc51f08950ece35387330db2099c350439385fe0ec41ec8392876302240364393a9d604521c7d45f003d0e362f98c7a871312042b0438188663c84218437fabbe482c4e242af8fa60abc6648d390d720544052930d097d08fe11f81a286f70ee41e18176857703f415d80a686f30424170431992261334653408d85fe023204bc09703410abe8e987f307861de4a3882ae858b080c4cd42bb84020ecc05883188433120410c42ad8aee1122154c2a905760ab41628ef686e748e491f43119f9207047cd4255831614c4a084117822e3122020c255258601040a040db81b63d120f3c1e7062206f21b7c36f06e6429c14790cc86e70a24140913a86df444c8b1828521650d2e1f19464867b0b74994433987c6271a199c15f0b161a0a197c5b11fba443c352962082870eec0a18210865b4974b65422f865a323a116c22f045a2c0a196c797009a4752192c0bb14b90c8698c8620863b45348aa84551db90c5e01583d701f90c3635386a9022d063e0ae818e861330140598b1285d70d940cb42c58576116478842bb85520ab423784571df10ab623984711b410aa65f696a508ea117c8c842a78a762aa202ac78d00aa160a148c5ad2502200421a426b84d6352444d84bc84f7322403c41cf9f9e07047d041c597ea07140e081cf1f99071674e81c51d0509ae6a4826b08ce113c77c426b9dd6116c8b4424f8b864d1a11ec23d2e823b3a11ec5d508d6117c88b41f1ac6a07c48918475224907c622f8461226505ce3f585fb0bc224940b98ce11b010726b508de0812f07240538afd012e07c42c285a70b5a2cfc0f98b3c83e3025c59c878115fa056c18981bf2892189452184f101ce104c7928f3503161644a078b3e812f1e0418981bf03e216b42ee9415281e512431285c909e225b40ca80970a3e340495f8522812f039c57e8fcd1e4e1644401809683e32bf45d6815b2bbe1f543e6823d03e22e7a11ec597173d07c61b48cf68393029c0e48585289217ec4ab85fb03920c4c0df818b0b0a2bf40ad897b01ce07c42cb8bac83e32e5c2038a5883932bf40e481f1014e169c2d6823d197a08045c88b8f13f61bf45c6899b10a908f62d6815b06ce3e5c3ab8fa70e1e2eb211cc4f714ad07c60e48313037e062c2d680a683a7056c2088cc883932bf40ad8313037e3e7c0c580a70bf6255a0bac5df10e1050e3eb87d50fea202c11c40ef87b603bc3f28de88273190474181cd1f19048e27886fa80f3337462181c11a09017e1d380010679015e18394b502ea32ac1e788dc806f19b433986fa805f00dc83b81c9005d00de017902705220a141478ea3200240dc0f88ccc805f409c837802f20ee0a44142828f1d46400481b8041199a100c1a78443271e06fc84280331f4a3f442ab8521049e4b8c433905724fa117402f402fa0de409c6ac802f20fa015c75189c120020a9c1409037069a0d3c3aa84431fa200cc8428fa50aae071429080370fd2093a02bc02f20fa41bc813807905060a340a18139200240dc823866f1b3a11ac33082ad1f4900be83786eb0dd2015c09192e30c4a3a8c8238921005d07266ac875f204e40dc140828d20022704751414383a6072481b834d1fa104e68138ea320de048c9de86eb1e76) (q (ReplayFast.packedGroup 6 0x511c4b6429586723c4a124c0a710f205520edc16507ca10fc18b83b907e6206c3e6881d0fde20643e9871d06e237146648d390d7205440528343049233f42a495b90b0a04a4040836b052a561c0ed410d821a061205dc0bb0d7e1272214c109245d1096212905320d60f1c8214425884a0f7c208903c884b41441e490408847010c21885dd2c2d058e2e181628843447489283c72265107e88d83df222d09ce5de82f514f909b6139900d05e20ce4876911d04da42e220ed0db21ae0f1c86a4385870a484a02cc47b00b1106e23e8058882f11ac02c441388da0162208c46900b101fe03f8058881b13a402c440989b60162203c46700b110162328058880711c402c43fd8b2201621fdc58900b10fe6230805887ef117c02c43df88ba01621eec45b00b10f6e22c805887ab115c02c43cb88aa01621e4c45300b10f1e22880588783113c02c43bf88ea01621dec47300b10bc6237805884d30c1c13441e583ca0eea077c2f101dd08e611c81768233060408c43b785321ef2116c22d0cf10236088808c83934f240e44173879e26420b3c16702e504860908e2286530bcc19442a7a9fe32620f1c1e3054d0e2e005840c870f15c4381405f8732017a00dc94d003508f61f18dfc83e3016411e925d03e10ce62318058837706ec07f826506710d7e17c82f304c50626367801d03110cde970850514290c862cb8058863b1cb469642fd8bf20c8203ec07d00b10bae2718058859f15bc2ba84a683eb09449ee86f883a307f40e881288097012c1678d8482f707d40bd426b84d6016200ec01d002e043a167c0cf115a1b3a083c107028102d605a80588567000492593c109464932154c67325010a0e21d8058815f0a6436580af0206393a13cc3e724720dcc35283472acd08b60df822c82471eb43c08243098a1aa4091426b863a538476c845b229503c6053836b02aa0be435f80f084d30dc4b93421180b2264c925863682d71c6c38a811a8103020402c416182c20bac0d341018552016204bc0370869008665e810129fe008201acc9700b10086a09802118ea025c08083e723ae17ac2df85c9137e383424789e1025200d467e826b03b205ac0d18177047e084410084810d7e09a426c93ff27721c1c27e854b044500d6a09810113c204a40108c75012e00d4135c36b2032091617c80a6806b008404b80350423504c08089e10346008463a837b091e08fc0b589bf03b20f9c70681511b0a084432d87d11426488c368824500b100d63928343006a1b5c3264021a826008408089e102520584706848f1b2a025c036961f02c9025e1f3810123ae16fc2e489bf1c1a504c010848f06e227841a68d95025220bc46b8d1b05320a7c4ed8f39012e196c32a86e504d604d4494426b80b204dc02488b90d2d09a61f3810118ea09a41ca803505c21b5c1b8864d0686359c67e92b506aa06d410389e90ece4b64128426982020f9c8eb813f027a173401e853684a309ac02c42278d2e016210cc089006106b620d80588293028450d40cb9192057c40581ac80b3016415940a994421da202ec5690ded016602e80590292032c5e48a890bf2169c1eb82f70f0225ec60d821909b220540798481173e26ec59083d1071e2844568810b16d2080ca6d85f70ac2473c3f385bd1a42370436a86d3102e496c05280a9022a2fac70b8c1b13c605246108c6d0a0213fc20e8f808433052406585a7255d01760a4805d019617e427b825080bb017402c814901962f2461085f90b4e0f5c27b948b0c3e2b44590810d86d6043202ec05905e62f2202cc0cb02920d4c02e82191642306c6a687d7108e01642bd8a8880b3017410c8b211a9a1f5c42388790ef61afc05d95570fb601640a480cb0bf2080c27b8f5f184217dc24094df18f5086619b80ca80b30524065821900b22c8210cc14901962da41f394f915a20174a098a890b4e0daca7387d310321f5c3fa82fd0292032c2fc82a3077a35bc1c3877b127a09a2078ccf5070e222a02ec05d16d2052406585f9044e1dec2d38cbb1836153c101821901e2536c2fb848109be1f8c3f382830f3e134c21c97430af1089e5cf821900ba2da41138beb059e2c840658149121609e43ef94da859f0f64088801f13162b42113c2990d5a0f341138b21040a084a113c3cd00ba2da410c82cf29b5086602e8a89173e2da410c814928be2c841ec80cb041e2fac7a68c8b15a108660a480cb0bf21dec2d384f70632089c323872d2c6e32042be405d8292504c544835f173e05241f380cb29f22b4402e8b210bf608644de89311215086660d91dd0fa62064416405d96420f9c0a494130bf6081c3bd80cb29f22b442d38cbb1836477405987d7108e37fc35c877100ba2fac10c8051184101766cb8c5300b908660ae8c1b23ba1f4c40c87d510160edc1b3821886bf05240928b9e866f01640a4432b86a625b2193c6cd0245077649881288197032c59081dd064e21dc5f543278292032c59081dd0b5a0c9c4628b68864f0d7c5688c25064e300c1b388350ef60d7c5688c252e16473c40b83d90292032c59081dd0b5a1894a2484f11512306c19b83bc8507052427d85c918f609a665d8c1a83bb0d7c5688c251842162c1938c0307720e2c5f5815f0e1e1bf41b3885d0f9e203413481dd05060caa1c5cc2506be2b440658b2118420c9c60183b909fa) (ReplayFast.packedGroup 6 0xf1627b949311d6260c6168c31035a102481f4237981a1c3c5ef40df8df2037c1284015957a14fc31d8237002a48fa1dad06d1d420efc20b83f720ea411449d905486d33a5c2028e9e86b339f41ed8e7686673e747d083bd1ce50cae199832b080e10147704333a29a3b74209915c86573b641de9150864f101c821430b9fe2101c7f443098796101c8ca42ff85fe3c4a181c75f12950bfe1ee919e85f70da45ee40d587963fb202ec4f3193e035402e42f5a85e4cc49f491fe85b70b6c1e083dd1de50b6e780840722e107de0fb91971e160f2c8bd42d9a35a101c78b42b1880a104c78342af855e0ac41ef83f91e250ac677d83bf233d0abe78b91b107ee468a151cea9209a0f2c82e429185223c4c77684111e2d0a461489183077e461a148c413082e46c2139c2731df63c4c1e38eec84e709cc8c183f722d509ce20b83cb233d097e20384032305094e34583d30f8507de0fb916d07ba3bba0fbc40703ed08de31e842b091108961398e9a841b08340df87810005083649188d524ba083474f81bf000613dc0df82c9000608dc30d8225075d08de106842f0c7610c400588d5247e08d674e83df1d310896b50925d0392109a106c1bf000601f427b82c883e73a7c2328e9c83bb413483483c120b9075605a940904d9074e227911b2256101c76740ef81de074c82183c120a5074e20283db207906e60638038815316fc2e080a8836b088c0d681a283070d7c0ab82ed02ed05d622496d2829f056c1d8412dac923fd2092d15d229a0f248aa412384960bb44e740bb9a9a502c05d41218792449a07bd11f22520f2c76b40efa09e40fc1e4906081673c3c1e5919a80bb177c311824f0c4a1fec90f804d0871013e0278185004a2a942fd81750251013e3c08184804b06143c08025156232f456583d9030a04a40278a311c361f7c3e986cd00ba18c436684f11c6e0c9c346960b1bbd01760c2812909e2177c54f8d390c4602943f0404f8252009455881850bbe13cc06b86cd1c860c9c260868d090a181436d40258252061465e812115960f640598abb076a009454f877b09e20a5c17c82a30406089475582db009e03dc3ef87e30da20d8c1b287a50ffa2b0c18182d9055e097c1c8805d06b10096090877b030a04a427880b3044a009451880d50c4a093c14840258252061465e812106a62b743bd84f101662aec56583b505460094077836306ca1b4456186f90a320f3c185412181662aec65e884f159502ce0948185197a2b2c17c80b3146213c40908a9f05460f6470d91cf102e32dc1c183631586094c1e78307188e048a090c2a3044a08340588f2d2e06552494b8f64816732f4565818505f227dc0c2812909e6177c3bd94a115ba10ec059411f9d9e0f2c88d410587ee0f1c76440dd8842107c1e48411224502ce141901c8033153400c409b87f607ca03dc2ff05f62e52023c0090166037417f82fb013601ec088804716fa02bea81896d06661f2c37e404793f2011a04dc0dd00f60bfc00d80b30a26026c0048207024a02bc8f3818b045a04440488e7281bb006c04d8009025213c417f82fb154e1b344de8cc5024102ce00d82ff01360f9400482070bf602cc09280dd158e2c4c057807b23ce114c116836903a607542c28193046e03b44bd8c0509be0c2206ec5fb0012077404d80b3053217ec13c80dd03721e4206ec11100f625b41fe8111001202442d68e9c815f0f941cc876d015d02ce17d82ff01360f940048111171e2a9c03d810515fa03745be80b3008f04444b683e50122054c0234105846a054c4b68091008d037608881d300a20ff44b640b38372060cafc85fd0b420d1ca2840af815e371a04dc2ff056204445298959023e002423485fb07ca0bd403d809b177602ccab187d70f7203744b6812d020a103409380ed046e06d42d6809124820ff422a412d878a0f940a78193025a08da06ed5f901da137c093409b85620444195811114a60ac44ac811f05ea0f14004846900f617ec1f2809b046e04b406e8104825b0f142c5812d03e60d8cac18bb481bb24b4158409b8222294c36682b109e200242348193036a06bc0a7810501ba16dc32d809b117511a617f82f515650c265898309078a270c25a44278de63954695430b86161c5433541f58a32109c0fa44678e0a03920fac1f50df200dc266446588223a5a231c8ad072248ba1bcc65505320de2230c28312d9117e74c83c71d2d1176a25801a8027004c4b644519de20f0477f42f7a2fa46641e58f0c813b02742284273a0c2104c81f41f79dfa0f0478541499ed60fe47b8411f85ea2bfa082c11105fe09ca004d4330011040e74e811f1e6902362ee850528a205242ed4009a896002417b802a801303f4a19800880370bfc015400986ee044410c80e10036069400481fb1dc607da023c2831d31006ea7f8103020a06944ec83e728960ddc04681531a62006c1d987470e86153437980471fb64aca22dce8308b3156c74c445782d236da22ac2831ded114e17f8bdc88a31294244444f889e100c19c8ec8889f3b3420b91188893112476683f7224111261ea84031d95110e2fc924c888316ac55f443d801610d221dd3151a8604fa148c5df09e6487c260867305210f0e3a9866a82bf0f0c125836902be1c3ca3186fc887316b4a3e41eb8be607aa216ce5d051239921f9c5e10026))) (q (ReplayFast.packedGroup 6 0x20427b84d9003a06ac06c8e6a81f301bc00280d3004a03cc1898137003b0f4406986cf003a04ba06cc2f303461204169856080df13d401280f309ee136403781290102036403680f91d260bcc01540f9a84a0db436340d9882a0594094831701b200aa037c4f701e603f2012c0f309ee13d4a25806f01f259e40e4802506ee1762037c4f7289600ac27b944b00de03e607c89df00b501be179807301e613d406983d1143a0e2c10d9679026e0e8c1ce829b062a043c03781f103de0d5a07cc4f709ea02c2079c0f3026604d41bc40f389961bac372920d05ca04c4084407f89ee031427a807f06ee550203fd44b122e01fc1b1819b01e6167404d407fa5c6512c48b807f01360ddc079407fa8960df471c817d00fd03ce3b4835503f5038610892e3036d031648b820f1916008a058c37d1c7205f402885d8815f0c1c1cb86eb0d260c34084934d1a6232a204dc5ab00b501fe0da830080e713dc00d406580ca0f2478f904680cb41dc2678f7080a74b8c01a405180c206b40aa403b835a1afc0b8402582b206b410a401b997a026c00d8129005601fc00280f102c9006e03f809b004a00840188219000a006c0b08165014e02c40c283b1029e092c0a1402580fe029c0128031062e00ac04d821900a632dc40c807300ca00140b24025805600942c0807f06be00ec3bd81db098e0bb201dc07f00560d7c01285810772059418b809b00a20d8c1b8806d07da131c40c8ff50fa635b401d4051804a01fc704805107ca0314b9580ae818b13d428c86fb0ad21b244f3892f06e902be03f802b06be009427a85e31c120f9435486a70a06039448191b7018a0344724865b1fea078413f93a92ab654e40ba407f8136009403f8031015e16040108a95025200ac0b2831700da03660ad8cc90fa6206408a82f301f902be54a8cc280ff026c088802500a225b41f281530506024403f8e988137009402881a50b620ad404d802b0062117410c896d06ee01b41b2832e813700942d882b5043200c4015831701fa117407982eb00da01fc09587b9103a0e0a032c2bb00d9014e027836700d9009665e8053000a026c00180650446061c38781a7004a0594100950303b207ac24081a31986003a032c025004200140b2805300c9026e002816500a6472c01280210056019618b80fd00c20bcc08640638b6a10d4113405387ca53e4031800500a5018e21f95850049014e65e805b004b0864036806100a6009401880af0309014e10c803101c2059422e805300da018445a83650709014e10c803101c205940c382231916026c4b64025843200c4012806100da0594aef87d3103200ac15f8382804b00ac01880e1007200c41c98024805300a41f582a2805303dc00f8b4507963a4a00fd10b178644a2007c22303b2061c0af8176800b0014007801f0a3a086200fc00f000a007c01491c704ad011e21b83608077065c125827c80530014324800f0062011c00f809100fe3a4a00fc40b01c200c2007c9fb000b003c00f838f0bf61784014816711820fd406680c10cae001200fc00f003e038401d8373006100ee00780e1006200840ab849f03220664699803b204a014c0bc81710342098c0fc84fd065220841c640538d7e06740ac836506ee048a01dc7ff05d9003e02980630432003c66383730252019415380f9007605ca032c0811d25018e0bf80538252014c032807d0222018c32480471d250196324812900a6011c088806501b20f440eb920681b31924029804700ca4b0c176405380ca014c06982a504ad014e12e8065025200c42fd85e100c60edc06c8049008a014c1f387810c42111c3af803487cf406474981cd1f290ede018895300c909760a3825c86e700841b9425d80ca09740698021054a0dce1af8156854b03344a9425d8062256401880630bc2019432492c32b7a294c0298e8f1c460f9c1db96391d2e0dcc01a8e9907823a6c37282e3069a0a0474a40658842117c8e285e100c609742328065028e396c74782a514c1051e040812880cb117c8e2842100a6018c74988c127d60e440a380652036105c1e59021088e4072232c45f0842018c0948649008e481a22fc649084200c402384f905d6407a210c421001e095e12b8156884317ec2f093eb118236041c880f90f6200fca4143d987b21082029c5e10bf6014a180ced922960fe48a841199d923b2c1e48ed080cb494429a811880c7018c03283012a922302031c5fb265608cc03183912aa1095e010835f0b02540c0f08ff5098e095c9bc863b088a16d40f842ed83c23fd210bc5e5253e23d20f0c0a702db092c03641578c9200840ab8cc7054e243407c85bf02e60334483415782ee055c1768187015a3fd49f8825d28064de49f685e502da1c3c11141d7aaa200eca7b401f803e003e1e8967903c2343c06982170b7e075c0c6962707ca540c483800f007e01346b481410dd616d40a98226829f053c0b243c787ee0f7c1e38e9320464d2c80d4121824244ea184c3091e1110ae2159118816702cc8bf445388be105c1fb903c889f442488583c7221d112622491731dce0fdc8b244498892105c1e5918e88933bd41e38f02884310848bb4309861245e208fc11f224510ee459942e88573b341e59120884f1dec30c8cc08843464c1e58f06883f3a5c1ee903c87b30f641e083dd1dd90f668b584071df5) (q (ReplayFast.packedGroup 6 0x217c0188c8b004606c49ce808707f60a0c391941c815f4f7cb5792a6813f034c4bf8140800f1aa43538503099a11dc003407380e6029a04dc06f0062001409f88a50279025620481a28113113c137841c810f08c4030407fa8b657b437d407787823a1a037ccbd00560224036801b00720254028c01b057d012eb85802a807713f42c58a0e805f0b6c059402187fa0c8454785f9281e282451f400589ee00840b284f5000a1364053802f02a9008665e802109ee00aa010c03b09ee008407e403b89ee13d4002803b09ee13d400283d7014e0554036829705de1afc699831b0fbe006c9368038807721dc4808051014e0bbc80d402f890202ea010c02f09ee13d4028803b09ee13d40028cbd005e018c64583770d4a029c01086eb24ba012c17c81d900ee0a0c8b5404b89ee445c5a2828303b1008601d84f709ea00140108cbd005e018c1bb80a7022201bc17c8b45095e02bc04d403b89ee13d40028021197a00bc0318c8b06ee1a9405383e3022201fc01d804b00de0be404f86e70dda284c057911d01ba0a4c3a18119010e072a057c8d524964f241b78ff5050e0aac216409fa23e2354070404b8dd61bbc92e918b00ee447a01dc07f09ee13d40028cbd005e018c64583770d4a029c1f18419036a0be41b2809f0dd61bbc8a180f70076012c0ce409f89ee13d40028cbd005e018c64586a5014e06d417c809f22520f248a0409f80c6322c352841909ee13d40028cbd005e0ddc05381b505f203741f186e70dda1d0c509812119fe00ec43581e90506051203fc4f709ea001465e802f00c6322c1bb86a5014e026c03f81b505f2445488586ef0792444204dc4af24964f2406d407f89ee13d40028021197a00bc0318377014e04448a991090dde0be4037407785f21afc0d1406389ee001403180a680e749ac0aa4063822213dc27a8005004232f4017806300de136403986bf02a901ce0aa805100c204a4a3a884b108e1f6c465957b138a05940368039067632e40d8406f89b208e40d181b5044606a435f84810932080c420884710ca232c0ec89c524d6344c39a81870ef62f3a031c4f5025200bc65e800509ee136408886a30102018c11c81a3036a088c35f848109320c84422883d0835018e27b800501020dac03193f100cb029c17c816d1fe9018e1f1800509ee0dc402582451d8d012e35386e5000a04cc9f082e702d649c2017c3e300de01cc037802f055a0f8c70483b3023618f4025855100fe02e4435404b80de00bc09a84f7009632f400284f50252018c094807706e2276c053806505f208fc0568f2880cb05940328f2c80c70dac031823f1e5901de0b280651e5d018e1b5828f047e3cda017c06300ee00bc37386d90dae01fe2d8837707d101de372802f80c60f8c509806f05ca0994017406380de012c1f1800509ea04dcb8b8a1700c603a4024803500e71b9417282e704ce0e8c1ca83a91c121aa408b406380de13d40258005026e5c5c50b83e314261b94031406f81f603fc0988133009632f400284f709ea00bc0b281290102396c032c0f1047d018e03181288097179402581311e960872025c04b07c60d2c17082e70dae01bc0328505026e0334060821f048225aa037c5e5026a535c10e8181011d019601084f70bfe17941028217026e0e6404e84b90c9d012e2f28205004213d427b839507560a7c150848900ca04d409880cd07ea085c0b782650dca012c17a85ff0a6214fc1134065872a5992025c1bb043e22cc03b402f86ee1b0a012cc8d001657b41b880ae800b00940258065000a1bac376807e800b00141bb804a800b0194012800525c613d401786e70dde00d492582c1193a04c4917402f80ca012c012807f00de0194025802f004a105427b8073272a227c04d81fc80e7001401280c3056e08f2037c065009600941608c9d026248bc372807e80cb012c0178025082a001427b8133026a0ddc043839700ca2704037939508524e7c373809b0ed501be09a8397004a04cc03280010532012c04382b90426516a025c025000a012c0998135199a0196b0c8462809713d4094800525c6012c031c0352496014a025c4f7082a012c1e68161072213d40948025000a4b8c37586e5245e04c4160924b08a6020402ace950ebe3a72025c4f5004a0a6400292e3168e00d437591f92be24724061823c805f009414c800525c613d41e88d1112e6245c5a386eb199a00d2012c005004a019c64688bd02664b8c0178c37199a01941988ff8805f13d400280252e7a18ec0338c8d117a04cc9718377010e10cc032902f203a0a3c829402589ee13d40028415004a1b943778c8d2e02002c9a4804b06ee4b8c0158029005e40bc2678f66809704a401580fd01020bcc749402589ea012c92580250252014e0408e8f1d3e0a1474940258096105427b84f5000a01cc012817d01c6016a025c05300090096971820501a60f44b3c8d0f043604dc2e085bf0b8a012caa387c1013e2874256805500c5001627b801b0009007614e84372651001627b8005026603cc27a84d9007203f40aa83890da20b42002c06f090603cc27b80fd00de034c27a80250252020427b80f9000a3ae417981871c2e07240da8ebc800b01bc069885309b213dc27a8025025201bc00280d901f2034c04080f3003a385c0e480511d91036617980d90351007600284f50252) (ReplayFast.packedGroup 6 0x153416180c302d2115c39f83408023001c65e806f0062023c0338069003a50e4031801e801f001c1b88cef0006038c047844b00ce4c02003c02b000e32f40018371030601bc0188005001e004401180af2a81008e67e8371060e4f840e983c30e8e0e44497401199fa1e3400882512716002c6464011920a4f7a007c007197a000c1b8818300de00c40028ff5001e0a2414380230f1a004476881ed224a5cf434c84c922790046001802300de00c400280112e0204fa011ccbd0006060c7fa800f04de0a1c0038371117e3ae4008ccbd0006060c7fa800706e20c1c00d86a7116e5cf400880230ea61cf45168041072209a2020c007197a000c1b881830111008e1a18d19127100461b887410e9a25d2007c007197a000c1b881832031001e65e8003030601bc018800500820bb2001ccbd0022013c011806f0062001400183e306ee003c00386fb0e8603aa003c37707c600140038753017e34c43df8dd8801f008c0378031000a0ddc6568605001e1b5c1f18047061a1aa43718007086e1d9418787151a6259b419e83d30f7e59ba023c02b00de00c40028003001e008c3528377195a028c30283e30df604043bd808510d61ab40cf809905ba094c163402380561a940d88283004610240aa402380de00c4002904e803f01bc018800503b202541418e0b2242011c8aa827521e1003e0378031000a000c1f186f70dea284c3a087590eb61aa4353800f19fe21ac00f81070235007e03780310006001437a801f0dee1d043ad857f04ca0f8c0078cff00a2284c43581cb00565cac3ac8e09017e0cb40f885c108920254011864f12a1008e0378031001e008c107824480a3001400386871bb202fa007c06f0062001400186f50dee1d043ad857f04ca007c1f18011003604a4007800680570044645804e802332f4008401f80de00c400286f70e9a1bd2008c1bf0055000e01b8c8b003e01bc0188cbd03b200dc001801104ca099c1f186b9017a00149158283008e102402881a2808f44848aa8281051a0a3c7fd8ef51382464200fc037000600440378031008e1dec64592b503620314053828305f2007a023c06f006200441338003006e01840238e09063e1534124816480c30f8c00280518ad203aa023c6b9006e58ec46181550036322c01c8061058a06c201bccbd0055003e18781e71a61000e008806f006232f435c8005069e0dc41a680030ebe1d6c036800f0632096c704816506fe0182007c06d0ffe029c032824b25c64bfc7ac81d880070dc41bb836300de00c465e86b9001e1dec01b804704b60594001867c808f0dec02380512a25011e0d38177030e088c4e2870f019500de037803107c6003c36f8a130ea21d743bd8011069a0d2413282670d72001401b854928d2009c021923f020100de037803102a205bc33e8164801f0dc41bb801104ce01bc0188cbd000a1be40418fdb008e4ad40078e090a9a0394309803704a23d8403180ac801f00440378031000a1be40238fdb06e20ddc65e86b900ea096c6ab812900c6003a023c01100de00c400286f905ba3f6c041834d06e20d3c1338cbd0d7202f4023876125fe19c433189ad059601d41e88d5705d101d6025807e808f00447ed826504ce01bc01880050eae168c285951704865a8412892bb00e9004603780310136004436f86b10dba02cc02381bb2a2e02d42d1809b00221b64023806f00621b7436f86b1016606eca8b80b50eae142c12180052d4203ba05ac37100de00c400292ff020257cc9c7804304d9011e03780310136004436f86b10dba02cc36c837707c6001400d86a5008e16d470480e5006e03ba023c761020219c40f280e5061e011a059c06f006200143a58437006e19d41364011813601bc018800500221d243a286f880230044037803105ca03fc1f182e30746026c1bb800506c202d405986f90eba1d4428587d90ce60752059c3e30eaa142c05940b580de00c417280ff05c60e8c00d92f5037a053405a87550e0a02ca05ac06f0062001400d86f90eba0794080401180de00c417280ff07c60b8c1d5839507464834509809b0e660ecc4a186e11a8601bc01880050d4e1be43a8875d0ef61ccc1b886b9017a06cc2ba856f059e1a1cb9f80b500220b3204dc09b0e661b642bf409b87c602e404d80b38d521b746a5409b87c602e4059809a81731cbcb0d40b3899a19d445f409b80de00c41f180050df20b8c906857f07460e5439d959506e901fe0b2822306fe061a015c063005501ceb97802a8023004410d406380de00c403180050ef6061404d80fd003600e42fb83b900a20dac03980a705f236442b681b1102e1cd48e780c7045603b40c9899f00ca359c03f4073830a01bc0188063000a1dec04d80fd003600e418c825b041e38240b2804b000603b4a1580c680c7061404d80fd003600e41dc805100de00c41b583f1102e473c06380ed00e634d4031407380a2061400d803907720dac1f8881923a636ec0d8809b01fa029c03982f901660cec0f0812d019102ce00d8039030a01441dc836b07e2205c8e780c701da026c07e806f0062018e031804a8137006c01c926d010f473c40b81128097006c01c816500de00c470a806f00621f448e780870166061402581b10e6a06ec04d40b38fa2473c93680fc810f1f448e7926d01fa01bc02887d106ee17dc8e7822b0326)))) (q (q (ReplayFast.packedGroup 6 0x30c02480392d91030e3bd80c3009601b43fd805a8187005c03683d9010a3bec78383d505fe00e492e408580da005c0428efb1e0e0f6c78b4085810a0ef41ee91a2810b46b41fc919280db005c04280c3019500ae000805100ea4efc026853b0962128c66b80db0c7e00ac0a5806d0a21032e82a83f920e9030e00b80c304e6011c0428061028d030e06180b38cda00e405940c3a0da02141fb801720a902ce030842e810b001400b8efb010a09cc1578f1301861d543a48f1b210202cc37f86890aa64f04b648eb3009a199473f852106461c4439488a681674204059855312d9030e042801704e60abc0308d7503a1030602880750bb603fc3fb863f085d021600280171df6019c230404580a201d4218842f001a18fc31e87f70912036a015c04d0296223cb6b40179aaa005c20c802b0522011403a805500a20214635806100ce02640c74085882641d2022c02b002e0ac416c402b802e5cac0158067008a3c1c20b91a880571bbc01540458832097c14a402bae56020c015805700960ed2015c0672e55005e00b802b25c6011488082772275011606180c1002e01146aa972b248e002cb6480cf09460212061c0c1002e461c065972a8183005c0228d55208a005664d8083002a030c006800b247e250431d842f0a7a0302022ce471c0219b4389402b802e3bb478b866d0d2200ac58d8432805719b46358d552e56491c005843500e6033c2518044802f005c776806f1e260bc47838c6b1aaa00ac8408573021a1a6ca178015247e002c061410d8096128c21d402b80de3c4c1788f0700561a8c6aa92e3021a020c1598270821b25b49f485571d1901be033810c802f41140408016802b00549304017877e1a8c00b806f256a23ba037c3bf077a005c8d48d5501060acc14590c4802f0ef46aa806f002e043403993c105163fea086c0392482111431d843c80df04a40378440802f014403a84a301fe036c2b19241088a005cb4b410786b239e207ac0f518ad041617b8451080e0f748b7410187f20f6c73c40ff80ca01d429780da81fb3dac1e48f7081db07cc0768413077e4102070c28301c1036e06d85db00ae00061cc800081f33f2c07c8fc881f71d4c354846681f30f047e340f784f604a207ac00d0d6500fe68c803f07ca06bc40940f39d123a142028e8a81db03b40f940f18a3e05ea076d06b082e410a075c235077e0fe482840e985d61024545408b8106019404540e58a8207f2071cf691ede10447b840e1a0aa417406fc77120b1037607284cd01e90086008805e8007008400140db884e000a06cc3c50005017602e800281af10e400140d38846000a067c443000502360468002819b1e1c00140cb86a6000a064d21f0005031e0b18002818b0bf400140c38702000a060c22f000502fe12a80028177093c00140b793e6000a05ac9fb000502ce4eb8002816338a400140af9422000a056c24d0005029e7a080028147342c00140a1a7d6000a04fd4210005026ea078002813350540014095a866000a047d45f000502264608002810b4b4c00140838bf2000a03fc611000501d6307800280e71684001406f8b5e000a036c5a90005019e2d3800280cb177400140638bf6000a030c4f10005017e312800280b7188c00140578c42000a02ac61b0005014630a80028097177c00140478b66000a022c0030bf218743a0833680831a44971834705c900e62d68002806f1e14001402ba892000a00fc0030b9a171400086210bae0eb42e984268003007c01580390002000c2d985ad0316169c278830d09ee235498a82c919f633b41e48cf08003000c01c802b003e16cc2d6818b00020eac08884f10252224c15e8cdf006e0eba01cc003007216cc278812900fa311201cc0030056007c2d985ad031613dc1648cde806f3954641402b8006007c00083a7068a13dc015403180020e9c3af8753067d00ae00185b30b5a571400193030b4e13c418693bf0061007e00185c50442007c43b80b7061a13dc0154031a48200d2015c003299602446a08c450826354a011c0230005007e00185ad000617141fa861b000a0fcc0c685a72482000c2e28221016e0fd4022861b000a0fcc955818d2606007c01a402389e204a200fc3a1074e1d1c3af835a803b000c356877b18b9006ea35800280231e040014007823e001c0829116801f114c74e905107964102003c11f020a105c765400380de00c40028003000e003c008801b0282033c06b8129003a5c049a480811d263a4474b8e9b04ea0ce402a401d801e132c0378031000a003c0a0801b00061e347ed8251096e1bd200dc00f00de00c4002813e8023003c0378031000a04fc0378031000e004400e8003060e0fbc1be801b1c22525c217877b001e001406f97010161006e008801d197a0c1c1be8007079a01bc0188005013e059400d807319aa012c3ef80ed0371004600180e2801f001c65e800300de00c4002800f006e038c008401d800e32f40378031000a004604f805a801f003c003806f00620dc46778cbd00060c1ca4b83cd000a006c008805711c202142ff931502ca384400f85e900460074b9e88bd191a191c65386f50ef61ae43d788c3239e00e42078de501da012a011c08510520c1c1e68aa103be067c02f834110d604f40508700803b001c1b88307292e00740378031010a0f341ae87330e5e) (q (ReplayFast.packedGroup 6 0x13c03380292e561d643a9801b005a4aa402380390062005c02e80b10a3e49cc1dd826b03ee00bc05986a91c2209643b8834300f20bea00bc031007601c4023806706a200b4014972b0eb201ac017875303ee1d1c00d8771002e140c05a81e6807700b403380292e561d6401887470ea6006c01c803b0172159402586a70a0646dc472403b805a00a403587470ea6006c954803907360f8c01d856500521d1c00d804b005a1a9c28191b701f500ee32e82d50d9a294c042403180521d6400d802d006202ec0644031805200c43a38047007a49e41ae403180ce00a4b9587590ea6006c0168047007201dc13581f7005e071c01d805d00b2062c3b8811900da00c405e805480630e64018406d805200b43ac8753003601740238039031602c43a380c9027617440c4923503e901661358077038e070c7288e77078239d202ac01b01a200b4014875900ba00bc3a981f70096011c01c96d70bb61dc42558016807700b403380292e5609ac03b81c70e8e041422c896c805300b401d8047023e013c01480f2807700b4033931501dd00a619581c706d23a6a00dc02900ce006ca1792b506b900a6223801b80aa00a401680f901121d1c02a8029008e04a4036801b00b2023c01d835d005a1d64033896d0166011c01c8ccd11620c0c130836b015502ce135802f07d6043a01dc039032a2dc401d8aee811f00a4059405980ce016401c8c31035a30b202cc0470252065401480b3007201645b8401b81121d6402a80470252019c01c80b7018606545b8801b00b306b45b7401b81121d6402a80b70072011c0948067018606545b88747005200b427e86a30b0a0d7411d808f0a4e216c41f80591162006a02cc26b020a071c2ad8058811f054400d406d81121d643a387530d460154014804702524aa403380390b0a01b405b80c3032a2dc45ac823b09fa06b4047885b0dfa149c6d68b4a811f20fc423808f1492103403e841a811f023c0508b37014a12045f440c381b225b2036c02900da02ce0318c4a80db011c09492a900721614059819516e22b940ae806c816702243a387530052011c09492a900ce00e42c28b15180e30341ae823b035a057466787d510b214b411b9487133e5714646408980aa00b4077406d832a2dc45728b5909fa333c0d687ec80ab00b402a806d00690156002806712da0154023802d0ea61bac048801705460a0c06f4029805a019c014800500aa25b403680350ea61bac070406d800a01ae0238090807f00140484029808e00a4048802900ce01ac68c8063007d01ae0148047025200b4954803900d6033c3ac93a500da0c0c04480ab045a0ebc8178493168a0f0481840ab9f763edc1e08fb880d700a4055901f005a4aa4023803901de3e743ac93a500da0774181808900d502ae014802d2552011c01c80ef021a1d649d2806d03ba0c0c04483eb045a3e6c1e08f9880f32f8c0ff8c1480db00f496c4029808e04a40168029028204fc41180ff00d900a603c802d04a21d1c082875303ee1bfc3ac826b0dba00a407480ea80f300b41288759005e1d4c0fb8771002d01ae1f5822c80b704047434045822e3fbc1de8fec805b01e40338047007200b4015804500b6018409488d50271016e000805100ea147c21a84310c7e128c16b4045805a0004028807500aa01e4033803907ca08cc0598045094601aa016c02d00c6016c01c87590186497202dc06307ca0074119404980920134044402d8072004405d802d0ea61d1cb64925d0092012c02d84c10b921974281402d8156011c03780d500860134016804e81ab004401c80968157019c023851f00725b2400e4079840e00e4033804700f2147cb64843100c2007203cc04705be173c1cf85c7074a00e43d5835b0e8e1d0c34e80d50156016c03c802281ab002c132843528fa10c431e86db00c21bc203bc0771fce0354744407780ee0f742038fe481d7041401783090d0a091c39388d281af03ac74f402d805a035c72881c1039a0f747f041019d160f6c74440d7805a044472881c31d160f6c743401d80ce0072016c107005a3f041ee8fc2803b047c44a801d007201fe1a693c11ccd007601c8047023e00749e0807f0092245421a863f0c7618f42b2801111ca0d544e4407f8072011c08f807f112a022406b812922c2083419940d7802202ec02580b50982147c06b406d80da3a6a03fd3c103c624441e7826880d7176c38083870ec500b60838101077a3efa00ec11f112a00e40a08049086a18fc2b293c9027e0074035802d095201fc0248096823f111c07740f381e60c2c20983bd1fcd01de03b8e84823708941de832682333a5c03a8e9b01fe1014b958e9e822f0f741fc8ff082273a7c1ed8e9882233b7476d83db1dc1033e0678124821f0014042c08508550436002901f203a0f0480d40ff883e0f042038e9881b7156c77a40cf819e0f042029158819f45441ed914a819749a437c40c38096016a042c0850782101c76540859d920f7488b406d9f3a07348184017810a005c03683d90196497402596c900921fec06180cf00b5030e061806d002e036c8c983f72351036e061801708060bfa067c7590109032e03680c301960f741fb80392351032e061801700da464c201803905fd030e00b806d010a3bec78383d505fe030c3ac8f1c8187005c77d806d1e0e0f5417f808507b2) (ReplayFast.packedGroup 5 0x2914009800900c204a400d807d001a00140858001019a25b40488022804b32f40108b610026006c00480610252008403e800d000a136409587b9103a0024094810b0002395c08a8b5510ee2dc41908f84804300240308129003601f426c8cbd060a00842aa952a804300341e8801b144a32f4182800900c204a403e84d91c361f8c3dc8127014a028200dc00514a232f400d80051501006e0028061001204a466c808714d9004e0028d24801b001469280050216002403081290036004c03e8cb3196239a400a8be7262a01a43e4800d01c625040534013803600140858061001232cc65880151ed200847918e3b1126491c00984131ee100866588061196600547b480051516125c7b986eb0002038a00dc01b00420014085800900c204a40128a8f07fa00047b740259ed60094734814907ee23dc92e402591aa01cc045402387fa39ba010c021000a042c03080091e463dac7b48893079639a2010c0050216008400dc01d00350086030800515163da424b80fd0dd63dca00ec009007d006e0048061025201f4002810b1cd1004e61d8c3d00c2005491f9241248e39b43228e71013a10440538e6e8017191c640831c801300040058005191625b4005801d00c200249a58d7507fd0026a2580270042002c00e86e50dd6322c002801300c2008c08e80090046322c00580050026018408e801d2e561b943758a8b012a47dc00d4009801201ec8fb84288043002c00e86ef018e1b94375800500420ddca25802714a619a416081090d4e009405c8018804f322c005801d2e56018480e83c72041008e645801d2e56003a010cc8b00160074b9580050026018408e800e803b322c008801d06ee1da43b5942f01ca089a00ec3770022002c030876b003a010ca36401d99164c54212401b85063ecc798849720a9005e000805e80170084000c0670016000400b875f0eba006c01380690195006e00b875f0036002e00080170eba1d7c01c801d001601bc08983dd077a414a005c047009e00e400b875f0eba000400e800b009a025a00ec2a90df5002e00080170ebe0ccc00080170eba1d7c37d803928fa00740058001002e1d2c3af8067005200ac13092410045007600080170ebe0072015c039009251f2011c0330046070406d402980724f0400b8757195d009e112811b06d1008e022805a803703bc000c067008e00e403a80510002006c98a80612482002c0c7820b040a082407b95c5004d006e00280170ebe011c00d806b006a0b7c015401b800a011c048801b002e1d2c01980050ebe019c023896d08b6008c18883f9039d006e0028039002e1d7c035807f0069005e00d8061008e))) (q (ReplayFast.packedGroup 4 0x2c007c8d50849002e000800301ae001e008800d00c6026404f8009000a4b8c005800f000e08a4379844d2cb202a419a80911ccd001e003800d00c6081c0308009000a2234418878f11c6259cacd808d0afa5b5c0bd400f801a018c9ee96fd2639001e1cc801e800700040068063000601843778057018e019492e800f0026031434786eb000a1b9400680630d52006c0034013801a4ebc9d6888c800f00240489637000e0064529400f80c200040048129000a25b4b9583fd01221152001c00d00c20014007800115160f8401b840107321e4c47680e700c6081c004812900ae031c03280bf0592024473d8e5906420c94001400f801a0f8401b8401072a018400280a3015a024c00480130dca4ebc1a694c512ce566c9a48001001d004e00683e1006e10041cc83950f26018400288ed014602b40048013088e00540488034802b00341f0803708020e6405180ad040e018406080f50d6a1bca009c0e700c6081c0948057018e170403280bf002a004c0e2832102063b3a00ac96701a609e421240139cca398c61c83df0822398400a8e5e801b0004009801d001a00843728041001d008600080ec8037020c00086e500821aa4353963701b9004e004806124960074094805300c20024377925d1aea4d2401c809b01e100360028021004a) (q (ReplayFast.packedGroup 1 0x1498a8c9b01d900160048061000a001c4b6800300020034031800b00ca004402b400b82520ff40078454800f000c000800d00c601840088099000e) (ReplayFast.packedGroup 0 0x4400b800900c204a404080030002003400880ae800700040308003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39110 : (runProg 6 (evenMask 217) (s39110,get4 s39110 0) p39110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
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
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h62 h63 h80 h88 h91 h100 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s39110 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,(R (R Z7407 u16 16) u80 80),(R u1 Z6 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4650,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5710 u100 100),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2435,Z6552,Z2435,Z2435⟩⟩,⟨⟨(R u20 Z161 20),Z3761,(R (R Z7481 u16 16) u80 80),(R u20 Z161 20)⟩,⟨(R u20 Z1000 20),(R (R Z4858 u63 63) u127 127),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6042 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2578 49),Z6761,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z334,Z4050,Z7618,Z334⟩,⟨(R Z1225 u56 56),(R (R Z5114 u63 63) u127 127),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u45 Z2090 45),Z6222,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2927 113),Z6855,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z503,Z4350,Z7748,Z503⟩,⟨(R u29 Z1468 29),Z5434,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2240,Z6384,Z2240,Z2240⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z7108 u88 88),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z30 65)⟩,⟨(R Z721 u80 80),Z4734,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1733,(R (R (R Z5773 u63 63) u100 100) u127 127),Z1733,Z1733⟩,⟨(R Z2484 u80 80),Z6592,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R Z7501 u88 88),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),Z4922,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1950 u46 46),Z6082,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2626,(R (R Z6788 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z369,(R (R Z4120 u63 63) u127 127),(R Z7652 u88 88),Z369⟩,⟨Z1323,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1323,Z1323⟩,⟨Z2152,Z6272,Z2152,Z2152⟩,⟨(R Z2997 u126 126),Z6882,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z542,(R Z4430 u100 100),Z7781,Z542⟩,⟨(R u93 Z1492 93),Z5474,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2269,Z6426,Z2269,Z2269⟩,⟨Z3337,(R (R Z7196 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,(R (R Z7446 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4767 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1785,Z5966,Z1785,Z1785⟩,⟨(R u113 Z2509 113),Z6650,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z275,Z3868,Z7538,Z275⟩,⟨(R Z1144 u88 88),Z4986,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1974,Z6128,Z1974,Z1974⟩,⟨(R Z2757 u56 56),Z6812,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4188 u63 63) u127 127),(R Z7677 u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1356,(R (R Z5221 u63 63) u127 127),Z1356,Z1356⟩,⟨Z2182,(R (R Z6312 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u124 Z3083 124),Z6953,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z567,Z4518,Z567,Z567⟩,⟨(R u29 Z1508 29),(R (R Z5541 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2314 109),(R Z6466 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,Z7259,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z113,Z3718,(R (R Z7462 u16 16) u80 80),Z113⟩,⟨Z955,(R (R Z4812 u63 63) u127 127),Z955,Z955⟩,⟨Z1828,Z6000,Z1828,Z1828⟩,⟨(R u49 Z2528 49),Z6722,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z294,Z3994,(R Z7577 u88 88),Z294⟩,⟨(R Z1195 u88 88),Z5058,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2035 39),Z6180,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2869 120),Z6833,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z477,(R (R Z4252 u63 63) u127 127),Z7712,Z477⟩,⟨(R u91 Z1412 91),(R (R Z5267 u63 63) u127 127),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2212,(R (R Z6342 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u124 Z3099 124),(R (R Z7068 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z594,(R Z4564 u100 100),Z594,Z594⟩,⟨(R u93 Z1582 93),Z5603,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2359 109),Z6504,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3463,Z7344,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4656,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5720,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2458 u16 16) u46 46),Z6564,(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩⟩,⟨⟨(R Z188 u84 84),Z3765,(R (R Z7485 u16 16) u80 80),(R Z188 u84 84)⟩,⟨(R u20 Z1004 20),(R (R (R Z4867 u63 63) u100 100) u127 127),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1920 u103 103),Z6050,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2589 49),Z6771,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4078,(R Z7633 u88 88),(R Z349 u103 103)⟩,⟨(R u93 Z1286 93),Z5121,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z6238,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z2952 62),Z6859,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z507,(R (R Z4366 u63 63) u127 127),Z7758,Z507⟩,⟨(R u29 Z1475 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2244,Z6398,Z2244,Z2244⟩,⟨Z3317,Z7130,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R (R (R Z7432 u16 16) u80 80) u88 88),Z35⟩,⟨(R Z746 u16 16),Z4740,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1737,(R (R Z5801 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u49 Z2490 49),Z6606,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z251,Z3843,(R Z7509 u88 88),Z251⟩,⟨Z1111,Z4957,Z1111,Z1111⟩,⟨Z1957,Z6090,Z1957,Z1957⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z6792 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4138,(R Z7659 u88 88),(R Z377 u16 16)⟩,⟨Z1332,Z5172,Z1332,Z1332⟩,⟨(R Z2159 u46 46),Z6288,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R Z6932 u16 16) u80 80),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R u91 Z546 91),Z4442,Z7798,(R u91 Z546 91)⟩,⟨(R u93 Z1496 93),Z5488,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2275,Z6434,Z2275,Z2275⟩,⟨Z3352,(R (R Z7200 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R (R Z7450 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z883,Z4773,Z883,Z883⟩,⟨(R (R Z1814 u100 100) u103 103),Z5976,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2513 113),Z6658,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z282,Z3876,Z7550,Z282⟩,⟨Z1148,Z5007,Z1148,Z1148⟩,⟨(R u39 Z1983 39),Z6138,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2772 120),(R Z6819 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4202,(R Z7687 u88 88),(R u65 Z440 65)⟩,⟨(R u91 Z1388 91),(R (R Z5234 u63 63) u127 127),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2186,(R (R Z6320 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u124 Z3087 124),(R Z6975 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z574,Z4528,Z574,Z574⟩,⟨(R u93 Z1528 93),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2318 109),(R Z6474 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3430,(R (R Z7298 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3726,(R (R Z7467 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z981,Z4819,Z981,Z981⟩,⟨Z1832,Z6008,Z1832,Z1832⟩,⟨(R u113 Z2549 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z298,Z4007,Z7587,Z298⟩,⟨(R Z1199 u88 88),Z5064,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2043,Z6190,Z2043,Z2043⟩,⟨(R u120 Z2877 120),Z6841,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z488,Z4319,Z7735,Z488⟩,⟨(R u20 Z1427 20),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2223,Z6350,Z2223,Z2223⟩,⟨(R u124 Z3103 124),(R (R Z7072 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z601,Z4594,Z601,Z601⟩,⟨Z1606,(R Z5611 u100 100),Z1606,Z1606⟩,⟨(R Z2381 u126 126),Z6518,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3489,Z7356,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R (R Z7419 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z692 u16 16),Z4676,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5737 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2467,Z6576,Z2467,Z2467⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3793,(R Z7489 u88 88),(R (R Z192 u84 84) u100 100)⟩,⟨(R u20 Z1008 20),(R (R Z4897 u63 63) u127 127),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1936,Z6058,Z1936,Z1936⟩,⟨(R u113 Z2604 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z353,(R Z4084 u100 100),(R Z7637 u88 88),Z353⟩,⟨(R u93 Z1299 93),Z5139,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2133,(R Z6248 u88 88),Z2133,Z2133⟩,⟨(R Z2970 u60 60),Z6863,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z511,Z4386,Z7770,Z511⟩,⟨(R u93 Z1484 93),Z5458,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2251,Z6408,Z2251,Z2251⟩,⟨Z3323,(R (R Z7188 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R (R Z7436 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z772 u80 80),(R (R Z4750 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1760 u100 100),(R (R Z5842 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2495 49),Z6616,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z261,Z3850,Z7516,Z261⟩,⟨Z1118,(R (R Z4965 u63 63) u127 127),Z1118,Z1118⟩,⟨Z1963,(R (R Z6110 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u113 Z2708 113),Z6800,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z383,(R Z4151 u100 100),(R Z7666 u88 88),Z383⟩,⟨Z1344,(R (R Z5186 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2166,(R (R Z6300 u16 16) u80 80),Z2166,Z2166⟩,⟨(R u124 Z3033 124),(R (R Z6937 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z551,Z4452,Z7818,Z551⟩,⟨Z1500,(R (R Z5498 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u124 Z2284 124),(R Z6450 u88 88),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3375,Z7214,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3684,(R (R Z7454 u16 16) u80 80),Z88⟩,⟨Z927,(R (R Z4783 u63 63) u127 127),Z927,Z927⟩,⟨Z1820,(R Z5984 u88 88),Z1820,Z1820⟩,⟨(R u113 Z2517 113),Z6672,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z286,Z3881,Z7565,Z286⟩,⟨Z1154,(R (R (R Z5020 u63 63) u100 100) u127 127),Z1154,Z1154⟩,⟨(R u39 Z1998 39),Z6148,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2787,(R Z6823 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z459,(R Z4215 u100 100),Z7691,Z459⟩,⟨(R u91 Z1400 91),Z5240,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2193,(R (R Z6326 u16 16) u80 80),Z2193,Z2193⟩,⟨(R u124 Z3091 124),Z6991,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z581,(R (R Z4549 u63 63) u127 127),Z581,Z581⟩,⟨(R u93 Z1534 93),Z5567,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2322 109),(R Z6482 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,(R (R Z7303 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3737,(R (R Z7472 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u20 Z992 20),(R Z4828 u100 100),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1836,Z6020,Z1836,Z1836⟩,⟨(R u113 Z2553 113),Z6742,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u39 Z309 39),Z4022,Z7597,(R u39 Z309 39)⟩,⟨Z1204,Z5088,Z1204,Z1204⟩,⟨(R u120 Z2070 120),Z6200,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2887 120),Z6846,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z495,Z4328,Z7740,Z495⟩,⟨(R u124 (R u91 Z1443 91) 124),(R (R Z5297 u63 63) u127 127),(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨Z2231,Z6358,Z2231,Z2231⟩,⟨(R u62 Z3169 62),(R (R Z7076 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z611,Z4599,Z611,Z611⟩,⟨(R Z1629 u16 16),Z5620,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u45 Z2386 45),Z6536,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3527,Z7371,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z26 65)⟩,⟨Z715,(R (R Z4706 u63 63) u127 127),Z715,Z715⟩,⟨Z1712,(R Z5754 u100 100),Z1712,Z1712⟩,⟨Z2475,Z6584,Z2475,Z2475⟩⟩,⟨⟨(R u1 Z201 1),Z3811,Z7496,(R u1 Z201 1)⟩,⟨(R u93 Z1070 93),Z4912,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1945 u46 46),Z6070,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2614 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z359,Z4094,(R Z7644 u88 88),Z359⟩,⟨Z1315,(R (R Z5147 u63 63) u127 127),Z1315,Z1315⟩,⟨Z2145,Z6258,Z2145,Z2145⟩,⟨(R u124 Z2986 124),Z6873,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z533 u27 27),(R (R Z4419 u63 63) u127 127),Z7774,(R Z533 u27 27)⟩,⟨(R u93 Z1488 93),(R Z5466 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2260,Z6416,Z2260,Z2260⟩,⟨Z3328,(R (R Z7192 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R (R Z7442 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4757,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,Z5956,Z1765,Z1765⟩,⟨(R u49 Z2505 49),Z6630,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z265,Z3856,Z7525,Z265⟩,⟨Z1139,Z4973,Z1139,Z1139⟩,⟨Z1969,Z6120,Z1969,Z1969⟩,⟨Z2734,(R Z6806 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R Z401 u80 80),Z4164,(R Z7672 u88 88),(R Z401 u80 80)⟩,⟨Z1352,(R Z5212 u100 100),Z1352,Z1352⟩,⟨Z2176,(R (R Z6306 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u91 Z3045 91),(R (R Z6941 u16 16) u80 80),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4468 u63 63) u127 127),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5532 u100 100),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2303 45),(R Z6458 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3395,Z7239,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R (R Z7458 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z932 u84 84),(R Z4803 u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1824,Z5992,Z1824,Z1824⟩,⟨(R u49 Z2523 49),Z6714,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z290,Z3975,(R Z7570 u88 88),Z290⟩,⟨Z1169,Z5037,Z1169,Z1169⟩,⟨Z2030,Z6164,Z2030,Z2030⟩,⟨(R u120 Z2820 120),Z6829,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z470,Z4231,Z7699,Z470⟩,⟨(R u91 Z1408 91),Z5259,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2204,(R (R Z6334 u16 16) u80 80),Z2204,Z2204⟩,⟨(R u124 Z3095 124),Z7017,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4553 u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5598 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2326 109),Z6496,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,Z7313,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R (R Z7477 u16 16) u80 80),Z141⟩,⟨(R u20 Z996 20),(R Z4849 u100 100),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1840,Z6028,Z1840,Z1840⟩,⟨(R u113 Z2557 113),Z6756,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z328,Z4032,Z7612,Z328⟩,⟨(R u20 Z1212 20),Z5093,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6210,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6850,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z499,Z4336,Z7744,Z499⟩,⟨Z1451,Z5426,Z1451,Z1451⟩,⟨Z2236,Z6368,Z2236,Z2236⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7081 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z615,Z4604,Z615,Z615⟩,⟨Z1645,(R (R Z5637 u63 63) u127 127),Z1645,Z1645⟩,⟨(R u109 Z2409 109),Z6544,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3534,(R (R Z7402 u16 16) u80 80),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3551,(R (R Z7408 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4652,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5716 u63 63) u100 100) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2452,Z6554,Z2452,Z2452⟩⟩,⟨⟨Z163,Z3762,(R (R Z7482 u16 16) u80 80),Z163⟩,⟨(R u20 Z1001 20),(R Z4859 u100 100),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6044 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2579 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z340,Z4062,Z7622,Z340⟩,⟨Z1254,Z5116,Z1254,Z1254⟩,⟨(R u45 Z2095 45),Z6224,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2933 113),Z6856,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z504,Z4351,Z7749,Z504⟩,⟨(R u29 Z1470 29),Z5436,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,Z6386,Z2241,Z2241⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z7109 u88 88),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z31 65)⟩,⟨Z722,Z4736,Z722,Z722⟩,⟨Z1734,(R Z5774 u100 100),Z1734,Z1734⟩,⟨(R Z2485 u80 80),Z6600,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z244,Z3823,(R Z7505 u88 88),Z244⟩,⟨Z1095,Z4931,Z1095,Z1095⟩,⟨Z1951,Z6084,Z1951,Z1951⟩,⟨Z2628,(R (R Z6789 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z372,Z4130,(R Z7653 u88 88),Z372⟩,⟨Z1327,Z5158,Z1327,Z1327⟩,⟨Z2156,Z6278,Z2156,Z2156⟩,⟨Z2999,(R (R Z6886 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z543,Z4434,Z7782,Z543⟩,⟨(R u93 Z1493 93),Z5475,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2271 124),Z6428,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3339,(R (R Z7197 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R (R Z7447 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4769,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,(R (R Z5970 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2510 113),Z6652,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z276,Z3873,Z7546,Z276⟩,⟨(R Z1145 u88 88),(R (R Z4990 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1975,Z6130,Z1975,Z1975⟩,⟨(R u120 Z2763 120),Z6813,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z406,Z4194,(R Z7681 u88 88),Z406⟩,⟨Z1357,Z5224,Z1357,Z1357⟩,⟨Z2183,(R (R Z6314 u16 16) u80 80),Z2183,Z2183⟩,⟨(R u124 Z3084 124),Z6954,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z568,Z4519,Z568,Z568⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5542 u100 100),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2315 109),(R Z6468 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3420,Z7266,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R (R Z7463 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z962 u27 27),Z4815,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1829,Z6002,Z1829,Z1829⟩,⟨(R u49 Z2530 49),Z6724,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z295,Z3998,Z7578,Z295⟩,⟨(R Z1196 u88 88),Z5060,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2037 39),Z6182,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2871 120),Z6834,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z478,Z4314,Z7718,Z478⟩,⟨Z1413,(R Z5268 u100 100),Z1413,Z1413⟩,⟨Z2217,(R (R Z6344 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u124 Z3100 124),(R (R Z7069 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z595,(R (R (R Z4585 u63 63) u100 100) u127 127),Z595,Z595⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z5607 u63 63) u127 127),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u109 Z2360 109),Z6508,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3464,Z7345,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R (R Z7412 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4670 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5724 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2459 u16 16) u46 46),Z6570,(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩⟩,⟨⟨(R Z189 u100 100),Z3767,(R (R Z7486 u16 16) u80 80),(R Z189 u100 100)⟩,⟨(R u20 Z1005 20),(R (R Z4875 u63 63) u127 127),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1924,Z6052,Z1924,Z1924⟩,⟨(R u49 Z2591 49),Z6773,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4080,(R Z7634 u88 88),(R Z350 u103 103)⟩,⟨(R u93 Z1287 93),Z5122,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z6242,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z2953 62),Z6860,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z508,(R (R Z4367 u63 63) u127 127),Z7762,Z508⟩,⟨(R u29 Z1477 29),(R Z5454 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2246,(R Z6402 u88 88),Z2246,Z2246⟩,⟨Z3318,Z7157,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R (R (R Z7433 u16 16) u80 80) u88 88),(R u1 Z36 1)⟩,⟨(R Z747 u16 16),(R Z4741 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1755,Z5802,Z1755,Z1755⟩,⟨(R u49 Z2492 49),Z6608,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z255,Z3847,(R Z7510 u88 88),Z255⟩,⟨Z1114,Z4959,Z1114,Z1114⟩,⟨Z1960,Z6102,Z1960,Z1960⟩,⟨Z2681,Z6793,Z2681,Z2681⟩⟩,⟨⟨(R Z378 u16 16),Z4146,(R Z7660 u88 88),(R Z378 u16 16)⟩,⟨Z1333,Z5173,Z1333,Z1333⟩,⟨(R Z2161 u46 46),(R (R Z6294 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3025 u27 27) u63 63),(R (R Z6933 u16 16) u80 80),(R (R Z3025 u27 27) u63 63),(R (R Z3025 u27 27) u63 63)⟩⟩,⟨⟨Z547,Z4446,Z7802,Z547⟩,⟨(R u93 Z1497 93),Z5489,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 Z2278 124),Z6436,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3353,(R (R Z7201 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3679,(R (R Z7451 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u20 Z894 20),(R Z4774 u100 100),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1815 u100 100),Z5978,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2514 113),Z6660,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z283,Z3877,Z7551,Z283⟩,⟨Z1149,(R (R Z5011 u63 63) u127 127),Z1149,Z1149⟩,⟨(R u39 Z1984 39),Z6140,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2773 120),(R Z6820 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4203,Z7688,(R u65 Z441 65)⟩,⟨(R u91 Z1391 91),Z5236,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2187,(R (R Z6321 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u124 Z3088 124),(R Z6976 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z575,Z4532,Z575,Z575⟩,⟨(R u93 Z1529 93),Z5554,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2319 109),(R Z6476 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3433,(R (R Z7299 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3729,(R (R Z7468 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z985 u84 84),Z4821,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1833,Z6012,Z1833,Z1833⟩,⟨(R u113 Z2550 113),(R Z6736 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z299,(R Z4011 u100 100),Z7590,Z299⟩,⟨Z1200,Z5066,Z1200,Z1200⟩,⟨Z2045,Z6192,Z2045,Z2045⟩,⟨(R u120 Z2878 120),Z6842,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z489,Z4320,Z7736,Z489⟩,⟨(R u20 Z1430 20),Z5278,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2224,Z6352,Z2224,Z2224⟩,⟨(R u124 Z3104 124),(R (R Z7073 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z605,Z4595,Z605,Z605⟩,⟨Z1624,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1624,Z1624⟩,⟨Z2382,Z6520,Z2382,Z2382⟩,⟨Z3495,Z7357,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R (R Z7420 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R (R Z694 u16 16) u46 46),(R (R Z4690 u63 63) u127 127),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5738,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2469,Z6578,Z2469,Z2469⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3794,Z7490,(R (R Z193 u84 84) u100 100)⟩,⟨(R u20 Z1009 20),Z4906,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1937,Z6062,Z1937,Z1937⟩,⟨(R u113 Z2605 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z354,Z4086,(R Z7638 u88 88),Z354⟩,⟨Z1307,Z5141,Z1307,Z1307⟩,⟨Z2136,Z6250,Z2136,Z2136⟩,⟨(R u124 Z2975 124),Z6864,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z512,Z4402,Z7771,Z512⟩,⟨(R u93 Z1485 93),Z5459,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2253,Z6410,Z2253,Z2253⟩,⟨Z3324,(R (R Z7189 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R (R Z7437 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z773 u80 80),Z4751,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1761 u100 100),(R (R Z5846 u63 63) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2496 49),Z6622,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z262,Z3852,Z7517,Z262⟩,⟨Z1119,Z4968,Z1119,Z1119⟩,⟨Z1965,(R (R Z6112 u16 16) u80 80),Z1965,Z1965⟩,⟨(R u113 Z2713 113),Z6801,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z386,(R Z4152 u100 100),(R Z7667 u88 88),Z386⟩,⟨Z1347,Z5208,Z1347,Z1347⟩,⟨Z2170,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2170,Z2170⟩,⟨(R u124 (R u91 Z3034 91) 124),(R (R Z6938 u16 16) u80 80),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4465 u63 63) u127 127),Z7822,(R u91 Z554 91)⟩,⟨(R u29 Z1501 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 Z2287 124),(R Z6452 u88 88),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3378,Z7224,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R (R Z7455 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z929,Z4799,Z929,Z929⟩,⟨Z1821,Z5986,Z1821,Z1821⟩,⟨(R u113 Z2518 113),Z6674,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z287,Z3887,(R Z7567 u88 88),Z287⟩,⟨Z1155,Z5023,Z1155,Z1155⟩,⟨(R u39 Z1999 39),Z6152,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u39 Z2803 39),(R Z6824 u88 88),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z460,Z4219,Z7696,Z460⟩,⟨(R u91 Z1403 91),Z5242,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2197,(R (R Z6328 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u124 Z3092 124),Z7009,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z585,(R (R Z4550 u63 63) u127 127),Z585,Z585⟩,⟨(R Z1552 u126 126),(R (R Z5571 u63 63) u127 127),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2323 109),(R Z6484 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,(R (R Z7305 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,(R (R Z7473 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u20 Z993 20),Z4829,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1837,Z6022,Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4023,Z7604,(R u39 Z310 39)⟩,⟨(R u20 Z1206 20),Z5089,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2071,Z6202,Z2071,Z2071⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6847,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z496,(R Z4332 u100 100),Z7741,Z496⟩,⟨(R u91 Z1445 91),(R (R Z5302 u63 63) u127 127),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2232,Z6360,Z2232,Z2232⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z7077 u16 16) u80 80),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R Z612 u80 80),Z4600,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1630 u16 16),(R (R Z5624 u63 63) u127 127),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6538,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3528,(R (R Z7398 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z27 65)⟩,⟨(R Z718 u80 80),(R (R Z4707 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1723,(R (R (R Z5760 u63 63) u100 100) u127 127),Z1723,Z1723⟩,⟨Z2478,Z6586,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z221 65),Z3813,Z7497,(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),Z4915,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1946 u46 46),Z6074,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2615 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z360,(R (R Z4117 u63 63) u127 127),(R Z7645 u88 88),Z360⟩,⟨Z1316,(R Z5148 u100 100),Z1316,Z1316⟩,⟨Z2146,Z6262,Z2146,Z2146⟩,⟨(R u124 Z2987 124),Z6875,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4420 u63 63) u127 127),Z7775,(R Z536 u27 27)⟩,⟨(R u93 Z1489 93),(R Z5467 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2265 u60 60),Z6418,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3331,(R (R Z7193 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,(R (R Z7443 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4758 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u39 Z1770 39),Z5958,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2506 113),Z6632,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z267,Z3857,Z7530,Z267⟩,⟨Z1140,(R (R Z4978 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1971,(R Z6122 u88 88),Z1971,Z1971⟩,⟨(R u62 Z2742 62),Z6807,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z402 u88 88),Z4168,(R Z7673 u88 88),(R Z402 u88 88)⟩,⟨Z1353,Z5213,Z1353,Z1353⟩,⟨Z2177,(R (R Z6308 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u124 Z3079 124),(R (R Z6942 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4514 u100 100),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 Z1505 29),Z5533,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2306 45),(R Z6460 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3397,Z7240,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3712,(R (R Z7459 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z933 u84 84),Z4804,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1825,Z5994,Z1825,Z1825⟩,⟨(R u49 Z2524 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z291,Z3978,(R Z7571 u88 88),Z291⟩,⟨Z1172,(R (R Z5041 u63 63) u127 127),Z1172,Z1172⟩,⟨(R u39 Z2031 39),(R (R Z6173 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6830,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z471,Z4235,Z7705,Z471⟩,⟨(R u91 Z1409 91),Z5261,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2209,(R (R Z6336 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u124 Z3096 124),Z7022,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4555 u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1567 29),Z5599,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2328 109),Z6498,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,Z7318,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3758,(R (R Z7478 u16 16) u80 80),(R u20 Z158 20)⟩,⟨(R u20 Z997 20),Z4850,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1842,Z6030,Z1842,Z1842⟩,⟨(R u113 Z2558 113),Z6757,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z329,(R (R Z4046 u63 63) u127 127),Z7613,Z329⟩,⟨(R u20 Z1213 20),Z5096,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2083,Z6212,Z2083,Z2083⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6851,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z500,Z4342,Z7745,Z500⟩,⟨(R u124 Z1452 124),(R (R Z5430 u63 63) u127 127),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2237,Z6374,Z2237,Z2237⟩,⟨Z3264,Z7088,Z3264,Z3264⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4618 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5642 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2412 109),Z6546,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3536,(R (R Z7403 u16 16) u80 80),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3553,(R (R Z7409 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4654,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5718,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2456 u46 46),Z6556,(R Z2456 u46 46),(R Z2456 u46 46)⟩⟩,⟨⟨Z172,Z3763,(R (R Z7483 u16 16) u80 80),Z172⟩,⟨(R u20 Z1002 20),(R Z4861 u100 100),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u109 Z1905 109),Z6046,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2586 49),Z6769,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z343,Z4064,Z7629,Z343⟩,⟨(R Z1278 u27 27),(R Z5117 u100 100),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 Z2110 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,Z6857,Z2942,Z2942⟩⟩,⟨⟨Z505,Z4352,Z7753,Z505⟩,⟨(R u29 Z1473 29),Z5437,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2242,Z6392,Z2242,Z2242⟩,⟨(R u124 Z3309 124),(R Z7111 u88 88),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z32 65)⟩,⟨Z724,Z4737,Z724,Z724⟩,⟨Z1735,(R (R (R Z5778 u63 63) u100 100) u127 127),Z1735,Z1735⟩,⟨(R Z2486 u80 80),Z6602,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z247,Z3830,(R Z7506 u88 88),Z247⟩,⟨Z1107,(R (R Z4936 u63 63) u127 127),Z1107,Z1107⟩,⟨Z1954,Z6086,Z1954,Z1954⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6790 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z374 u16 16),Z4132,(R Z7654 u88 88),(R Z374 u16 16)⟩,⟨Z1328,Z5159,Z1328,Z1328⟩,⟨(R Z2157 u46 46),Z6280,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R Z6902 u16 16) u80 80),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R u91 Z544 91),Z4435,Z7786,(R u91 Z544 91)⟩,⟨(R u93 Z1494 93),Z5476,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2272,Z6430,Z2272,Z2272⟩,⟨Z3340,(R (R Z7198 u16 16) u80 80),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3674,(R (R Z7448 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4770,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5972 u16 16) u80 80),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2511 113),Z6654,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z277,Z3874,Z7547,Z277⟩,⟨Z1146,(R Z5002 u100 100),Z1146,Z1146⟩,⟨Z1976,Z6132,Z1976,Z1976⟩,⟨(R u120 Z2764 120),Z6817,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4195,(R Z7684 u88 88),(R u1 Z408 1)⟩,⟨Z1358,(R Z5225 u100 100),Z1358,Z1358⟩,⟨Z2184,(R (R Z6316 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u124 Z3085 124),(R Z6971 u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z569,Z4520,Z569,Z569⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5544 u100 100),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2316 109),(R Z6470 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3422,(R (R Z7296 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,(R (R Z7464 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u91 Z979 91),(R Z4816 u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1830,Z6004,Z1830,Z1830⟩,⟨(R u49 Z2531 49),Z6725,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z296,Z3999,Z7580,Z296⟩,⟨(R Z1197 u88 88),Z5062,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2039 39),Z6184,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2872 120),Z6839,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z483,Z4316,Z7733,Z483⟩,⟨(R u20 Z1424 20),(R Z5270 u100 100),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2219,(R (R Z6346 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u124 Z3101 124),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z599,(R (R (R Z4587 u63 63) u100 100) u127 127),Z599,Z599⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5608 u100 100),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u109 Z2362 109),Z6510,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3465,Z7353,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R (R Z7415 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z671,(R (R Z4671 u63 63) u127 127),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5732,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2461 u16 16) u46 46),Z6572,(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3773,(R (R Z7487 u16 16) u80 80),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z1006 20),(R (R Z4888 u63 63) u127 127),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1930,(R Z6054 u88 88),Z1930,Z1930⟩,⟨(R u113 Z2602 113),Z6774,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4082 u100 100),(R Z7635 u88 88),(R Z351 u103 103)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R Z5126 u63 63) u127 127),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u109 Z2122 109),Z6244,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 Z2964 62),Z6861,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z509,(R (R Z4368 u63 63) u127 127),Z7767,Z509⟩,⟨(R u29 Z1480 29),Z5455,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2247,(R Z6404 u88 88),Z2247,Z2247⟩,⟨Z3319,(R (R Z7173 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R (R Z7434 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z748 u16 16),Z4742,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1756,(R (R Z5806 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u49 Z2493 49),Z6610,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z256,Z3848,(R Z7511 u88 88),Z256⟩,⟨Z1116,Z4960,Z1116,Z1116⟩,⟨Z1961,Z6106,Z1961,Z1961⟩,⟨(R u49 Z2682 49),(R Z6794 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4147,(R Z7661 u88 88),(R Z379 u16 16)⟩,⟨Z1335,(R (R Z5177 u63 63) u127 127),Z1335,Z1335⟩,⟨(R Z2162 u46 46),(R (R Z6296 u16 16) u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3028 124),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u91 Z548 91),Z4450,Z7803,(R u91 Z548 91)⟩,⟨(R u93 Z1498 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u124 Z2280 124),Z6438,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3359,Z7202,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R (R Z7452 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z908,Z4775,Z908,Z908⟩,⟨(R Z1817 u103 103),Z5980,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2515 113),Z6664,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z284,Z3878,Z7552,Z284⟩,⟨Z1151,(R Z5014 u100 100),Z1151,Z1151⟩,⟨(R u39 Z1987 39),Z6144,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2776 120),(R Z6821 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4211,Z7689,(R u65 Z447 65)⟩,⟨(R u91 Z1394 91),(R Z5237 u100 100),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2188,(R (R Z6322 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u124 Z3089 124),Z6986,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z579,Z4534,Z579,Z579⟩,⟨(R u93 Z1531 93),(R (R Z5558 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2320 109),(R Z6478 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3434,(R (R Z7300 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R (R Z7469 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u20 Z990 20),(R (R Z4825 u63 63) u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1834,Z6014,Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z6738,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z4015,Z7591,Z300⟩,⟨(R u20 Z1202 20),Z5067,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2048,Z6196,Z2048,Z2048⟩,⟨(R u120 Z2880 120),Z6843,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z491,Z4326,Z7738,Z491⟩,⟨(R u91 Z1440 91),Z5279,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2229,(R Z6354 u88 88),Z2229,Z2229⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7074 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z606,Z4596,Z606,Z606⟩,⟨(R Z1627 u16 16),Z5618,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2383 45),Z6524,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3506,Z7362,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R (R Z7421 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R (R Z695 u16 16) u46 46),(R (R Z4691 u63 63) u127 127),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5742 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2472,Z6580,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z195 1),Z3799,Z7494,(R u1 Z195 1)⟩,⟨(R u20 Z1010 20),Z4910,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1940,Z6066,Z1940,Z1940⟩,⟨(R u113 Z2612 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z356,Z4087,(R Z7642 u88 88),Z356⟩,⟨Z1310,Z5142,Z1310,Z1310⟩,⟨Z2138,Z6252,Z2138,Z2138⟩,⟨(R u124 Z2976 124),Z6868,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z519,Z4403,Z7772,Z519⟩,⟨(R u93 Z1486 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2255,Z6412,Z2255,Z2255⟩,⟨Z3325,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R (R Z7438 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z774 u80 80),Z4754,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1762 u100 100),(R (R Z5856 u63 63) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2499 49),Z6626,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z263,Z3854,Z7521,Z263⟩,⟨Z1121,(R Z4969 u100 100),Z1121,Z1121⟩,⟨Z1967,Z6114,Z1967,Z1967⟩,⟨(R u113 Z2719 113),Z6803,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z392,Z4156,(R Z7668 u88 88),Z392⟩,⟨Z1348,Z5209,Z1348,Z1348⟩,⟨Z2171,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2171,Z2171⟩,⟨(R u124 (R u91 Z3035 91) 124),(R (R Z6939 u16 16) u80 80),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4466 u63 63) u127 127),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1502 29),Z5510,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2290 u100 100),(R Z6454 u88 88),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3392,(R Z7237 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R (R Z7456 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z930 u84 84),Z4800,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1822,Z5988,Z1822,Z1822⟩,⟨(R u113 Z2519 113),Z6676,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z288,(R (R Z3970 u63 63) u127 127),(R Z7568 u88 88),Z288⟩,⟨Z1158,(R (R Z5028 u63 63) u127 127),Z1158,Z1158⟩,⟨(R u39 Z2001 39),Z6154,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u39 Z2806 39),(R Z6826 u88 88),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z465,Z4226,Z7697,Z465⟩,⟨(R u91 Z1406 91),(R (R Z5246 u63 63) u127 127),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2198,(R (R Z6330 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u124 Z3093 124),Z7011,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4551 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1553,(R (R Z5576 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u109 Z2324 109),(R Z6486 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,(R (R Z7306 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R (R Z7474 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u20 Z994 20),Z4831,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1838,Z6024,Z1838,Z1838⟩,⟨(R u113 Z2555 113),Z6754,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z314,Z4027,Z7605,Z314⟩,⟨(R u20 Z1207 20),Z5091,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u120 Z2072 120),Z6206,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6848,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z497,Z4333,Z7742,Z497⟩,⟨(R u124 (R u91 Z1446 91) 124),(R (R Z5306 u63 63) u127 127),(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨Z2233,Z6362,Z2233,Z2233⟩,⟨(R u62 (R (R Z3181 u46 46) u61 61) 62),(R (R Z7078 u16 16) u80 80),(R u62 (R (R Z3181 u46 46) u61 61) 62),(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z613 u80 80),Z4602,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1631 u16 16),Z5632,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u45 Z2395 45),Z6540,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3531,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z28 65)⟩,⟨(R Z719 u80 80),(R (R Z4708 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1729,(R Z5768 u100 100),Z1729,Z1729⟩,⟨Z2482,Z6588,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z227 65),Z3814,Z7498,(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),Z4916,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1948 u46 46),Z6078,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u113 Z2616 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z363,(R (R Z4118 u63 63) u127 127),(R Z7646 u88 88),Z363⟩,⟨Z1321,(R Z5150 u100 100),Z1321,Z1321⟩,⟨Z2150,Z6268,Z2150,Z2150⟩,⟨(R u124 Z2988 124),Z6877,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z539,Z4426,Z7776,Z539⟩,⟨(R u93 Z1490 93),(R Z5468 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2266 u60 60),Z6420,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3333,(R (R Z7194 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R (R Z7444 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4759,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u39 Z1782 39),Z5960,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2507 113),Z6638,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z270,Z3861,Z7532,Z270⟩,⟨(R Z1142 u88 88),Z4980,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1972,(R Z6124 u88 88),Z1972,Z1972⟩,⟨(R u62 Z2751 62),Z6808,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4186 u63 63) u127 127),(R Z7674 u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1354,Z5215,Z1354,Z1354⟩,⟨Z2179,(R (R Z6309 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u124 Z3080 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z560,(R Z4515 u100 100),Z560,Z560⟩,⟨(R u29 Z1506 29),Z5535,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6462 u88 88),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3399,Z7249,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R (R Z7460 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z934,Z4806,Z934,Z934⟩,⟨Z1826,Z5996,Z1826,Z1826⟩,⟨(R u49 Z2525 49),Z6720,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z292,Z3983,(R Z7572 u88 88),Z292⟩,⟨Z1187,(R (R Z5046 u63 63) u127 127),Z1187,Z1187⟩,⟨(R u39 Z2032 39),(R (R Z6174 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2867 120),Z6831,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z472,(R (R Z4250 u63 63) u127 127),Z7706,Z472⟩,⟨(R u91 Z1410 91),Z5262,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2210,(R (R Z6337 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u124 Z3097 124),Z7024,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4556 u100 100),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5601,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u109 Z2356 109),Z6500,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,(R Z7332 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z159,Z3759,(R (R Z7479 u16 16) u80 80),Z159⟩,⟨(R u20 Z998 20),Z4852,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1844,Z6032,Z1844,Z1844⟩,⟨(R u49 Z2576 49),Z6758,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z331,(R (R Z4047 u63 63) u127 127),Z7614,Z331⟩,⟨Z1215,(R (R Z5101 u63 63) u127 127),Z1215,Z1215⟩,⟨(R u45 Z2084 45),Z6218,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2893,Z6853,Z2893,Z2893⟩⟩,⟨⟨Z501,Z4343,Z7746,Z501⟩,⟨(R u124 Z1455 124),Z5432,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2238,Z6378,Z2238,Z2238⟩,⟨(R u62 Z3280 62),Z7100,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4619 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1654 u88 88),(R (R Z5646 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2421 109),Z6548,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3540,(R (R Z7405 u16 16) u80 80),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3559,(R (R Z7410 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4655,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1659,Z5719,Z1659,Z1659⟩,⟨(R (R Z2457 u16 16) u46 46),Z6560,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z178,Z3764,(R (R Z7484 u16 16) u80 80),Z178⟩,⟨(R u20 Z1003 20),(R Z4863 u100 100),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u109 Z1906 109),Z6048,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),Z6770,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4070,Z7631,(R Z348 u103 103)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5118,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u109 Z2115 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,Z6858,Z2946,Z2946⟩⟩,⟨⟨Z506,(R (R Z4365 u63 63) u127 127),Z7754,Z506⟩,⟨(R u29 Z1474 29),Z5438,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2243,Z6394,Z2243,Z2243⟩,⟨(R u120 Z3310 120),(R Z7117 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z34 65)⟩,⟨(R Z745 u16 16),Z4738,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1736,(R (R (R Z5782 u63 63) u100 100) u127 127),Z1736,Z1736⟩,⟨(R Z2487 u80 80),Z6604,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z249,Z3842,(R Z7507 u88 88),Z249⟩,⟨Z1108,Z4955,Z1108,Z1108⟩,⟨Z1956,Z6088,Z1956,Z1956⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z6791 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R Z375 u16 16),Z4134,(R Z7655 u88 88),(R Z375 u16 16)⟩,⟨Z1330,(R (R Z5164 u63 63) u127 127),Z1330,Z1330⟩,⟨(R Z2158 u46 46),Z6284,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R (R Z3021 u27 27) u60 60) u63 63),(R (R Z6917 u16 16) u80 80),(R (R (R Z3021 u27 27) u60 60) u63 63),(R (R (R Z3021 u27 27) u60 60) u63 63)⟩⟩,⟨⟨Z545,Z4436,Z7797,Z545⟩,⟨(R u93 Z1495 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 Z2274 124),Z6432,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3351,(R (R Z7199 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R (R Z7449 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4771,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5974,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2512 113),Z6656,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z281,Z3875,Z7548,Z281⟩,⟨(R Z1147 u88 88),Z5005,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1981 39),Z6136,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2770,(R Z6818 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),Z4196,(R Z7686 u88 88),(R u65 Z434 65)⟩,⟨Z1359,Z5229,Z1359,Z1359⟩,⟨Z2185,(R (R Z6318 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u124 Z3086 124),(R Z6974 u88 88),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z573,Z4527,Z573,Z573⟩,⟨(R u93 Z1527 93),(R Z5545 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2317 109),(R Z6472 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3424,(R (R Z7297 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3725,(R (R Z7466 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u91 Z980 91),Z4817,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1831,Z6006,Z1831,Z1831⟩,⟨(R u49 Z2532 49),Z6730,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z297,Z4006,Z7582,Z297⟩,⟨(R Z1198 u88 88),(R Z5063 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2041,(R Z6188 u88 88),Z2041,Z2041⟩,⟨(R u120 Z2874 120),Z6840,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z486,Z4318,Z7734,Z486⟩,⟨Z1425,(R Z5271 u100 100),Z1425,Z1425⟩,⟨Z2220,(R (R Z6348 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u124 Z3102 124),(R (R Z7071 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z600,(R (R (R Z4588 u63 63) u100 100) u127 127),Z600,Z600⟩,⟨(R u93 Z1593 93),(R Z5610 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2364 109),Z6512,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3467,Z7354,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R (R Z7417 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z688,(R (R Z4672 u63 63) u127 127),Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5733,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2466,Z6574,Z2466,Z2466⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3774,(R (R Z7488 u16 16) u80 80),(R (R Z191 u84 84) u100 100)⟩,⟨(R u20 Z1007 20),(R (R Z4893 u63 63) u127 127),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1934,(R Z6056 u88 88),Z1934,Z1934⟩,⟨(R u113 Z2603 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4083 u100 100),(R Z7636 u88 88),(R Z352 u103 103)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5138 u100 100),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u109 Z2128 109),(R Z6246 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 Z2965 62),Z6862,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z510,Z4378,Z7769,Z510⟩,⟨(R (R u29 Z1483 29) u61 61),Z5457,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2249,Z6406,Z2249,Z2249⟩,⟨Z3320,Z7180,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R (R Z7435 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z771 u80 80),Z4744,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1759 u100 100),(R (R Z5810 u63 63) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2494 49),Z6614,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z258,Z3849,Z7515,Z258⟩,⟨Z1117,Z4961,Z1117,Z1117⟩,⟨Z1962,Z6108,Z1962,Z1962⟩,⟨(R u49 Z2687 49),Z6795,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z380,Z4148,(R Z7662 u88 88),Z380⟩,⟨Z1341,(R (R Z5182 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2164,(R (R Z6298 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u124 (R u91 Z3029 91) 124),(R (R Z6935 u16 16) u80 80),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨(R u91 Z550 91),Z4451,Z7807,(R u91 Z550 91)⟩,⟨(R u93 Z1499 93),Z5494,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2281,Z6440,Z2281,Z2281⟩,⟨Z3373,Z7212,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,(R (R Z7453 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z926,Z4777,Z926,Z926⟩,⟨Z1819,(R Z5982 u88 88),Z1819,Z1819⟩,⟨(R u113 Z2516 113),Z6668,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z285,Z3879,Z7556,Z285⟩,⟨Z1152,(R Z5015 u100 100),Z1152,Z1152⟩,⟨(R u39 Z1996 39),Z6146,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2785 u126 126),(R Z6822 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z455,Z4212,Z7690,Z455⟩,⟨(R u91 Z1395 91),Z5238,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2189,(R (R Z6324 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u124 Z3090 124),Z6987,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z580,Z4535,Z580,Z580⟩,⟨(R u93 Z1532 93),Z5566,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2321 109),(R Z6480 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3439,(R (R Z7301 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R (R Z7470 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u20 Z991 20),Z4827,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1835,Z6016,Z1835,Z1835⟩,⟨(R u113 Z2552 113),Z6741,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z308,Z4016,Z7596,Z308⟩,⟨Z1203,(R (R Z5072 u63 63) u127 127),Z1203,Z1203⟩,⟨(R Z2056 u56 56),Z6198,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2883 120),Z6845,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z492,Z4327,Z7739,Z492⟩,⟨(R u91 Z1442 91),(R (R Z5284 u63 63) u127 127),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2230,(R Z6356 u88 88),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7075 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z607,Z4597,Z607,Z607⟩,⟨Z1628,Z5619,Z1628,Z1628⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6534,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3512,Z7364,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R (R Z7422 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z714,(R (R Z4692 u63 63) u127 127),Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5746 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2473,Z6582,Z2473,Z2473⟩⟩,⟨⟨(R u1 Z200 1),Z3810,Z7495,(R u1 Z200 1)⟩,⟨(R u29 Z1044 29),(R Z4911 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z6068,Z1943,Z1943⟩,⟨(R u113 Z2613 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z357,Z4088,(R Z7643 u88 88),Z357⟩,⟨Z1311,Z5143,Z1311,Z1311⟩,⟨Z2144,Z6256,Z2144,Z2144⟩,⟨Z2982,Z6869,Z2982,Z2982⟩⟩,⟨⟨Z525,(R (R Z4418 u63 63) u127 127),Z7773,Z525⟩,⟨(R u93 Z1487 93),(R Z5464 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2257,Z6414,Z2257,Z2257⟩,⟨Z3326,(R (R Z7191 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R (R Z7440 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z776,Z4755,Z776,Z776⟩,⟨Z1763,Z5954,Z1763,Z1763⟩,⟨(R u49 Z2500 49),Z6628,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z264,Z3855,Z7524,Z264⟩,⟨Z1138,Z4972,Z1138,Z1138⟩,⟨Z1968,Z6118,Z1968,Z1968⟩,⟨Z2731,Z6805,Z2731,Z2731⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4162,(R Z7669 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1350,Z5211,Z1350,Z1350⟩,⟨Z2175,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2175,Z2175⟩,⟨(R u91 Z3041 91),(R (R Z6940 u16 16) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z556,(R (R Z4467 u63 63) u127 127),Z556,Z556⟩,⟨(R u29 Z1503 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2302 45),(R Z6456 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3393,Z7238,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R (R Z7457 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z931 u84 84),Z4802,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1823,Z5990,Z1823,Z1823⟩,⟨(R u113 Z2521 113),Z6690,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z289,Z3974,(R Z7569 u88 88),Z289⟩,⟨Z1167,Z5036,Z1167,Z1167⟩,⟨(R u39 Z2002 39),Z6156,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2817 120),(R Z6828 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z466,Z4227,Z7698,Z466⟩,⟨(R u91 Z1407 91),(R Z5258 u100 100),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2199,(R (R Z6332 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u124 Z3094 124),Z7016,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4552 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5580 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2325 109),Z6494,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3455,Z7311,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z139,Z3741,(R (R Z7475 u16 16) u80 80),Z139⟩,⟨(R u20 Z995 20),(R (R Z4837 u63 63) u127 127),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1839,Z6026,Z1839,Z1839⟩,⟨(R u113 Z2556 113),Z6755,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4031,Z7611,(R u39 Z320 39)⟩,⟨Z1209,(R Z5092 u100 100),Z1209,Z1209⟩,⟨(R u120 Z2076 120),Z6208,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6849,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z498,Z4334,Z7743,Z498⟩,⟨(R u124 (R u91 Z1449 91) 124),Z5420,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨Z2235,Z6366,Z2235,Z2235⟩,⟨(R u62 (R (R Z3182 u46 46) u61 61) 62),(R (R Z7080 u16 16) u80 80),(R u62 (R (R Z3182 u46 46) u61 61) 62),(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z614 u80 80),Z4603,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1632 u16 16),Z5633,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6542,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3533,(R (R Z7400 u16 16) u80 80),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3618,(R (R (R Z7426 u16 16) u80 80) u88 88),(R u65 Z29 65)⟩,⟨(R Z720 u80 80),Z4733,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1730,(R Z5769 u100 100),Z1730,Z1730⟩,⟨(R Z2483 u80 80),Z6590,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,Z7500,(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),(R (R Z4920 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1949 u46 46),Z6080,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u113 Z2617 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z365,(R (R Z4119 u63 63) u127 127),(R Z7651 u88 88),Z365⟩,⟨Z1322,(R Z5151 u100 100),Z1322,Z1322⟩,⟨Z2151,Z6270,Z2151,Z2151⟩,⟨Z2992,Z6880,Z2992,Z2992⟩⟩,⟨⟨(R u91 Z541 91),Z4427,Z7777,(R u91 Z541 91)⟩,⟨(R u93 Z1491 93),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2268 u60 60),Z6424,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3335,(R (R Z7195 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R (R Z7445 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4761,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u39 Z1783 39),Z5964,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2508 113),Z6644,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z273,Z3866,Z7537,Z273⟩,⟨(R Z1143 u88 88),(R Z4981 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1973,Z6126,Z1973,Z1973⟩,⟨(R u62 Z2754 62),Z6810,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4187 u63 63) u127 127),(R Z7675 u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1355,Z5216,Z1355,Z1355⟩,⟨Z2180,(R (R Z6310 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u124 Z3081 124),Z6948,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z565,(R Z4516 u100 100),Z565,Z565⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5537,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2313 109),(R Z6464 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3413,Z7257,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R (R Z7461 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z936,Z4808,Z936,Z936⟩,⟨Z1827,Z5998,Z1827,Z1827⟩,⟨(R u49 Z2527 49),Z6721,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z293,Z3991,(R Z7575 u88 88),Z293⟩,⟨Z1193,(R (R Z5050 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u39 Z2034 39),(R (R Z6176 u16 16) u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2868 120),Z6832,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z475,(R (R Z4251 u63 63) u127 127),Z7711,Z475⟩,⟨(R u91 Z1411 91),Z5263,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2211,(R (R Z6340 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u124 Z3098 124),Z7026,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z593,(R Z4562 u100 100),Z593,Z593⟩,⟨(R u93 Z1581 93),Z5602,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2357 109),Z6502,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3462,(R Z7342 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3760,(R (R Z7480 u16 16) u80 80),(R u20 Z160 20)⟩,⟨(R u20 Z999 20),Z4854,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1871,Z6034,Z1871,Z1871⟩,⟨(R u49 Z2577 49),Z6759,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z332,(R (R Z4048 u63 63) u127 127),Z7617,Z332⟩,⟨(R u20 Z1218 20),Z5104,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u45 Z2089 45),Z6220,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u49 Z2895 49),Z6854,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z502,Z4348,Z7747,Z502⟩,⟨(R u124 Z1458 124),(R Z5433 u100 100),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2239,Z6382,Z2239,Z2239⟩,⟨(R (R (R Z3289 u56 56) u60 60) u63 63),Z7106,(R (R (R Z3289 u56 56) u60 60) u63 63),(R (R (R Z3289 u56 56) u60 60) u63 63)⟩⟩,⟨⟨Z618,(R (R Z4620 u63 63) u127 127),Z618,Z618⟩,⟨(R Z1655 u80 80),(R Z5708 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6550,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3542,(R (R Z7406 u16 16) u80 80),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39110 ok39110)
