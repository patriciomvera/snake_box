import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s32189 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408193) (lf 155653) (lf 155653)) (node (lf 1044928033423917192) (lf 1135024764781297750) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679437) (lf 1116987273641574444) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 1130534364192292972) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2885804043) (lf 3424633) (lf 2885804043) (lf 2885804043)) (node (lf 16308953267) (lf 139649520484396) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269854716052) (lf 9371954901322555981888) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 139104664576213) (lf 7674674287159932289060) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161207443) (lf 15033172003) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297269) (lf 138555109113976) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321741) (lf 738675560569667598) (lf 6510321741) (lf 6510321741)) (node (lf 16712130745) (lf 8781695132953935151192) (lf 16712130745) (lf 16712130745))) (node (node (lf 1581215) (lf 1116999921515298860) (lf 1581215) (lf 1581215)) (node (lf 8523341855) (lf 7822284265248361283614) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 1130512370469748792) (lf 1990891) (lf 1990891)) (lf 3482023))) (node (node (node (lf 1335435) (lf 3162451) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 100066027552796) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806791) (lf 9150404811357684154414) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438324303) (lf 1044909887320522760) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10537246853) (lf 3539327) (lf 10537246853) (lf 10537246853)) (node (lf 101716973740181) (lf 116560312827956) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164759) (lf 9150593984532266614870) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298276040562678857908) (lf 936839987327434790) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 954848892909928580) (lf 878288799225069596) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 417835) (lf 8264916049926136627228) (lf 417835) (lf 417835)) (node (lf 16980353181) (lf 1130538755930636302) (lf 16980353181) (lf 16980353181)) (lf 1040507)) (node (node (lf 29140078338053) (lf 918833285130903604) (lf 29140078338053) (lf 29140078338053)) (node (lf 581699) (lf 1008900885806055468) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 138003205521476) (lf 6778560549) (lf 6778560549)) (lf 3277077))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 112160789856286) (lf 1433647) (lf 1433647)) (node (lf 1843409) (lf 9297978767246163886132) (lf 1843409) (lf 1843409)) (node (lf 16040960209) (lf 6789077436038792790028) (lf 16040960209) (lf 16040960209))) (node (node (lf 43433863667727) (lf 13087637548) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424645268) (lf 12885540928) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120901717) (lf 1130504670667014152) (lf 8120901717) (lf 8120901717)) (node (lf 136905775308983) (lf 8560262128882793775160) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118208171532423) (lf 819744752982736926) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056347) (lf 9298023790048298139676) (lf 2056347) (lf 2056347)) (node (lf 14967038111) (lf 1130531059885998102) (lf 14967038111) (lf 14967038111)) (lf 14093884496544365527102)) (node (node (lf 8412490009117514285188) (lf 105558351306816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 126458200121538) (lf 1144013272673927220) (lf 126458200121538) (lf 126458200121538)) (node (lf 7986798631) (lf 1130531063107223622) (lf 7986798631) (lf 7986798631)) (lf 3490079))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (node (lf 1071952929991475342) (lf 14362673238) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972369429) (lf 8265060184905422045248) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662515) (lf 936826793187901454) (lf 16443662515) (lf 16443662515))) (node (node (lf 1712271) (lf 13087801408) (lf 1712271) (lf 1712271)) (node (lf 135801968418967) (lf 15033172046) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810643) (lf 1107970729612066824) (lf 1810643) (lf 1810643)) (node (lf 66528440393817) (lf 7969930297422576746566) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10478164998020038606868) (lf 100066833752118) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 1144006674933071902) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 1130504672680280102) (lf 843877) (lf 843877)) (lf 2040033)) (node (node (lf 127005338427527) (lf 1144026468625399884) (lf 127005338427527) (lf 127005338427527)) (node (lf 7047094341) (lf 1144050656069271672) (lf 7047094341) (lf 7047094341)) (node (lf 15638257833) (lf 1130534362313244752) (lf 15638257833) (lf 15638257833)) (lf 3244337)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 1135030262339436640) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 9150539918246993887276) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726061) (lf 7305541231908302716936) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 112161863598126) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106488855) (lf 963886874261880910) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028021) (lf 1044925280483311652) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46731190509587) (lf 16643981347) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115288703145) (lf 7526983236581629083676) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820701) (lf 85221681168398) (lf 6241820701) (lf 6241820701)) (lf 16712114409)) (node (node (lf 1843393) (lf 864786796906020910) (lf 1843393) (lf 1843393)) (node (lf 12819292319) (lf 963857187447881758) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 1130531062167699512) (lf 1990819) (lf 1990819)) (lf 3178761))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 116558702215196) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556239) (lf 918829986730311726) (lf 61028197556239) (lf 61028197556239)) (node (lf 61029808201775) (lf 7674737322161552801800) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 13758603405) (lf 10469531676) (lf 13758603405) (lf 13758603405)) (node (lf 134702859493557) (lf 138550545711156) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061571222) (lf 9372063005305799114848) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827109511255) (lf 8560181054193896308774) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1237015) (lf 878296495806578716) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 783712102304301084) (lf 1548459) (lf 1548459)) (node (lf 6510338127) (lf 85222083821588) (lf 6510338127) (lf 6510338127)) (lf 2056427)) (node (node (lf 10773348927598900822020) (lf 878307492667850806) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 918829992770109486) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 138004547862596) (lf 16443613413) (lf 16443613413)) (lf 3211543))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 3154436111) (lf 123155906297886) (lf 3154436111) (lf 3154436111)) (node (lf 5704933395) (lf 8265060178308352278580) (lf 5704933395) (lf 5704933395)) (node (lf 1941737) (lf 972854491232108556) (lf 1941737) (lf 1941737))) (node (node (lf 10671480971) (lf 13087653934) (lf 10671480971) (lf 10671480971)) (node (lf 31339772698647) (lf 136352327729216) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866687700) (lf 1130512367248523272) (lf 123159866687700) (lf 123159866687700)) (node (lf 140204310323415) (lf 1062958370958917700) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963857191810515078) (lf 918841536971112478) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575917) (lf 963856087936253980) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 1130504672546062372) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9408965512754617893054)) (node (node (lf 10846928735012479320070) (lf 1135014321366990912) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035945575395639430) (lf 1135012670488936512) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1130534361642156102) (lf 15638257863) (lf 15638257863)) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3211631) (lf 11208351879) (lf 11208351879)) (node (lf 4362461229) (lf 17047027838) (lf 4362461229) (lf 4362461229)) (node (lf 64327403610133) (lf 1116998268757852224) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 8560181040999756775438) (lf 2007157) (lf 2007157))) (node (node (lf 1712265) (lf 13691805772) (lf 1712265) (lf 1712265)) (node (lf 9076653869361651925142) (lf 117661971955796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 1130493675819008012) (lf 1827027) (lf 1827027)) (node (lf 66528440164409) (lf 8560262136579375169606) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 8117414155484147122316) (lf 139649252352126) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 9371720695450234617886) (lf 16980091037) (lf 16980091037)) (node (lf 876611) (lf 1130512369261789222) (lf 876611) (lf 876611)) (lf 3162371)) (node (node (lf 8486322024707295297670) (lf 117660831105102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7046995977) (lf 9371729710346070769708) (lf 7046995977) (lf 7046995977)) (node (lf 1117020816129425576) (lf 1044953871208480856) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 1144050657881211000) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323533) (lf 9371954890327439704108) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 7305649318299359805448) (lf 15906676909) (lf 15906676909))) (node (node (lf 42334217805837) (lf 3506557) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864357) (lf 123156980039726) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 1135024762163740750) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461525) (lf 7969930278730879074340) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99516339626131) (lf 16912449571) (lf 99516339626131) (lf 99516339626131)) (node (lf 1116998273120780456) (lf 783718704608559132) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15101305045) (lf 1130512367651176462) (lf 15101305045) (lf 15101305045)) (lf 136905641238713)) (node (node (lf 319523) (lf 95668451000366) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 9150593953745941037086) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 1130538758749208632) (lf 7852597349) (lf 7852597349)) (lf 3178765))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884133) (lf 138548935098396) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465358) (lf 1144009971320078382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 8781541966586139164680) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552835717) (lf 10603749406) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915996881045) (lf 12214452278) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 1130481580922486792) (lf 1777753) (lf 1777753)) (node (lf 69826975162423) (lf 891813885987291192) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 47832447049751) (lf 878307490923020316) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 810733700068573212) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 1130531059751780372) (lf 8523604055) (lf 8523604055)) (lf 14020088513050138345532)) (node (node (lf 99517145063557) (lf 1116992774085738550) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412128261) (lf 1116988376374771758) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 138005219033156) (lf 1892455) (lf 1892455)) (lf 3375389))) (node (node (node (lf 4764803079) (lf 3228003) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810447) (lf 11544100908) (lf 61026049810447) (lf 61026049810447)) (node (lf 14430150867) (lf 9298276004821570879540) (lf 14430150867) (lf 14430150867)) (node (lf 130857723298000) (lf 8707800028486463782924) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 11745353871) (lf 13087703092) (lf 11745353871) (lf 11745353871)) (node (lf 65424633159703) (lf 116561923440716) (lf 65424633159703) (lf 65424633159703)) (node (lf 136354476007636) (lf 1130522262853320712) (lf 136354476007636) (lf 136354476007636)) (node (lf 9372063017957968363734) (lf 1062963868517138500) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1269787) (lf 1008895937332641822) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 9298113862040845713436) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457315920) (lf 1130512369127571492) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 2089209)) (node (node (lf 88859811120685952352403462) (lf 954875276826345539) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4765294601) (lf 123156577386574) (lf 4765294601) (lf 4765294601)) (node (lf 16040911015) (lf 972891879123910736) (lf 16040911015) (lf 16040911015)) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3178869) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 105564659515436) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 9150539929242110165056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867093) (lf 7674584206371291693076) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 1597518) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 139652204838996) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 891797947766325260) (lf 1728715) (lf 1728715)) (node (lf 66527500640313) (lf 9076843028238220197958) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86441664369572064459407374) (lf 878307491996762156) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 8264925058224903012382) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1044926383417786406) (lf 1892581) (lf 1892581)) (lf 3227907)) (node (node (lf 101716168335497) (lf 138551552344142) (lf 101716168335497) (lf 101716168335497)) (node (lf 7047159817) (lf 864785691690139692) (lf 7047159817) (lf 7047159817)) (node (lf 16040960235) (lf 1130538760896692312) (lf 16040960235) (lf 16040960235)) (lf 3211577)))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 11275567132) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 9371756733043346669614) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 7305739390291907379208) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988683) (lf 3408255) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025198314593337380) (lf 100067638165556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215052822) (lf 1144052852273938510) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9298276040563618513108) (lf 9002947946860493013028) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117108525670533) (lf 17046683683) (lf 117108525670533) (lf 117108525670533)) (node (lf 1007677) (lf 1008898685977493532) (lf 1007677) (lf 1007677)) (node (lf 16980353237) (lf 1130531059349127182) (lf 16980353237) (lf 16980353237)) (lf 16711884985)) (node (node (lf 1368227) (lf 1116988376039227438) (lf 1368227) (lf 1368227)) (node (lf 1581245) (lf 810742502201393196) (lf 1581245) (lf 1581245)) (node (lf 7315693637) (lf 138002668585028) (lf 7315693637) (lf 7315693637)) (lf 3162383))) (node (node (node (lf 4630683653) (lf 3440987) (lf 4630683653) (lf 4630683653)) (node (lf 1062944631225090188) (lf 95668115193886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223439) (lf 9372062977818008420398) (lf 6510223439) (lf 6510223439)) (node (lf 140203773452463) (lf 8781587002582412951560) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 25840603750411) (lf 1597608) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424759972) (lf 136351656640566) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769431) (lf 738675560167014408) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775538391) (lf 7674737348549831868472) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100615985488019) (lf 1144021518205829148) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466523) (lf 9297978754052024352796) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 137998776172566) (lf 8523603999) (lf 8523603999)) (lf 2089087)) (node (node (lf 125906229502117) (lf 1144014371850010678) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 864790095776448564) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274535) (lf 1130517868967493702) (lf 7047274535) (lf 7047274535)) (lf 3522845))) (node (node (node (lf 2617434119) (lf 3178857) (lf 2617434119) (lf 2617434119)) (node (lf 105015105872015) (lf 12886278208) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1008906378532208694) (lf 14430134419) (lf 14430134419)) (node (lf 7852679219) (lf 7674584203072756809742) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171597) (lf 13087719478) (lf 1171597) (lf 1171597)) (node (lf 101717107859607) (lf 138552156323916) (lf 101717107859607) (lf 101717107859607)) (node (lf 778323) (lf 1130533257969762312) (lf 778323) (lf 778323)) (node (lf 9372063017957162926262) (lf 1062968266563715140) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1302683) (lf 1144003926154002462) (lf 1302683) (lf 1302683)) (node (lf 8389107741) (lf 9371954881531346681884) (lf 8389107741) (lf 8389107741)) (node (lf 15101272273) (lf 1130533259848810532) (lf 15101272273) (lf 15101272273)) (lf 2072825)) (node (node (lf 100616656707719) (lf 1117004865827602499) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047159879) (lf 1117015864165466208) (lf 7047159879) (lf 7047159879)) (node (lf 9076870068535266164902) (lf 1130531063778312272) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195179))) (node (node (node (lf 11342520455) (lf 3252619) (lf 11342520455) (lf 11342520455)) (node (lf 12282405043) (lf 117659287601196) (lf 12282405043) (lf 12282405043)) (node (lf 990910679573217428) (lf 9298122889031309770816) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 68727329169461) (lf 7674584207470803320854) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 14362001443) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 139652339056726) (lf 66524816023605) (lf 66524816023605)) (node (lf 1663131) (lf 1130531059214909452) (lf 1663131) (lf 1663131)) (node (lf 16712130805) (lf 9002983999846767853648) (lf 16712130805) (lf 16712130805))) (node (node (lf 14966841503) (lf 94568939372588) (lf 14966841503) (lf 14966841503)) (node (lf 4228309023) (lf 9371756724247253647390) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 1130534359494672422) (lf 1925351) (lf 1925351)) (lf 3326211)) (node (node (lf 128104447385737) (lf 1135023667417153620) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 8265060173910305767468) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478797) (lf 1130534363923857512) (lf 68726792478797) (lf 68726792478797)) (lf 3506491))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 548869) (lf 548869)) (node (lf 1044936279962468488) (lf 1135024766928781398) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928820162629) (lf 1135001672419491884) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 1130538762373087342) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5033287691) (lf 3449251) (lf 5033287691) (lf 5033287691)) (node (lf 16308920467) (lf 98967723868206) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 9372062987713613070400) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 891802890871013412) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7748434236364146507923) (lf 15033720928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719529) (lf 139654620758136) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389402717) (lf 747682759824424974) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456473) (lf 9003056061838852423768) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1843359) (lf 1135001675037114412) (lf 1843359) (lf 1843359)) (node (lf 12953575607) (lf 7822338308443889827870) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 936849887965347896) (lf 1925315) (lf 1925315)) (lf 3514795))) (node (node (node (lf 1597579) (lf 3293523) (lf 1597579) (lf 1597579)) (node (lf 3020201997) (lf 105563585773596) (lf 3020201997) (lf 3020201997)) (node (lf 44535523106831) (lf 9371765740242601426990) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826438324271) (lf 1062924286098440200) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11610988677) (lf 1597475) (lf 11610988677) (lf 11610988677)) (node (lf 99517816152213) (lf 117659824472116) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 9371954913417183887446) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 972868784883269670) (lf 2023543) (lf 2023543))) (node (node (lf 954862087519248530) (lf 92369916755996) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 94905178124558540946620442) (lf 9150359765465805717532) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9298167940976408625308) (lf 1130493676355878932) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 2072827)) (node (node (lf 55528894341157) (lf 954862087988478004) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 810743601713020974) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 127553751547972) (lf 15906709733) (lf 15906709733)) (lf 3293461))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 10603839518) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 9371765743541136310324) (lf 1728595) (lf 1728595)) (node (lf 1958121) (lf 7674584201973245181964) (lf 1958121) (lf 1958121))) (node (node (lf 9961448981879698046982) (lf 11677319203) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 85221278515208) (lf 8120967257) (lf 8120967257)) (node (lf 140204310421719) (lf 936857579513495620) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782210711) (lf 864780749256523806) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227824150015983770) (lf 7822338307344378200092) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587295) (lf 1062934734277804054) (lf 17114587295) (lf 17114587295)) (lf 115457101795695841518534718)) (node (node (lf 8412526037914533249156) (lf 107215269249088) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117661100425350) (lf 963870387090407478) (lf 117661100425350) (lf 117661100425350)) (node (lf 6912794663) (lf 1062958374113345606) (lf 6912794663) (lf 6912794663)) (lf 3522847))) (node (node (node (lf 11208302727) (lf 3195245) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260750) (lf 15033761888) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 46734814781461) (lf 954868679756595264) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 972855590743736334) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155209) (lf 13690830883) (lf 1155209) (lf 1155209)) (node (lf 135801968320663) (lf 16643981390) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 1130538755527983112) (lf 1810635) (lf 1810635)) (node (lf 66528440393785) (lf 8560226107782356140102) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10478164998020038606860) (lf 136350717468792) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091061) (lf 7084324430306089467934) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 91269867536422) (lf 942181) (lf 942181)) (lf 2040001)) (node (node (lf 6715398561535624495238) (lf 116553870327875) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436383241) (lf 1144052855092527228) (lf 5436383241) (lf 5436383241)) (node (lf 16712016101) (lf 1130537660848177232) (lf 16712016101) (lf 16712016101)) (lf 3309873)))) (node (node (node (node (lf 548883) (lf 3227973) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 1135043453861691459) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947140) (lf 9298113870836938735660) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639757) (lf 639585918440816648) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 24740957888523) (lf 3391869) (lf 24740957888523) (lf 24740957888523)) (node (lf 64325255864371) (lf 11677581358) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254295) (lf 1008922871206674510) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641205973) (lf 7674737337554715590692) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 29139004465157) (lf 16644333688) (lf 29139004465157) (lf 29139004465157)) (node (lf 136902151184565) (lf 711654508266242076) (lf 136902151184565) (lf 136902151184565)) (node (lf 8389369933) (lf 137998239301646) (lf 8389369933) (lf 8389369933)) (lf 16712114393)) (node (node (lf 123158188507292) (lf 878307492130979886) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114325175) (lf 1116979577060179998) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 1062950677531951160) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211529))) (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 117658213859356) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197523471) (lf 9298077843139431333934) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438094895) (lf 7969885227341442498568) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13758734477) (lf 13087506460) (lf 13758734477) (lf 13758734477)) (node (lf 101716973625493) (lf 139650057355316) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 85221278965768) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827109511223) (lf 7969930279830390702118) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 30238650327059) (lf 783715955829489692) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548443) (lf 9150368772665060474908) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 137998641954836) (lf 8523620447) (lf 8523620447)) (lf 2072701)) (node (node (lf 99517413531813) (lf 100060793167926) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 95668786544686) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 130852286480452) (lf 15906676901) (lf 15906676901)) (lf 3277079))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (node (lf 7449468967) (lf 136350046027806) (lf 7449468967) (lf 7449468967)) (node (lf 7718232147) (lf 9371909858729212428340) (lf 7718232147) (lf 7718232147)) (node (lf 15906709713) (lf 7969885229540465754124) (lf 15906709713) (lf 15906709713))) (node (node (lf 11745222795) (lf 12080021539) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508519) (lf 138551351017536) (lf 65424767508519) (lf 65424767508519)) (node (lf 1117015867454570708) (lf 936833943771676680) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140204310323383) (lf 1071965570347876420) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963870386419851410) (lf 107212987547678) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575901) (lf 1116978477548552220) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600517712) (lf 90170355908644) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114833145)) (node (node (lf 10847144912193109418018) (lf 1144019869408149568) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5436399685) (lf 1008918477992099916) (lf 5436399685) (lf 5436399685)) (node (lf 15638257831) (lf 1130537660177088582) (lf 15638257831) (lf 15638257831)) (lf 3309861))) (node (node (node (lf 13355835527) (lf 3244399) (lf 13355835527) (lf 13355835527)) (node (lf 20401471532) (lf 95669054717996) (lf 20401471532) (lf 20401471532)) (node (lf 64327135043605) (lf 1135012667535769664) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867123) (lf 7969930266636251168782) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 114358739894408) (lf 639011) (lf 114358739894408) (lf 114358739894408)) (node (lf 9076626847213796245654) (lf 123159530176596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 747682759690207244) (lf 1827019) (lf 1827019)) (node (lf 66528306077785) (lf 8781623065464292442182) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1302559) (lf 783720904101576748) (lf 1302559) (lf 1302559)) (node (lf 9298023808193998979228) (lf 6641611579735509680158) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 942147) (lf 936839992360697894) (lf 942147) (lf 942147)) (lf 3187075)) (node (node (lf 101716168335525) (lf 123158389325902) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047159889) (lf 7527082324569524437036) (lf 7047159889) (lf 7047159889)) (node (lf 1925227) (lf 1130531064315183192) (lf 1925227) (lf 1925227)) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 1144052852273938499) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472298815690) (lf 9298276000423524368428) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16980484301) (lf 7674584199774221926408) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887652997285959254020) (lf 3539325) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 64325255864341) (lf 136351119769646) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151174) (lf 1144031961552699470) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664461493) (lf 8560226089090658467876) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117108525670547) (lf 16912769148) (lf 117108525670547) (lf 117108525670547)) (node (lf 1116998273120764072) (lf 810740302372831260) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 15101305037) (lf 936833944174329870) (lf 15101305037) (lf 15101305037)) (lf 136905641107641)) (node (node (lf 352291) (lf 107214061289518) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 9372062969021915398174) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 108862053597252) (lf 7047258181) (lf 7047258181)) (lf 3195149))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 139648446742556) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 8265096203806836424750) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 9076689871766028861448) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552966797) (lf 13087522846) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702859460773) (lf 116560447045686) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287348821) (lf 698139315229851656) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975031351) (lf 936849882932084792) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256632915856606773254) (lf 918841536836894748) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564827) (lf 8264952078723155656732) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 1130537656821645332) (lf 6376054815) (lf 6376054815)) (lf 114852565098911132447113276)) (node (node (lf 125906229469349) (lf 1116999922186387510) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 1135002774884286510) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 936857579513495579) (lf 7449944167) (lf 7449944167)) (lf 3391773))) (node (node (node (lf 1543626759) (lf 3260771) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 11678318638) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 9372080995515052818484) (lf 16309199059) (lf 16309199059)) (node (lf 1990771) (lf 8707836057283482812428) (lf 1990771) (lf 1990771))) (node (node (lf 96217938911371) (lf 12214255651) (lf 96217938911371) (lf 96217938911371)) (node (lf 93694038668630720082395158) (lf 117661435084876) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778333) (lf 1044920334828765192) (lf 778333) (lf 778333)) (node (lf 9372063017957968363702) (lf 1071971067906097220) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 237595) (lf 1116999920575774750) (lf 237595) (lf 237595)) (node (lf 8389107765) (lf 9371900838335818137628) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401323098192) (lf 1044925283906158628) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 17114800321)) (node (node (lf 100617059377319) (lf 954875284275494988) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973352519) (lf 138549740404814) (lf 5973352519) (lf 5973352519)) (node (lf 16577781959) (lf 972891876976427088) (lf 16577781959) (lf 16577781959)) (lf 3260711))) (node (node (node (lf 7305658333200028598407) (lf 3228021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3691421747) (lf 112161729380396) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400518164) (lf 9298113881832055013440) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727597867061) (lf 7674737328758622568468) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570207763) (lf 14228414548) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558581) (lf 123159664394326) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 936833944040112140) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466164280) (lf 8560262142076933308496) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10671546511) (lf 918828887084204067) (lf 10671546511) (lf 10671546511)) (node (lf 4362592287) (lf 9150368773764572102686) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 1130531060959739942) (lf 1990885) (lf 1990885)) (lf 3260675)) (node (node (lf 128104447402121) (lf 139651063988302) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 8265006130714777223212) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1062977065811017832) (lf 15906726091) (lf 15906726091)) (lf 3277113)))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 1335431) (lf 1335431)) (node (lf 3020251173) (lf 94568469331996) (lf 3020251173) (lf 3020251173)) (node (lf 1062970472097464460) (lf 819750794927980590) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127393965) (lf 891787497708224520) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758472331) (lf 3441023) (lf 13758472331) (lf 13758472331)) (node (lf 93091568025198314593337364) (lf 105565196386356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 9298122900026426048596) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298276040563618513076) (lf 9076734923155465437220) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117110136348821) (lf 17046986878) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 1134999475544096796) (lf 516147) (lf 516147)) (node (lf 14832803997) (lf 1062934733740933134) (lf 14832803997) (lf 14832803997)) (lf 136904835801273)) (node (node (lf 1400995) (lf 1116999921649516590) (lf 1400995) (lf 1400995)) (node (lf 1581241) (lf 918828893258481708) (lf 1581241) (lf 1581241)) (node (lf 7315693605) (lf 118753161936923) (lf 7315693605) (lf 7315693605)) (lf 3244303))) (node (node (node (lf 4630814725) (lf 3490139) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674252) (lf 98966650126366) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223437) (lf 9372080992216517935150) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983726) (lf 9002947931467330224136) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 43432789794827) (lf 11543085091) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002857885867424759956) (lf 138550679928886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120901719) (lf 1130493675550572552) (lf 8120901719) (lf 8120901719)) (node (lf 136905775538359) (lf 8560181064089500958776) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118208171532435) (lf 774708756708950046) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056371) (lf 9371765730346996776988) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 1130512368188047382) (lf 15101321431) (lf 15101321431)) (lf 14093884496544902529118)) (node (node (lf 125906229436549) (lf 1144021519950659638) (lf 125906229436549) (lf 125906229436549)) (node (lf 47834057990151) (lf 954862088324022324) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986864231) (lf 972886381565771846) (lf 7986864231) (lf 7986864231)) (lf 3359007))) (node (node (node (lf 4764917767) (lf 3211625) (lf 4764917767) (lf 4764917767)) (node (lf 131403384938639) (lf 13691584588) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309182611) (lf 8265105215404137693238) (lf 16309182611) (lf 16309182611)) (node (lf 7986896979) (lf 7674593210272011567118) (lf 7986896979) (lf 7986896979))) (node (node (lf 14026924173) (lf 12885426211) (lf 14026924173) (lf 14026924173)) (node (lf 135802102669479) (lf 139651667968076) (lf 135802102669479) (lf 135802102669479)) (node (lf 778267) (lf 1071941932593037320) (lf 778267) (lf 778267)) (node (lf 9372058511608756486326) (lf 1071975465952673860) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269907) (lf 107213927809068) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 864783498035593246) (lf 12953559221) (lf 12953559221)) (node (lf 15101272273) (lf 1130534359360454692) (lf 15101272273) (lf 15101272273)) (lf 16980582593)) (node (node (lf 127005875314855) (lf 1135019269370642508) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973270537) (lf 1135030262674980960) (lf 5973270537) (lf 5973270537)) (node (lf 1908841) (lf 1062963871671484496) (lf 1908841) (lf 1908841)) (lf 3326251))) (node (node (node (lf 11342520453) (lf 3277175) (lf 11342520453) (lf 11342520453)) (node (lf 12148170899) (lf 123156845821996) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 9371909865326282195008) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 112434528969722038816768052) (lf 7969930271034297679894) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013707411) (lf 14362632278) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058262908980) (lf 136354475212896) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 9224371956932425629850) (lf 1062934733606715404) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775554793) (lf 9076770976141740277840) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8191210140077751713934) (lf 107213927071788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341879) (lf 7527091324072197799966) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 1130537658029604902) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 128105521160329) (lf 1144030862041055299) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758980235) (lf 9371864818334892130348) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478765) (lf 1130537662458789992) (lf 68726792478765) (lf 68726792478765)) (lf 3522875))))) (node (node (node (node (node (lf 548871) (lf 3506497) (lf 548871) (lf 548871)) (node (lf 1044936279962452104) (lf 1144031964036055126) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535388872717) (lf 1144008871808450604) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484331) (lf 1130538762775740532) (lf 16980484331) (lf 16980484331))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 100067235512366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587207) (lf 8265096220299510841420) (lf 48934106587207) (lf 48934106587207)) (node (lf 134706483601589) (lf 936838887815807012) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1220629) (lf 15033172035) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 139654889193596) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321693) (lf 1130494775464869902) (lf 6510321693) (lf 6510321693)) (lf 136905775456441)) (node (node (lf 1581213) (lf 1144021519279570988) (lf 1581213) (lf 1581213)) (node (lf 12953575599) (lf 9298077834343338311710) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 1130517868027969592) (lf 1925283) (lf 1925283)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3342675) (lf 1335443) (lf 1335443)) (node (lf 7315234853) (lf 112160655638556) (lf 7315234853) (lf 7315234853)) (node (lf 61028331806735) (lf 8265006131814288850990) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438291535) (lf 1071931485487398920) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13758472325) (lf 1335363) (lf 13758472325) (lf 13758472325)) (node (lf 134702322573477) (lf 123157382692916) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061571270) (lf 9298276023513268551766) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827109511283) (lf 7674737338654227218470) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 954862087049461892) (lf 107213659275292) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564861) (lf 9297933718055750565916) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 747682760227078164) (lf 1826911) (lf 1826911)) (lf 2089211)) (node (node (lf 10773132750418740527108) (lf 963869287243235380) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 680003) (lf 819750800967778350) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 138004279394372) (lf 16443580645) (lf 16443580645)) (lf 3326229))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 3154468879) (lf 116558836432926) (lf 3154468879) (lf 3154468879)) (node (lf 5839167571) (lf 8265006135112823734324) (lf 5839167571) (lf 5839167571)) (node (lf 16040927441) (lf 891789696731480076) (lf 16040927441) (lf 16040927441))) (node (node (lf 9961593105863866925062) (lf 11678277678) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 31339772796951) (lf 117660629778496) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622509781) (lf 137997836648456) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310421687) (lf 972886377069330500) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118209782145159) (lf 878307491057238046) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548349) (lf 9298077833243826683932) (lf 1548349) (lf 1548349)) (node (lf 1144037465621446814) (lf 747687708499165220) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 17114783983)) (node (node (lf 8412526040113556504708) (lf 954868679756505152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126457193447558) (lf 1116992774421282870) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040927463) (lf 1130533262130511942) (lf 16040927463) (lf 16040927463)) (lf 3178789))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664227982) (lf 16644374648) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 963875879145553984) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 1044913185855406094) (lf 16577880243) (lf 16577880243))) (node (node (lf 14026907785) (lf 13691543628) (lf 14026907785) (lf 14026907785)) (node (lf 7010591510958326464662) (lf 16912449614) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 698136016963354636) (lf 2056413) (lf 2056413)) (node (lf 66528440295513) (lf 8707800060372300988486) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10537312397) (lf 138549740724348) (lf 10537312397) (lf 10537312397)) (node (lf 12684992669) (lf 7527046288075924013086) (lf 12684992669) (lf 12684992669)) (node (lf 827459) (lf 137999849914406) (lf 827459) (lf 827459)) (lf 1843393)) (node (node (lf 8486285992611741450374) (lf 117658683621454) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159877) (lf 7527055302971760164908) (lf 7047159877) (lf 7047159877)) (node (lf 15638241449) (lf 1107999867945271376) (lf 15638241449) (lf 15638241449)) (lf 3195187)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 1135043458626453624) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 9371900847131911159852) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484325) (lf 7305550239107557474312) (lf 16980484325) (lf 16980484325))) (node (node (lf 42333143932939) (lf 3416479) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987412501) (lf 116559910174766) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003847) (lf 1008923970718318670) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641205941) (lf 7969885242734605287460) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46732801187861) (lf 16643981379) (lf 46732801187861) (lf 46732801187861)) (node (lf 136901614280873) (lf 9297870667660967264284) (lf 136901614280873) (lf 136901614280873)) (node (lf 6241755165) (lf 891790796242771982) (lf 6241755165) (lf 6241755165)) (lf 16712114361)) (node (node (lf 1335331) (lf 918829992434565166) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 1134993975838097438) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1130534360702631992) (lf 1876069) (lf 1876069)) (lf 3227913))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 123155772080156) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 9371864819434403758126) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503516619794991923246) (lf 8560181037701221892104) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95118293049477) (lf 10603487262) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025317) (lf 105565330604086) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 698134917183275016) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440148023) (lf 8560262118987189125158) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47830836371475) (lf 878297595318222876) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056381) (lf 9297942725255005323292) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 1130512368053829652) (lf 6510338079) (lf 6510338079)) (lf 14020088513050675347516)) (node (node (lf 95119098552453) (lf 963870386754863158) (lf 95119098552453) (lf 95119098552453)) (node (lf 5167947781) (lf 963865989043896366) (lf 5167947781) (lf 5167947781)) (node (lf 16443547813) (lf 138004682096708) (lf 16443547813) (lf 16443547813)) (lf 3293463))) (node (node (node (lf 1543577607) (lf 3162467) (lf 1543577607) (lf 1543577607)) (node (lf 7449468943) (lf 138549069316126) (lf 7449468943) (lf 7449468943)) (node (lf 5839151123) (lf 9150593965840568942644) (lf 5839151123) (lf 5839151123)) (node (lf 1941713) (lf 8560181039900245147660) (lf 1941713) (lf 1941713))) (node (node (lf 10671480967) (lf 12080930868) (lf 10671480967) (lf 10671480967)) (node (lf 65424767508503) (lf 139650862661696) (lf 65424767508503) (lf 65424767508503)) (node (lf 136354006221012) (lf 1130517864806744072) (lf 136354006221012) (lf 136354006221012)) (node (lf 140204310192311) (lf 972891874627551300) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870385950048390) (lf 954870333990141982) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389140541) (lf 1144000075715428380) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348696) (lf 137999715696676) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2089213)) (node (node (lf 10847144907794593103878) (lf 112155421147203) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973270597) (lf 1135019267558703180) (lf 5973270597) (lf 5973270597)) (node (lf 16577847527) (lf 1130538759688732742) (lf 16577847527) (lf 16577847527)) (lf 3162407))) (node (node (node (lf 11208417415) (lf 3285391) (lf 11208417415) (lf 11208417415)) (node (lf 20401618990) (lf 98967589650476) (lf 20401618990) (lf 20401618990)) (node (lf 102762974726248130400632900) (lf 1144019866924728384) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329415253) (lf 8560262105793049591822) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1204243) (lf 1335374) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 136353669906516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 85221546950668) (lf 2056415) (lf 2056415)) (node (lf 66528306077753) (lf 8707908146763358076998) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777399830) (lf 878297596391964716) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 6715398556030482104350) (lf 1564735) (lf 1564735)) (node (lf 548899) (lf 1130517866820010022) (lf 548899) (lf 548899)) (lf 3195139)) (node (node (lf 92919941079177) (lf 136347495546947) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973352457) (lf 9297969755648862617644) (lf 5973352457) (lf 5973352457)) (node (lf 7449976939) (lf 1062968269717995608) (lf 7449976939) (lf 7449976939)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (node (lf 15772016811) (lf 1144052856904466556) (lf 15772016811) (lf 15772016811)) (node (lf 990906280989769868) (lf 9372062976718496792620) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16980484269) (lf 747672309497905160) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887797121270128132100) (lf 3359103) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64324987297813) (lf 138550143057966) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 1117015860944044110) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664330421) (lf 8707800041680603316260) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283283) (lf 16912449603) (lf 117110136283283) (lf 117110136283283)) (node (lf 516157) (lf 92369446354972) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 1130517865209397262) (lf 15101304989) (lf 15101304989)) (lf 16712016089)) (node (node (lf 417827) (lf 963877534318641198) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 9372080983420424912926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 138001997414468) (lf 7047258149) (lf 7047258149)) (lf 3244301))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 846771849111306380) (lf 11275583518) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465229) (lf 9150593962542034059310) (lf 5436465229) (lf 5436465229)) (node (lf 16040911023) (lf 7969930263337716285448) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046286980775231620) (lf 1376419) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 117659958689846) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426882133) (lf 698140414741495816) (lf 66526426882133) (lf 66526426882133)) (node (lf 113039213253971786519593014) (lf 972878680487919672) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 10256777044238822162438) (lf 107212853329948) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056383) (lf 9297969746852769595420) (lf 2056383) (lf 2056383)) (node (lf 8523604047) (lf 738675561106538518) (lf 8523604047) (lf 8523604047)) (lf 16980549869)) (node (node (lf 125905424130181) (lf 1135007172595253302) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630279) (lf 1144009974139043886) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 936857584546742342) (lf 7986815079) (lf 7986815079)) (lf 3440925))) (node (node (node (lf 2617368583) (lf 3309923) (lf 2617368583) (lf 2617368583)) (node (lf 96218744414351) (lf 12080971828) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 8265006136212335362102) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 7674512145478718750734) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911367) (lf 12215148598) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855654) (lf 123158993305676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761939) (lf 1130531058946473992) (lf 761939) (lf 761939)) (node (lf 9372063017957968232630) (lf 1098992666072973380) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 253979) (lf 1134996726899245086) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 9298122869240100470812) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 1130531060825522212) (lf 1843423) (lf 1843423)) (lf 2089185)) (node (node (lf 96218610196615) (lf 1008918477656555596) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047094343) (lf 139649252048974) (lf 7047094343) (lf 7047094343)) (node (lf 16577781927) (lf 1130522267685158992) (lf 16577781927) (lf 16577781927)) (lf 3309863))) (node (node (node (lf 1122313) (lf 3211639) (lf 1122313) (lf 1122313)) (node (lf 3557187603) (lf 11543363628) (lf 3557187603) (lf 3557187603)) (node (lf 134704738771093) (lf 9371900858127027437632) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528305913909) (lf 8781587009179482718228) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3422740499) (lf 14227767363) (lf 3422740499) (lf 3422740499)) (node (lf 66524279136309) (lf 136353804124246) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728667) (lf 1130517865075179532) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466033208) (lf 8707836094666878156880) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14966579351) (lf 918828892922937388) (lf 14966579351) (lf 14966579351)) (node (lf 8523358271) (lf 9297942726354516951070) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 1062940781927301158) (lf 1876163) (lf 1876163)) (lf 3293443)) (node (node (lf 101716168319113) (lf 1117009266760155220) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302231115) (lf 9298023798844391161900) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 1130533264412213352) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359035)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 3020251149) (lf 95667980976156) (lf 3020251149) (lf 3020251149)) (node (lf 1062970472298815628) (lf 7896026214343152943150) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 9298226494919463764140) (lf 936823494653018120) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95118293049483) (lf 3473791) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025198314593222676) (lf 112162266251316) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441649815) (lf 9371909876321398472788) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298276040563618382004) (lf 8560262117887677497380) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 117110136283269) (lf 17046683715) (lf 117110136283269) (lf 117110136283269)) (node (lf 516123) (lf 1144006674798854172) (lf 516123) (lf 516123)) (node (lf 16980353229) (lf 1071941932995690510) (lf 16980353229) (lf 16980353229)) (lf 9187586568371679461560)) (node (node (lf 1466531) (lf 1135002774548742190) (lf 1466531) (lf 1466531)) (node (lf 1597507) (lf 94569274916908) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 118757658394692) (lf 7852564549) (lf 7852564549)) (lf 3326223))) (node (node (node (lf 9463472261) (lf 3539291) (lf 9463472261) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 100066161770526) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206733) (lf 7822239241346715402292) (lf 15101206733) (lf 15101206733)) (node (lf 16040960233) (lf 8560262102494514708488) (lf 16040960233) (lf 16040960233))) (node (node (lf 25840603750407) (lf 11544059948) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002839869819446395028) (lf 139650191573046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288981) (lf 747682759421771784) (lf 6510288981) (lf 6510288981)) (node (lf 140204444672215) (lf 7969930289725995352120) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782145171) (lf 878296495940796446) (lf 118209782145171) (lf 118209782145171)) (node (lf 1400987) (lf 7896071240443822080028) (lf 1400987) (lf 1400987)) (node (lf 17114603743) (lf 1130517865746268182) (lf 17114603743) (lf 17114603743)) (lf 14093884496544902529086)) (node (node (lf 6641602578041397330052) (lf 918841539252813888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768159698950) (lf 1008905283852566580) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927751) (lf 1130522267014070342) (lf 7449927751) (lf 7449927751)) (lf 3408159))) (node (node (node (lf 4765048839) (lf 3260777) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 1376334) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929188018558074372242) (lf 9150593966940080570422) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 7969741115451901263886) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171593) (lf 12886237248) (lf 1171593) (lf 1171593)) (node (lf 135802102669463) (lf 14227767374) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608356753915930) (lf 1130534357481406472) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2039929) (lf 1098997064119550020) (lf 2039929) (lf 2039929))) (node (node (lf 1269899) (lf 98967321215011) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 92369580572702) (lf 12953559213) (lf 12953559213)) (node (lf 1843417) (lf 1130537657895387172) (lf 1843417) (lf 1843417)) (lf 2072801)) (node (node (lf 100617059360903) (lf 1144026466477916236) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047012361) (lf 1144037461929738336) (lf 7047012361) (lf 7047012361)) (node (lf 1621361843598311524) (lf 1130533262801600592) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3178801))) (node (node (node (lf 92368171745412) (lf 3309943) (lf 92368171745412) (lf 92368171745412)) (node (lf 16308936883) (lf 136350985551916) (lf 16308936883) (lf 16308936883)) (node (lf 1098997070630109332) (lf 9150593972437638709312) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905641320661) (lf 7674593222366639472676) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161191059) (lf 14362001475) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 138553498501216) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 1130533258238197772) (lf 1810525) (lf 1810525)) (node (lf 16712130793) (lf 9003056057440805912656) (lf 16712130793) (lf 16712130793))) (node (node (lf 1302685) (lf 1008900885470511148) (lf 1302685) (lf 1302685)) (node (lf 4228243487) (lf 819741998834958366) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 1130538757541249062) (lf 1892547) (lf 1892547)) (lf 3416479)) (node (node (lf 828755251310133384) (lf 1117010366271782998) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15772246155) (lf 954857684640317484) (lf 15772246155) (lf 15772246155)) (node (lf 68726792429645) (lf 1130538761970434152) (lf 68726792429645) (lf 68726792429645)) (lf 3350935))))) (node (node (node (node (node (lf 548875) (lf 3522881) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 1144031966183538774) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 8265096202707324796972) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726093) (lf 630578719186059272) (lf 15906726093) (lf 15906726093))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 105564793733166) (lf 1482805) (lf 1482805)) (node (lf 65426915254355) (lf 9371954907919625748556) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028053) (lf 972867685371641892) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 29139004465171) (lf 15033983072) (lf 29139004465171) (lf 29139004465171)) (node (lf 136901614297257) (lf 6420178592157042720796) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389369941) (lf 1130504671069667342) (lf 8389369941) (lf 8389369941)) (lf 136905775325369)) (node (node (lf 1843357) (lf 819750800632234030) (lf 1843357) (lf 1843357)) (node (lf 12819292335) (lf 9371864810638310735902) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 1130522266074546232) (lf 1990851) (lf 1990851)) (lf 3383707))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 7315234829) (lf 10469621788) (lf 7315234829) (lf 7315234829)) (node (lf 43435743043599) (lf 9371810776238875213870) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438291503) (lf 1098953083654275080) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11611119757) (lf 10940022812) (lf 11611119757) (lf 11611119757)) (node (lf 103916265447573) (lf 136351522422836) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191327264458147414166) (lf 9372081014206750490710) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827109511271) (lf 7969885243834116915238) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 954862087519248516) (lf 774708756574732316) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548467) (lf 6641611578635998052380) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 1130504671472320532) (lf 6510338135) (lf 6510338135)) (lf 2056435)) (node (node (lf 10773348923200854310916) (lf 1116991674574110772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 864786797241565230) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 129752774836292) (lf 15638241445) (lf 15638241445)) (lf 3162391))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 117658348077086) (lf 7449468971) (lf 7449468971)) (node (lf 7718215763) (lf 9371810779537410097204) (lf 7718215763) (lf 7718215763)) (node (lf 1958097) (lf 936825693676273676) (lf 1958097) (lf 1958097))) (node (node (lf 9961593105864873598982) (lf 11677491246) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 65424767508531) (lf 123158187999296) (lf 65424767508531) (lf 65424767508531)) (node (lf 136903762043093) (lf 891797947497889800) (lf 136903762043093) (lf 136903762043093)) (node (lf 135805995245751) (lf 1044943972181000260) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 819742003734659206) (lf 918823944785068062) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575925) (lf 954848888547295260) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 1130494776941264932) (lf 1843297) (lf 1843297)) (lf 17114718431)) (node (node (lf 1368103) (lf 963877535526600768) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 1008911880922333248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 1071965573368102982) (lf 16577798375) (lf 16577798375)) (lf 3195173))) (node (node (node (lf 10134610055) (lf 3309933) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 16912810108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 1008911876090347584) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 7969885230639977381902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1712269) (lf 13690830915) (lf 1712269) (lf 1712269)) (node (lf 9076653869361651925158) (lf 17046683726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 738675560435449868) (lf 1810587) (lf 1810587)) (node (lf 66528440295481) (lf 8781587036667273412678) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14832345237) (lf 138551552704636) (lf 14832345237) (lf 14832345237)) (node (lf 16980091053) (lf 774706002561171486) (lf 16980091053) (lf 16980091053)) (node (lf 843843) (lf 891803996086911014) (lf 843843) (lf 843843)) (lf 1144052860462039232)) (node (node (lf 8486322021408760414342) (lf 117653516173379) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973254153) (lf 783720898397323308) (lf 5973254153) (lf 5973254153)) (node (lf 16712016041) (lf 1130538760359821392) (lf 16712016041) (lf 16712016041)) (lf 3309875)))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 1144050655733727352) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 9298122878036193493036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 7305586267904576503816) (lf 15906676941) (lf 15906676941))) (node (node (lf 42333143932933) (lf 3441021) (lf 42333143932933) (lf 42333143932933)) (node (lf 31339638464533) (lf 117659421818926) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003799) (lf 1117010363385823310) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641074869) (lf 8560181053094384680996) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10182981059645083369476) (lf 16644595832) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1116998273120780468) (lf 9371657643955939688476) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8389369885) (lf 891797947900542990) (lf 8389369885) (lf 8389369885)) (lf 136905641238745)) (node (node (lf 303139) (lf 918841538044854318) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 9371909846634584522782) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 1130537659237564472) (lf 7315726437) (lf 7315726437)) (lf 3293449))) (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 136349911810076) (lf 103915460010125) (lf 103915460010125)) (node (lf 100948774286038799349235726) (lf 963865983540903982) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718443) (lf 8707754990291166740488) (lf 17114718443) (lf 17114718443))) (node (node (lf 112710479093893) (lf 10940039198) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025301) (lf 112162400469046) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 698136016694919176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975260759) (lf 8781623047872106397734) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 47830836371463) (lf 878301993364799516) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564851) (lf 9371729701549977747484) (lf 1564851) (lf 1564851)) (node (lf 6376054863) (lf 1044920335634071572) (lf 6376054863) (lf 6376054863)) (lf 14020088513050675216444)) (node (node (lf 125905692598437) (lf 963877534855512118) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042086981) (lf 1008901985317683246) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008067021611172) (lf 138005084799044) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3326231))) (node (node (node (lf 2617319431) (lf 3195235) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 139648580960286) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438002440724053245970) (lf 9371954894725486215220) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1908945) (lf 7969930265536739541004) (lf 1908945) (lf 1908945))) (node (node (lf 11745222791) (lf 12080144436) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258007) (lf 13690847308) (lf 65424633258007) (lf 65424633258007)) (node (lf 136354476007638) (lf 972862740790706184) (lf 136354476007638) (lf 136354476007638)) (node (lf 135805189939383) (lf 1044949469739221060) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 963870386419851398) (lf 963857187447791646) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094074925) (lf 8265096193911231774748) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 891802896575283236) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 17114833089)) (node (node (lf 10847144912192639614982) (lf 112163272900684) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047012421) (lf 117659019165774) (lf 7047012421) (lf 7047012421)) (node (lf 16040911047) (lf 972891874627551259) (lf 16040911047) (lf 16040911047)) (lf 3211559))) (node (node (node (lf 13355901063) (lf 3342703) (lf 13355901063) (lf 13355901063)) (node (lf 20401618988) (lf 100067101294636) (lf 20401618988) (lf 20401618988)) (node (lf 102762089264516544363790356) (lf 7896161332227578953792) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329415221) (lf 8781623034677966864398) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1543675923) (lf 639043) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 138552693194836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 137998105083916) (lf 1826971) (lf 1826971)) (node (lf 66528305946681) (lf 8781695123058330501190) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10551960982613777399822) (lf 810742501865848876) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 783713201815928862) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 1130522264866586662) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3219847)) (node (node (lf 128104447402149) (lf 138546787237955) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047094281) (lf 9371765739143089799212) (lf 7047094281) (lf 7047094281)) (node (lf 7315742795) (lf 1130534362850115672) (lf 7315742795) (lf 7315742795)) (lf 3424567)))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 86871887822876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062963875027697804) (lf 9372080991117006307372) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906480301) (lf 7305658325498614562824) (lf 15906480301) (lf 15906480301))) (node (node (lf 10537246859) (lf 3383707) (lf 10537246859) (lf 10537246859)) (node (lf 93089501971846011145191444) (lf 139649654702126) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 1144037459110920270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134705544077493) (lf 8781587017975575740452) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99516339626117) (lf 16913031292) (lf 99516339626117) (lf 99516339626117)) (node (lf 499739) (lf 963862689703706652) (lf 499739) (lf 499739)) (node (lf 14832804045) (lf 1044920335231418382) (lf 14832804045) (lf 14832804045)) (lf 16712016057)) (node (node (lf 1351843) (lf 1008901984982138926) (lf 1351843) (lf 1351843)) (node (lf 1581247) (lf 783720904437121068) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 114359611818052) (lf 7852630117) (lf 7852630117)) (lf 3293453))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674276) (lf 94568603549726) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412365) (lf 9371954891426951331886) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718383) (lf 8560226073697495678984) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171471) (lf 1376323) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 123157516910646) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288983) (lf 1130485978969063432) (lf 6510288983) (lf 6510288983)) (node (lf 113038991888536552793096246) (lf 1044936275599589432) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 84023517546408279781031942) (lf 963877533110681628) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466539) (lf 7084369465202851627036) (lf 1466539) (lf 1466539)) (node (lf 6375989279) (lf 85222218039318) (lf 6375989279) (lf 6375989279)) (lf 9335178535360133824700)) (node (node (lf 99517413499013) (lf 1135014320695902262) (lf 99517413499013) (lf 99517413499013)) (node (lf 5839118407) (lf 819754099502661684) (lf 5839118407) (lf 5839118407)) (node (lf 7047274567) (lf 936857582399258694) (lf 7047274567) (lf 7047274567)) (lf 3490077))) (node (node (node (lf 4764852231) (lf 3342691) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971431) (lf 12215189558) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 8265060179407863906358) (lf 16309215443) (lf 16309215443)) (node (lf 7852679251) (lf 6125057700878335901710) (lf 7852679251) (lf 7852679251))) (node (node (lf 783713206178758790) (lf 12214362166) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 136353133035596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007709) (lf 1062934733338279944) (lf 1007709) (lf 1007709)) (node (lf 9150697582724241866934) (lf 1044953867785797700) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286299) (lf 1135014319085289502) (lf 1286299) (lf 1286299)) (node (lf 8389107757) (lf 9371909845535072895004) (lf 8389107757) (lf 8389107757)) (node (lf 1843421) (lf 1062939682415673380) (lf 1843421) (lf 1843421)) (lf 2089153)) (node (node (lf 127005338443943) (lf 1008918479804039244) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436399625) (lf 1117010366607327318) (lf 5436399625) (lf 5436399625)) (node (lf 15503777959) (lf 1044949473161969744) (lf 15503777959) (lf 15503777959)) (lf 3326247))) (node (node (node (lf 145136138895364) (lf 3228023) (lf 145136138895364) (lf 145136138895364)) (node (lf 92487031301390908245950482) (lf 116559775957036) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098999269854716114) (lf 9150548936441364922432) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727329300533) (lf 6789140491931134230550) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5570224147) (lf 14228676692) (lf 5570224147) (lf 5570224147)) (node (lf 66524816023607) (lf 138552827412566) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056395) (lf 1044920335097200652) (lf 2056395) (lf 2056395)) (node (lf 13872496542763149099064) (lf 8781623070961850581072) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14966579343) (lf 918841537910636588) (lf 14966579343) (lf 14966579343)) (node (lf 4228309039) (lf 9371729702649489375262) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 1071947981182058534) (lf 1876131) (lf 1876131)) (lf 3318163)) (node (node (lf 128105521160357) (lf 1135023662652096579) (lf 128105521160357) (lf 128105521160357)) (node (lf 99740291179273090748661770) (lf 918828887218683948) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 1071984265065775208) (lf 1941613) (lf 1941613)) (lf 3391803)))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 1204363) (lf 1204363)) (node (lf 7315234859) (lf 98966515908636) (lf 7315234859) (lf 7315234859)) (node (lf 61028331806795) (lf 8264961095818015064110) (lf 61028331806795) (lf 61028331806795)) (node (lf 1957999) (lf 972852292208853000) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093899) (lf 3506559) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973740197) (lf 12080234548) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 9371954912317672259668) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298262528114529304756) (lf 891803990382641190) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 810733704834072708) (lf 17047249022) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1007679) (lf 7527046286976412385308) (lf 1007679) (lf 1007679)) (node (lf 14832738461) (lf 1130534357884059662) (lf 14832738461) (lf 14832738461)) (lf 1024123)) (node (node (lf 1351717) (lf 1135014320159031342) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 963864889532268588) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 118755510911044) (lf 7852564517) (lf 7852564517)) (lf 3178773))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763625100) (lf 105563719991326) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712333) (lf 8264961099116549947444) (lf 1712333) (lf 1712333)) (node (lf 1958125) (lf 9002983960264349253640) (lf 1958125) (lf 1958125))) (node (node (lf 43432789794823) (lf 11543273516) (lf 43432789794823) (lf 43432789794823)) (node (lf 9002857884217955877012) (lf 112163071557696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769429) (lf 1130494775062216712) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775440055) (lf 8560226100085774745656) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 100615985488007) (lf 878300893987373086) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056363) (lf 8265006121918684200988) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 1044920335768289302) (lf 17114587351) (lf 17114587351)) (lf 14093884496544902398014)) (node (node (lf 8412526040113757855906) (lf 105564055650368) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023044231) (lf 1135006073419169844) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 1044943975603830854) (lf 7449927719) (lf 7449927719)) (lf 3440927))) (node (node (node (lf 9597689991) (lf 3342697) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260774) (lf 14228455508) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 9371954895824997842998) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 891790796243107854) (lf 16443662547) (lf 16443662547))) (node (node (lf 14026924169) (lf 12885450816) (lf 14026924169) (lf 14026924169)) (node (lf 100617327796375) (lf 14362001486) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 1130537656016338952) (lf 1827037) (lf 1827037)) (node (lf 66528440393833) (lf 1099005860212703300) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1286173) (lf 98967321337908) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 1008898686111711262) (lf 12685058221) (lf 12685058221)) (node (lf 1843409) (lf 1130538757407031332) (lf 1843409) (lf 1843409)) (lf 2072769)) (node (node (lf 127005875364007) (lf 1144026463994478659) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973352517) (lf 1135043456814514296) (lf 5973352517) (lf 5973352517)) (node (lf 16712016103) (lf 1071971070926241872) (lf 16712016103) (lf 16712016103)) (lf 3211569))) (node (node (node (lf 1006739467) (lf 3342711) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 138550008840236) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 9298167925027583557696) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641320629) (lf 8781397866791225835556) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013723795) (lf 14362894422) (lf 12013723795) (lf 12013723795)) (node (lf 101717107974313) (lf 139653010145376) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321749) (lf 1071941932861472780) (lf 6510321749) (lf 6510321749)) (node (lf 16712130777) (lf 8707908156658962727000) (lf 16712130777) (lf 16712130777))) (node (node (lf 12953313437) (lf 1008913530458210348) (lf 12953313437) (lf 12953313437)) (node (lf 8523341871) (lf 8264961087021922041886) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 138001057873976) (lf 1892515) (lf 1892515)) (lf 3449251)) (node (node (lf 1044936279962468516) (lf 1117010368419266646) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1053954476615417994) (lf 963864884029276204) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792429613) (lf 1071986464089030764) (lf 68726792429613) (lf 68726792429613)) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p32189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ffc7f44811a0223a2a3eec88710c500e6745803920311e660e88811077900e601c87151d2500e674580390fb91636442879880b721e4435403987423a4c80981fb201e01f4738802b007a3a1472180390b62172c2e285c71cfa3a5c74d824b00b6163473c480d844e16642048ffc8b1b03747fa8e59058610ac805405b83220e8402d80ef05a207443e788870eda3f4480440399d2617a42c685a31d2a089c2048039101a20fc4338fed0c0540767d1826aa033405c748426d832209b23eec7dd1d15403e01f807c9fa718b4235c7d70ffa21ba01cce850b1a11ac01c83b282e705cc0a447dd9fa640447098e7d0b8601740c890191cb209240e687cd110a1f74807501b81c6402c72180bb006e089c2048094a01f3a4c324826b1d2a089c8075019a02203747094fd3a02e3f4c7485017879a3a1280ac64304c53f4e74985cb1d02404470981f30bd23f4c74285a31d323a5403e803f007a39c415e8e4308d60a4c2048aa1202a2a723fac8970fea0c8a80ac5170839404e709901187a23a12807c0e31c85403674b85ed1d293fae0c88fea88d716942358e849fe30b247f84f5383323d4a805c19101c603747218e5900fe092402a81d11f9e0312240c6c105d511f623e84e109013fd67fa8fcca013037472c5007866e0972802c409044e29ca136c1cd04da3e8e7d187cc8f4f22143d35003859a1ada800c2c9039d3ffe215862c854f0a9c15083429ffb17b43014ffb8b921e8a7f1c57d0afe00a2408cfe3102111ae2358e989ff3221c427856e83cf06640f34fab8322013c2e08faa9fef0b6c0f34ff583020c427f9c21506853fc60c885c3039d3fbe0188e849fdb17b47f44feb849207327f4c6431d2d3f9e12080d69fb73f6c3eb4fe588ea0abc0924fe3907e1f527f0c4eb082512b612581cc895712ac27484ac9fbf01c434f4fdd88a212a27edc7fd10be17727ecc5931d093f5e41f878e9fab018403e42ed8ba601941e342eb85d60cbc1764fd38b4a1c3c2f44fd180a601fc0064fc983223f227e7c7d10f3721e43cd4fcd8022003c0a34fcb801e05227e4c5b900b2073a7e3c3a707813f160c880ef0592073c09a87d31f8721b43d54fc180d60f12160c1b1023a0af6160832705793efe0aa87210a560e0439f8f0f02d93d4e0388f5297db126c1e0414f869a0d1c1a48bec8297053c00c814a9f7b065c02281bc8d4303e408f469d8d4215cc34e4fbb8cba1a6a7dcc38705c908a607c8148834f063c01a8229034d3ede08d82ba8db31c9439187668dab1b542bd86d883d317540f44fb5870a20727d9c8a10ff70c8c40487fa85af0b5c44d87ef91061fba7d8c6ad0d522af27d7c4530ccd3eb60cd820f00513eae16581ce9f5309e41a14fa7833217442c54fa5900e1e223f0c8790fc13e8e44287dc9b1f0fbc1ea8cc89a67083412e488b9b1e0a3c699482988da223c44188288cc7162c393866309f51df6445877d10861532440c34b07291bd644786f50eff1dfc440472d869a1cb27d0c4e709f210527cfc18f034d1cb638f872c899b12bc266465f8e4e197a7cec7950f91197e32f84fa9f3703e4090440d87ea14042064f998a2e1052348c15506fa03040b746818d221a042c54f9786ae18043984f95908e212440247bf892e3d343df412782a6153423481608247048c00881268edf00343b7876c9f27153c3a08f91912a21027c7c38f0e911e962ca81a68f470e9c3d247778eee1e8a7c6c28106853e2e28b84189f131a3c38e4f8784f20b9a7c2c7c70fe13e0e07c814c8e931c943a447f390da1fca7bdc3a71ef53e0622884fa9a3b347c68e84fa9eff20fc40647c7910e1f1a7bec2f314a93dee24e83c29ef317247ba47a5893a0f1a07dc0fb06851dee3bd87a4810f05740434f77874e0f0a7bac3a707893dbe2eb825e8d3f0e9c7b742a5854a16b4330869e9ecf06b401447bb9ece1eea7b9c61f04c53dc639281e90ba217543a44f6f8bae0f127b6c5d503cd3dae0cc81e89ed303fc0a34f67912e21027b2c119022600a240ec20d04c51e1e28b8478885f14a4282842f0f0e20721e4c3a707913d8e7a7854e9ec30e9c2eb83c89ebf06642eb81e89ebb083430a823a9eb7114423f479590f21e527acc89710391e8643687a090cb21e44324f578cba1a627aac51308293d4e2eb81e69ea32104416c8971059207e3d988428f031e0440f47878f0e21042a74f4f9e2a210a419c84910653d363bf88309e970d7479b47b58fd6220c3da4f498ce60d4c3974f478fd6220c4474f45841a097a7a1c78311213d0604485f71e6d3cfe2e686d29e7b22544444f3386a23cca79dc2ef066e099a79cc19b033a0d0a79bc20d04753cd639183670c361cda78cc71f1e313cce38f850f0ce61cba78dc36f1e353cc678e83949e5f20043d9c88d0f653cb60d5835f04693cae40087e9911a1fa2794c3a9075613ea793c1050cd211ea792c06f07893c8e13c8f21841a0d7c1a14f1f82a6143c0b04f1d9e2a200278dc27305ad3c66287872e909b1f14403c8850f991e163c288068ed71dac426856e9e2f114423d4f15911a222a789c7ff1e23225c3dd4f0f913e1f0642487c0912b225c44a4f0d811208ea785c35f046d1ede44a88970ffd1e0e3c187b69e13054c282834b02c13c1e0aa852d06e605b22a9c3f9082515462a984d30aa13c162fa833d09f5) (ReplayFast.packedGroup 6 0x3a22387c0550e1d21b62dc81cc90d7157438a84ce90c7211c000485f843a0a243eb485787aa0f2c74448559d1e0f847414853870e0b9a04bc097005121460628fcf039921262e881e4908f211c74683cb1d0d211e1ef83d31d051e863d0800c907f17b47e9483d8b920f22093c505024d1176794845c907706647b848398e523c1241bc06d10d520d6025870e9063013c7f547a5831e1e92412c71f1f2d103621b840c82c3054c0b0416f82aa05ba399c71f0e6506960c781a48353063c0d4416382a6058a1d9c39f0765208e1798f1a82e305540b8416d82aa05b20e8c19103a107260c881c8839b06440e641cb8322072a39ec7210e791d0e39087428e7f1c8439f473b8e421cea404c71f1e911cbe38f872e8e631c7c39847418e421d023e1c8090f851ee640487b88fcf21243f3481b9092211a3fec84910351dce3fe87728ef31ff43bc479d8ffa1e723edc83f0fb51dd641f87748f5b20fc3d64797907e1e5a3f5c8830fd51f9644687e48faf22343eb4819911a20623fbc8970fed1fb644b87ec904321b443d43f790f20fda3e6c8870f99082e443820a8fc722143f147d9910a1f623b4c8850ed115be42b856e902f21542b7481590a615ba3fcc8510add137641e84dc8fef20d426e47e7907613723f2c83709b9113e412844e8fc7208422747db9046113a1fbc81707ed1f6640a83f686471fe419147d78fee0c8a13bc7e704ed1f363f2827684171f6410547738fb6082a006c77300191dc63b8800c8ed31da400647758eea00323bcc77900191eae1d38fc08f471c9c7d741a78b36069a348c5370d211e4e0378f7a8edb01bc3d1410382b6040a333c7270ccd085e0cd821683cb06640f243ff87520ffa0b4c15702d107160cb81c48387065c0e141bf832e06fa0e0c1970381078e0cc81e28beb1ca42fa4285833a0a120dec197037905ee0ac817a8e6f1c8c39b469d86b23c622b1c06d10610f062e983c0878701c47af42ed8a3a3cd211fc33706620b9a000c83900020e9c3e680610786127434e8e9084730324014413784720ca411f40018f9a0004031869f1071000673c8e7d1d021f3441c806500020b4474d85d31ee9000641c81371d220bb43e68065000216e47e487d70ffa217c43f8f750002174c74d86e50d6e158c2ee469d8fc6000209bc7cd20121f3400080591072396474d85b905a23f243eb87fd10be3a5c43186df1d323a1436e8f230fa621b43d587cf110e1e4c3b68e131ce200fc1578fe508ea1a740768735026e406c74a486390c617740004e138f9a064407780e31c26390a791c39f1d093a5e3e68065074e120c1e14e8180023a043f18e9085db0e9c17687cc9d0339e441c87cd1cb20bac73e8e81059200042ed81ff14ad0bb6241848b05da3a6a749c0651ee93a2e2e78f749cb30e9c24d82ec9c2700cc7e84bed870e3c8a435c0f910d521d63fe87d690d70b8c0a648639fb20002407c5cd101d213e29f8f8e9073000474583cf1d0920c60cc82e31ed90f160cc83c4904f174c5f6465f911a209a22ec65f09f6040422e48138322094c0e641cf8322073a408c1910b724002407c7450da107a6036819905c607a23f1c3e51d0912b60c884ac8f9b384c00083e91d091ebe24984dd1062220c41c470f8b723faa1e3c06b07910f162ea8ff6807301c47b040019d2600e42e483a700020f1470940019d2600e42e483a700020f1a244cfa500ed0006000848905a23a6c3878e9107ce3a123c7c077044e1e3c135883f0fc51e663eb856f0ffa215a2cec06f1ff50f1e7928e78800312240c8804f00023a6c2e081cf0f9a22143c48fef00ed000674980390b9212240278191078239e42ce806b1cb209240e487cd0fa6221443687890f5600021e0c3a700de128c1e340018912013c74980390b920e9c03b8001026a120c1e0470f9d2600e42e483a717d9122674980390b920e9c2448e7c8e0b01647e245a38a2e11ea1e2c0650789167601c8f791d25122603883c4877b14ac7c940c7897a2bb2004c5bb0bda1adc43a887f110e1ff442787af0ade002409a40399d263a2c01c8049018e1b744088e1300c2018c02f8e791cfa39640c885c3077a3a0438d87050e223a4474d8e9909120b4432a86b710f621b43e9824903a10ef61de8fed1d210ef601c88111c26018c73e80611cf20b2474585c3018e1b740248e930e061c3c74d8e990922195435b887b10da1f4c7f840c78072012474583a11d262044709806100c6017c73c8e7d1cb206442e180c70b8a171c74b8e9b04a610ac24882d10f31031e4088e130b3a3a4c74581fb0bd2168c74a803900be39640318e7d00c239e40248fe90492170c0c883a10856218c435886f10f21ff440787d10f3a0ef40e88131018d167674580391022384c0318e7d0b86017c72c80611cf201241d08e931d023fc43eb87fd102616742e285c71d2e3a6c215849107793fb680b8e8a8b3b3a1401c88111c26018c73e80611cf23a0474585c300be396402483a104923fc43eb87fd102621bc7f6859d1d3612441de842b1d2e190c7494fed9d2617a42d18e9510c63fa22cece930bca1672431c42b0bd717b4316459d8072204470980491d16018473c80631cfa3fc43eb87fd10de1f3c443884f00be396412485c30322006c00e83a11d2617ac329865d1d3216742b786430c9240322f5c58b0bd6)) (q (ReplayFast.packedGroup 6 0x37fc6ab824b1aea0664014895ba1ae256c6f9493d92da05740ac80d702b605746818199127a00a2870c96d02ba056467f90c7849a035c6724d779aee431c67d50df89f2139c20d4d778446089c6ab4d039a0609341248d769a0713e427784e709ea340c68ec24b1a39434e6b182491a113f9e0ad815d21a524ee7f3815b02ba24ec112822719ce065c0148ced074e33c432383cb19e5434e0e081970aea00a249dc32b067a08ec8698fe709ce13e420d893b12ea43760708978a1b70dcc1ca497582b605744ba8977005125e64bc8407080633b24bcccf30812365a49dc33d02b60ccc0ae815904ba25b449e802912f224ec86d8974927b05644bd8977127a436e0608d09081233927f3c32b067a08ec869815b02ba436c0148da71aea065c6ab8cfb0afe408c3e288071fce3dd46e14fe782ba05642e1805d1fcd436e195833d0476434c6ba8cfb02ba05641d38da71b8600dc2e1805d21ba355c11185a11f3e436c3e250dd874e370c6d385750382435c6f981f921b1436e4038fe79fd607347f38d1aa1a713e40ad84e702ba066401485750836434c67d8da721b6355c0e081ed03de335c1f48df2a1b7369c1118977080a376c86b86451be5256e6d38223074e370c4ad81f321b30f4466b50d7874e370c1e78da6a1a7139c27c841b074e4334112897721a633b467890d7079e33da86bc4e709f2106c112897721ab434c67684030c8a33ca869c409080e191c6cb50d18c8a368a866c575074e433411389770812352c6c981c103da07bc66190cf87ba368a866cced19ce07040f681ef195a0fa467b50cb99fe33ec195833d0476056c199815d19d6097c125896d044a339c0cb802919da0e9c864c3cf19e125b60ad815d12da25ac01450c7844a339a862cced00820fa465650c38122058a860c6070c1e162a85fc5031e621cc285ec5410d82050c25442d386de0b4c1ca90bb8fde200a85cc19b0332097285bc13b028200a285ac52b0e42054c28287e4a16712ac257845109a1099615a8264a163084c131440f8a02103a302c60d0c0a162a857c6830d26162a856c52b206242ae7c8854ca0630dec81850a9903e1532853c81f0a9d02be0578168a14b05bc851c7bb0a9942867678e3707a23b8a70cc3cb07c6386284fc1d304c109962d681c484c309941988260904b14048288824a13b184c209509b83a6426611f825ea12f140c404509588b2040a0b8c53907021acc0b8509380d2078a848c3c11ec20b9a82bc3810a721d027d9c10520ad1d0e39086ab04e63ecc39f417182621d0c78781709ee702dc7b941bf8b5606fa847c895206542360e9825ea11713fc25f8548a06314ac81847338c02142c39950898a162092207c3f5081d421e0ee8fb8a10b0ec41d790838eea205a840c6110c12162a82ec53120b941fe1ba873ea0fb224c81e507b86a619e43975075814641d283cc20d071e098a83bc1ab056d41d604c8028a0e706ac0fe507184f20aea837c4eb083141b6351812905d541ae0ec82e4a0d314e481947fd88f613c420c440b8ffa102a833c3f5081541960e382d49e8f0d4c7a3872ea0c718dc1c7825f00d2098a830c8950e81417e22a810290571ee4415505d8d521cfa82dc3590a1e17dc398505983560ae282bc669057541561fa8430a0a701a401450519122206c2a4504f8c2e02ac11d504d89721542825c3810e7e4126787816ea08f18ac3a04f479e8e0a6a822c8991e2a2022821c337046d410628386710e5d40fe29a9032a07b19c434e503b9e7a1cba81cc7e7113d40de1c28262a06b1acc39f503386f640c6355873ea05f09cc3fa502d81a2098a419c833113d40ae2e98e928ffb1ff4448502982521a8c174502783a60972812c06f1eed408e2d08ff4a043169c7c2c0410381167e2cf82911f09407e025807684b701a412d417380ce05ca80dc06b1d153db60348f6ca03301140e05017808e16b415a81c2a02716547fa50118fc209aa806c04f09593f060f78fc0895b16fc256500b8f1201da2cfc2910b3d40260378f78a00317243d5459f8b3e06a22fac3f90be93ffe13c82e89f0b3e1417d471b8b921c6c2f44ffb8bae07927fbc2c914ad3fd601a82231f3d3fc602c82c9039d3fbe13c838705d13fb626f84a89fd315c47ba4fe5808201f27ecc57103813f461af8f369f9f02ac20b4fc980c601f27e2c5a703813f062e585a71f5f079c0f281c317da07027cbc33104752f0e0328f78883b0bc417582c91785105e20b84e308393e4e30b865084b7096c7b8c5d11ed508e607c823904513db612d88489ebf0e2417446658db6116c33281029e9315343f288429e7712e456f4f3584f20ada792c5d503c9217635b882110b93c8e10a858a9e371aa456f4f1980b63c16126862c9cff18fc73f4e9b82d63a662a3818a9d2f0e2c1a14e9580c208a2748c7b70e81204602c88109d131fdc3d84e8589662982741c2cd09162ad2740c65d0df2203a73ec11502051fce3f9800c8ee31dc4062483d9cfa21ac41e4e7d911a21540004e798492214241ec83d000139c6617813118351e6e13f81028ee31e6c3b84e438a2e384e23c887989e2105241ec84700ca20f443c8e8707c23a7244bc07f0edd22360328f76910f019441e48858a8605ea441c3fb010d21fe6a78d5109f521ee1c38f3a90af1dd43ea485590ae215243cc3eb07be) (ReplayFast.packedGroup 6 0x264c20284231a1125b66758ce5084609244c9483981ba19023e7c3a70c8233c46c9840501ba0e9c6b3833d066609746878249131d035e320815b02ba035c6da83a70f9e065c02080288f9f35ac6798641067a0cac19982350002088c06e825d1a2609245cb807b12d9035e6b586410f9e33cc0a885c300ba05740ac80d71a2601fc73c842b0c7e377a3e7c33d0666037412e476f85222e62320c76f12f219043e78cd31bae0f5c6df47cf8c9205423b7cf790edd1226027848909591dbe320897919a6375c1f18da28c8325e43208bb719ee37dc66988390ede1a7c6b8804f095a1f3c3e38f750bde011c6d190231aa51dbe4bc8bb719a620e4320893d19ee345c6fb8d2f1b461dbc34f8d708edf0e7c03f804b005a064425683e70f9e37a43b7879301de34fa41cc979176e36fc4bc8bb71072334a5dbc64b02a12e6e016803119d92d967ce8094963f0c0415d46418c820542132c04704c924ee7458b1107d20f7449d4b11998e0f3c66149798fc225ce4b98ccb07c2330a4b9c3e907de365a406c80d162124f619e833302ba056406b8f6f0f5524ee7458d92901b1a7c100480b8b0218723f0c64d02a11f6631f81508be317c47d3478d836e08d22f7c15b02ba3f8a277c5790c3909be1658bb682a305446d3826f19ae13bc0748dc30796376a277ce8b02a224ec1378cd70082355c6bb8da719f637fc81187c90fc23de46f983e11bb63dfc06f8d1a884f03a46ed426f82a2369c1f48df31ef20f446e1404d809a01da0a8c93b06560cf411d826f09de054427384f908361e341138be5044e367449e8e8b1b260f6486843b380fe02520a8c32b067a08ec49d826f09de20340a88ccb01d6330c80d83cb198d0546277832b067a08ec49d826f101a32ac258878d044e00ac27c815102ae139c0ac843317360e7c2cc8409083625cc58f8b650ab603845fc8caf0a5a14142a5807f108202543c887951d16202c66383b312f21da422487f70bde109c3ec4b9b86560cf411d893b04de13bc4068cc292f3015c30146458c8a334a406c78d09f2139c20d80e9044e24f23c6c4f909ce32b4020841b19da35dc406878d19ed24f64bc8a72901b3a2c86444ef84de13bc406886787ba20e61e88da2901b3a2c3c7cdbf07d2364a3c6d0d514e513be321826f867a09bc120893b065608ec277802b0f1e2034656804119da35dc67385990f192036113826b0fbe1f743e3880d034e330c0208d4a8f1f13e42738cff19b6089c20d8b9b1b551e367cf8653a0221f22277c33d066609bc12f82631276090401584ef0f1e33b41e8878c89df01443c6865309de371a3c6c4ef19e1194e113826b0fbe1f744068d9309df175c3d5426f86560cf411d88671aee2fec659826f197213bc6928d4489df219c659826f19720cac19e823b12762fec6bb815d02b220e449e8f6b1a6a13bc3c687e11efe194a43fc52d214913be01584f909de139c27a901f00ee3404028900110fd34d60158cb9127a08146a982d91a6a013403b84f909de139c27a878d0fc23dfc68083dd0f5621fa49ec5d70b96353c1ee8d52907305740ac8b97049a194e06b8d008c070384657426f8ca60cac19e823b10ce2fec2f68d770b36069c3e488650c06101c3f08f7f04de05740ac883901ae344a41cc39302ae0564220c4410315194e659832b067a08ec49d886717f635dc27384ef09f213d441c802b19ce32b42cd8f9f0f8a201c7d18653201a33aa329c5ed19ce166c0158f9f0f963f5c3e2818f002600548028cf70b9633b41cf893d0ed6194c2f2858a927b16f46789001127940161f48cec9f470cac19e823b02ba05648638b9699670cac19e823b1276219c5fd8d771966339c2cd85ed00563e7c3e488650fc2180c4bc80df1efe3392659c4e709f224ec20d832b067a08ec4338bfb0bda35dc659859b034e1f2443287e1101a180c4bc8f7f01be34227bfc24d04d532ce6a58b9b881201ec5cd4bfb9aee33fc27c84e7083636ac5f2c40914e5219e195833d047613e4273841b10ce36ac8028cfe92b7172c0f2486789ce13e420d893b008200ac195833d0476219c5f28cad12b633ac0f285cb21892f960ae8159044e32cc2048be517f6035c6814bfb97ca13bc19981e50baa1d245fd862b17ed32ce1138cc31966358c0f285d70b96433c6c94cb384962e5a433c047008200ac0d890cb044e219c6618cb31ac6349612585bf009e09ac7d181cc996707ac0f78da306660ce41ee83f11b2636741e18f610bae1db45f5c49b05d1219e1138157081216644068be5163e2fac433824b1efe0ecc0868d25196607bc1f48d2ea19701040158cad12b633ac0f790c5a18a33da4adc15d02b2092c2df804f039a1f547eb80d7127b407c672493b86560cf411d84f902b6139c0ae893b12b6065c0cf8fe70052106c1d3893d21ae089c8668ced19e2432c67b81f907a232b286bc3a709ce13e420d833d02ae0ccc67d8dff1b4e370c86b825f1aea092c4c780911259435e0f690d8927b0cac19e823b09ce13e420d893b066625d449e8cfb1bfe369c2028ddb21ae25b40708262a1af09340708d1a927b0cac19e823b09ce13e40ae815b12b6106c0cb8029033e24ec19990cd04be24f24adc93b06560cf411d815b0666057486f8d7712ea435c131825f033200a486e8cfb12b6355a86bcd7702b605744b690e1127a))) (q (q (ReplayFast.packedGroup 6 0xd6428787b31e2a05847d9869c901b074c7dc47d58a6240d23dfc6bb0d7e43023d3c5391e2222540b682cd0e7d1e96295854c892f14b425c8131092e3c1c26a90a28f430d7c0ab80a717da13940b4478f8a4e14142a6478b8f7e05b2220c07f006611023c4c54d0edb3e4439f469f870e409a325cf950a9d17be19b8327035608da2cec25f04c60214829448d86be0c340d5904320b112261a690408823143c0b143c5891a1f92199c391110909b60f583c4846716a42f840db809e21b2061c5c70e0617a2026c0611f0500c60ad815d018500b624d86d4805700ac016804d199e00c466583df198500c6015804d005a333c0188cc307ca192c669407780ee36ec6da83df1b2501de03b8d9d07a6365a03bc3cd07963742016c02d009b013403284f8805b00ac13680d9005600c402680db19a601dc665859d196a0e9c19e8333067232bc31e8cdb04c610941268f79104e01c467082ef005a32f206dc02b04da039c4b9404d81b600ac588804c835317bc4b540db81d2013406d85ef1b69036e02680e9079e0f546cb404d809a00ac66980e9009a36fc0158cd3067a0ccc6eb84f900c6017c34f825d1256108c03c8baa80ef039c136404d8c9200c2025c03b0b423e7a015c0310c9200aa016c2d1183500ae03a8031067a055c199802d08220f741f783e912e61e840268d9301b6003c0158043008a24ec6948d4b1b5624f413185951a12012c126880d00ee12243c587891ac61f1c3d385d71ec20f0c0d4876d09060b0c08381351a6d036e1d3803102ae057442880b51ac6036c10c82330b7234246a58831005e21343d24411805a368c1f180e71bad030e0cb8045005101362088d96805b00b4433878e805b035c035807100de01245cd80c3005a0fa46b18d37106a1f547eb804c805b00b4061cd1707d23422016ccf71a7e35c4495802d00fe030a42dcf630e611c6e022871a82a305446eb471b8b5608cc0e044f981c6035a213c253085639c45b74151932636fa018c0311b4d030e061900a8063109c66b83e907a200c41f38df31b8637b427c8d570b42054400e800f10a235d46ab806f1a8601ac68d80490492216c67d807f1fea030c3e244f982a201bc6a1801d001e21446ba806b1a3601242d384f91b1607dc38d44f984920b2480f8fa50391109e27c842682a3054442dc4f901ce376a428c15b02ba0664038802889f321446d3843309ce13e4209885b19f625d41f18cd692eb0cf4195815702ba00f411b80b490a321444bc806512e925e642d8cfb008a065c0ad815d00520e9c4bacda70796370a42dc85b10a3214466b485b92ea346c044885a92eb02244ba8cd712f2108c6e1806502a125e64bc8d75016e10cc27c84e70112106419e832b02ae0ccc11d825d04922ca4614809117cd25e64ba8cd70112018c0a84975816e10cc044807501d521461f18da68b1b094c2df842510a1030e0c8858d100e07340e480c30ace04ac3b4496d8a7205ba42dc05f02a120e60238fe68fc3143c1ac87308fb31a443e7cf1307291e861f483f11b391a7e68b83d51a1d19160388ffa8c07143c398426d81ae0124656826d195e01a4301864519ae089c3218cbd0c82336a322c6490c051906125901d0959180e06b826d195e01ac6638cd30c060f54665460384da180a220c7a1021d09b605b826d0c9e03aa136c0d70c82331c0388cbd049201240ab815919a616e434f826d07261102320c0b701d61914126864119b51916322833d016e0ccc131869f0c830ed4320469f816e03aa322c0b701d62a2c1da842b19b61906588864481af1f8406b45ef87aa0f846c940d78fb2190406b896d0bde07c40f688390d3e33dc1f08cec8d3f190406b896d0bde07c40f6883906560cf411a84f909ce105434f885b12ea0f843e7497589f2190406b84e7033210544b685ef06560cf40f6823503e220e40a8807b12e9216e6df8d531bee368c2108223080a2fda41cccf31b2e377c6eb8d830002408c2d985930f8e0f941e7885b1ba236d42ee8e590dce37922f7c96d0c82035c0cc815b02ba20e42f78cf31bae25e41d38ffb005209040208001131b194c809497992da17bc6eb896b9b2e0f3c6da45ef8c82035c19e833312f201042f7896a92f3190406b896d10720cf419582350d3e2e744bc83cb07c236fa4bccd93084236aa4bac15b02ba00a44ba85750b0618744bd84370eba25fa41cc219131a25e441c498d80823f9a4bcc7cf07c233dc1118d5292db190406b833d066607cc2e5896b83ca0374131483999e6088c00047cf931e33b206bc83901ae05443e78d030c7a24ac1f090d29257345c1248d708f9f2ea4199833d04ba0cac4bc823502ae1f3c4b5892b01223e844c647cf81ae0ccc19e825d12da190427c815b09ce057420a87cf132200a25d4c333067a09744b680d70c8233c46758ce5049226442f78f74932313e4273841500f62eac21a8ba892db035c320833d02b60ccc0ae896d107209745db8ceb19ca108c1248bab132201ec0144bb786660cf441c825d065625e411a80d70796352c6848d630446108c1248be693270f2c6d1496d907225b24c7c2231a9525b619e815109f2139c20a80d7066625b24bcc0d70c82054427c833d02b60ccc273815d032e010420a80290f9e20e44b6c25d12da25e4681863d131e0f546b8498f84920f2c6844979931e) (ReplayFast.packedGroup 6 0xe527a0c3590a1e1ecc78a8f409b470e046d14be786f22f9a88bc88910113d062088f410e614116287904520d14456351907ea2271ecc0b051118f663c5478f910f85261a72886c5a50d35442e10387f48f6b1ed414d468b8d16162a650c04500860ada62dcca118b6317a650cca119521ab46514ca18d561acc650506fa0de1ffa884c13f0665441e0078120a20b0d8c85f8736a2073e6c87151018576011c15c50ff807e07f23d3c37b0f4e1ec287ec539070205b287dc3630d2a146439b50f987021e9a4b6c38112d943de08e87868837145c20d84f108fd43d68718041056d43ce6dd87fe9a6b34d456350f189d205ea04fc213013e220a877c3950f6e40ca876c61f016e0982843c13f210d045e08b81bb83760af2875cdd10e8143a60cd819904bd439e0ee908700ce0982872c3611972046c8655049a0ae0e0429c9048a1c70adc86481c0a1c3075c13050df84f21a3433f8b9a9fe71ca47f950dd84aa3ee286cc51708ed409e44a90270e420de40aa8f11112a25b416780b70fea081c13150d7827e04e401450d5a19e01b412e50d38a2e41aa167c37b0a7220d4167816ca03b40743d8508f911214d484745af836616ba670c72719c1434602180450579433e131825d03cf17440f34f818a2e3e02057c51f06c202ba866c83309253dbe13c83891edd3dce34a8d1a93af0e247b949d593aa275c01450c38d1e146c86150cba192406415b4217842e10626ddc53907023c4444a8dbaa1930adc2d682baa18f0e2417350c580de05327bac3891ee92fe613c8bf8a187046c83550bf857216ac4bf507d86ae410283dc51d0c261cda837c89510691fb60a1901e849f0ddc44a87ed049e1fd2835c4c71e2d41662a0817aa0a73c7434e504b84f23dba823c541028605ea6fbc783113d18be3178df6a087150c794500d8b8a403281acf2f07291e2e299878aa053017c031825c9b871a8c0948dc2a04f187c82b502386b23c7a35cc4570d7219fc6814dbf870214e46df905698b731743548c5aa0430f3c7144f7987023de280fc27905c9407629a906099e70d646794fb381123eca6cec3590a1e3672809c699057140462f0858aa01b171c3a4500b9e2a1a72802c6ef0e5d400637f86d49ff7041415b4feb8b8e1b4a7f3c3591e3e1ee483e4fe38a660e043ea81311b7d3f5e1bf905c9f6f0a8c1a14fb38f0610427d2c06102993de6106825d1e8a02dc30f8f7912d93e8e0318f249f43098c12e85d11eff018c0f34f7180c63dc27bccf0f20ad3dd609f906a932718444c94f738d823dbe0a182e89ed722547b04cb98a3632e27b1c50b080e1cc27b0cddf15c13d7e1c3820d06be06ac17f81d3046e3d1431e81fe99e73c7c34e810519e53c8e28b87fc83d3150c1c881e89cf30d343974e718d9a1d226ffc1ed04b9136e26d873e96431a8c41a473d86960d24590424f849e1cf26fbc6070be937ce2e686da9bdb06ac09b46398c723e3a6f4c68d03660af26f2c617026d096e21589ea83d307a412d8cbc9bbf14d48234ddb83a60b9a6e8ccad1141371e7a984aa9b8720d46dfcf0f02d936ee41a902902d936ae0ce8d009b4f077c7a24d7186ea35c26d1d0571ee625b26cec7311e8610426c5c4df20dd360e3948211068535de1af81b90d1a0ae26bac61f0ca135c644488931ad71e9c6564d678bb6080a67bc0b319ed358e33489749aaf179c0d581fe864302247c5424f8642093c16a4d5382b609ec7904d4b8a1e0d646a581609a9f1a3438e4d0981aa3422057c117015d352e7a1869c9a8b19a43974ccf8c22333a6a1c06d03c934fe34c82ba9a6f044408b80289a6b2bec17b8ab69a5f145c2094d298cd2346e1b08fb696e30dc41b98b7090770d7c19b82a3046907a60f4883b00d20cca12dc25b107601b40bd4d17866e0ca419e8cec9a272bcc0988a489a1f0cdc19482b89a13034c0144d0384fa199a4bfc2b90576011c0e0484f92fa25fc2c546bd8d7a213a680c27b005133fe28b8bb708ed33ee788816e99ef147c0b4471b8e360afa679c669057d32d63658cb4842f0fe41fd821699e30e3c39286cb0d8a33b679c8f23068533ae1b9836f16fd33961b88ce499cf3c542444ce586de307a670c27d0685336e2b985710dad08f611e82be99af21943e44cd386863ce4108858a999f06e409b401f803e053265ec54307221d2265cc11b02d132d6362858a99673f0409b4caf86de3cc2656c785072932ae34e81050cd211f2614c53302dd2fee1b280b304752fe61c4834297ef06ac2f782b697cf04c45f2c53302d92ede2788412975306cc1024b9b8b162ca40ef82e696df09e44ba423d866e08f2594c6bb0d7e162a58fc2791ebd2c460d5820493270d7c0dc8991841a08da4c7c6310c6a162a1dec7210779163602a858c90db0d3485f41a98d1e21b20a8c1a902a1103e21b840e92f314e4825497586be41624b9c0551fd51f6e1d287da8fc70e943f1444f874a113a13bc19504ed1f360ca87cc8ee7064c3b9420b8326082a1fbc3a307ed24ae1aa892a906b14e441a47d586f61f52208c359082125ae283907a8e670d5c3994827874e209a2f5c42b0b7a09342f5493d83f2408249dc3811e22225429c883502da1a8c09484a89257143486148858a1a0e5479790c290db09e408d8b1e90cf14e44448f11112a05bc428c24d20ad20d61c0873e9063)) (q (ReplayFast.packedGroup 6 0x1e5e18982e88ac300d411183b308d61e5c2b087cb1fe911ae4b983b30f2a1f420e6c24d0b7e07342358f04a3ff02a420b51fd91323c543f051fb89661e3a6e8cdd120fd45f6295917d20fd138e27884e308ed441e07184168edb14ac3b640198032441a78bc81f0a95144628884c51e2d08f61af81ab047947e628785491e9e1a728fbc52b069a0dd42a788411086212c44a8f150f0a41fc39783950d4619a4178871ca3eb0d343d287891086212c78a8785238f39e437183948deb1bd473c46898d12471a8f9c5c91f8d47c62a88f952281182e30585f4a3df0e0482e5131868e44c28f6c527097215328f5c35102c1377e1bf87889aaf0c346ab4bf586962fd2646c52b1919116e1bf8dde83530d840d4433d8506116a195c33d005617dc195823a8b3b43a42ce441d8252107211cc0670471125e3568496a12301bc84851e9897a2b0a81ac34b2069219e1b88866a0c314ac830854ca3cf0dd41b8836f1845462e25e8a5e9d5f46cc8c58e3d9c3e0f8471e40c78986031a72eceaf1cba092c73751e586ae1cba8f1c35502c547861b68342a3bf35c48444bf586aa2fd200bc017001e02d281ad03502c52e3e295852d0a4e2e3a8eecf432111476e3d9841101120d7c11d833710613c364188411066e3c32440c37311014766126896ca3af07f42f451d59086153a2ebc5d70b15474e1c083bca3a3130c58151cf897a10ec56851cd8ac612928e5d1b3236b387c8da8e3ca39313c4271847aa38f0d8c39b517da2fa227a3b6c76d0a9d418683088409ea315347a88494a38b14ac83f51c38d1e11fa8dbc197236d47062908736a37f0dd41de509380d2424a5fac35917e909ee008827b022a438a65cc361197139f622a8e7c8f4709f43d151bd87d23b325fcc15917f122161aa8884a377185487d51b98696058a8d9d1b31dae0f4477451b7833608da8dac3cf1c5546ce1ee83e91d8927e628184ff13f146c609484aaa127424c7928ffea35f0e0443f4e51844a088c72851ad8b4a169c15c4c738a0613fc63951ab86960d2459151a9958612cc56251a795de12cc57b51a59e9e1cba5a1c5050a0213fc5a149d38a0213fc4e951a386c642bc39b47898a561e228d0c51d0825202e2b9880aa33f147c20951978556465a0fec19703f9467665080b4a3370294014519984f20e2c1724e7d84f639f27c2c5ab1f0913be2b884eea1eb0cdc19490f4a32f0ab423f51958d2e0ae28c9c0250b152d1628185050a022d123d1c6850f45464634b82bea31f0d7c15d4cd386be334a5a8c5030a0a13fc5a841fd833207f28c6c7b31255462e7708ef307ba38d28c4c03f057d2c961a58349069a2c92851c52d214605b28c2d185097212fc5744e978e4a09e474b51878a4e15328c2caf509662bb28c1c33706520afa638cc7118ee12fc637518180ce01a480f517f86920d344c14d019e7234041a1517d9036153a757c24d04923aba8bdc57b0ae21a62809c197033a16242bb9012a2f312241a68f30a2ef14b41b987bb8a9e1eec0b751758f9e05ba638c4b9096631c28b9cac3097e2b228b8ca7d097229e28b7c26914a542962968373214945b626184b715e934fe15d865d219234fa7dec81b0aa1368e300886c98fb149c249401f802e007a345c8951e2208341c38da28cfb19f434541bf837e3ef420b460386b21ecc78a84110c06022463e516b9e7a1cc2689cd13156d45a62d6869a847f0c1c0e9823f0d3d07162d581c49bd30c346f44285838600642b98284a2cf0674012801b02920bba8b2c51908ed458e09882d699ef0d9467b4f6980da3da28b0c5411fb9457e1c391208f6b09cc3da487b90f62a9214dc3470535456e13f915a89b706443cc81ca849f225439084db049d45761a68730852f1fa414b46638ba6198a5fdc61717f5456e183880c8fdf02dc3f74dc3870e074c1c08539101a370c17342d584e60dbc88c90bb05a93c4e7899118a2b30d9c1a1511f835e04da808c5e520211ed61a887b5223940be28b847e98fb17dc09b4c5d86ee40ba62ac38506ba447a626c6ab20dd30fe62a8c45189a30fa62acc55189a317262acc7d05ea315214bc105052d455e14082e6a2ab074c1c38f78a2a709cc14c50eb86ea43aa22dc45b0ccd454637f915085a709cc16951518e16199a8a7d1470e810b4e17982d2a29b3c4444a8da2a29714d45704c8d8a6214d46465135868e4502176c68705d93c7e78f869d020a44d28a4d11d1e8625aa8a3c359113222848a2d1111959450e0cb819903fd1ed608687b49ed70dfc7b5514186ea44c617c8394a0cb1ffc44a905c8e871aac3a14c4d85e60bdc6264c5d85f2317262fc36f06ea317a44dc2210fe921ee8988ac68fdf04a4351861f10f51d0e1bd82f504e6055429c883512f21d0c44d80b7040e1fbc832825ca27f081c0e3825c9ce30e2c738513d913220d289dc5c90b15411e1c49046a2730e1c0e9830322721f0444f883520ae1a8c30f9098a2730c0c1c0853912da05b489bc0b7025244ce899869ea26b19a48355133866e2032898c2f915f544461ac911085af0dec35982d70fa944be083810b0ef144b60ee825ca2570b7c12e512984fe0d0a893c5a70385449614091238cfa1e8a890cf11112a36ec19b8da2a23f08347a088990f7a368a7b0c37f1ec1423e8478f32a23b0d44284810d02c1446e400911986de) (q (ReplayFast.packedGroup 6 0x16419f832d037a070c2d5823a812b01645f540498092156c0e78da4800f21c4439876b0f2a001c04a41cf80920fbc1f881d1039e1b7439387251b4207bc3898db083df1b7437386df1afe26bc6d741cf80b236840f78daf039e35947a9807100720b0c7458483093636b46d885b30bba195442e41cf8b72013c2ee8859100e073c161879309b634e41688db083df0e9c1da80590e5213dc1a084ed066a139419d81970b5a0ab42eb866319de0b9c6bf8d6505961c2c5e241d18092163c6cc864d1b5106466628049874e1ca419f84f70e4e0d04276833509ca1c9419d8197073e07bc2c983e90ab2175c331858b0b62173c610804900de01ac03283bf196e0bbc1338cb1197e338c66e82d104a6064460e8c1b1846074431086af0f3130860f783e9032e15642eb83e510ea32fc3938729074e162c2e784ed09ca13dc1a0866319c6334402c833506761e4c65b82ef05a21bc666e8cbf067e0cd4378487580b23f922acc1ef07ca0fa42d685ab0ae2164c1cf833506761eac7f4804900de01c40328cb7197e334466c8cdf196216e46c08cdd0bda094c43a8ce30ab20b9426d487583221954168856f10ea07420f7c0590ab607bc66a8beb80ca3f922adc1970b4e33d20f7c3e700b20cfc19a8deb03de15646fe87931a82156c7a98d7305a2360442bcdf90de3097c1258ba48ab7156419a833b1fbe0bba0f7c7931b12016419a833b1a8207bc6b982e51fed136e39387250ba6215a0f7cf5317d600e202cc0591fbe136c02c81ef0ab633243788dc08baf1ca439383a70bad1c3e28191f689b701640f7855b09b63354383c3cf1989136e1da805903de156c1ee884c80b3156c26d80590dd732fc1f48d648ab31c9c39287070e2501662ad8559198a15642ad84db00b20f3c66440598ab2156c26d86eb10b2201c3878cb100d6406c66e84ad00b232dc4d98f7b19a126ce1f28cc48dd7156c2ac86eb198926be393872318411bae2ad855909b616e42c986eb19be17741f28cd10e4e1c9436e86df19c60f3c66487138ba6126c36846eb8ab2136c4d9855b055a26ba2acc4db07ba1c4c403885909b626cc2ac8d670b22361c1f48daf0dd636826c3c5b90bb9359e39387231acd156626d855907de0fa46cc455993660ab4389880710b2136c2dc83e90b221c8c3928d951b5e177436e86df1b62156401683030ecd1c4e02784db07d20f742568d951b0236b2156c7270e460ab438991689acf0ab4386916898430ab48b4482787361b6226dcd67136607dc2ad8cd51ae60cfc19a8da5109a0f8c1f38dd91bd6360412f8df9049635cc2df839f066a1c9419d8793104e35041778dfd05a230846118c1b0d4a188426d85990c9a37d26c0c729067e0cd439285cf2036097431d4d678ab626cc0fb8cd51a5736941f387191bd526ce2ad89b30405099607c82650e3a12748624173893e05ca4d9c1970b4e33d44d98d2b1a7b36541f1864f1b7134ae1e883d70c9e36624d9c9b30ab6065c66a85a7198a33d46954d2d893e1b42695ccc90796193c6664cf58e521c9c1d3913a99df1ca427b834109da13946d88d95074e198a4ddc6e71fb63eaa4d9c55b1acd26be1f28cd090af126c36d481187ba1bc61f48d948d3326ec4d786a91365156e0f681f524221bc42ad902b0d311c166778da107c2375234cd2191cb2483c19d833505ca20441e78d391aca35fc16486990dfe359419f8727066a1c9479f825f1b5a092c61046998e4e1c8c39286dd0dda1b4c36a8daf0ae2120c34c870508ea34aa408d20f06760cd417287270e461c946c08d691a7636544088593100e216480084830e0a34b42ee86dd0dda1b4c6e585710fa711d434c455b8de248440fa81ed09da13cc42b920f095e486490d8cf50ab636046b48d3b1b2a1b9c40885931fb5156e1e78d391aca35fc40882c909221b9c2ad87d30e0a13244108d2b0d6e11d432a8dae99eb37341e78db099df0f941f58d9890af1bc490881f503da03a403283a700821ca419f84f7066a1c940cb80e301ba0974043802901da215c90a8cee90af0e7c1f08d3d1ada361467a8d1500b220440c8803700fe215a677cd6519de36646858dad00fe1632378d21f0f26487c1e08061242207d40f68d911ade361c6f885b90dce3a2c3784d9187ca0fac0748d988de335bc6c38df11bde3684165824b0b263f6c0e546e58dca1bc46c8521fa42203a490dd21b07aa0f846ca521b9b720f3c6cc5219a4320f3c1ec8da0a43336f41f28d94a0031c94800521183f248646e08da50796484290cc1f903da35cc0fa921b243203746b98d891a820b2419d833505ca0cfc12e922101d2487a910c7290e4a485290dc1f903da35cc0fa8d890e520cfc19a872506760f046fe82e70596486c06e825d01d2485490fcdd91a3237e490ec4251835486e0fc81ed1ae6486612582491bf2406c68c52179ada01746dc52158b9e18ea909c6e70dca361a908c0e91bb1483e2db85b91ad121366e08da507a233522c8c5930b2236ba025c5c312e62134025520d844a3e7a905d20b079e0f64724520b9c8a0f9472541cd884a0732904c6fb1f7521e628b887908fd44ae19b912aa40f1e947ca9118a3eb0dd428191f4a40b12fc27f87a4a407200440292018f663c5440d87cb824e1a72297c2f7223110c63f0852f07ea3d8c04685f9086210b402b83b92105) (ReplayFast.packedGroup 6 0x7261d38ec307ca190c771417380a20f4c1e683d91d9e07e40f980011d4201740b986431da505ce0b986491da105ce112864080a3164c1d388588047198c20583a7004601441f186df07960f842b081c91c5a190c3248e311c5e16640b98e11007608947cf8cd71ff905ce2cc85ed074e0f8c1f083cb1c5a33246638027003a00547e081f71c2e38642df81cd1c1a0b4443088071fe2072c70781731c650b461d382d101b238220e6c055039907261f083cb074e038c06e857503f207b47348e4d1d5201fc2c680371dde0724113863f1dd9072612480550afa0e9c2c3846b076617043c88ef1100e1d1437f81c905861b4a2bac3cb07c2037407183a70b0600ec2d0857503e6170a2bac3cb07c215d42c1c3a70fc63a3a2bac0dd01c60f841e583a7007616842ba858303f6170e7348e4d00fe088c5b28ff48b070e9c3f18eba8aeb0bc43f181fe8ac3008c02883e107961b7c1f18663074e38ac77481f903e6211c75384db81c6037472585611ccd0146011840b00a2241a12dc3e9204101462a888430f663c5441387948047102c01183a71d86014404480e301b2104470e8e610f660f744218ecf0aa2190c12d8ed280a3102c0118d971b320e9c7618ecd0b0615f42ba839d003a00542c38e470b86387402883dd1d9e1c5432186491da63b442de85ed09b6089c7508fc1000204dc0c7859b034e213c4c087c50aa21dac421866b2015170e2058023074e3b0c06e8e610b8617dc31f87e11da62244215881b0aa227aa2e1c0230816391c3318ed1044e241c2a88843118204dc6f681f511a2444475940238cc6102c1d385c310e63b1c1f78e1b01c603747228023074e215431f8eca80470e9c722840b1d92105c2038023139d21561d38e5f00fe3b1c1f78e1b0c3e10942c689eb1d3e10ec0f689cf10aa3e4c111897a90e7102c2e183a70fc6386c32486431d9621d406c887290eb0e9c7648d931b2a007400a8e45082e101c1138d2512ee32cc74f48738b860e9c76287150c863b2c20587e31b26365428780eb1cbe022421288748b870f541eb85c31c420374732842311e1170e20586630b860f5c28787150c8619243f181cf198638942108873011221d620887b3108627ac21d854d0a4a3ca44e7851709a121ce71184171c0e21c620389ce8fc7192407184170046273c21d89ea8047009c00e8015004610d421c89d48b870f541eb8e1f1dae07cc751805d0b86190c3248edb1db21084125883f0959198e00e801500fa102c1d387e30cc621663728e1b07a63872372c3df079a38a2331c57d0aea0e9c3318e351c3a38a41e786e48cc715f42ba83a710b20f2c1f08e2b0cc638b242cc57d0aea0e9c70f8e1b07aa198c71047e3881615f42ba83a7120e1f8c42185930aa20f8c1eb83ef1d8a198c763459387ce164a3f1c7b31e2a1e542be8575074e1c4c41385931d860f7476686e5a142198e38a85e88caf198c811462984f20d7c83b440b8816241a218d1dd1255102e219843f0816143c47888e90a52209c8ea440b887e039c42c843306b2143c0a9871f073a228c47888f711d214a41fa854f0816210442185f70bfa18042fc8f590fee1ecc78a86e51182408c208869d006603cc32b887111a2043c7e8879f11921dac3f18629086121c61d388090526243c26388ff076e1c64758485d832606543eb485991e210cc48384bd0aa2210c3d990231e2a1a7423288410a1e054c38f85290fee0fd421f88e88817143c20587e0904f1ecc78a841108121f82408c39b23b51e661ba83948aab15542ab8f288f2b10443f080890bee105c4744793921e12e447f471386b21ecc78a8f6308211c1e474843711e11b963d98f151956408a36fc40508063672331cf430fc1177633481051a9514f6392853d1e5116ce082866908fd16c62fb85a7811236722c9c3a707da163e1ed8ec28ab713c469741cb8596092c0e54559844600d420381a71f3a0eca26dc2270c81133690986e51be1109e1ac8f310fc1107667182cb0de101662ae8058877f108c2108d1e876b190c6e44341884a3442168c407044e3ff206dc24b01b50ab60748cd483a33f7c6c040c386fe140c3c440598e32209a024c0590186012432781cf839e0f5c1e88d98839f33341e58cc48093016402480c31a7a33220e1c1bd199236e41f68dbc837b06f466683d319a106f61eb83db1ba9030e0618059009221320c8c8110321030e0248059018606463838cc881870124408405f9b1e33341ee8db880b3012402c833f065a010402f9127037a070c2d580c31b82486c072823a8187016402f8041224e012406180e5039d030e90d81d080bf21d402f804901d20184031801d00b21ca419f8727066a0cec0cb825d012a486c0c88db91a2235a469d8dc10492169c061858b05de37342e282d1243a37220c8c875009203a490d809500c2018c02f801d00b21ca439384ed09ca13cc0cb81d1127a169c10c858b055a465c0c842ad8ae2030c2ef84cc832315c490d8095066a0cfc12e84ed02f60cec27982e503220f2c6d28d390186171425783411a0a341c1568d2086830d046b08d7d1af21244166824d18390d062138d8d1c060ab6248841c83df37040e8cda5079637620c8cdd91ada485c2e286411bc1025604a81911b7a0f2c6ea419187be0f346dc40959b2a36641e98da08093012404a8190839f))))) (q (q (q (ReplayFast.packedGroup 6 0x4182011c02312ee1d644e4476b904e1dac42c47dd8fba1c1c2a749af86961e620e7c3a7039d26a610589068ed7116c3b5499f8a0a153a4b9c38312e5266e17e8f8693170e147a24985814e08d24c0c895119125ee02b903092ef06143af81a692e70bf47ff4971a23a23da4b3c67123c9230647488c1104a245a49cc80909724142496c9351272116c49648c9923e23c422d88c89297280c5038503235d24f6295893c928b24e44f0892b130924de3be873090e70124112800090e30cfc43843bf87aa0fbc70d434186820efc6f0842b1a290d0602883a71b920d046dc41cf839e36e466483e31b291a66439869914221acc4ff49319e7a4222028c0510f9301dc48343c589620072028c94b127e014430f89310fa20f143e4817d12a51f260c283c58c3e24fc4a5805112621f448df83c5077a0e040c087c8878b01443e3894b127e14ac30f83bd0a9e0e041bf8937078a25144c5895781a2411a498c75f11c2252c49f80510c3e24c44744953a37e474c4a2494b80a21c1a4a4c94b086e25224a6c5210d0e04940b447d38fa60ada49fc20b123d24f629489f2926f0dd41bd89a8878b1c8430f8841108622547ac87410e760c741ba89bd138e270c1fa83c5085924ce295873a926314048df43a986f60ef2028c3a900a2191c31f919e80a3069c3238050925f02dc8244921a2d6415a2f7c3a90bdd23fe06c80d690eb24c44b8892b137921ce34c86ab0d5a281a438c049046d21be830905710dd21360c8884c90df0dd44a247dd8fba1c8c3e8486386aa089c0b14859942a008c49c485580920cfc19682368bdf147c2f7482b91b2234447f82f3068e3c4c5f347dd89fa1f1c0ab8f288f2b0d943ca476b925a008c4cf474787ba38722e1c3930315082e3a8874d1056190447487d1041623c224bc38f0b85082e3ee882b02ae1c9442a876b1e521d1c42c872502ae3ca429f876b086e14a43ee854f10823c44416820b12ae280c8bb8691092e02dc4cf89b704c2074c4b3420b8a5210dc2a788431e2a0fd41d5871f069a122473c873110124224334866b0bf2082c4a6893f10c3046c23f420b8a52153c42587850a5e2104788881b02aa0dcc8bb816d0d221fdc05d80f704d61f7c3e6820b0645216621b8529141a254c8bb854f016e0304421899b1e2a422483c898090ab20ac28d84370a521f742a788431e2a243c48b848911ed213e7ca8394908f10dc2a7482b8e9a069a413c935004627c22d0c11b0b411f263e489208fc721047888be68fbb1d5c47047d18a0614044ed47c98046255a3e3c5050a0224ca3cec0491f5d1e560538f368ed71c948214733887e014628e80508dbf447441584708cc7134400e465385f219cc1a688091e8e224c18d8cac8c830ea428f843f0bdf02a420a45eb815232e22e1c63704c5170630a89908b7b3c7486d45b7a1b63c7439945a18756146c8e145998a3e02a40b4458386ea160a2c9c36902d116360e082bc8a2b0d6c28a4583868e41948a045758e46055c2908f288aab17bc4ba453d9e5e058226dc4db1155145613c82fd0575136e28c80e4879f09e417e838305c90eb621b882485a323a404888c083f30dfc83041a791560396011891681bf0dd43c440c582521a8c255405d925e24e43ea893680b7210c78a896a80af3e442a4405187524272025c1570a2a14f201dc3851a650076025803b07a600742e0805b00a2190c3248ed31da203740718e611c8e015c2f5842b049a01fc437879d018900ee2e0801d00a2012c02d83a70c923b243218ecb1d8603740718e5f1c8a105c2128870803b012c028801d002a0f341ef85c1007601f202dc3a700b63b1c1f58ec280b70f641e98ece809701442c684db00b615540f9804b1d463b342aa86430c920b4476c84210bda0172025c4db0796016c0258ef50c921552025c4db00b601442c6855503e60f2c75581f90b06012c06e8e6a80b7193c02d404b844a012a02dc64d09b6163402880df00b63b5c7368eff0b32191c78085bd0bda10ac12685eb00ba15d44348ead075a1f1c0f6920d1d39016e06f864d09b60f3c7318ed900b6136c1e7858d00a2037c731864d1db2164c74383a70f92069c072920a8b2716dc0f68ea312e61f4402dc05b0bd6191c76d40df81be01422baceff0bda01743168ead10d207b43ee85751ff901762de805c89b70e9c0288ec50b1a136c75381f30b25136e1d38ec50b423a3402885c11dc2038c26d84051c95170607480508b430e9c762858d00a207e42c9cee907c203a4770458d80a2007400a807c8b070e9c43145759d3a089477f45558aaa3b342b0c3cf1de515561ea83cb1dad0b4677b83cb1db501461d382d107a2193c02844fb9f7a2242235c17f028d0f468d983db07e20f9c76342d180a2193c16883d0881714fc27d42d1874e0b441d9c3cd07b238820e4c6870765014602881c887a30e9c8da43b387564592168ce1b03ef0f9471641cd856a04da0e4c3a70392387c71583cb1c6907261d381c903970f5c1f18ec483930e9c766817387a23b82011c02300ef15741d381730aaa157c03b4173874e157c04a405d80ba092c7e984ac80470e9c2058663004605cc01d83df00a20fac76381f31d3e190c3248ecb1d9217b40e680dd1cbd00ee02883a71d860f9477181f903e60004752803b0b420724773824b0c923b9411286532419) (ReplayFast.packedGroup 6 0xcb419d900f056d01660178727066a1c9419d8fdf00b239641e085d305ca1b4c37c8deb1b4a13942798dfb08ee119c5dd40599ae6362419a833b1bfa0b9c137402f99aa213401780591bb100be66a8335067601d47ef802f05cd01d6024820519aa36247a9802f1ae637f41658049040a0cfc19a81c70c8e215a02cc3e31b4900be6b980491aaa00bc6c48727066a1c9419d83c10ba6350417282c90da61b7437c859f1bf5013e027805900ea0ab4695846280eb016423184ad09b601d436e870d0e021c642c883f1032237c46b781d10b6a37bc7ed80da89b712b402c804f09b60744074833f066a097c024832d197e080466e824b0c9a08dc16e8b9689b7136c38c921889b7118c02c44ad80b23f7c074819088c70e6c2af86d883df486c0f744479a2a0f5468844099ae635a41ea8d6c876b13dc27684e509e6092468e42dd809232ec1128cd883f721cc6ee41bd809207ec0de8d5883f708941118cfc80b3013c02c81fb1b49016602c870483f737641ef80591bd506f61138ce8809f013c3278fdf00b20252027c04f0c86193c02c8649178606f40fd8dd507c633420fdc3e707be33320dec0491aca36a46628d4d1b5a0894692404f80b20b7402783b503f6193c0de43b589e613b42528049067e0cb419a86430c92193c12f8237076a35b41e98d6e876b0ed4204824b17560edc5d644098092356c1128e00876b2e741db8b9e809f012419f832d066a35446b4804f0c86192412f8dc9046e37141258225172d013e0248d5103f63324017804f0c9237142cd82251f3e1f1440384ad07690b7638b84ed09e60eac20282dd00b2129a202c7270e4a171c36844038e4e0cd4392833b05ce0b942e38d2c878b0124393832d0e460cec2d287d322190eae39387251fd5021600a823b046e02147b34067841a1a7c1c38343101a00ac03385f701ae08da0aec015070e083413c8bed1aa605741958ca10052460489643a7866e0ca415b439d84462632050c0150136466a04bc0150142025a168ca6505f22952105ca5f1d0a298a0e7d1a9158d072600a85ab0be1035e00a803101ad069e0088fca82f305e40d38e4f080639220d3c40708123b320bccef51ca6101476c41778c8e03aa0b3c45b1e1e1a42072c34723e10176178915e80a31f343fa404b869614ba011c6a920fd007628287a51f2a26ba00ac0150096060c0be8907135205dc00e84b1098e05e406880510046012c0c1890702fa00540bb89a9127a007425884c702f2034402885050a9a210c3d9816707563c24082847f0d0e0392028c051126a10e42a88841112a017484f892482f30074258804b0306241c0be89a902f224d4496889f08723ef20bcc01d0962012c0c18907135224f428290ab0096060c483817d002a05dc0b389a9127a0eac3b581c90d0e12c423f8179020a210c3d98f09004505de0b3804b0306241c4d4893d02fa05640d387231e5215043c98179108205dc4c041798a9a1ccc3e341778096059c0ac81a70e463ca40bc8177030626a42a08175120e24f40be884b0f0a210c3d98841112a014440e857d0b0e1b444bb873310ea2514131837520fe0cdc34c82e905e20e544d783491251069e4db804a82cf012c00a817d09b501de068838d1039012e0b38077009626a203bc97700ee062a0b3c01512ee01440b3801d0962131c26289070316247c0d3855110823c4444a88c91166243c4b69031016e236484f88b8834f10cc2f78706818b3c4444a8f07018a41fa0b3c8b3002a25dc028816713d200742588077120e062c2a281570a3615d4794894b066a0cfc05b80c104c626520b3c7c90a660074258801512ee151c0c585450aea059c2d086410fa21c1c2a68841112a271c48f88c911821a2c415416792ee1d9a00ac8f100ee198c3ac8014804f0c046dd4015922e01dc483820b0a52005421f89d308660f142a58843138e3c54420889501ce03841a687310bee009c46480511e6e0c9440e4027920e14a41e288c0802b01dc48383c5002a271c29489f90a9a210c78a891700ee241c10589f912ee01441a687310bee19441a0801c802b25dc470873302ce01dc4838977002a062c0bb8541004e10dc4744027878a01441d380270eb2132c770842b1ded009e73587590995005600a8077120e1ccc29489d3078a1534420820b12ee05f44a481a712a61c8401390a51165009e1d38429085636cc76184630fed005639988e900ee241c1e2816712ee01441d38027002a10dc0e78121031639d47398177085639520e7c8f700ee241c39989d30a5210dc2a7817d034e46fc3108841112a41fc2dd872107ea0e9c1ce88a31166055485287f7017e02ec2158449088e421476141a780ee24fc4834167938e073c0b381a70e6613f43ee82d102ce22aa3eec077120e14a43ee42d186961ccc03b89070416210442188950f6625c40b188d11192022416883631eb9059e03b8907039e05f4320801d041613f44e3816710dd271e4bb88e090df241c4bb8529096215344208895129222cc4e3886f123d271e4838529074e0554852842b085239cc6db8ec31e92118e23188f69293252421b8373214a27844e1c42520c10d0638a8766839f270c0ab8f29068203740e749c380ee25dc0c581591e521c8c0d3434180a20d024dec38d205926de0be81a690b31e141c390db05e24482413d0a5049a)) (q (ReplayFast.packedGroup 6 0x98c0ab8365068609fc14081c9013a02b401440698c6e1d22021c1d31f0d00c6000838506b608346a9804300d20ce41958ca1056e09bc0d580310c8640a403581890156039c0a8815d179610d45e8415d94b610dc52e41519bae36d41ee8cca80e3098c11c825c80d301a41c2820d06b633840008f39132607cc06c8fb480d300045f683851e4208341ad8f2d046a06dc03483c50196433a034cfd10c7e3ed4034898a80870834000835b070a010c41d832b068501ae035807104b9010e1c2820d0b0e3c2c1ad800105460d0c0d582b509ce13d48db815d0372010c6a9826f02ca03640c480e704ba04842e88f5308ee166c26385e902a1166e3b184ce8b0f0e14000820d0086354c2c3459587a23abc37285918766386a2c5c26321d20b722c3c63f04dd08ce13c815d0e4e01244388233057115f63e7816c8af707b47bf4579842a182a2bac5a51ead1566293842088b3116409d84a88a8b1b24361804e8a7b41743db89ae89ef14143d244f38a5613fc3be896a89cb0d3442d41c9841a072226dc20d103a072612e8f37039208d2256c34b0a7a26ba253c7b31e2a3c7a235c5f7028d119e3d98f1520463c9c39742318a12043436f422d845a08c41a144638af20c0413c857b0ae207ea223cf85082d11060358f76884703d416287cd0f5204d2210c4ff0a99107644c889f0f661f040b78409a04611042084405888a149c24a44038cba1be436b4015802a334a1f4c01523450f1600a8daa8783005468043b5802a34da1d5c0150cf90d0600a90d6866b005486f42dd802a3422165c01519d90b2600a8d16855b005465a4295802a33c2137c0150b39092600a87be806300540184239802a17c2119c0150465089600a908083f700545cd41f3802a263a0f7c0151651078e00a90b683a3005430241c3802a43020d2c015215d064600a8f64831f005483a40ed802a08e2070c0151f59025600a8fa680bf0054340404f802a162a014c015005100be0178e6f08463baa017c421084a399a003c0070cf500b61808f8680030cec3928335009e025407680010dfe00b40c780e1005d00b61e082e5005900060c7804f005e03b40c881a501ba16e4024805f2036070c1f78d850002379c2ca89ba838701242ed81ff06760cd4173841d198106966b683ef01ba32fa0c8c0ed005e064407486ea8323025402780ed005e0cec19a82e701d2070c0c881a4838700bc0748ce307d236c20c8c5b90092176c0ff86e705962f1438585910c8e26ec378418f831e03b404a802f0bb6013c024833f0e4e0cd40ff825d0322070c0e88d05049a35e4323880f093610220e8c72704920ed4323880f0936111a0e1cbb1009e00bc3918bb30e4a2ed435180950962069437681c30aba2eba0e1c5030a561e242a68315234906966bf83e907c233040748d8483230cfc19a825d0092176c0ff84b10e461c9419d82e7032215740d28baf176a2ecc5d88ba50a0642b20d2c249076a342c32383e11a29064619f833504ba01242ed81ff09621c8c3928d611afa3414373855d17622f7c5f08bd906fe06420c7c04f005e03b404a84b10bb6012419f832d066a1c8c392833b0dfe1c2c17382b903fe09743b181a5031e341c2ae8249176a2ecc5d78ba3174a2e9c2818353240d063e024833b065a0ae40c78a56834b0cfc19a825d00920cec19682b909621c8c3928d611a8e35ec68282910aba2ee45df8bc117462ef41ba8191849a140c830418f80920b2c6af8e051a420a441248ba2828f140c295893681db00bc0a380e901d9051e0178fdf032103b67ef921a81c30374070805e81b73c9417481e2812b00bc04a80db1366334206dc3f107d2368204ac02f01d21c1201ac2f3223100be017804f00921ca419f8727065a1c8c01a80db012a193c3248237028e03b40c781a5000236141488de2834b06941f18d7f052236ba0d2c04907c635320c7c049067e0cb411b8b9903f60f8c6d482251a99051e00a81fd202103b60248cc119760b743b78cde81b70124196833b057246b438483c501b633d432781c281b715fc8eb40958e12443202cc04900b235246ae82931a4501664458291052a349a01ac02f067e0cd402c80350b9607cc6a180dd202900d602c804f01b600d419d833505ce0f043278094806b13b4279803501da051c36c9009094a06040a541478e521c9c0a381831f99051e00a806100fa060c0a385e10bca464a076c03500c213b427980ed0022004c0a684a50bc633d2076c0610bce01f206dc06100920cb427287230e4a0cec27987150aba0f141a084d1057211fc01f80db01f21a84201846a80b3013c276833509ca0cec27980590e2a21ac2ae83c509a211fc06d82e5006a2f0c25740db80c607cc8074059809e13b419a833b09e6016437e8035080a0b947ef84a680eb172c0f98f7e80b313b427984a901d2221c04a40358dfa0eaa017c04f00920cb419d802f00ea00d415b80e30092355419f832d19f208d41118a6c806b01d4017804900b207fc0319143002a00fc0248d55031e0cfc27b80dd01c634640438cf900fe00a401a822301da03e40d28d410f8a014c3b4839f1b4901d6017804900b207fc8a18d551b120a446fd80dd01c603a468c8cf91bb207bc2ac85d70b5237d202cc059005e03a40f74059805e01246aa8d8900ca01d402c828f201e34c203ac0650092) (ReplayFast.packedGroup 6 0x16f42e883930aee0664009801b004a06748a1800102ca072408f806709ea3ee41b382a32412052424f847c82cb0bc40ce835f00ce05942ab45c3871e0d0a2e0c0d904690086009801b004a008481a859f0a0a2752273c34b09cd16f61b2898485370a6c86d45b990a225b2127c6ab049d16de13991628b3f143481a459b8a56429a2c3c1990336161a2c9c3670b8116261a5850d02c1161e1c786048aff19dc337856e84df09bc0fe85c284df233415188a70696004c012838904de047c3a8857f0b0e1a8c48d8375228e47122c3c199033a0b9c17889af123515fe2828801100a1ecc78a881b082223ec04485270f1e153c25884331ec6390c47244f9896e1e3a151c8a7122623348a488f283fb13e415181fc8aaf242c17b88d483fb07f445a436d87121fb2151c9130ec20a8c4538577002600942c4836d122613e418488a689f31d8445382a305e20d2c0c18913115e242c1b990db22f2190440088f30cd213e229ec6690bad0db634d811f0a220db227cc7b30bd111d630187bc86130d7c18442a38eaa0a8a1b6c59f09f2352a021c2ff00850c260ce819705720abe2ee82b685471d8445382a3121616242bf86d103320abc178858705d50abe48d8375055e14f450042af92360dd42c4857f0da20d2c0cc819d032e143c1578641095a19a43398105134a0afc192818322cd0abe1ba853c85531e144d742a3914e0a8c50289b9141e012c3ff8f1117ce060c4ac42a386ea0a8c4d787ff112a0aa482e89ad207e2792151c90b05e2065c17b89b5135a258435482a303f90aa64fe87d513610a6e3ff8f11112a182a13ac2f304030d34657872e8347141c33884b50de90686281818d869a0be42de880882bb140c31d81519e9e47b204ec4b9214501660cc819703fa0bc40a88669013a05f40c38059061a0c1c388820101c60574481859b0aae16e4331415d86d20c2202cc09d030e05f40a881fd00b215dc2c482a90d360c3c0ae838b070e164c2f8809d02fa22bc4858059013a05f415481510aee162434d81fd06d20c3c0ae836d07160e1c2c985b905e20e543ff8f111e0e14b40b78053100a206c40087e9112a19a40c682af11ca166408288cd117a229448d88c505360a7483f87410d4a1a9c05c8275034606843119082855f14042a7843711d90aa602c88dd03fa0544154809d055e166417f818702fa19a4178801300360094010847522fe19ec4a8897d141216dc4ea467b8aae198e1ca88011e2a244c31dc5031cf111d60fe815105fe02740c3817d05e21a5423a8349117911d62ab8395100a206c485890311e622bc2968584813b11d4485805902a219a40fe830d060e18ec34388dd119a2354453809d11e518ee0a8866903fa0bc402c88dd164a198c48988d50c76229a331c5770b120bfc183869a8c83414c1ca447582a219a40fe82f100b215dc2c486dd08ea1a6c17f88dd122623544538b250c77414c88c460b92da43b482b447588ea01643ae818a88eb016423a88dc8be325f4134899682a3166c0a884758ba211d445e45d38a5215322c2c4bf0841157e21980ea8aaf0dcc1b7894082a3166c2c281fd05e2016448588bd115e0d241b990db100220143d98f15103605440c588a70aae157c2ae888511ca1d74489903d084e408c20885f111e505461b982f1030e240c296815106d2148439b85d30a9a140430988e48ba7240c261890a82a3242c489850322f239e4479815106c2174a302c63704bd17c62fb810501121ff22f7c5030a9917a681185d7820a14422e9c19d032e046c15f458580b2161446e45d18332066c1c685a08b0b07f41868761060e0bc402c85850316240c2dc88cd11aa22bc1b791190a5a20042be8f15026223ec2e888f312d61d6448945d18a36114426384768b730d1c1a4896e8b0b1d642c245a58a561d022c2c15902fa01640fe830d06d616943b0890305e206640cd819d032e179c10080e900020d0c1b6838d122616142bf886d0bee18ec2dac5e70ca1169639283911e71166e02c88dc8b27250c4e5898902ce26fa27cc59b11e513361ba8e9122810c2e290859283fb07f406e914300b2237418588bc88eb09a4462430b833209a4462864304c107260e488d48613004c012894c837b22543fa82470e8101661cb805882e318ac060817080b313e40de8763004a004c0c2811f0aee1624391869b0736016446641bd89f20cb40ce819708ea06f41858709057106f623a84f9065a1c8c0ce8197099a0c240fe82b9056e404c3248669020a046c07181bd1306352c49344cd89f20cb4391839b0b4911d627c832d0e4613343b185a505fa11d22d2c965033a065c15c82b7202619a4082811b1a96248a266c309228511d64b1872512d20cb4391857f0b1206740cb86d312c21aac1cd8dfd05720adc8098475099913e62d283990336006c0ce84f9068516961cd81fd1169167e2cf89a30ce2269a2d0c0d104b9167e339867913e9167630d8367236d166e466810d114d161e0cc801b004a06740a490c7029913d60cc819d10a5139e179860322350f7640089ae86730dcc1ba8958854714c483f8603113109be0cc819d0712050c36082ee84731a1c83541c9919a0bcc46e4165802600940ce819705720adc347812082bb055c39183691e71054648588cd0ce6244a056c52d0a7214dc64b409d85e61ed2035c387041a))) (q (q (ReplayFast.packedGroup 6 0x122c41a47158a1e1c523bec1050b1112ee25d873a8ee323f425d890c8edf0e7c1d2896b0cf220a23b5c75d122919d648683750e7623f2118c67504611cee1d283a10a621aa4866905c8e6709e44eb467b8cf619a467f84e30bee169c7cc471b8112390a38ac375069a12b429e86408e0f19a439885f719fd1c160aa83a5074613743e1816c8deb0d3486d46f1830e22a2376c71f02aa0e941d187f70fca222444c8e790dc220d2375c34d0e3e05541d283a30fee1ffc44490db0dde39e2373c3730ad6159c44c87bd100220d40b6900321b51b961cf83a50ce2141c41484888dbf1ab41bc81310f151b663aa891c8927124c41991ee8daf0d341b991c68da71ef434846a186b63ea2115ccb902360d84872822b056d1a6e87d86950e351a6613c9071057e0bfc80c4687841a0c9c13f82371e6e01140144681870e074c12f829b066e0bc46e145b99e2222542dc467d87460e943f244d3870e426a249c4d509a61aa4249467b8a2e352c34e810511223ecc709467785ee0bd454d4663954e0bcc5644605870e0c0c84d45f386ea0d348fa8503072a1ba4377903b238917c631583bc8bd3185c7a545d7873600c22e8c279231d170606882608b5b1acc06f423383da08ca26dc5a90be6013a009c01309b51166009845881a7004c069430980260c22117c013045d1516009854488c7004c23140858026021204bc013012d028600980a087d3004c1f443b580260ed21d5c01307550d060098340833b004c0ce42dd80260b72156c013055909260098248844b004c11241fb802607ea0f9c01303e507be00981ee83c7004c0f141d1802607420e1c0130385069600981a48323004c0c8418f8026063a076c01301d9017e009805e809f004c0274029802600a2116c22d038116765568a6f04d22a1202cc5f71ae9004e45a80590432004a2c3c503098614a421c90511011155e44a8f110a72155c0b64577a07647ba2abd06d106913d622884c50951139e1c68024835f06bc4c844db8756116628d819120d503567a991cc81a7035406980290682456a202c5e703cb080c02081fe832f018c02085ad0f3903860cb8029042603847ec81e487b703bc0298768867f014c03f8770867309fc84a43358d760a04174432f86d24702195c011001e0532119c0411f9108be0ad818f065501ae1c390b9041a09740ee833500d62074119832f0c3e0c2434f822f06560d0c1ae833903060cfc5348a1914ce296452a8a6307670dd4295914e872f14a42938bce86730e1c85c820d04ba07741978335045e0cac1a1835d0d3e296419c838721720834184869f072e299c1068497070e42e4106825d03ba0cd4035869f14320e1c85c820d04ba207411981dd065e187c34f83b306e60b0c6df90571b76227c8a387b10ffe1f044ae895f0822408c4d7896d00fe03bc01982fb00a61fca1d9c20d0d3e29a21cbc20d0d3e28d219cc20d0d3e0ce451a83872172083412e81dd065e0cd4117832b06860d14035881d0466187c184869f06e60cfc1cb83b3178225744af8b130a721d046df8dbb0a1e227c3d8888902c21f0424480ef12da014c20e43b386e619cc17c90db0c821ffc8af8b1c872f2efc5f190f322690cfe106849686730e1c85c820d04ba07741978335045e0cac1a1835d0d3e2962117c387041a42e412e81dd066a01ac34f8a19041a1a7c1c390b90612207430f825d03ba0cd4035808901560cbc0c7815b06860d141ae8497067208bc20886030f62226419f83970a6a457c2958b5d03062f421cbcbd50a6e14a45b0818317b90cfe534838722be1cec3a086a306ea0ba409c8b5a86732f245e68b1b17c62f4c286816306ea407219ac3870e4e2074394820d04ba02543088854865f0e1c193827f0502063c26d4309870e083412e81dd0e460d9c184818f02b644a2184c3670e460e1c106832b1f1a136a119c35f04650b5617c802085a7184c164c43f23fd07261a381c8833b0c040ce42a389661012116c0490459008e295802285230f6c1d9425b87c2096a147c32f225508e628c823884df150422c4069871e01a2121c38313350666198819883fb0d6478f41fb870e07ea0e4c2f305a906761c3833483370d1c1694199867e0b220b2c2810ccd047e8af87fe80cf140c533403b841a2fea010c84f0a99006e0558de4802722f40cd819d00260d748db85f70056006c1cb802480370d740cd8197046a029c1ae91b70bee066c0cb8235011200ea009c013117a066c0cb801b236e04dc785834506ce0d9446e88cd0112229c0fe806706e202ac010891302a602240cc81970e3e10443d887b911261a7414582910fea090c12280d91cad019e0fe88a7032e26744cb84e70a1e10444c387b904de224c40489988037004c45e801b11b900ee4538d9d1225009639191588037231430a8197033616f44898371114e0d2c0a985f70332065c38f87e1084e222444882f10f060c2481188cd05120a3c3fa8243048e39fa009c013117a06640cd819711ba0d742e0803a802722f40cd81970b7a229c0cb81990696004c00d83730536436c40086031226066c0ce81970e460d9c2ce91b7046a17dc044802b0b3e0d0c1c789dc803717440cd819d032e006c39183670b3a46dc11a89470bee0224286802b23c240d200dc34b032e17444aa860310020e542c38338802722d417881970336) (ReplayFast.packedGroup 6 0xd6426e87e70cfa1ee444888430d3a1cc40938003010a2712166c007059a089c24989f7097e1d4450543158e3e2452003c0070e3e0e7a003c00502a60e8c1d284930a0a14b43f38891062a001c334869d073f089c48a4315892614b41138105073e2452003c4b108f9000e002815307460e9424985050a5a1f9c448869d0cfa210c2a784dd0f72058c20381610f0a15b42b580030ace15942b48373072a1bac00342cd844e124c29682cd000a14140a983a50746284c38f8359073e13743f3867d074204143dc8891108612c40b1869d0e62153c0448f630cd2049c2fb843313be3c8c4fd4133859a2472042c2cd09260214099422782d60b34002815f044e062c3a7891c859b0b343b184f4859b00142498505074a0e8c39081530a563d2425884950f7242d44218133121a47b447e8451059a0c540b081050f0e23bc42388e6859b00142498505074a0e8c39081530a563d2448690b5108647b447e81330a9e12c43de88990e820b3429e88ee89eb237c249852b000a14141d283a3216a210c2a7872102a63d243f38891092a1ee440088990ada15ac00185670aca15a41a58375238a0e5478491b90dd224343ac89150d3a1cc47b18127000f0a4c4318006892b0014249850502a60e941d187210a561372237c213068100c617e8030873f00140a983a5074613d2151ccbd08a2150c1518332863f1b34034431d8dc21cba18cc37322f10c5e1b280a702d100160028492801715040f1817a800b22a4002800b0eb22452002c00512190b36458852b0e7e40c435188d7092a4582002c4c3000904ce47a84bf121902163a9891c8017002c00281330a0614b404286eb123a1d444864085830a237a005c17d000a002c04281551161021629585030e3e0e941d187e5113222c41c087048017002c29585030e3e0e941d1894f02aa0e043fb87e5108222643de854f0e820b344b6400b890614ac281871f000a0e942b385690746002c0be81851162237c0aa83810dda0d343f288990f7a1b9c3a0896d10ee109478c400b8a56140c38f84b1074a0e8c2a78841108622543fb8f15063a0c5c0aa872f0e7e22c4370817f121a237c38785e7116d0016454808509260014281872102fa0e844584005800a002c47e42cd884a279a005c8a9030a2454042849311520b3446f8319001610cc1b4879d20f5002e18f874b0aa2212c3c288cf226a002a18fc551020a210c32f88f5073e0e9427f846e8633239c29587210a020c7c09942cd91520c2c04284930a561d6446f876f059a1d2c39d8669063214044ec89a10de20d1c89a90eb1006187c3bf86f70bb61daa18cc085092614ac18c86f112190b362958721044e0e7c1d283a3059a3d242688d9a8edf0da42cc476b81ce1cd4328474b88a2146c34a88608e7714847ad44af8a7e11441c881e3197a05ec151d01b095d0216454808505462452378c2f9119d0eb629483ac8d6b0dbc010408589260214099467587221b348254495828622c2249c227120911b629489e687430e941d181550a5a3d22042c52d01090bae1a6852e859b13fc28089d0819303340648028810b05541d183a50e3e140c3f288430bdd001611389051152001428189150016089c48280050a0624541668483010a1b7433a82a2859b22c41138905000a140c48a83a109260a8e3a6891c810b05fc46f4005844e24141d083a5000a1a8c042413382fa22c2002c227120a0e841d28005010b31f47a68845230d001611389050a4e120c0028915010a24743a5890d0d5a235c3a5890d0e9e237c113890506321cec17882f911ea233c13c8f72810b1bc4005c7591219001600288d7044e241429383a507420bac24a8131059a22c40bf87af11bd0016042871f044e241429383a507460b0c15187b50e3e089c482856b001600141d28567074605ac099817f0f5a15347a488df10fa210c18b87af0d6a3c54371872e85d7089c3b889048547089c3c58904810b1c7c11389050a4e0e7c1d283a10de21acc48688d7010a23d43b788cf06c20c041758129054620bc32f846f08da0414334907085d709e4113890505d20e2418f88b0810b089c48286f1121a1c7c29383a5074206a446783530f7e237c1ba854d0f5e051c83088410bee20b445b849502520bc430f8227120a149c18f88b107120e843b5909b118e0ba4175824d04d23f7c193833704fe076445f80851a191dae11389050a4e1daa18fc3a507460c7a3dfc227120a1c7c29383a5074605fc3dac8b1063f05547a44319874a0e8c2a6831f10820c6418b87f68f5f140c1a6831e82a3140c0a888088f3b1cd48ff47938c363f3a18fc3a50746008418e831f1e911e2e1d083a50a4e3d423b8cf4d108a15323b5c3a507463d2239dc4ff08be089c1cf83a507461d2c21084cb1082367c6cd87f68de31bc418e873a8a2b041428a46f18e420e941d083a30a621aa43d746d9a0ae14f6212896c844f1d9411388de89eb408c2878e8889773c543d990230a7a1a72113c183116223bc37884bb0eaa1e2c25886dd0ee21e4c48e853b08a2059c49d822689771e7436c853706e61e2c25d8167044e3c4444a816d106a04a435188fd11ea14ec27a422786961ec43ff888921b6231c113876a8f3b1e2c372876a8f27130447a478b8ec22432113c7e12046104434e85f7044e0a4c04488bf1fa2233a382c7050917)) (q (ReplayFast.packedGroup 6 0x2b6c28284dc835b1d342f881ad0a02233c5458529108e235642187b311a329ac4958a1c919f233428084f510af09a454041ad8a021d342f881ad10ae2a2c30a8247944e2b9c0a9834b0e4214ac8df854f048e2104421884b0fea29743d987851e1246e41ca8089051237b454f41ad86ce14043a685f10a52211c420884310961ecc3c28615035a287454b815306963c248dc872106ea45f41ca80890d460bc411d82070fea0a241638a831ede2a120d6c6150a0214a442388430f660d9c27a8a331e1246e40828089026e08ec53481ad066e0cc4107800b03c6425406448cd84d229d2464c7db0e0d231e1c880a30132036400543a186be1824460823b036e06e41078211074122f62a08e71208e187c45e45f182fa2b0455f8501150e120c51188c715961dec56487510be11dee38f815307ea14a428084fb108e210442187f70f663c54208902310121a7404780f3021e19ac3bd844e918f2afc2808ac1150e1d342f8cacd06fe17c2462c48d1469230630481368f6b12247a787b4917f063c11d405780ae116a45ec0b7115122e6295897a916f2ab43558ac8916b1aac8be48b3876a0c2a458cbf502c515ae106856a850b0a1486742a382861b3415148af90861dc678a877086db0db40a19093208d1dc682d87709157228c53248a98a524152453c5e5009d22965588ae320622b9a2b5c1dd0ad6035c1a1456b8502077c2b5440b8e4a102a451ca1914ce40f452f489789be3f82445c53f1ce1221e5198b0515563ccc58146c78d8e2caa23cc03f08f121f65ba8b6b212e2dca43bca39106a2a5a43acb79212e2e4a363cb2d10122c9a22bc4570d8d1f2e30b8416867304f419c46c78d8e05920adc7bd1e221ecc78a88410f9503ee0ad80fa90e706ac6878f2c890312f45464235847616ac11a414583ba051424048718a56293a437c5030a0230aa435c35306a22d021f8c3f107ca3872430c35910c1219606087ba90c32264900889e90b70d3440344e189c22eda374c30d0dd116161af8bf6894b1a5c86c406f88a212940378fdc89b313642c2485786ea0dc4618482190422142325c52b0c9644d227dd03d097e13ea429c451098e42f218fc53f063d20ce2818505168120864108e788937126c41944e7841a139a428cc51166a012c620484f9086212c3c287a6909b165c00445c38e4a08342e1484586e644c241dc0b70f7714b43dd4833997a406c199482f905e198c556482f8cc620a2415c145027a00a2414cab905f22a62410c809069a19c42978c3c902f0d342948566902b3db440146098c1218442a2863f1979203e212854e900f0dd44208d6b10951cce18087328cef13847f646638cee198a401c27905dd11c633884708ffb1be438082ba8ff335dc00a47f380923eda3f6c5470ecd1d1e850825b0e8e3b0a3f4c5030a022b623f3cabd05e62aaa3eec37122f11f4e27f850115a11f4622b8666806b0d1c01a47cf960612fc57847cd95c612fc56e47c98dae225441a8f111e0e18ec8ae86f50caa165c87c80088f8f06ac2c947c58c2a0cba3e1c4ff0a022e0a3dfc67904011af631b86bc8f6b14a421b908a8f5f40c455a4769a30a2bca2b7caf505f22a8a09ac7690add03fe07f825c801b04d47e1800c8f5b41bc02547a9870e42323d3c34d2222436a3cec5f70f1735c48ae43db8b2e0f6a154c84310964444154477986a2058a1edc3db1ff91dbe296876e8de31bc438347758a06153c7a790888ee31ecc786476f8a522e223b5c7271f191bde0d58f0a8d6f1adc41086f687b7219439d400380060f6a19fc003067d15fe001857e883b000c20e4409800610223b4c003225d0036001800c8ea7000c3bc474f80061da2004c00300111cee00187f88e0f000c40b470580063fe22b7c0030add1bde00188148de3000c3ba46ef841e0d02376c16715bd162e0b38c6481630e340ac861706be08344c98fd119c2215405881f31aa6162a375c4bd15d11ba62f38f888dcf14a456f45158a2a408a372c4cf23911a1e2828b548cfb1c1c39745db84f220c223ec2fd08f915b644a8b208ad7089434345659002012a07fc0ff0ac9124e28184928ad3140c0a3805920c1159e8208f4f0b091596036814c8a7b07cc13144f5886e137631591be892b1ffc4208889072a17bc377863a892742247a78846859f0e0439081551e22225416787f488fb0d6c13c8831010911b613c82ff1b85101e1a690330f6e14ba1d2c20d070e2fb47bc8ce110aa077c11243a38a1e1ec4444839f90c61f8218ac50d0702167c3d391b8859b0cc46dd4133800619cc0298f331a962244077810b0f0604d420888970f5102163de8899106a43f4003c6a3025225ca002c5170142384a001c0030926130c166890c80070b340018133000a124c2828153074a0e8c4f685291e921c7c3a68a0a80070e7c00284930a0a054c1d283a300060c547a44003873e001c00284930a0a14a404289ef13820d6437289e3000626ac29782f706de2004402886d040240d43d98f15103617dc3348089204615440828f63083627321d0c545095d0e7e3a68132800704cc00186cd02860a8c4f142cd8ea204ca042c0850925089e3d88841111210447b1854e810b149c2364003800622c2003c003030222c2001c005092614141138003062a0e82001c4930a5a00142828153074a0e8c00382cd0e3e) (q (ReplayFast.packedGroup 6 0x22e45c541ad8eae0e6454b8399030a0e040d643998eae15444208f110d220c0e44a88a485bf03cc3ab850103020b7c25888e523a214ac1bf876d0a9e1a8c42083030647130c52543039e220dfc87e812909563f7c1cd855685bf03cc0c282df0aa2210c3d98841112a03cc0c08757117a0c0c191835b05fa16cc17e835b07310c8e2a888431e2a06043ab8a4d10ea06042a88841112a116c521430385be15444218f15108203cc0c08757117a1404181888703021544420884306060df43dd8f110d2222541c1905704a20e6c3908155103621046dd827106462b941ac835316610c0e788869107061d5c1ad82fd060516ce46b8b0f0ee22e521ccc7b30302116c4708b8d0ee22c2a181c2791b7623644188c9885bf03cc0c08757117a0c0c0c280f3073615444218f15117a03cc54b887d0a5a15444218f150f66210444a80f3070622f42808547070220d46dd85570d4609e416f86450d8e12ac85984d109d2137c54a91f90b66408a181c185060615444218f15073221f6583887d16ea0d6c2ed439986061544421884107061d5c1cc88ed070236ec2ab833704fe0a040ed81d911aa089445f48ed9e2a30ec61c8b2f2112425c5f487711831092e126824b1cb506ee34b811d037523a654f86911475182619b860891cf01ec07548d591aa1542472c4c3152523865b3892b1615237e25e8af091bb2cec4958bee91b32d343488b0e91af2da44958b0e919f069468148c9944e24ac53a48c786fe28e2460cae7152e1a4452748bd8ebe03ca454c5290fe5211e5718a4b0d222a4a27ac50109e91a6e1b1869a845b16ac11647f38a02211a24ec4371151126e24e849a85630ac43f9455989661562115c33704551a861c186a0832f07b40cb42df85be3da2435c34710d5228e1b38f5c90df083434f45758df615d2021c3870085118e1c38462849f0ddc12744a786b2129a320c34b0c8115f61b9857c818b14ac062486586b2480a0e6c349068e0d2c5408aab039a28ca3f2c7b720611f1621c8ace81e71f14567843901e51f1621d80f28c43140c3104791818221fa310c34d0041182604380288be30dc41ba8c2c8ad314141a5802088e70d342b44449a11229c2185cabf086e2b02123ca3312562a02079c0f30906182412385f1061621bc54a8a9714720dd429591bf22fa45dc2a788411086212c7888f150f0a05b402987c886171d643c887210c4217c423983730a5a05541238a8911862a4c280864b0a9e45dc8df917d1506210442185bb0d4a1d2c78888190cbe2a340b684bf00a62a2c1fa830b08921f920e6c0a70f8a18540e64791848e182454b462181e63a62239c24701e628e2206c69d0caa0ebe20887e1011e02342fc85fd0de10c2e28080bb0c420ebc833840d0bee0224197830b0cd2041423943b1814e32e21d7c3b1075e1bc20e6c1cd0615196619c8096848f182407985f1048e196428088a314811966241879122ee1964060875915c91e465208791149d091e2f8860901e62194123850111472b6c3bdc167159d091e07986090be22194241877b0c1217c40798865114645dc0608247153d228e296854f10961e144208371226216e4581424784d245dc0608a750c2a45dc0608371048e29740538dec90cb290452788218a021e4627a8a428c1317c4304874d0f2214b4437854f10961e144218f1515122a541a687750e5e29ac334882110a31d4454948218dea0bc41a681a10a5e2a0c5428b6f14a51e463a686090be2120c3c887e90cb22b623c8c74d0be2182428091770182120c572865986e614b42a788411e2205b4425878510863c548bb80bd02aa1c7c1a6872f0dea09143fd86590516108a3bdc3730a5a153c4208f1102da212c3c288431e2a45dc05e80c102aa2b94571871f069a1cbc37a81a1048a1fec33584228c4b2b941758ae28c1303cc52080f3147217c4079874d04d228dc3a88a4b149a120c52185010a52211c3bd87b51086285c5228f15014e425c65c8a3a81271e4404944e586be180c27287708be32a1c0798abf158228fc28084fb86fa2192272c1ab062111961348a7e847b2afc565877514e106b650e8a93150a1414355876c81e706b42f880f3047a119454444dd82fa2d12232cacf15b61fa426e423d81e62a2407985f1047a0e861348a72847b03cc0d688c7159e1fa456c85290a9e210c78a87511182296c0be8ad7035628947998a9c81e717c40d6817d074203cc467860881e70e84241823d0a0228744618a8b152e2a540a9852907ea1c848df917d108e1884312884110861fdc3d98f150cb63c248ae8e7901e617f423288c885270d7c3b8423d86e2140411e8ae7048e2b9429585f709c908f61b885010a5213d44238b051466210c425834d0f663c543c28f092372457473c8395020a02242fb8669052629a411e8aaa87430e8427d860994d628742188a9489f7120c466826914fe286c3bd875114f90e863048a2715ca0e843a88ae28743231c28084fb15ba0a8c55882f7040219cc1d08a9e8c131d44304466385e21dc2304c4830c122874549877b152918262808529108e21047ac88bd10961e14463860910422c0455c834d2232198c6f68a6490431404294884710823d6445e884b0f0a18241b888431e2a231c241913110420e84428877b143d20864108ded114506b60be874d0be206b45448a25159e) (ReplayFast.packedGroup 6 0x21b43008a36823300dc07981cd02320964527852b147e14048be854f0d46210442588950f0a09ac3ac8a4a84d740c489a8a3d1476010c51a4259949e14ac5268259146e04643ba4259947e046410c834d0a5622b4280824122fa46fc2a785bb10863c5439787310caa17f42fc87050fbe09aa0e6c7570ebe03cc01b8119149e14ac52685010a9e1dd44218a37030a0d747a08a16823310dc52141138232044c3d04037806e03cc3a686bd063e1d5c2968099039a10dc5728a752112224c3c282590c4a2ac212cc757061508f60358a230a5e28820e6c5010a9e08f44258785039a1dd41a48b010a5e2aea0e6ca7f14fa0bac537409981e614fc03486c90d861d5c2a388ef031501ae53e892b145d00de47d80f300d600dc56681cd013208763ac8b04839b10dc57340998a5a14042a787751086212c5408f150f0a457437a85f705e21e5451987a723b62aaa01bc759006e10dc57281cd14ea42241ab8889061602646b88ab0839b03cc01b843715ca10cc280820d1d32029c3ca85bd0bee0734444915d061507367888895229a182c12c823301d502660798037086e0e048af82f106162b946d18a74806f0e04079852d0a02120c2a783bd0eda1eec420884310961a8c7888f150f0a43f40298099006e08f43e48a7f15760d24403403789061404296854f07020ef43b687bb10823c4487e8053039a057c425878510863c5440c82190f2a17dc10e87c912222aec095803715c9087602988db155a04ac01b8ac0839b210478890fd10863c543d985bb0a02073451188db15962ab4095840c839b212c3c288431e2a21043e48abb14620d2c40340999e2243f4094852d0d1623b48af823d029e23c2035c0f311f614b40358099159a23a458181cd06e621044258f110f0a3c1c0b790db0a5e04a405b82f1157a44cc534409980d603cc47d852d0a02151c04c8437120e087444a8313114908763ff88410a9a2b8c18587cd226a1d2c54f409981320e04390852d02aa140424185470a9e1db43dd88411086212c788889510321e1487e805303160c4c45b834921b6201c4148ab9050e1a9421187f5114a087c10e840e81330264280856b086e29d22b5ca7d14e20e042a383bd0eda1eec325861f0d5602dc5368a6f04c20da40c5409981320ce445180890a0214b41c0856b086e289c5608315156115ae2a7876d108622dc3d991b9145e1aac510406b91f614b4079856b159a23a45818b0506e62104421884b069a3c4478a878521b614bc0b7908905e22af405b806b150115ae07988fb0a5a14042b582190d8e236429684830a8e153c4818313108115ae47d8501120a10dc53a843711f603cc29689070ad62b945718ac1080e2ac2483c8fb1d3124161c0852d01e6120c2a783bd0eda1eec420884310963c4478a878521fa014c481868b047a1f2453f490387021eec296854f10823c4487e805310961e144218f150eda0ef445b87c916021aac55d48fb81e61d8c3af852d11f623a458288431e2a4224540835d030a3d0451948fb8a5a23ec0c286c691b310dc572852d0d8e422430083571112051c46c86590f991b1e47e84370d8d23f6280854f0eea210c8c68a3091f723ec2418a7f14fa23f40c28a1a91fb22ec1c2852d06b2089c8138f1114de43f44b6915f02660bf453648fb870a14b41068185229a21043f98a2718aa2b9247bc63521c123d644a8f1121fa182c0948dc691e30bc43cc476b870e3ea20f0c1e104c116f610685bc846b0e1c0ab8365041a029c79b82350ed608940f98da68e9f0464089c1130127032c0678028806f140405d840f20ce00dc3a780928ad70e1c1b2820d11e23de42de80cb009215aa459c88921111a660e883e886d31c8c0ab8369070e09e41a182131fe614840ef81dd07d2069445983b50c1a1a62479c349182d23c61c3815706ca083405387950ed608d403848ef844a1e523d0c38704c242c40ee81908cef1e8415885bc8673029c4514313912a20d435190570c3e3c4487e812912da02dc30583870cb2457c0ee81d3229a42c41898329076a0ce404b816909a219da32cc3870a363c4444a914d0c160ca410981dd032219640b448ed86023fba07dd14d064a3d0204cc723070e08341b388a30612028c04c80cf005203ec19c48e98fe62b9a113c3590a02089a470d14d222d236653a8ae51262229246bc4c30a9123562948c04917f10dc78b48bd86ae159a255c185144906b61ad818505fa09e44188b0881e706b454484ab01e606b43ab8ada895703cc0c081ad095521d63158439077912ae3bd8a40835b12ac0d68847886e2a2a255c0f3117a06b443a843715ca211c21b84aa910f10dc5714847830a060421b8847148610dc513837f0a561ce421b84830e2622643de873f206243f44b688a511d61a8c094813312e623a2423c43716961c4c3de884690fb29f425f8a7690eb1d8c07946c7944e10c457245b38a52207c3f94551a11229d2255c75715cd06b6079876303590e667ef91b085bf29348448a36835b1404079875705be06b447291d10a560dfc2a783bd108218ac18141ad85be03cc3ab81ad073212ac0c08b76895714040c08b6d11722dca1ccc0f3030a03cc45e82df073206b4255818106b6154442187b30eae2c3c5ca88d707361dc2255c55110863c543ab8886873306b42a88841112a140422d818116fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142c0c68aa5065e148657d8ac7069a2adc69a852f22f2200457584e5076228b2197c18b0616298a14ecafb10ca1854563829d03150ad6286837105f2160c89a859f095a1ffc047808d1e222254077429d8a420c5c053832f020a04dc334819f056a2a941a382f9226a3cac14e48b5958e22b61348a9090cb1d3457f485982ce2b82012c0ff004920a60c18a1690330bcc51048158a1a46e23f2c2f914f903be87e896d106a03bc05e86ab00191f7e0c18a4a8f932a1c3d6c16715811e9e35587ac8c333b3c77983e71c6d06be1b38619035d110622085ce8b23472c1e885908f43288c561810d1535173e2e7879d9fbe09823c6cab115820bdc571474b88621d060c28a2c8323064455046f1830e288a377c0ef08111ba617886f48d8f19cc17c86408b87055c1b285c28d37060c5264697830628fa325c183148118961ba914720ae1e9c3de91d88be72bdc2edcb051fc62aea14ac2e105290eee281915c845732e406c8261213e0774115809705b239f21dcc3b907761bc2107c279036e0d7c107459b8a321a54882456b8f4a051c42187b310c513ee109802888df0c042ed4169876a05a20d6c35f02b20e24180827920e2440415c8d831aee0ac40f781ac88970bfc80f4421875e04a424c43ff8a8601a431b80d10b820b8c19942eb85d610b21e0c63700ed0ebe1dd83b9075d0e2e13c811b19723dcc17f869a837306dc0dc43418e4a0e3c6a9820d06be125c83180cb045e063c3c683c0863b10dc27d420f9e2a1ecc67941b7835606da0dcc72506be2fe4107838b04f205646c181b9057e1a1434b8015055a18cc65e41b9823a04541a080c9066506de392835f17f2083c1c5827902b2360c0dc81b7055a0d0465e881506650c4e0608c648617029c17f81ab1e5a0e9c10783b500f2076483942eb87760ee422583ae836b0cdc19482ba835b1bbc58f40d3860e074c20280d30d3e11bc89940f38a4e14a464940d581e6035401b81ad157e151c35e831f0e9a06d456b8aaf0fd22b6452083ff05ee0d3429682c78986008206ac03715b603543ac80f301aa00dc0d68abf15ae0b1c19c8a7306920bac01b80f302fa290456b80d5035a2afc1ba854706260c2c3ff920522622b443a58a9c858f00dc56b81ad157e28941a582c705d7102c55742c781e6255c17540d5806e06b455f87e915b20c74557834d0a56035456882c7144a05f45208807084211f68e7854e858f00dc06a8ad108fa29cc079831d155e06b455f8ad9069a0dd4295872102a6219443083a3094226bc8e2874114820b1c30f910b1379035601b847d14e606b455f87e915b2051456b831d155e0d341ba872101aa28940be90c314822a740aa84ab9ae200d4139915d0ffe087c3fa40d5806e06b455f87e915b2051456b84c708a211f453980f3063a2abc1ba852b074622548e287410d46187c2508a410a8245842e08129038e03540cd86e9153912861d1834d1ae20b3c10f87e088fb00dc0d68abf0fd22b640a28ad7063a2abc1a680f308fa2b442508a2502fa1e543ce8a40894303cc106803722922a7452d86b91aae1bdc0eb822488fb00dc0d68abf0fd22b640a28ad7063a2abc1ba80f308fa28948618795153a17dc179886c88fb00dc0d68abf0fd22b640a28ad7098e1144079820d063a11f4520838d0a8203444de905904ba187c09d814101aa0ecc0c78f2d153911f601b81ad157e1fa456c8acf063a2abc1a6852b081f201c0ce431d806e06b455f87e915b2051456b86c101e60c74568840f144a045c54e8423897a13ca207c03701e6452454e804314b50c7601b80f3035a2afc3f48ad9028a2b5c1a6852b08a2131c85e8acf14820c2c0cec4390a9d05161a683750a5647d42f984951002225478a831d238904f61ba8373170d045e360838702ae0d84180846304f21ae447681451fe6013c09e819d2192045c01482b904260ac2206c2130652146c0b487a1019e0642205c7e50a5d0ffe1b7837316f50ea618987fe8617210442c884a85d73a640d6c037035a060452041ad806e06b43b18ad6835b00dc2558037159e141401b875715b606b411e84bf05d61d7c56c42eb870214ac01b88e309060bac557904520d21aac4bc8fbf017e04ac20e42eb91c60b0c099847d153904ce79988891e2243f4099896c847b0e044e1887e835b1d8c0c0875f0eae00dc56d8ad7006e29041c0852d15b21fa4079854f0eda210c3558f15155e425c54e884310820bf48af81ad170900de21d803682331d645714037806e03cc1c680d120b2050409d817d0302411c2a381b50252140408c82eb061608f41d485290eb223f21d4c50115ce166c464423d869214041d485290fe6210c42587b30f0a24ac11e43a995ce2ac445a8ae28617140450d8a6f150229d40a9834b06de0ea4390852b22fa1fcc30f88431096098c3c282070f320b1c3eb42eb841a20740c790cf04ba187c79681c7237e2aac0cd8abc823314045668aad14462b0408c83a90fe6187c421881d0f6624ac53841b58a8201a436486c30c6e0c7c3ab87510e9a0e340ac80d104c226f4199817d2162158c19b8329042a066425081e307fe17940da807b08160814291830f023a4642135c4430fed096631f83e8839b06c410241198a5214ac6364099831e228a01bc119006e03cc35e8a4b039a28fc18f8a3d05ee0dbc3a68a4d0132) (ReplayFast.packedGroup 6 0xd342858867049e1cbc2c48669020a03bc17882d10ba2295a077c24f08220224285818d06ea03bc07888ca84ef2874128c167144d03c61af86c702a60d3438f9179084e19042cf83950bee19ac047880104761ecc27282070b120b0c078413d8eaa29a2078c7d701e209dc3bb810e81eb04f407a87df0eba03d434d834d0a160dd412886c7062a022440a8d9d0b3e1ee42fb82f111261cbc334855505190c563ae80f50d360dd412886c7051a0ad66f682af0bee0bc421342af83563cb443985dd074d0a360c18a3a84a3061c41440f586ea1c840c3875d02aa0ad4285834d01ea2a4c5178867049e1cbc39884110b1217dc0448ded154e18948a3828d0ffe415c3fa8f1104a225b207ac50b030e0c5407a8089102a1ec43d987b9112a200444986d7106903d629c84070a16063407a8a8515060bfc13c835f03560abc43940f58a1606341a68867049e1cbc39884890b1219a42fb81051bda232c55080f50a222a8a18ac539080e06341a68a1d143e288443382ff04f2358c39742b5952a2c044888a31056a2aa41af81ab01de0bc417b8abb04f20adc0828589049f16e43d840ef8a1a0dd42cf808f011a26bc25687ff1e2222547eb80ee827b061c3ae8755152e2c0c5828a3306e21b1c1a68aab06be06ac301880100960e5455e82f104f20abc4ba405d8056093c18a8a730ec21d5456d8183148214e455f813d15ae1d7456c8407155e1074569853b00ba2b4422884c5030e24ec1d18a2480bb12248bc805d1111107629c8407155e160c54e846d14b50c5618a8a710eba2b2c21886f0862b060c3aa8315150228dc0c38a1b0a1a1d7453f841d0ec229f2220c4411f8d107629c818d080e29b4537846d14a10c560c3831486bb24ac3d8837500ba221218ac35d0692060c3b0875d062a142c2189089142e28bc6b8818d144228642368a1e862b0dd45188a4d1256024444283150f620bc48af8aba86bb1d54519892b0f72224c3ae908916090cbe89a8a4a85cf1c84222903920b9093e173802b049e060c3aa8761065e29ac218818714390cbe285832f14e222ec5408a3714fa219c0c684891cf229dc0c38a1b01ea29e438a84bb0dc644f207ac8670912055429c834d06e21c7c354905d12f2226405e824d048a1f5c20e80f51b7d0cbe1348a3f159a42242dc888885eb09a4528424f849e00aa173cabf14e609a4544424f8eba08665658a7f04d22a52042c26914f902067888691158100ae015821901021d7c57e8185030228b4524875718aa2bfa040c02b03022a4456a808115fa00ac10c824f05ce29245528085156e24043ab8aff20d21aac44c889f12f21ecc78a87c1017a43f40958185145a40f4204408586ba0bf40c28757145a2bfc3b88084849f2a44524876306a6142c57d832f156e09cc17a875715fe093c88b432f95f619cc1a9850b12020b0c3ab8aff0aee04cc3a0421980562b54040821885cf1d8c57d421994f61d2c57e40818ebe00ae56a8ac700560b9c2908ab7065e1d643a8820d15fa2bfc0408a4902b20e34570853504322a942bfc99306be33840f9807684330204524834d05e643ac30f807681030d342858219120235c48ae8e790bee17e40408aa51fa202240538315145902061a6824105e600d414d87ff038e3c4416781c912da020435887730afd0cbe0158ad514f617943ac8afd08620cba2f2ca7b0a422adc0158ac715aa29243be8aff0bca22d61a491de8efb1d44015452185ce00ac29080d314c5148601582e70ea22bfc524852122aa298a290ca4900560b9c3a88aff15aa29ec29085e58eb22bf2290d0891112457c1838a6285cf00ac5638a910bca2bf41a6877d05ce2adc1348a7b0ea22bfc2908aa506be05f44718a2c8a4322dc01a42e782b22b1c1c4826914f622d4552835f04f20c040d68d831aee19fc0f7804f0a420b9a45acac70ea22bfc1b8817d145a451c7b0485984a20b3a3beca4915221d4442c8afe8bcb1d64015452183b6298a015c02b15a90ab68a5907e853b2bfc626913480572b1c14e802b041a0ab457e850b0bca03441e08aff06ea148434f8a628bcb2b1c57e8a4906e6148411a818a855b00ac14e8afb158e0ce44518a2d011220543d887b31e2220041568a490e9a034457f83091a6a26ba156c339145a0d2c156852f156d0ab6184874d016e25b457f402b853a2bec5638a7b06921df457e850b0c0210c4844802b145a222444987850a5e2adc1c3817d1492063437a8aa505e2298c1b0804304f2457c0e98ff315fe0ab40d985e503fd1df65638a7b053a1df43a680d115fe0dd445a8d35110a0cba45acafb02fa411c5168af3125637dc82e477d958e29ec1a48afb14920dcc3be8ab71a6a1d3457f853921dd1df6524829d03160ea63a68aff07522a942368a6287532b1c57d8583226a0ea4579429d95f62b1c5488371053a22d453d877d15fa142c1a6852102fa23645168aff0d8e2a941af88e395c218ac22d85350cc743ac33188988a432bec5638ab71a6a148410086731549236657d8ac7069a05f451686c7154a083c1af8279037206dc4008aeb072a3f9c1788ffa8efb2b1c57d829d116a29ec3a68aff02fa28b41a58615152223245528ae10c56116c29a90eb11320bc453187b30efa1612464cac7226a22de7b587fe865f05f4516429d958e2a441b88afb149222d453d829d15fa)) (q (ReplayFast.packedGroup 6 0x1a6e36e854714fe159c31d83bb14ee19a42fb86e51f15198e36e84b10972461433d8af6872f0dc479d88cd0c2e006c0558ded036e198c1cb85688cc71b741c9878c8ba303ec06a843f0a121a6c33186c90d86174234dc0fb062a03541b8869a8ba3035418a8ab1038610fc2e8466381f60354284843f062a0dc465e863f0cc61a6e2948675096212fc037826914ed19d6282834b0726008417b859c8cc70c5455880d50ba314141b882f7206a0e86044841681f71a6c36e80fb02fa46ec1d080d51686461433185d11465198e36e91bb01aa46140be8b4306e2174457c85270ad20bdc53480a3157917466ef86a90cc50e8607d82ad0d3503ee35686750ba21ab433a80d50cc612e407d8501074103ee36e8ddf02fa03ea33ac0d50dba1acc33a88568d67035436e86b184d245c233ac5050ce91ab634d843f02fa184c325869b21f614741b1872310ae141436e86ad042e461433ac2690ce91ab628283930d5a42b42ce46ad8dba09ba34dc6dd07261fb234bc6dd028a2bdc07784b91bbd19d61178dde80bb01743a6867509bb05f43a883930a12137406a8ad716022b8c517867d086e153c42184e5841e139234ac4e5108519f629386e68ceb1d4404244af827239f218ac391208e222c33a86cd0286200c17f8f6c84df09a443e406f8a861c940ac8f8107f60fe422884a50a8a12bc037826f023a001202ec05d062a1d645818759055a2b5c27a8ae2862b1d64042405d80ba0c542e8c17d14650c5602e85d116062c14534830d0bce0abc0718b1080bb174402e817d0a12289427a8a2680bb14ac2e8835f069619f434a8663062a017234ac5090ba11a2628b81fc8cfb142456c84f515c9017606a852b06be2b3c5718227112a471402e81ad08de1a3c42191fb15b9198e06a8ad309ea2b7a2e8c17d0ba2192e1348a1a8ba317441348a7314ea13d454045d18a0a0dc421f82690ba229fc53a8a8108b618ac430906114ee1906258867a8c2b1a5483d460390c60eea2f2c4b90f1e210444a8023152d068e35681a28bbb1aa43c445d18a5623522dccf150cf9167e45f892a8b0b1aec8924557869a23ca298c34914fd146e34790d28a1310fc225c0ab0f95111655b8aff0d662bca213c6cb0d8a0fce0e1841687e3146c835874f013e11621d4c19904bd0cc6287871f0746109c44d9034837f10fc0df4321843e1f5a173c5f706410b3616682e585ca0fc430c42e587be0fac1f68e20859b38f471a42ad8c3610fc7e741db820603240bd40db81b60b92051c6150dee084419891bb0c2a37b40d582ff014616146878f9b034a076c225405f80be185401580ab055a37b453142ad80be00ac30a80ab06ce3cdc3af859e82130b4c0c5405f94f61d7c563810902fa21941a48a2d02a60dd402f836300561474309868921f610fc3918afb15d614241738af3042e2adc355852f0ffe2254156421797f2411c06c80d1042d076678882cd0aae25b40ec80b70142220c01442e78a620b9c1f991a0821304240af875f031504263af8ac710ca017c015851d0c261a241a48109156e2bec52486ab20de14ba084c75f145a0ea4084429d819642c202fc75f14f62a945638445053a017c51685b90eb22bea2dccab704e60dbc0a9834f0e9a2bfc39091350d5622b43ff81c901a20e3489f87f4888b062c14ec759154a017c0be8ac715f62adc524874d0539017e3af8a630eb22b1c2dc873d0b3e074c43d805f0ba203442e090470c3e3234875405f8b72167c0e9874d189e32a45ac85d101a2170447b869f208e18c41948ca3088a327c28c805f0c7e1cda2e8c18b0b73167c1d4c17d0eb20ea452445b18142105a2cfc75910ca2a9454888c915f504264568a7a801b042400645898686095c1774577a00e0bba2b6c33704fa01c22b2c64d0c8e0fa410a89bc823f047c1ca45358e6a42fa290c56d11e90b3619b82cc896b0be48ba4445888a12d41184195832606543fa45118702231a286c67306a615da285ca170262288225dc6b3157111d61ac8357143511c61a98359143d11b6285892088cf1114238441d9e362b8a203c2791ac639e21d2ca850d662a3a02ecab10d662b7a015c05d0eca00aa117ca7d0d5229e207dca2f0d5228aa077cb010d522bda02ec02b00ba03bc07d8abf0eba2b2c2858755159a060c0c38a3f14461d8411742b5870e074c18381ef22ad08be564822f155a41a4822889909ca2a6a117c20d070e23847bc8a9b03ba0d7c11783a481f71d8407d428d9efa295a07dc20d0eaa1d740c18187051a10741ba80fb1496285c3638a3b056a28d207dc75d0eaa060c0c3828d083a14e407d846714ca101c52b4467870e1a2c7bc87ff03ba1bd411782d106be0e9207dc53906ea08348aa8467056a20bc37a87ff01f6200215ac2b50b621bda20ecb03149e28cc1b986c715560d7c20e8f5f14d10a365828a4d051a45545334467945e101c510441d960628cc55e8f410ac90a365828b0114621e9c55d40ef805601740778abf159e1d840c38a250eba2b645448ad7051a192a18ac62b0cc6116a146c3710d8e2a7434884750356296a077c02b01de0a32161c7ad15990a3634b875504ef1f24566413d86b2119a077c02b00ba1d8407740f58cfe0252078cd571ee22c42077c1870eba03d409e80ef030628d2077ca6701de2a4c0b38ae281df09dc5298539080e) (ReplayFast.packedGroup 6 0x1c7c51c852d02aa0dcc46186dd0bde429485188411086014c44a8f15077618ec2cb8751152e21dc83088070caa16ec2f680090e0a123c4348f4908523c120d6c0d5151e0bd47f181a9150904261c081d8800f000c0848a39152614b40c28a1d0a0a06b454b851108de2a3c06a875f087e2a541ac8567151a190485690a30f12001c54241ad8eae04260018a87021203545478a3915262a2429381ad06e614042a6846f10862a5c78a874d152a057431083bb211219a41788a530bee15545354109950e10fc0848a39152a136c29685eb143a19040f485ee8213151c08444db94722a4c54a8a8d0a5a0d342b3449b8bd63a620d6c483035a2a4a001c181000501be1ab8460800701bc0018a8680df0604037800315350ede281846e818712e435480c2862b0edc77041e583fe07940e2410f90861562037c10f000606043a8817d14461414560852900de0e445628499062a2afc21b854b10861d342728aca862b06043a88ac100de0e44294817d14461d3418a835915950e4628480d480df14a43a8818102fa288c2828a7100de2b1424c83910b3e2afa1c8ca7106aa14a418acac5159214143a6843f1596159c8f68ac303d3078c421406f830205f45118a7106aa14a43a88ac9062a07a406a874d00de2b2c2b38ac283c7145c3d98f152046104434e87e1020a022433485f7083213c4817406f887e150c1c8872502b23e0403783fb07f2126c0f18011001e029408e85b110f2183c34284db0a8a403431985d883c7078c1998e7d01911476074841689ef06cc8ca44f590863c5445544dd95962b0c53889671591126625c8ac888df12e42ee410f8006043c0c0846e890b1544567446f82fa288a230c52b0acd110e1fa90b5090a10b2087c003021e0604566845b113e206c2948439133d10be294843911ad0f6e55c903d15650ebe53b904114f9083e78a87b306b210448118731011204142fb841a83471f54556410f8006060456040cd8ebe2b32047c4b1086619ea046c52b0a0a15344218f1520c21c840a98359028e1cbc42e83da80b312cc578400380060164541405d85ee068a001c059041e118402e837100b2054c282834b088614a446580cd01aa2a74551843707ea22a425c8841108615a43a6882d0f663c5455481631e1218ec38f87b5011e0234371866b0fee113408783af0f3e10bc0018498819b1d3421f834b06e21b741c98aa90ace2a842378aa30cc61e3c2b4884304d220bc3d98a6d019a3c2430b85b1020a09fc09c905e88df0d2c2b38aa10dba0e4c151882f098615a2230c059041e141402c8443155618ac21c91be8887016454f405d80b201741cbc751154d017602e8059041f05f450f405d80b201745558a9d09ea2a7a02ec05901f6017454f8aab0a0a0dc43159061237e12c4219867b155103ee3ac8aa680bb2a7c555852908b62aa44308aa080b3017402c839701f6057c06a81ad151e2a243c788411086212c44a87b30f0a008c468804b152e2a14107874d152903ee0be80fb14390e961b18614819b033488441ad89722a3a07dc1ad087e03ec1a585050886118442187b302c602241d28427197a11ae31f8416874b212c3c2804b150906b607d85e5151d03ee0d6874d152a0e9425f84891e2a03ea1d2c1ad087e2a54546851700de12c407d87b31e2a3c24082863b0cd23d6a0d6c43f089606b454b42178f663c5430141ad887e14142958375028a2a5439183630c26147487d8217151a12fc33a405980ba016454981ad072f05f450e41ad81aa2a240d68a970e9a2a5421884dd14d506b6547850502be06b417a878f01be210c1d287b311a20d7c3ac846f152906b634781ad0eb22a520d6c5270862089c5358895035a1f54542405982fa017450e805d00b20e5a230c5050a9a1e3c2948c2e888712dc547439790a22a4c21f834b0a0a1d6422182f5072e210c3d98a97152a051c284886314d5110e1a5850508860e5c42187b302c6022420b8a9708d62a52221c4b10cf62a52210ce7d022a04042d142f5951a12cc54740fb8a0a210c2e98a8a80b30174428850900ba01643998a9280b3017421f850502a6479c02c8397151614a407d854f020a0bd4549851b14d62a5c54a8a8d0e420e8c23088610fee107c2d24059a3ce210442188951e2a01621cbc50509ee15342948c3085eb1d6454941db8f6606e621c91d481f7479c78487b10f722254449805995261d6454a8a9714a60eec2d285e700b1017607d805c836f24ac53c40fb86e203ec3a681b703b605f45138529146228ac281834d0ace12e40108a2904d20bdc50d81b91441076e3a6837101aa10fc0ed80d505ea14a418a817d1462288417b862085eb05f425884bf00de28a20edc17d144d06de07d874d06e214141a585d1072e19f435686950042153417882f710861ecc784810503b60d7c3b88abb036e3cd20edc5050a9a210c3d98f09020a3c54420882d06960dc401082f104d2054c07d85430722119433a8a7905ea22ec539871f0ace18ec13c83f514ee19a4371866b1e920b04221844d0842076a34ac6dd0e9a0e5c356867d072612e48c286b315ee2b4c0dc86950fe51ab633e834b0a0a0dc479d8ae5119a00842a6835f0d370bc44574397869614143a68371087e0e5c29486630042153413482f710861ecc78a81631e120224082869b0c2e006c6f681b714ad))) (q (q (ReplayFast.packedGroup 6 0x1d64526915d1cf217dc33488c482bb1d44051c4db006e120c00380030a8e101c233859f014605742dc8b0082bb46ec04240a3800e00dc26d8003080e119c2cf848302ba028c58285550d2d028e25c859f01460e942828501024e0e2c512459f86e2149c24191850b3e140c1a688271606159c578459f890646141b8859f15da2c0c27f88268b3f120c2cf8aef160a13fc34b459f8906461405185050a0213fc51482d315a1028e1b8846f214604c455e8269150229a418580a288cf000c003803709b6101c241854708ce167c0ae85b98b72062c1d886b08b732424281845f06e209bc1348a2f076229f20aec34d0a061c7c22f815506e2149c25c815d23da188485290a30cd2210c1788269048a02f409687b310ba1f5c20482711a36286c4ba8a188b3f119c3a68407160212e42cf85558a0a1fa42f58a3088cf101c0aa83710a4e120c8c2874d0b721c7c281834d0bde1884852884305e209a4122865f1e2a0ebc3eb915d1cf20d7c13885f70cd20aec2aa810514be119c53245b98906461457784ff0b3f0c8c852440786e2292c2038a4f08de141428084ff142e29042f58a44880f149c52584b90b3e0dc428185ef0c42210c17882f704d23c5451e8a35080e28da2cfc74d1499136e0038003147e00dc25b84da8b1737dc0d644db86fa152c565850309b5152e3ac854a8ad32ab47f18acc8a972b242a58ac30e9a0e945668abf0a0211ba2a5c4ff08de1d34566451586c21662225c5111701049e5578fe315b502365598fe315e100de0038003024e00dc0468a470ebe1d5c3b1844a89cb139453c444ba2da112a272c43115ed02360c28126806f02342008036893742a449541f9960a2bc4519903d160502360038127011a03540c287570ebe07e422885170ec6112c25885dd0a06126c256c4c315c5126e0b38691146604f43de444b86fa14b42ee850310fe15340608841095a210a0fcc75f03f21d8c22541f98c060df4296887f0a9a030442088430bba2b9c513849b03f20d6442c8ab0895b22542ee88a509370d6c1c1827905fa36ec4188b4c88971f340b387ce86470304572408d824e1d8c04642218bbe070a046c127000e000c5258757030a0c8c06a875f0ad22934438854d1082210c44a822108960dfc6ef81f908b61a9c3528623011a2c2a225cb69161e185c408422190e215344218f150f66210444a91e50cd2293c856845b161614545be406f946e2934522806f149d049e11080070006049c52383138a020c7456f41278442049c569426f86b214b443f90a30a9a207c0d6422181aa049e00380030b3e09bc0938ac509360884189875115be14b40b3869116ae056c64e43138442140c2a380a90626112c30b8ded0415112e1348a7886270df443f80c115bd08863ac8c910eb2059c3a88ca683b314b41ac85030a9a0884256884282b70d640ad412784de167c00383130b16174409385d10a9610fc0ec834d089612c427285b90f79139625886910cf62d22225c54b06fa14b443f862104d203041788bff05f62d220ecc43f04d2112c60741278a960df429685e5069a076427286911e22049c24a8617015637b45eb41d98a9617942e98617015637b40ec8b168bcb0df46528c9b192212fc3c845d186fa14b42a385eb0ed2174443f854d0182210c78a8c89191e122464845d18a0613fc64d458b874a0b4c3a682ad0c06179430a84e4862709bc2cf800718ee10fc2968313167a14142c58c7906b2159c6378c6506fa0304348887f0f7a12c42dc458b8e9a162c63d431386fa17ac6378c7109fe0c4c43f426f84de14242e8859f000e1d44466816710ad177657281671609174613780070b3e1d44161426f800e167c13785d0824f2c941be852d0f7a3c443d98f15108209a42ee84950c762c8c0938c088bbb302c25f8c128ba714b45a890a50a9a09a40608843180630046738bfc84df1774284826f08a2145c2f5866b0ba619b434888cc8cdb12c43de8269143604f453f466b8a061414518426f84de198e28184ff15dd18560b38269182a12fc60646038a0a13fc5a98167168d179613490a501820df44138c048bbb0e9416982ad0bba09be13785d28bbb141427f8a288ba7429406088cc8ba3167c00385d10fda0df41d285d309fe136c56084bf02ce320a2e9cc6302ce31d22e8c59f000e1d342e885eb1066145c22885d309622b0434887bd159604f451145d386fa136a2e8c74d0a1231cc1be852d0ba203048b9887e8ba331a46358c63117a2fc22d2c4bd1489167e001859f000d168e0018e988b3f28fc28485508ad3140c2828b0c8aa309a451b454b8a061a1a288c5eb0315139664484bf191d136e43f80c1158112b63d9800c85f70d7c45785ee80a30dcc1a6852d02aa140c38f84b30ab218848518841108604c40968f1505f618ec1dd87f10cda087c028400986e60d3429685030bde4294851814701be4184421880700a617fc78a80090cda18ea110c52d0a06051c2a6884110860b3c3d98221082107661af83730a5a140c2a6869b0ad106b602986ef02c1022e2968f11112a43e4783816f20ae40d4256812b084a0762006c35523c6022c0b080330019001e54181ad0ec6001a0d6c0030a8e06b40c541d980660cfa0d6c00314722a1c0038759152a07643a88a97035a2a1c3ac8a9503b217ac24042f58bee0b220ecc34d0a06) (ReplayFast.packedGroup 6 0x153c4208895126602c60588a80802f433c7d081eb002e157a0bcc17d00820a1c01b826d03ea00bc18680d111ee0afc68781b3042a0cdc19487590c3a0aec08285e70426035433e85470622467400c83c902f2132425b91ca82f31fa406a854701d2132425b854d02f2210c3d9817683eb05f40208287006e00bc06a826d0eb21fa433e81f50a8e082a0f5c1eb0a9d0d8e3f480d50cfa00bc1438037071a124438e84b103e90c4606a812c85b315ec07540b195b61dd45824041805e0a1c01b80d1087e01042f3830d11ee02c415f831101a2343c0f682610c7e12ea15fc68d0cfe06640f989bc8163151c1438037005e010418685e7039a002c06884c911ee3f1c21f8594808305f421f8287006e0344058802f071a0b6402083010e1a3e8419b8329099601f400c8447057d0106020807d003243d48144041814a010401f851d057a0e9c307867f00e10c464de80e308d50b6601782d90e2e0a1c01b843f01a203ac052800b0882151c264859485b30a1c01b802f087e034407580a502fa02c41c684db062226f427285e30c7a0d8c16c44e5850e00dc1c680b101a210fc0be84db062226f412e854701d60294005802f09921c7431f856305b1136e1438037087e034407580a5001600bc220854709921c242ca4311866e0ca418890bf05b1111e0718446899701048c444bb840603a4883400b81a20e3482c81410276002c061c0a10185073603d81cc892302744bf833704fa37cc131448584c209742e28198880f0cdc194838287d30cdc1949100876f3f1415e4383a35a25fa1b1cf9b0b190c46880910285b729bc3ea8a808347068c56642d9912e05ea136c38d02b208342bf4259890a2b92097cfb109762c0a017c17d005e09e4143803701a204bc1db82ff101904be1438037005e06042a3812f090609b43b380d106121394293838304b20b64130863f21f60c4212cc159071a09e41b18ff301a205ec27484df07d20b6c130863504b10fa640181df119e1a621c1c287006e00bc0c08547025e120c136876701a20c2413c84e50a4e166c188d185168607d62a681eb908606c63d98406805f06c4017812f09060a1c01b85470302034413688f70ece1b5487d87a303a106c6143803701a200bc0978483050e00dc1c6854703020c4413687670daa43ec28c91bb0f461834326864907d201c20d2c06b15ad05de512902315b1025627d90ce805f05f404a8181025e120c8c28547099613942938287006e0e345a1854d01a209b442588f70ece1b543c28383005e06c40bb817b0606137c21b83f50aca3bec73d8dcf1ba6123c7a441778f8e0d8c06888f7071a056407f801f1f363fcc05a81a5057e07ac0fa817704c106c60978483050e00dc13686d501a246142a384cb071a003c195817b06060f2426f84370aca3bec73d84911dc100be1438037025e120c13686d501a223dc8c2854709960e3401781b102f60c0c26f84370aca136a1c1ca2515ae2abc0258abe83630d8c1c680ff1f360e0a017c12f09060a1c01b826d0daa034447b91850a8e132c007832b00f606c410283030792190c327802f09b502560be809483c318d40f04095830204bc24191850a8e13942938287006e0e340ac8b430a9a034413688430ece1ecc1b18407041a264c03b825d19c218c404a43e986c60cdc10a853507d218d432844f7866e13dc0cc44e5850e00dc068812f0906151c143803702ba09b40c0876689b7120c73d8efb0922110477044079432296c4958a5088070d54282816087b70bfc89943b783a61a7c09f82ff0272084c01481b121fe0e9a1c1c38d02b23fcc0d282ba81ff0cdc07f412f830204ba1bbc3fb00150c0e1818840825f0a1c01b812f01aa2b4c1368ac515f20ddc21b8ade86ef2bd4280837501a21db48df86ab0c3e2ad484f8a60825f0a1c01b80d10a8e10fc097815d0ece09b6068854307fe125c31b806906660cdc1948261106e17540368403057e09b415d415d887e0d8c309907b0d261a0c0f9857904c219442e581a4825f03441c69059208e050409d80a1018603ac005807b008200fc18883a7219d04b656984e51455030e10988828147114487b403781461d8c01b409d8ae615c436d4037814600dc2938007000602741c1827905fa101c3af8185018619ac1be815d08be04b412791ed16022c0c5178ad71b76089a096c84110863c446dd87b302da30a448c8a33160a04bc096840882bb057442088431b763c540fc424f8cd6093a061ca4b149a030c52742fb949a20c450b409d814600dc0038003080e1d7c1bb837d0bb6140c0c282fb08be0f6c7f18131013a2c0a1bbca4b147a29345278377076d02360468a4488cf2ae47f18b02880f1d5c05143db91a62ae455d8a210972140c13742fb890646140ae8b512146210c28581311e2a0f6c55d424f849e10cc29391ed0a9a2c043208a2e849f149c826854f0a062c020aec5590a4e120c8c2854d0a062bba051c037000e136c203815d0146119c3ac824f096e0bea127c68f160a3f8c55d8301035228c41278f09020a41c41af846488cf1d443ac85dd05f612cc02c816715b90bee28183710a4e1884851882704d20bc40988a6915020bec55e830b1465101e051800709b600dc001815d149e101c522868f0eb2293425b834d028e09a42fb8a35091a28da203c4ff0ab2210c78a8269146e)) (q (ReplayFast.packedGroup 6 0x100c51840ef8eae151c04f800101de1442095c66b160a2b3448c8a3306e609ba077c0ef013e0e940ae8041074a117c143812b16022424281826f030a28ba0aec287006e09e417e815d0a0619ac582913921c9057617e8279050e00dc1ad852d0a9a2104421915f1e2a2c1454091e5106219a468d8a3282570e9409581850cd504ae1d2845f050e0614296854d10861ecc02090a310fe014c0ae90ad02562c1448c8409146505764698abb04de2882077c547013e0e940008a4b01de293c3ab851081df000451b8a4d06ae140c29590ad03d6153451e835b108609e417e8f1505f634a4397409f80020a1c0ae866303ea19f42a688431e2a03bc07b84dd013e2bb457a8b0100a229f204fc15d0cc607d4143803704820004037867d0a9a210c78a80ef01ee137485280b710961e1431b827b213e07e428a809f076a077413041f98cc613d42a640f780020a1c01b82410eae01ba077ca4b149a28dc83e8a4480df198c0378b8f02aa153415388430e420e0478a90610f12428c43f85bb01de08bc1ab81470e5e21742fd85970caa1c1c38288690c5a10a47a480f7091e1f6c8208af483eb05743318001050e00dc0fa8757063e07e40aa852d02f21534851884310963c543c284dd04f62c0453e8ab90e3e0d3437a82ab87760b14190427b8a5a09ec17b852f0dea14c20fcca4b147e29345228817148507d6241815d0cc60004143803700de14b42a6884110863c4444a8f15054e43f44b68835025202dc35181f909ba0a8428a809f076a07d41558aed1602002453e42ab8cc642b413d42a18cc614b42a688411e2243f44b680530702210c3d98b250042201c178915f054107e60c281f8854f2c0c5828a81117a2bc213dcabb156622f4537406f80de292a0fcc75702ba0004335827b0a5a15344218f1503f205743358001050e00dc3ab827b0a5a153442187b3108222547888385090643f44b6883520ae04a402986a312e60c0c21282a11172409c517835514f90a865108ab311a60034537427b9496293450b8a45149e0d6423041b7800228fc562854b07022b320aec287006e06dc0ae8514836f1d7c0db42658ec606da116c59701be41842dd86550bda1ada107cb250eb246aa105c001031507d61c381dd100507ae281852b0a9a210c78a80010a8e47d45b183572082112a0aec09b02ba033c1da404187020102013c38704f2009a093c0d5024e2b4a0ddc569158906de0008e9883672abc53790891575068e16f8a4082f30dcc1bc8aac82ef0a7c06a8b8f0a9a21044218f11112a1ecc0658115025e049c5f3883511b9045606a8ad3036e28aa065ca41142e24ac51b40a3819e23fa04dc21301960fec04d808680e3149c3b74067834e438a020c379157900be27584df014a105200bc2790ed6012415c400180020a1c1368036800300bc000830d0eb2019c3f4817d0622149c0f5843b0f890006143803701a20104017875900ce1fa414380370ea21a3c1c6817d0622149c00b8279095e421c00088ed066a1a8c0388029053a187c1058095896e1532038c1bb07d214f2000c01704f20a1c01b9087005e034c02084af00ce1d640be83110a4e1fa4347838d02b202540148213053a097417186430c8e3e242588fd50a9a000407588430ed602243d9834502c628940388a1a812b06ec1f4825d04c60b8c04a401780ce0104017875902fa0c4414380370ec61d44347838d002e05ec27484df08ee149c3f4868f0962153423f88411086041444a87b305b6068c0bb8f0900e310ec4128a30802f0a1c01b801711ee00bc2f380410d1e0b04033875902fa0c4429387e901aa1d441c6801f01fe01c405a825d04c601b430f8631029a045415e8de903da013c075912308661a8c0d9401780ce0104017875902fa0c4429387e9050e00dc3a8868f071a005c194840706c502563d181f280cf0a1c01b80410a2e00bc347838d02b2019c180830d01a2028c15f81791cfa05ec04a84e909da078438c847b094a0a8415381990e02448a0bcc159071a1a3c186830101a2028c15f843f045a43548c18f8303c21c64061c51721b2138c155841280cf0a1c01b802f00821a3c03382c103ea034422081791cfa030c039c07903aa01ca0bcc0d111ee179c069868f071a03fc038825d00da053422a8115205d01c6347832909ee0aec891804d106e080a033c287006e0104017868f071a0344033817b09d243641438037005e0104068838d0d1e01c40bc80671cfa02540f0817b09d210fc44b860f038615b48a84067850e00dc020802f071a1a3c068807102f21d4405180f3087e05f43ac80ff21aa0ca42038d0f04f60aec248871d04ca3e9425880670e8e10e42a68bd3162a083c42142ab88a6070a14fc5050a022892148d113108507de8e5859107a20a440fb422d8a2e0a7c155822d0ab611fa15fc517023a0cac878847e81e714ac079417981a209e425790870187030c01440718a2e04740dd83e902f211fc22980708147131c051800a83eb1a3c1c681590a82131c210800105ba0ddc7c04179823a434420d4041850e00dc136802f0ea2010406a85470cfa05e44de861f0c6a0afc3ac81f50fd20c3422386a3041605f41e48310888f179c264871c8417035433e820b03650f265a180d50a9a15648d38ad1145210c453b420b9082210c44a8f151266096421b8ada8367) (q (ReplayFast.packedGroup 6 0x42941788669025202dc24b913321ce466473e8d0f07d2038204fc449157d025e3a68637012e055c1b0822b1d2d01c603780d50cfa45c425c8ad71602124c571406f81aa03dc57b4041804e0144020875900de06a418884b700e1025e56c8a7f125628c2038c001004e0144020875900de06a403887e9050e1d8c22f809f025501c65208a4d146e10c450b406f80821d643b18027000201bc25b80d5148e2b4c57c8af701962b12037c02700821d643f480d500022e3c04f854d149e2be43f18abc8083009c06a800100a20a1c01b804122e201bc03881170972292c56b8b03160210c48448097145d045e038806f00a2009c06a8001050e00dc523831115f2045c04bc177111101c6020800100e212e42338a4a80e3009c03787e901aa0004523831115ea2be457b8185028a06ea037c02701aa01048b8805100020a1c01b875f036e01bc1c580710972292c56b8b0306ba28ba038c0d5148e2b4c515835d15f101be01380510ebe03540008287006e151c36a814b0f4639f4037818a8083009c06a8001171e014422f8287006e010403887e90a9a210442188950f663c540d1815d012e045c097817715b642245404177912a3c441c3914d0c16095c115412f960247bc582411795a62bdc8448a78812f069418891ef025501c60208051071601c2020c02701aa00045c78051050e00dc0bb86d502961e8c73e806f0fd2153442088431e223c540d181b300822f9c08b8af880df32e487d81d1012e03640f0405180a21d4403740f781aa19f45698a7909262b7a046c0d50cfa153442088431e223c540d1825903662f9c097406f804e0354143803700a219f431b87d3000246142a688431e2a01bc04680f70e9a137485280b7213e299c1a683bb075e180452d412f81aa2b4c57b83ad14f103de0468001004e014403780d50cfa1f4c8c2854d10961e144218f1510823c443a684dd036609ec5f38af4811b009c06a91850ebe03da037c0d50cfa1f4c8c2854d10863c543a681a280a3009c06a8001050e01bc36e8763011a293c5668af915022bc4028821c811b0a1c01b806f0ec6009c06a8001171e1f4c2a3809f039e046c3ac91a7011a0e1c13c83011b76210423e408d81aa046c093808d019729e445a8ab4813f0a1c01b8763004e03540008b8f0a9a210442188951e2a1d640d18381214620d409486a311da06ec0d9885b0be501be01380d500022e3c3e98287006e09048c2806f013e06dc2a688411e22032c5278af906e642948518be7016e04a455e83db14d1032e0138287006e090400080d5230a01bc04f81b700e22e3c3e983750196045c1b490610f1221fc3f790a2822f035409385010a9a1e24420812f112a1ebc57a40cb81aa292c52387c308dd027e01380d5230a0a1c01b824100021d7c0374071804e03540008b8f053e153442187b3022a032c3af81b706e60694237824715b5009e04f8751004e06e403884b715f101c604f8027022e1a3c0008287006e1d8c2f581b903b601c43ac866b096207ac0ec838704f20c042318dbb1082153c21980c283b306ec25b81d883d712dc52341db8eb212dc57b41b9813e1d640008287006e1d8c08b85eb0cd6145c01384b10d72146c2288105094a07ec0ed8a4f160a28cc573852d0371076e228866b0a5607d40ed81f903d507ee0f982790602118c0fd81c3041f06642fa41f988ea14ac0fc854f0872289c55884a114e907e64218807094e28820f5ca23158206e625381b883b719ac57281db03d507d63358a4d142e290c09e81b8822f009c08b84b70dd5016602c8af8811b12cc04641d9945629e42508ab4823729142598a46822f009c46f811b050e00dc04f8763004e07d48f4834d022e076429687590cc612f455988070a9e10e456e41f584ca027a0ecc0270002169208dc09f0eb2009c077c4bd15dd009e04f854700021d8c288809f0ea20a1c000809f0ec603bc03887590cc61b74200802703b2046c5788acd15f20144540411b8e3e15344218f1510823c44143803707021e2487e86a3025223b40dd834d077618ec4038597156a020e0aa854d10823c44421838120c21e244b690fd10ba17b42dd86af091e1cec7a4842901060fda013c09f0eb2198c143803700021d8c07780710a9a21045268b05004e046a077c09f0eb2198c14380370ec61b7400084830d7a03bc08b811b0e3e07640aa852d02f2153485188431e2a07d45668a81157a155c155862083eb14b42a688431e2a05e442081550e3e120c0fa834d077618ec403885d045907d65388aad06ae0b3c10f873083b328dc5278a3f06ae051c1ba85f720c228d430f843f0b69046e5268a7f15962c1455d8349100e1e92077c66301de11d408d852d0a9a210c3d98f150e620764519886315010766331852d0a9a2104788884302aa11d438f8381054243f44b6885d14e22b0c511805303b1046e23a8a37149e15ac50b40ef949a2b2c1508b04813f027c8b680ef013e12c4143803708a2129408d91d10c6e14fc7c786c30d9215140cc862e8237027c25880ef03ea17ac2618ac9041e046a0fac75701de0e9404f84b103ea2c0453e8b0306ae45b408dc3a51602140c0008a4b0a2e11440fc8f15027a1cbc5178669023611ea0fcc52d11321ef4421905712da153c2128ae283eb130c04f40ef818e027e2a3809f000203bc28841eb94fe) (ReplayFast.packedGroup 6 0x28fa012c17d0047151c0c5829f0002035402b80251536287c54e8aa3006629b4218892b15521ec43a688951556008c07d4033800201dc1e08a9f0c3e2aac21b91be804b034401280330c6e0ffc3a683330b8206f409481c7033629bc5108aaf08622aea019c02501a201cc43581bd01aa04b4293829f008a00cc0a980b100fe2b6c5678a7315b21c841ba841f0746451c16d873f0fee121c2f740b18162153c0b7837505b629fa039c025036e0344039411594f22a042c18a7c80e701cc188807f15b6160c04cc75905c901fe188843715ce160c09582e51562034c52e4073808a035433e829f0a9e210c3d9811500e624ac0b78ada80e72a042c1875914f9011606a8a251456289c5198045115204ac30f88431442427c0d840258002035403b83c10cfa187c012886b00662afc46d82ab14462b345608acb086e22a41fa8227108642d47ac87b31e2a11341754033853e01140198073086e2b6c1d98ad880e72b9c1d98ae48067035433e854f237e21044218adb15f224645828ae71eb21ecc78a83f5093a058c0b087310d3a10b403f8033020e17e42fe866f0771011614f8a3305f646fa012c38d01a2083412e803902b2164c184827b004a228c0228259035e01cc29e82830131015e02b8288837b2afc5388a2308622b2a0dbcabf14e2288c0db8ac080af015c16f81bc86432b2c0a88ac8862b2a3c54a815115250b7e435829f05be0c8418142df81aa19f414f854f062a0d0456282df14550d0606a867d053e153c4358331067f2b2c0a8875115910cc616f82d70ea228ba18ac75102b906f60de80578e9a015c1888759062a0b9456d8583157d015e3a6875900ad0c86188875105ca054416b8aca85cb221c56b42df90961e141b882db22621d4458041bd853e035433e81770a9e0bec18181bd15b62afc2f88acf05be2b620dec8a915822b9c5728713037a0f720bbc8411086212c44a8785063a05dc5668a3305ca2c120bbc86b08b6289c560817715c90c764258785108621ac5438a1d152e05dc54a431581aa0a2c14f805705f610dc188835115820b5c571405781aa19f414f854f10961e141458057158a2be489a8af480af0a7c02b8acd14662c0c1a582d685172a3c5438a970b062a4a0aec0d50cfa0c0c1454057853e015c0ae84b9145d0096106830900490c4606a8adf086e0a82181c84715110bee5128437144d057602b80d50cfa12e456b815d15c5015e1bf80d50cfa1524420889500ae107439f428b81aa2a545498939151d0576315805702ba116a144c037000628ea0dec34b02a60a240de87b11112443c784428985120a2c6a5415d913222743c0815c85cb0dc416d42dfa28e116a16ec2890379004667d801085b70d44421914510950b5e1b8822a85ab0d44282822a858b14b41b984b481ef03dc40040bb81760cfa046c359011902ee21480bf01761fdc3a9848f0cb6113a160c371057f44c478e9096837b0dfc39081bc856b0d343c541bf8c2e006c0df80ab1fa10916281871f06e614b40aa834722ee153c122884310961f5c78a87851cf20a2c86d41b9896e06e2116c52704590aae06a8ac4854f0e1c84c4005801e0012039c0cf00e50a8606a8ad2807b00f428e429189620b920dfc509037d0a162b982b4843b0dcc10e427b82b2139a135c7e9005500de143803684cf0dd4239426586e2209a12cc337050900461a68494800b00440024133a08a04ca126c43903f1091e1a884ff021a08c629682910a9908be2968501093508b621d84b71049087e295821e8457149c25c82d480b7016c2ac421f86ea008210ec38106fa309a10bc505042d082e82b861f0d0107ee42788a882630dbc09841f987021c842828153077a153c3dd8841108610a4135813c83eb1ec43d981d123a905be28281530a9e210c42587b30f0a3c240b791b883d718040f0c8890352051a0edc4a7108507661bf887483a33c4444a86d881071c8425b8082839f45dc12691be8393140418e41bb8db2153a072c43901c9025e01a82f30ffe025c14d41b988720c520dbc5b3125506ce1be80c108721eea0d6c7b103533c4444a848b21f9022e1a5803501161ffa098c34b04e604c20d2c2f300a1068e1c78f8f04ce1a8c0e381c8832709cc17982d682ef44443cc416f869e1c841ba885f0f310576293844282630bcc198412fa23a1ecc42184bf09b208c2095c7d50f6e00d208dc4b71589020e0a385ff0105045e44488911e221e0c08b40f78f6603da08bc16d01ef3c4438f815502de06540d6405989720162065c279101903161c0846e811714b428288070a9e0dcc0458193059d025e7ef80c4811b3efc4bc858b106901c641a90fd0c161a8c1cc405986f204c436f84d521450146098857c808314b443840278a8601a2000c027050e00dc0008547008200c40c58387041a055c33b4041804e0d7c1438037041a00040208071209e0d0406a87e9171e02341d887950bee01440bc81bb0be621b41a6873111122244788889510363c1c2a68e83106a0162028c0d5148e28fc08d8050811b151c020820a80e301040138287006e000419c8e9880a3293c2d68a3c8083009c14385d7006d009e01380410e9a01443a8807080a3009c02880410e9a1fa406a8287006e19f431b80010a9a02344208843109609e43ab8f110f663c543c281a3012e027c37a863b1e0e))))) (q (q (q (ReplayFast.packedGroup 6 0x42938023068e015c022806f0116293c0d28099957a0164534408b8a060d1c0118527080204ac04580830256008c01d800114de0164528408b8046000403bca3d00b228d2037c023008a000452685db14ce016601d85e703a60c1c0f282c8808b008c02c8045152e142442b404580de140c0228077096e099203bc503068e149c0118401010629aa037ca39008a154202cca4d0bba2a52010c0770e9a0c84241803300ee1d34000852700460d1c04580a901320c541c786370042016c0a88aed14960dcc0d2806f081a098c12f80b703a60b448ba40218c6e008c04580a9068e149c5808a4d0972016417c82c506e601bc01080b70cc6103424b4099806601dc3a680950a06054452581b315c502561a38b01149a0c8c162408b804601fc045805b02a22bb4525884f049d022e5808a4d06e60b5203fca171462068451740778a8e1d9c039c02305a6015e2a3818b0067015c06880330ea21d3431b83ff0666170409481c700de066c190406f9572054455d40338046015c035817d087e149c01987590cd621ac0378a2314e22b3456584b7004615340a388430bee1ecc1d091e280df008c3ac866b00d610fc293806f00e62c14540805b15e219042a68217108501ce3ac80d10a4e04ac25b83750a9a418416d861f14ce427c55d406f946604ac51080d3143100ce241802300ae01ac019817d087e151c0378077158101be011843f0906151c037807315ce01de22084cf037101ce293858302de10e4571406f9466160c517406b81a20e3421f8077041a02ac00d81bf10de18d416c825c80af015c3a8817d00ae1d344358483062a0c84011874d0cd60cc416b8559049e2bb202bc05702fa1d640358a2302ee13e2035c17d00ae01143ac806b0c96215c1348a7f076618ac53a406b943a1d6418e84f880af05f4241828b00ae0114134803280af2b245118acd09321aa42828dde808b14240114033822a29c2012ca3904d228fa011c0230eae0092011c025004600cc02280d515f2061406a800115462bdc47c8a2b02661d8c57a4033800201141358025004600cc555838108de1d8c5534033804a0614012806f008a008c1c28763000209ac296803300ae01ac106838108de45345808227145d01be000804504d6008c0378aab070211bc0398aa680df00940c28045004a008c3b1806e80e71d8c012406f800209ac29680d5062a015c1be806b08de2c044848a2f08e2089c7888895035225b482b8835028e08c405e80b90c4e188c35785fd026901ae58281511605015e1358a9d15b62b642868ad6808b1d7c0124033853e015c0228b03145e29f4019806a80af2b6c0628ad6808b12e48f68841112a47bc519822f15010096000805715360aac0128045067d015e0008025004603540398aa300ae2a6402c839680af009402b8073000201145548a9d004614b431b80d5154609ac1b9875100de12e443f8621016e427c1684073868e0114135802306e60094045822b00fe01ca045c0d515ee06843a88af480ff0d1c022826b00460dcc115806f804a015c31b8045004614b43a88b0100de29f4172877480df0114135802500ae0e3c0118373103a0b9441d405780460354037804504d6008c1b98001004a015c54e8347045601ce3a88ad680af008c000807300ae001a039c023008a0094135834706e608ac3a8826b16020574172824480df2a3c18982a080af072454f40458e9a00960228025159a008c06a8af900022aac1a38adb0a020dcc1158b0300ae2a043ac822d1609015e011852d01aa2be40008aab068e069455e8adb0a020dcc1158b030eb208d45828a3303f62b9a012c001004a2a6c1558abf004601bc565835300ae00940378acb00460aac7f18aad157e0114296868b046a089c511406f804a008c1c08abf0a020aac2378759159100960228001004614b406a807f04d6009454e8ad3024e0d1c04f88410129009603f826b008a000401180d500de2a8c5548fe3069a2a64012809f116629b2037c07f04d6011406a807315ee01bc01180d5011628ac11a8795156a17dc15a408b8482008c29680d501160264113407380e6011204fc1a922be0bc410f4073868e008c21d8072804b01fc13580450046009411a87950bb617dc0f0915c80ff01fc0008a9d01aa2b4c2c1875915ad02663458ab480ff011400080d5004a0ce404c8aa314da0d2403f4099804603541a3807f15be22a4420880714c222541058ab480ff008c1c0850108de0264039cfe30a020e04390852d02aa153c3b688411e2206a4783821f091e0bc47a4915f07ea2ac2022c02300e6008c022827680af29c40f5809e808b008c02b804504d6008c10e807f0876073a03fc26b0046035454787210a5a05541818a8b0a9e1db41fa88410fee3c442478f06808b008c022807395b62a5c0e48ae6808b008c06a80450dda2a3a022c023008a015e3bd8a88808b008c10e850108de01140b38118808b03540038759051500ce0d6822e804b3a6c011c025000228ec06a8a47004601145268151006501163af802280671d8c52540258302008e0128001147603545238023149e1d3452681510ea2292a011c025006628e40008a3b147e03545238a41004604ac2c18a3d149608d43ac8a37045a2932019c02501aa291c5208501000228ec51f834705ae292c0198751149d00ce0128a411042) (ReplayFast.packedGroup 6 0x192c1d9862b119900de0038003004e006c03580230a56020428280370f4a153c04184650a560d1c3ac80850c5609a43f290ea810b1d64256408388661e4c0ec8ae481030d1c5188a270eb218ac2668a2e80ff1d64517406b86fe0a1c5608a230c56116c0118505077a418444c843309621ecc8f58779020a1c6c3d0403782a60d1c1bf88411086212c3d9878523d60b741ca40278022009c01b806b0ec62b32035c011000e000c281872b050e012c5818891103610bc5734037804600440038003004e006c519914915e2145c2818371057e0b6c581803715f203cc3c7808f0a9d00de003800306a60a1c0088451094e131c40090bd0fce0e52013c01b0022008c5828027006e2b341b8885700222b345198505000e000c1768b0322622b9c4028529103647442a6403780221d7c58240278022006c5198b05000e000c578812f0eb22c0a010c0212239006e0be8007800e006c51c40258066291a00dc0070036009c52685030049009e0378a170a0a00960ec8a4280370094003c027003601ac003852d0046230c03f8a1d006e145c5458033151e04cc54984c7049901fe2818023030a2a1c0a28a9300662a3c545807f098e10e438785e70a1245bc535407f800e2a3424084f280d7006c01380070a5a008c54a806f143a1414545875f055a1d645438a6b11ca08f40b740378a0a001c2968a8d223a07d4545401b8036009e013806b00fe059c01b802300222a7c475914915ba145c0198adf02662b8c25388010c4a1d8c161407f80d6009c0b38503006e008c0088a27153e06141a982c310ce0bd4398406b804e140c00881b315cd009e013806b02ce141400885dd0ebe1d641618ae309860992035c011160a008c008875f00d60ab442b402780fe009c128407f804e01ce0088a32804f008c169802680d70044566404b80222c1455590971605009e00885dc804b0044527401b952e0046000801b0022150c00180690c6e008c21f803301a217041998563154601cc0054011803628ec019874d00221d44012802706e614b400d8757154e2a8c18f882f09861882008c01b000e0a243a88025009614b41b8801b154e020c008404b8e9a009e00d8aa8804b1d5c54d801b8ea2006a010c7b3021d006e3a680250a06008400d83650046166408280270ca6008c571817d149606cc01d8a928037009428180270066006c57a8a2f22922bb457185290872153c42782db14960dbc1518ab880370094013802100460d4c3399097057e0be4447831b0fd60a640cf801a804f1d5c042402580421d5c5658b01068e0be40128a950046012c5268027108a170c2de8cf7100209c40cf8296809701ac01140278cd62b942948b010eae2b2c17c8347149a0dcc163402596021d5c56583712262201440d804b02fa19ac2178ae480431d5c01380230152009453e807f087e008457a853f00d21b0c36483f280ff2b241348a92804b01fc28180270eae05443398081031a09d40be80b9148e009418f8a3c810301fc84b888f0fd6224c444867302a2009c1a9871f050e1d5c5388ac5010205f418f8a3f105e2ab40bc815504e6454c10d87fa81031d5c040817d147d02060408a8680ff009c0be875715962c041a38a4d02aa0dcc42282c51002201405b881b00962a54572807f09ae00cc57b853f063e2aec13987d7040e18dc0d1407f885e2c02025c757012a2b2a013c7570cd6012c0458a23016228bc518807f145619cc17c80270d9a0804510408b80960904335875710d6054c05e80270d46022c8a48033010a031453e811502622ae2062c673212e0be4363888f11220c6c3f5877f0f060a64379839d1161022e0258757017a009c351886b15962c0401980d115ee0ccc82381291576208c85d852e810b2b242c38ac080971d5c0258a23143a28bc1608a30809702f43ab886b0066031407d804b15920214549404b8e3e054c84b888911261e14025808b14e1012e025859c81f745243ab80fb022a1b1c1b8831505462a3208acaed05462bd207dcac305462b12062c757043102f63ab8e9881172a1c0458aac80ff01fc51140b9946e29c40d08a7c816328c40a88a2e813f1ecc3bc408b84123172039c0a511cd016e1528236808b02ac30d83671e6d00ce011843f000200840c2875f0cd600cc50f8aa908e21d8c000852700460114553403380421d5c0118021030a1d7c21f803300421d7c5828763004206143af866b160211bc1c08181149900ce02d81510ec6008c5178aed03d2093a010c001004610fc2938021153600cc555807301521d340be8aa914760d3404580b70106001c04d86370ea2125c0758261154e0ca4031856703221662045c503096e4292041c0c1153d01ce010800100662aac54d8023087e149c50f850506961d443a68aa7155201162b391ed03d22a82019c00100422a6c0118527080200cc022803b14da0d240be8a3b00de2aa4281808280df0b4c011404580020a240038167153d00ce000802115360dd40118a1f0a0a0d2c2378aa700661d64554804514763f8c54c806f013e0e8c5364045804200040118a9b06ea287c282846f154e00cc3ac8aa90a4e03440358a6d0746225483f87d50d462a6411f8a548067168c010c0210ea200cc0118527080201cc0228acd147e2b2c28183530a12020c538406fa2aa06fa02bc277147d011603980210066)) (q (ReplayFast.packedGroup 6 0x6043cc811a8043001400e8009003600448e880230a2e00cc282801115f2129c57388430a52067200dc02300120074002914900222bc456e852b0a12031c53b843902de1d8c5614005803a006c0048023087e00cc1a8850502a612c4001824100222c1457b852b15ca03bc22f80210ef247ac082810b020e00140058439149a153c035884080430044582852b0a0a000c3d981f5100229344ab8181157600d4565401d8012006c02c83530a06008c2588007006628ac513801d0e5e25ac3348a2908a2436200ec011000e28cc295800311122244449881b0f0a153c0e88041142e288c4ab806e80371d7c3ac801b00420d1c012852b0012004441787990ffe201444a881b003a14142a78439114900963ac80030012001c2a3808b22d90086004875909862b2200ec007098628ba00dc0090eb200448e8400980060024010801b0e4214ac01b81530a0a0d442a6884110861ecc78a911d008a0074025837b04e641843fa861f040e26f40128094803b14ac282854d10861ecc88e8f15004601dc4049111006600745618ac50d122b22022c75f0089012e0c08a3c808b00dc282801b0a56153442187b323d6041488e884b0f0a210444a8009008a42b43ea803515922b0c11c8ac4808b2ab400e8759105d00de01080410012008400d80370a56012c1bd800714620114511404b8a56001c59c8b3706ea011640c8620806f008c0018045000e28840208a1b14460d3c205807e80370024010801b06a214140088abd149e2b9c0c08529159a1f9c35a402180120084025803700960e042968007000628843358a310a9a418443f83531082201c30f80b7059e288c1039036809714b40aa8003048214141a882470462153408581071082210c035809e806f00840048023000601140038a2114360d3c0418a23070a1d0c01b40218a5a00240118007002200840398505048e15344218b0515e23c5401985170096129c57c40218a5a004400d85050a9a212c55e8785006a0332004c00304820024295802102a614141a8854d1082210c3d9877923d64474085810700d6023c04080970302009629585050a9a210c78a87b300462914526851703fa009204bc003048214ac0a9850506a2210442187b30ef244748f5810b020e01ac04b803312ae2b141548af6812f28fc1548a4c8103023c0018241001214ac01081530a0a0d442a6884110861ecc3bc911d23d6042c083806b1e2a02040c08095949a2024525408f8eb21d7c040c00304820024295802102a614141a8854d1082210c3d98779223a47ac085810700d6212c3c280810066255c562856f003902061978a3e80d722547888721070225b487e9057106a065405d4021804201ac020c007008101ae0018021010200242958007011e0024040806a811f0c148af88410cd61532045c957031500860408009000e19ac0104085800e3a62040c009000e0204041c007144e1d640728a2e81031d7c51140418302285a004c01b0102002401185170a0a000c0088b0500662be44ab8ae70082161c2a681db16050026004801a810300cc00d800900060d44282801115f2255c527804104621534082884b04721e14581884501990026001800900222bc457c824712ae293a03bcacb15760bcc00e406b8a560164281806a80df001c40c879880d715344218f151012001c5174059800e28c2010c021144500de3ad8a2e80430dd41a380070006037c10f90610d460bc450c861f09a5002600880088037001c039400980422bc2003c06f0012001c281817d1499001e00180330012008c01b806f0a3e00040548007087e05f451d8a47149a006c3348679148a41ac1f8874f01d601e451a401b82fa28ec13a8076801300dc03780330036000401180070006002401d814f00b2140c5548af7098e025c041405980de000401b8003004600ec0a7801b0a560164207805900de000401b8003004600ec0a7800702aa006c1ba80330a561c8436e806b08721db48df91770a9e10a405f884110861fdc7888f150cb643f4398884d0e5d01ae001802300de0004041800680b3000c0118001003601bc01b803b029e05541ba8721000e2b9453a8a9f14ba01642558ab08013006c01b806f0066008c00080070dba000c01d806b155229b455084bd001101ae011801b00de00dc00180010cc600ec0a7806b087e001c0408083011601642f38ab304ce25ac25880851111022e52f918b09e502160e8870e8107299c02c8aba81030dd429582f3100e43ac407917480d700045728add08462a7a01bc06f0066006c295802301520614003800315962b14281817d147e0e0401b84c7158210e43dd854f077a10fc05b88410c3e10ac07586590a4209840f88aad1fbe43e475c40378a06000454d852b158625ac44488911e22225440d81bb1581009e03c80ea8037000401180a90006026c0038011155600cc57c806f160a10fc00d86690cf22bc422c80cf01d601e4534401b802201bc5828503030a2b3400180011556008c00382750131001e03781850a8e00443b34003804e001c001801100662a5c5458a8f0a56035400d817f143a14143af8a9522922a3428b84390b0e153c0ed8a928037009c0088a970a562a2c0038003150e006c50e803714d610e40b74037804e00cc1c88a8e804f009c0c08006804f006c0138007000601ac01180370a12) (ReplayFast.packedGroup 6 0x3e6c0ce806100fa066c3a88193061a065a0cec17d030640940c0805f0b2a01740c185e70149066e0c0818300be05f402e419381be03dc06280c7032603320cbc8f70ece37a4019867f057a06d46ff416988b6014a0b1c36102d104f628b850f06b21ecc78a813d02c61f8427882e680b7215402d834282bb0c9c1928796823b2f9489b8c28821b02fc06f810d021d03ce0a581a700c20c1c03e40ef8bbe1afc31a81df0bb1038621f802481af23dc01940d582ba03ca051c34d06ae02e2045c0a301aa0d2c04540a3868e0d44047409588b601c2048c33721b902062e78e92802f0e6c00b4067830a02fa00bc189030a02fc3ab8189018a06040c4805f0ec6005c096915f111203bc05e40178312005c06f404381220112018c7d1067a052200bc03106b60bf40c2818900be019c08280810486010c00b80810486077c04a89728103028c17180e10146074c03381050312017c0c282fd06b600c400bc257002e19a4040401783a6077413c82b91072005a051c06703020bf413c835b00620e1c80f80a301ae04747408e95034e0ae43a287630c861b441018573038104761c3901f0946127c32181f701ba00fc12e82131055035e13c82fd0302019c04a80a38b9a1b3c873822880cf060417e835b00620e1c06b80a30b9a175413080dd0b8e019a051c35b04f2035c3fe82fd0576197486480490312017c1c382cb03320674051912c80cf09e436785d5203e080c03340d786b60bf479a8049048625cc0ee81df01ae1a8412b80958312017c13c82fd21ce0d6c01883870ec602540248f35057643240ce80d70486181435082cb032e432c12a868501d6193c0cf40958312017c13c82fd21ce06040c2835b070e0a74082822910560474880803f0cd2066c3028081812a352c040419b8946127c2ba81f681c3062402f827905fa439c0c2835b00620e1c1e78973101a077c0cd8763033a02fc08286571a9617dc33482b90706440406b82b101c2194473e80e9033f13447ef81f6833b09e41c380491e6a0aec8648d3f01ae1a14165419b831203b20cac3870aed06462df8812823317844534041808201ac1bf804a80830dd41b8804081df3ccc05d40e581de03941798118831b06347598eb507d63ada0c6c18d1d7a0f84760418d87ca0f7c75f417f85fe18a20b7c375018905960be80be82af362c01241339faa042208dc1a71fa90426084874704b60efa084c74702120f8c1e58e2c821338841eb8ec6820f0dd46e840ed80be02f2024c33b00920ada060c1070182046a057c05f05e204cc052802501ee02ec05e82f901be05940ab830b06c205f405785eb0a2a04ac096810f022241f41348889024e042407680c482cb029407b82f101760be406f80bf0266062c012805f017a059409583a3112a05bc0bbc269024d05be0b783ff12ae031482e80cc82df0dc41ba812707fe03120b2c0ab055d057607780b90862023a076c2790c6e074c4068043063e0a5413080ed21910266006809f04d202620adc1c30b61055632484170049017601280bd017e033407b80c7017601741a6852f021e054e0f1880082a31d8c05d4001800211120a7c00116e1017e000805e828f000468941458002317a09ac001187d04ce0008d3482630004675412f80023392096c001149104ae0008a7a824f0004548411b8002307a08cc00118ad04560008c84821f0004575410b800230ca083c00116fd03ee0008b9081ef000456340f3800231fa077c00118c103960008c4881bf000455240d580023112066c00115e5031e0008ab6818b000457f40bf800228b205ec00115f902ee0008afa817300045f940b18002301a052c00114c5027e0008bae813300045d0409780022d7a04ac00117b5023e0008b3e811b00045ac408b80022cca042c001169d020e0008bdc8103000458c407f80022f2a03bc001191501ce0008c5880e30004633406f80022f42035c001184901660008c3480a70004570405180023252025c001190101160008c868083000461b403d8002304201bc611223d00d63648638806707cc0cc826280571c9c394804e804b00040154023864a3e5a010c3730a1e0d2c440857d01ee1ffa00dc2cd0522006c30c83e31dad006e1f791bc80231eac3ce400d80022f1a004c6bb02c9001e17b8050800b000462d40038d82376a000c00100220604004852b000e00841ac80330a0a008c00288cb14762a8c1c08a9f03ea000c5508117011a09bc28b869d03fa1b845534003800a28ec004852b000e1414001802300662a7c0fa8011003629b4465802106b20e14430815b0db225b487e854f00a62104813800c804300443af8005155100760e1804f0bc61942008c011003a000c04280d1004610fc019800515362a8c1ba800b12ae029447380eb051a0082008c01d000602140688023087e00cc00280111896311c0058957014a310c3f380eb06de008643685f7007900760088003000a008c0198085003a001c5548a9b15461d641a58957154e102c54c401d81a210fc6298c4b0c26002c052803d01d5006e05585e8800f00140038a1e80130044555800580120074002801b004214ac01184b10a2e000c282802508a204f444c87bd1002210c2a780710872000c521895703022ac401a8ac0804b14ac01184b10a2e00cc1a8850515be10e42a781f91086212c52391110f0a))) (q (q (ReplayFast.packedGroup 6 0x8e07687510eae02bc06980d7011e053c02c834d0046032c3ec805080b3042c8bc805880a301dc8bc80508047023c055875701a202fc06980d70046053c1a68751015e0e544008f150e5e141c03680b08047053c3a880af010a029c667834d06c214fc6f681370476008c19b82110a8a1d241ca86331002013c78a87d10cd2405c73c84fd062d035e3ab80f681a71d5c07b8757063e1d44047810f026202bc8bc80ba81a31d5c0af80a08197291433880fa81571d5c06580a10156222c31f91ff0049032e0478751026a04b407b810f017605e48bc408f80be023a05ac0b51da903060608ecd0b1e3872060c0c107ce05ca060ce29079a38d205ace3b07ce3be202ac0551c29027e17f82bc80df025c037808302ce027a055c6471115028602f808f031502762d382ae812b452406f408f811e1ce40398095021e000409380bb030202bc3ee80f6812b023c012817d017e0d640008127087e1ce40398181015e03dc1b881530729023e3aa80bc811b1d9404a80c7019a014c3ab80c5011e031c0668001011902563af80bd00a602541ad82fd04f2061400b8181017e049c09688310da5025604a8757000d02563af80bd01be0544029809508b6005c09340958ce6226478a869d00cd023e0938171030204b2046cfe3025901ce3a88007800e293c0c180c4800f022c56680c5004a05ac1b980071502007c0c380ab160a28cc30b876116061b1c55580731fa22302003ca690116001c54b82691599001e04a808b159a0d2404e8b03011a2be429980a1000e2af2046c0c5004a10f40478b05098a02d451983a3027a2b9c78888010a6e023205ac1870189028604e8b03018a02840c38a328143023c582808b159a0dcc1d186c71e222aac17f811c812b023c0458acd012a09a454b409d8ec2031204ac0c50ec22b9c29b8af1160a022c5668b03091222244498f110f0a02360458acd06e61bd40b681290119023e3ae80c4811b022c56682f105f20bdc5558a6901962af2045c7650189021630b802480fb07cc3d4407b82c2352c3d88669112a445438e4055884a16fc02a8253107d01ce3de8f1105261ffc374404b818201ca022c095009500f601e8431008901b6134810a80c73b7c1ef8f0280070e1c001405580aa0642030c581050901261968048806b14fc01a405b8a1e045a015c381023d00560158014808722348f9801a8067141c2878084805f060c02f401f8eba017a005c649082d00061c680d10306000482c81410276009421f80a10016239c052400181c206040c1805f01a2007c199876700661c6438b800101c611042ca400180661c5c1788183005e03b41c680d1003e05ec292833302fa060402f80eb000209b418680a300c6170430f863f00da362c28780d5028a43ac81a8043007900061788183071a03440bd8525066605f40c080008067060c017818100b600cc01bc0f7018e0bcc06f4033871a03440c18181003e05ec199802f00fa01840ea805b0072022c071807b11ee15ec41e80370bce0234019867f1a1e26f431f8156811b02746a740378e16023406b80d3006e18fc6c5808f00a604ac728843501c9023637f870b09d613a48a8833d0c11022e2f3810880b7018403e81d50306179c00f802f01da0e34068817b0a4a13ac274833302fa0604046861f0c62095c31f805b0002022c04791510319023e2f385af01ad022e0e683c504fa021c06b80e31751000604580f7018a0004083405b8306179c06888f701da0e340bd852509da0ccc0be818100be056433483ab011e0d0c02d86610146035c036868d021a352a047c669068a01b46a58105021a065c1598204811b179c47b84e900be20741318651066e085404683ab0b5200cc30e867f016a048c081408d8bce19442fb8263066e207405188f70a4a13a402f80d31016199c05a86a30cca041432b808f020e0232069c263042a23dc00e802480fb060c052406d811e43ac0464063830603b41c680d1003e05ec274805f1efe018c7d08635066e083432885f709de02d408181050cae0592030c183071a034400f817b0b82190c31f806101c6055a030c203014900be00f80d1071a00bc2d08195066e1c047dc402f81a60e34068801f02f607740ef803900c201b437f8025005e01f42ca406d871a034400f81dd02f613a40be88ed00da048c3cd8025016b026c017802880db007c476838d01a2060c0ef81dd02f613b426f84e902fa060402f815900da0dac012809b005e00a413f91231fe6162400e406d903a18c431f83ab00da0ba438c847680db0c9c13f818f1e6d01862f18717066a00ca00fc0d100c2007c09f8139051e409403680ef016a0b8c891815b004902d609c813f0b8218fc2d8802480db007c0c183ff00bb0604026c05f0ecd007e0be81810306017c02e801f00720184068838d009a098c10a806d029a040407c832b016a0eac2ef88f7026502d68178024809b007c036814d01f200e403086310c6a079c1d585e70342042200fc32b071a060c06880ff003e01840be81810b8216843188635041a40940cd83ab009a3f5407580b50212178c24291230e06030a026c6350c620eac2f38193040601340d0c0e310f200920c9c63702520c340c9419f83860092030c183099206040c1805f00c20ffc3b3818300c2067606980a480c3060c094817d0302017c068838d0656) (ReplayFast.packedGroup 6 0x77c1c385f70002005c8ae872d2112141c33481150492070c00cc28100620cd200bc0011112457c096400980121c5c002400d8b0a067a004c00501c21c6400d80dd000a000c07080170ea2002400640158c7e00540028701003a09841c3825f066e001400a80e105de00b400c83870e22115c015402d84c2033c12f8337000a00041e38149020200b43888667005500b600280e100021c640798594803b098400a800501c2177c00cc7190059005600280150d7e18d41534015800a0e1c00e802b0032005436082a68057178c31e83a8802b00141c3801d0032005200ec6bb22ad006630f8017000a1d4407685f70006000411281c30146025c041846d00fd0056220838700060014070800104be098415380910dfe046c2ca4003800a179c00a8007060e006403081d3000611040ff80ef0b56017200cc015010a006400e4007803a0e4c0028051000d0076002876301ed000e36083070006074c11f827f080a024a00ac00501c21d8c2f386510c3e1d44007c0f7006e0314497800980120312002c00f018a00dc00e80ed000a005405f80df00a602ec84780c6802b00740c28012800b00740098067003a004c0768359002a04ac01a88990f7a00ac82b883512da182c1c2861f0d46001405b8263040e0cdc10a80390bee1f8444482cf018d00e6076850f06b20d6c070865100ea172c075839b011246b4208804f0f721f444498d44806b143c3d98f15073d00ae29c88990f7a25b40159033017500ae000804a803b0074007c757001d008e00b80f6803b003c0458001025a005c00e400f81ee017c05e8025072600ac06280a1006a003c07083930056031401180af0002017c05485eb007600e401f842702960c3c66d8e411f7604ac20b82231cee07140238878807f00ac062803501c2008c054851700d213ac20a403981c2008c2f580a90c6e00040948147084e044c20685990f52057201ac34d01c20e4c01580c5004602bc000814f072a200401281e3007202fa007c02b018a003c01a8025007303840398018806b14fc070803500d21b0c01280a907e5003e1c9800e80570e4c39c804c801300040968009003b049c0b38052801303b4007801300be00dc01c8767070e05bc1a683950ffe4534056834d00560c0414d81df21d6187c012870d042a0ca40548599003a03ac206803f024a03f4004403980260bc405780a5047e44cc1708dc2806f000409640278bc6177c11081f3041e0072009c0f7000f003c062802701c2014c000812d004a02a428f841907f201340b38127014a179c0038012804f0004013818a800f026c28f80a90a2a058c186811100f2001a013c08501c2009409582690c0e02a428f8127014a026c0098163019e009a009c0c701da00dc06f8013021e141c3df4013806e031c0628001025a037c2db80cd004a026c076834d053601340eb81d5002500b606e801a801f00040c540078406073402c4001814a01dc01680070002003c385848d00f5003e076800100ee001c186817d017e17dc04e807a800301dc2f3817d017e060404780e101da000432885f723fa0112000c0770bce001c1868181001e000401c80f1017100e60c0808f008a03b40be807d017d00b60c0808f0002010401c804501da05f405f802d05e20d64036404580020114035403981da00b40be80bf06b2023c000804105e222843c2839501ed00b604780e1001e03b40008181005a01c41e185951ee2194402685f702fa00e405f4071814a00b4003818103fe06ac04780c501da00040be80bf00f601ac05c807108b601f644a83a280f7000400c406d811e0004036402d805a029203bc181011e0132016c181011e179c026400782fa02fc016818101da00043a8804101ee049c00380df228e05a2016c18102ca003c000805f01ee04bc01640738c2e02cc20b405d833201f202cc1d50051012677e8ed507ca3be2017c02f016900f61f683d307be386a017c3ed07be389a010c5370041003e047800e805b02ec05e86c701bd003e02e800f10a602340ce80f7002a00660bb812a802b1424012400f801e05f405f802f012a043a007c02303020004020802f02fa02fc1ac800f05e201b407b400f80460604000803d04f200bc0be80bf0e560e240ac80770ece003c09f8019005a1afc35d80991aee005200cc64512b6212400c80e90ca217dc01cc7e111122254029805900e5006626481f6801f008c017872b030200f400080770ece09e40be838902b2407c7ff80db066a00e42ea8fa3001e006402487f900f61bec1db407b8dfe07da03bc38906d900f6017872b004600f43998766807b0e2403b82ff1ffe407c011802f0e561d9c2f386ff007200f407481f6807b008c1c4807705fe3ffc80f802f0e561d9c01c85e7010e1bfc0be80bf06b200cc2ca86f901ba07b4157817b013e137c2758525020a105406a807b0079021e07380e30dfe165203bc2ff04f23dd40be802f0e56008c1c48159028604e43b385e7039a03240ba84c905fe179c0e68121005201dc07380e3003501de6f4817f05fe179c13c909103ee03a403b8883082e0e9c12482331f0d01de291807707fa07bc30e871d1f0e03d43284077809211740da8086805f00bc05e406d872a1ffc44a80c500a6016622d81268047014402c802301190166076808f015e03dc08780bb063204b2028c73900e5)) (q (ReplayFast.packedGroup 4 0x7c00286431c72004e0078fdf00ae092c5498a8b152a28740098a3880370384071802b23e60002008c0e102aa0006070801d0036019406e80e3000e00240068025002e007c00084171fbe3a4c021902b1d16020427884eb07f617dc00284a900ae009c8bd801100463974014ca8d152619c454a4027802a1e1c23c80f90051004600d801d1d2645ec0118011098211a45178657160100465768aef145229140088adc803b009c00e402b818200f4060802b1c3e0f2c715402b83960302013c02b07d6009a015c02b07a60f7c763402b9d9e0f347714027803a0f641f28ec28047012403183eb07c23b72010c0b5005e38fc1f18edc803b00747668ec507aa3b5a00ec01d0ac23b8200ec3cb07c23ba2000cf550001006629d8000802f1d5400040158a260002009c4c100230dcc29b834b0a1e1b1c010805b2009003e2e48010801b0624000400983060002003c187000100163b0800080071574000c0050ea2001c001800100dd001e0028763000a03843a880070c3e003a003c0050ea2004c07080070ca2001437e8717054e077400483870002009400c80268013001407087090ca1001e003801503be001400680050ea203b401180c5001217dc00e802b002e4572015c0ed0a0e00cc11a80b0803b00143a880ed00460314004801503ba) (q (ReplayFast.packedGroup 2 0x30c01480208013001c07080010016036432180e300563f7c72e800f14a5001e00080e102aa001c1f683df0002038407180d90056382c32486431c4638947ef8054800f004400e83e701c2038c01580d90002001c004800d002e007c002864300263b4a00ec0e10022038c01580d90002001c004800d002e) (ReplayFast.packedGroup 1 0x18025000e000407080150016006c00280e301b2006400f802b0b92192432184e10aa6003c7ef90091cba12a400481190cba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32189 : (runProg 6 (evenMask 217) (s32189,get4 s32189 0) p32189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h12 h20 h24 h36 h64 h72 h76 h80 h88 h98 h103 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s32189 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1038 u88 88),Z4686,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1924,(R Z5485 u103 103),Z1924,Z1924⟩,⟨Z2754,Z6676,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z206 1),Z3860,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1293 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2188 u98 98),Z5746,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2978,Z7514,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4101 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1443,(R (R Z5054 u12 12) u76 76),Z1443,Z1443⟩,⟨(R u45 Z2331 45),Z6114,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3085 128),Z7819,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4360,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1569 29),Z5261,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),Z6500,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3697,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R (R Z4909 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1983,Z5529,Z1983,Z1983⟩,⟨Z2801,(R Z6842 u98 98),Z2801,Z2801⟩⟩,⟨⟨(R u72 Z284 72),Z3886,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1336,(R (R Z4984 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2231,Z5854,Z2231,Z2231⟩,⟨Z2998,(R Z7589 u98 98),Z2998,Z2998⟩⟩,⟨⟨(R Z507 u76 76),Z4124,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1477 29),Z5097,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2365 109),Z6164,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z900,Z4435,Z900,Z900⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5322 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6544 u98 98),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,(R (R Z4928 u12 12) u76 76),Z1148,Z1148⟩,⟨(R u120 (R u72 Z2076 72) 120),Z5596,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u120 Z2869 120),Z6921,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z320,(R (R Z4064 u12 12) u76 76),Z320,Z320⟩,⟨Z1359,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1359,Z1359⟩,⟨(R u36 Z2256 36),Z5988,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3035,Z7712,Z3035,Z3035⟩⟩,⟨⟨Z556,Z4206,Z556,Z556⟩,⟨(R u93 Z1498 93),Z5146,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2421 109),Z6272,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z932,(R Z4523 u103 103),Z932,Z932⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5351 u20 20),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2590 49),Z6580,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z4946 u12 12) u20 20) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2140,Z5720,Z2140,Z2140⟩,⟨(R u113 Z2928 113),(R Z7129 u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4080 u12 12) u76 76),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1402,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1402,Z1402⟩,⟨(R u109 Z2314 109),Z6022,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3055,Z7769,Z3055,Z3055⟩⟩,⟨⟨(R Z694 u16 16),(R Z4266 u20 20),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5207 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z6408,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z981,Z4620,Z981,Z981⟩,⟨(R u36 Z1830 36),(R Z5416 u20 20),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u120 Z2661 120),Z6616,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u29 Z1044 29),Z4702,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z5491,Z1943,Z1943⟩,⟨(R u120 Z2764 120),Z6722,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z1310,(R (R Z4970 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2198,(R Z5817 u103 103),Z2198,Z2198⟩,⟨Z2985,(R Z7525 u98 98),Z2985,Z2985⟩⟩,⟨⟨Z466,(R (R Z4109 u12 12) u76 76),Z466,Z466⟩,⟨Z1450,Z5064,Z1450,Z1450⟩,⟨(R u45 Z2336 45),(R Z6130 u98 98),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4378,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1591 93),(R Z5286 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),Z6512,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R (R Z4914 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1993,(R Z5551 u103 103),Z1993,Z1993⟩,⟨Z2806,Z6848,Z2806,Z2806⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4051 u12 12) u76 76),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1346,(R (R Z4989 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2238,Z5867,Z2238,Z2238⟩,⟨Z3005,Z7599,Z3005,Z3005⟩⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,⟨(R u93 Z1486 93),(R Z5107 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2384 45),(R Z6194 u98 98),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z907 u20 20),Z4472,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5331 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6552 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3424⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R u24 Z1154 24),(R (R Z4932 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z2090 45),Z5620,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u128 (R u120 Z2877 120) 128),(R Z6994 u98 98),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4068 u12 12) u76 76),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1368,(R (R Z5009 u12 12) u76 76),Z1368,Z1368⟩,⟨(R (R Z2290 u76 76) u100 100),Z5996,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3042,(R Z7736 u98 98),Z3042,Z3042⟩⟩,⟨⟨(R Z560 u76 76),Z4220,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1502 29),(R Z5166 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2456 u64 64),Z6360,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3263⟩,⟨⟨(R Z957 u20 20),Z4548,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1817 u103 103),(R Z5371 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z6588,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1203 24),(R (R (R Z4951 u12 12) u20 20) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2152,(R Z5729 u103 103),Z2152,Z2152⟩,⟨Z2946,Z7139,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4088 u12 12) u76 76),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1409,(R (R Z5036 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u109 Z2318 109),Z6048,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3062,Z7776,Z3062,Z3062⟩⟩,⟨⟨Z722,(R Z4310 u20 20),Z722,Z722⟩,⟨(R u93 Z1536 93),Z5221,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2500 49),Z6416,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3317⟩,⟨⟨Z988,(R Z4628 u103 103),Z988,Z988⟩,⟨(R u36 Z1834 36),Z5430,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2678 u100 100),Z6630,(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),Z4728,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1966,Z5502,Z1966,Z1966⟩,⟨(R u120 Z2773 120),Z6797,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z267,Z3878,Z267,Z267⟩,⟨Z1322,(R (R Z4974 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2209,(R Z5826 u103 103),Z2209,Z2209⟩,⟨Z2989,Z7539,Z2989,Z2989⟩⟩,⟨⟨Z491,(R (R Z4113 u12 12) u76 76),Z491,Z491⟩,⟨(R Z1464 u76 76),(R Z5074 u20 20),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2356 109),Z6136,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3093⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4390 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),Z5304,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),Z6528,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1139,(R (R Z4919 u12 12) u76 76),Z1139,Z1139⟩,⟨Z2001,(R Z5565 u103 103),Z2001,Z2001⟩,⟨(R u120 Z2817 120),Z6852,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z292,(R (R Z4055 u12 12) u76 76),Z292,Z292⟩,⟨Z1350,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1350,Z1350⟩,⟨Z2242,Z5960,Z2242,Z2242⟩,⟨Z3017,(R Z7688 u98 98),Z3017,Z3017⟩⟩,⟨⟨Z531,Z4148,Z531,Z531⟩,⟨(R u93 Z1490 93),(R Z5119 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z6212,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z923,Z4502,Z923,Z923⟩,⟨Z1730,(R Z5337 u20 20),Z1730,Z1730⟩,⟨Z2575,(R Z6564 u98 98),Z2575,Z2575⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1164,(R (R (R Z4937 u12 12) u20 20) u76 76),Z1164,Z1164⟩,⟨(R u109 Z2110 109),Z5650,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7011,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4072 u12 12) u76 76),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1380,(R (R Z5022 u12 12) u76 76),Z1380,Z1380⟩,⟨(R (R Z2294 u76 76) u100 100),Z6004,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3046,(R Z7743 u98 98),Z3046,Z3046⟩⟩,⟨⟨Z618,Z4234,Z618,Z618⟩,⟨(R u29 Z1506 29),Z5176,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6368,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z962,Z4595,Z962,Z962⟩,⟨(R u36 Z1822 36),(R (R Z5392 u20 20) u103 103),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2614 113),Z6602,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,(R (R Z4955 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2159,Z5735,Z2159,Z2159⟩,⟨Z2958,Z7207,Z2958,Z2958⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,(R (R Z5041 u12 12) u76 76),Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z6066,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3072,Z7785,Z3072,Z3072⟩⟩,⟨⟨Z750,Z4328,Z750,Z750⟩,⟨(R u29 Z1555 29),Z5230,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6426,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3321⟩,⟨⟨Z1023,(R Z4644 u103 103),Z1023,Z1023⟩,⟨(R u36 Z1838 36),(R Z5456 u103 103),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2708 113),Z6648,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R (R (R Z4905 u12 12) u20 20) u76 76),Z1095,Z1095⟩,⟨Z1974,Z5520,Z1974,Z1974⟩,⟨Z2778,Z6830,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z276 72),Z3882,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1329,(R (R Z4979 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2214,(R Z5837 u103 103),Z2214,Z2214⟩,⟨Z2993,Z7543,Z2993,Z2993⟩⟩,⟨⟨Z503,(R (R Z4117 u12 12) u76 76),Z503,Z503⟩,⟨(R u29 Z1472 29),(R Z5083 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2361 109),Z6148,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 Z3097 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4410,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5314 u20 20),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2528 49),(R Z6540 u98 98),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1144 u88 88),(R (R Z4923 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u36 Z2035 36),Z5585,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2831,Z6859,Z2831,Z2831⟩⟩,⟨⟨Z314,(R (R (R Z4060 u12 12) u20 20) u76 76),Z314,Z314⟩,⟨Z1355,(R (R Z4999 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2248,Z5974,Z2248,Z2248⟩,⟨Z3028,Z7697,Z3028,Z3028⟩⟩,⟨⟨Z550,Z4188,Z550,Z550⟩,⟨(R u93 Z1494 93),Z5136,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),(R Z6256 u98 98),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3211⟩,⟨⟨Z927,Z4510,Z927,Z927⟩,⟨Z1782,(R Z5341 u20 20),Z1782,Z1782⟩,⟨(R u49 Z2579 49),Z6572,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1191,(R (R (R Z4941 u12 12) u20 20) u76 76),Z1191,Z1191⟩,⟨(R u109 Z2122 109),(R Z5682 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2902 49),Z7087,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4076 u12 12) u76 76),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1394,(R (R Z5027 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u45 Z2302 45),Z6012,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3050,(R Z7749 u98 98),Z3050,Z3050⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4250,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1510 29),Z5186,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u128 Z2478 128),Z6384,(R u128 Z2478 128),(R u128 Z2478 128)⟩,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z970,Z4611,Z970,Z970⟩,⟨(R u36 Z1826 36),(R Z5409 u20 20),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2626,Z6608,Z2626,Z2626⟩,Z3519⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3854,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u93 Z1281 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2184 u98 98),Z5741,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2965,Z7312,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4097 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1426,(R (R Z5046 u12 12) u76 76),Z1426,Z1426⟩,⟨(R u109 Z2326 109),Z6080,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3079 128),Z7800,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4338 u103 103),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1565 29),Z5246,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),Z6436,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3327⟩,⟨⟨Z1031,Z4668,Z1031,Z1031⟩,⟨(R u109 Z1905 109),Z5476,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2742,Z6660,Z2742,Z2742⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1040 u88 88),Z4688,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1936,(R Z5486 u103 103),Z1936,Z1936⟩,⟨(R Z2757 u56 56),Z6696,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z207 1),Z3861,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1299 93),(R (R Z4966 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,Z5751,Z2189,Z2189⟩,⟨Z2979,(R Z7522 u98 98),Z2979,Z2979⟩⟩,⟨⟨Z455,(R (R Z4102 u12 12) u76 76),Z455,Z455⟩,⟨Z1444,(R (R Z5055 u12 12) u76 76),Z1444,Z1444⟩,⟨(R u45 Z2332 45),Z6118,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3086,Z7820,Z3086,Z3086⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4362,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1580 93),Z5278,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),Z6502,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3704,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1107 24),(R (R Z4910 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1984,Z5531,Z1984,Z1984⟩,⟨Z2802,(R Z6843 u98 98),Z2802,Z2802⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z3898 u12 12) u76 76),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1341,(R (R Z4985 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2235,Z5856,Z2235,Z2235⟩,⟨Z2999,(R Z7590 u98 98),Z2999,Z2999⟩⟩,⟨⟨(R Z508 u76 76),(R Z4126 u20 20),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1483 29),Z5099,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2381,Z6180,Z2381,Z2381⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z901,Z4442,Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5327 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6546 u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1149 24),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2083,Z5597,Z2083,Z2083⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6951,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4065 u12 12) u76 76),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1360,(R (R Z5005 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u36 Z2259 36),(R Z5990 u98 98),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3037,(R Z7733 u98 98),Z3037,Z3037⟩⟩,⟨⟨Z557,Z4210,Z557,Z557⟩,⟨(R u93 Z1499 93),Z5158,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2424 109),Z6274,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3237⟩,⟨⟨Z933,(R Z4524 u103 103),Z933,Z933⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5357 u20 20),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2591 49),Z6582,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z4947 u12 12) u20 20) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2145,(R Z5725 u103 103),Z2145,Z2145⟩,⟨(R u113 Z2933 113),(R Z7130 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4085 u12 12) u76 76),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1406,(R (R (R Z5033 u12 12) u76 76) u103 103),Z1406,Z1406⟩,⟨(R u109 Z2315 109),Z6024,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3056,Z7770,Z3056,Z3056⟩⟩,⟨⟨(R Z695 u16 16),(R Z4302 u20 20),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1533 93),Z5211,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2492 49),(R Z6410 u98 98),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨Z983,(R Z4623 u103 103),Z983,Z983⟩,⟨(R u36 Z1831 36),(R Z5417 u20 20),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u120 Z2665 120),Z6620,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1065,Z4723,Z1065,Z1065⟩,⟨Z1945,Z5492,Z1945,Z1945⟩,⟨Z2768,(R Z6738 u98 98),Z2768,Z2768⟩⟩,⟨⟨Z255,Z3874,Z255,Z255⟩,⟨Z1311,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1311,Z1311⟩,⟨Z2199,(R Z5818 u103 103),Z2199,Z2199⟩,⟨Z2986,Z7531,Z2986,Z2986⟩⟩,⟨⟨Z476,(R (R Z4110 u12 12) u76 76),Z476,Z476⟩,⟨Z1452,(R Z5065 u103 103),Z1452,Z1452⟩,⟨(R u45 Z2337 45),(R Z6132 u98 98),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4380,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1592 93),(R Z5289 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z6514,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3352⟩⟩,⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨Z1127,(R (R Z4915 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1996,Z5557,Z1996,Z1996⟩,⟨Z2807,Z6849,Z2807,Z2807⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4052 u12 12) u76 76),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1347,(R (R Z4990 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2239,Z5875,Z2239,Z2239⟩,⟨Z3006,Z7605,Z3006,Z3006⟩⟩,⟨⟨Z524,Z4134,Z524,Z524⟩,⟨(R u93 Z1487 93),Z5112,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),(R Z6196 u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3158⟩,⟨⟨Z920,(R Z4483 u103 103),Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5332 u20 20) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6554 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1155 24),(R (R Z4934 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z2095 45),Z5642,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2878 120),Z7002,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4069 u12 12) u76 76),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1369,(R (R Z5010 u12 12) u76 76),Z1369,Z1369⟩,⟨(R Z2291 u76 76),Z5998,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3043,(R Z7737 u98 98),Z3043,Z3043⟩⟩,⟨⟨(R Z561 u76 76),(R Z4224 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1503 29),(R Z5169 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2457 u16 16),(R Z6362 u98 98),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u128 Z3291 128)⟩,⟨⟨(R Z958 u20 20),Z4550,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u36 Z1819 36),(R Z5385 u20 20),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2605 113),Z6592,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3821,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R Z4952 u12 12) u76 76),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨Z2156,(R Z5730 u103 103),Z2156,Z2156⟩,⟨Z2947,Z7145,Z2947,Z2947⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R (R Z4089 u12 12) u76 76) u103 103),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1410,(R (R Z5037 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z6050,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3066,Z7778,Z3066,Z3066⟩⟩,⟨⟨Z724,Z4314,Z724,Z724⟩,⟨Z1552,Z5222,Z1552,Z1552⟩,⟨(R u49 Z2502 49),Z6418,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3318⟩,⟨⟨Z1017,(R Z4632 u103 103),Z1017,Z1017⟩,⟨(R u36 Z1835 36),Z5434,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2681,Z6632,Z2681,Z2681⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),Z4731,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1971 u98 98),Z5506,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u120 Z2774 120),Z6798,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z268 u8 8),Z3879,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1323,(R (R Z4976 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2210,(R Z5827 u103 103),Z2210,Z2210⟩,⟨Z2990,Z7540,Z2990,Z2990⟩⟩,⟨⟨Z492,(R (R Z4114 u12 12) u76 76),Z492,Z492⟩,⟨(R Z1465 u76 76),(R Z5075 u20 20),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2357 109),Z6138,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3094⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4392 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z5311,Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R Z6534 u98 98),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,(R (R Z4920 u12 12) u76 76),Z1140,Z1140⟩,⟨Z2030,Z5567,Z2030,Z2030⟩,⟨(R u120 Z2818 120),Z6854,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z293,(R (R Z4056 u12 12) u76 76),Z293,Z293⟩,⟨Z1351,(R (R Z4995 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2243,Z5962,Z2243,Z2243⟩,⟨Z3018,(R Z7689 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R Z533 u12 12),Z4156,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1491 93),Z5122,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z6224,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3183⟩,⟨⟨Z924,Z4504,Z924,Z924⟩,⟨Z1737,(R Z5338 u20 20),Z1737,Z1737⟩,⟨(R u49 Z2576 49),Z6569,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3771,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,(R (R (R Z4938 u12 12) u20 20) u76 76),Z1167,Z1167⟩,⟨(R u109 Z2115 109),Z5652,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2893,Z7017,Z2893,Z2893⟩⟩,⟨⟨Z340,(R (R Z4073 u12 12) u76 76),Z340,Z340⟩,⟨Z1381,(R (R Z5023 u12 12) u76 76),Z1381,Z1381⟩,⟨(R u45 Z2297 45),Z6006,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3047,(R Z7744 u98 98),Z3047,Z3047⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4244,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),Z5177,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6378,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R u128 Z3297 128)⟩,⟨⟨Z967,Z4596,Z967,Z967⟩,⟨(R u36 Z1823 36),(R (R Z5395 u20 20) u103 103),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2615 113),Z6603,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3503⟩⟩,⟨⟨⟨Z139,Z3845,Z139,Z139⟩,⟨(R u29 Z1255 29),(R (R Z4957 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2162,Z5736,Z2162,Z2162⟩,⟨Z2959,Z7257,Z2959,Z2959⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4094 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1414,(R (R Z5042 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z6070,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3074 u64 64),Z7797,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4333,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1556 29),Z5232,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z6428,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3323⟩,⟨⟨Z1025,(R Z4648 u103 103),Z1025,Z1025⟩,⟨Z1871,Z5459,Z1871,Z1871⟩,⟨(R u113 Z2713 113),Z6654,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1096 24),(R (R Z4906 u12 12) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1975 u98 98),(R Z5524 u103 103),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2780,(R Z6839 u98 98),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z277 72),Z3883,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1330,(R (R Z4980 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2223,Z5841,Z2223,Z2223⟩,⟨Z2994,Z7544,Z2994,Z2994⟩⟩,⟨⟨Z504,(R (R Z4118 u12 12) u76 76),Z504,Z504⟩,⟨(R u29 Z1473 29),(R Z5086 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2362 109),Z6150,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3098⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4412,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5318 u20 20),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2529 49),(R Z6541 u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1145 u88 88),(R (R Z4924 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u36 Z2041 36),Z5586,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2839 u103 103),Z6860,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z315,(R (R Z4061 u12 12) u76 76),Z315,Z315⟩,⟨Z1356,(R (R Z5000 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u36 Z2250 36),Z5976,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3029,Z7699,Z3029,Z3029⟩⟩,⟨⟨Z551,Z4194,Z551,Z551⟩,⟨(R u93 Z1495 93),Z5137,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z6260,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z929,Z4512,Z929,Z929⟩,⟨Z1783,(R Z5345 u20 20),Z1783,Z1783⟩,⟨(R u49 Z2586 49),Z6574,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1193,(R (R (R Z4943 u12 12) u20 20) u76 76),Z1193,Z1193⟩,⟨(R u109 Z2128 109),Z5693,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2907 49),Z7099,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4077 u12 12) u76 76),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1395,(R (R Z5028 u12 12) u76 76),Z1395,Z1395⟩,⟨(R u45 Z2305 45),Z6014,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3051,(R Z7750 u98 98),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4256 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5197 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2479 80),Z6388,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R u128 Z3303 128)⟩,⟨⟨Z971,Z4616,Z971,Z971⟩,⟨(R u36 Z1827 36),(R Z5410 u20 20),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2628,Z6610,Z2628,Z2628⟩,Z3525⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3855,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u93 Z1286 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2185,Z5742,Z2185,Z2185⟩,⟨Z2970,Z7370,Z2970,Z2970⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4098 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5048 u12 12) u76 76),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2328 109),Z6082,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3080,Z7801,Z3080,Z3080⟩⟩,⟨⟨Z776,(R Z4340 u103 103),Z776,Z776⟩,⟨(R u29 Z1566 29),Z5249,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),Z6440,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3328⟩,⟨⟨Z1035,Z4671,Z1035,Z1035⟩,⟨(R u109 Z1906 109),Z5480,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2743,Z6664,Z2743,Z2743⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3618,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1041 u88 88),Z4690,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1937,(R Z5487 u103 103),Z1937,Z1937⟩,⟨(R u120 Z2762 120),Z6704,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,(R (R Z4967 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2191,Z5797,Z2191,Z2191⟩,⟨Z2982,(R Z7523 u98 98),Z2982,Z2982⟩⟩,⟨⟨Z459,(R (R Z4103 u12 12) u76 76),Z459,Z459⟩,⟨Z1446,(R (R Z5056 u12 12) u76 76),Z1446,Z1446⟩,⟨(R u45 Z2333 45),Z6120,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3087⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4368,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1581 93),Z5283,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),Z6504,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3706,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1108 24),(R (R Z4912 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1987,Z5537,Z1987,Z1987⟩,⟨Z2804,(R Z6844 u98 98),Z2804,Z2804⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z3899 u12 12) u76 76),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1342,(R (R Z4986 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2236,Z5860,Z2236,Z2236⟩,⟨Z3000,Z7597,Z3000,Z3000⟩⟩,⟨⟨(R Z509 u76 76),(R Z4128 u20 20),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1484 93),Z5100,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,Z6182,Z2382,Z2382⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z904 u20 20),Z4446,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5328 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6548 u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1151 24),(R (R Z4930 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u45 Z2084 45),Z5603,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2872 120),(R Z6992 u98 98),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4066 u12 12) u76 76),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1363,(R (R Z5006 u12 12) u76 76),Z1363,Z1363⟩,⟨Z2269,(R Z5992 u98 98),Z2269,Z2269⟩,⟨Z3038,(R Z7734 u98 98),Z3038,Z3038⟩⟩,⟨⟨Z558,Z4212,Z558,Z558⟩,⟨Z1500,Z5163,Z1500,Z1500⟩,⟨(R Z2433 u103 103),Z6350,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u128 Z3242 128)⟩,⟨⟨Z934,Z4527,Z934,Z934⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5360 u20 20),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2602 113),Z6584,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z4949 u12 12) u20 20) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2146,(R Z5726 u103 103),Z2146,Z2146⟩,⟨(R u113 Z2934 113),(R Z7131 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4086 u12 12) u76 76),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1407,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2316 109),Z6030,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3060,Z7771,Z3060,Z3060⟩⟩,⟨⟨(R u80 Z708 80),(R Z4306 u20 20),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1534 93),Z5213,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2493 49),(R Z6412 u98 98),(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z985,(R Z4626 u103 103),Z985,Z985⟩,⟨(R u36 Z1832 36),Z5422,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u120 Z2667 120),Z6622,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),Z4724,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,Z5493,Z1946,Z1946⟩,⟨(R u120 Z2771 120),Z6739,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z256,Z3875,Z256,Z256⟩,⟨Z1317,(R (R Z4972 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2203,(R Z5823 u103 103),Z2203,Z2203⟩,⟨Z2987,Z7532,Z2987,Z2987⟩⟩,⟨⟨Z478,(R (R Z4111 u12 12) u76 76),Z478,Z478⟩,⟨Z1454,Z5071,Z1454,Z1454⟩,⟨(R u45 Z2338 45),Z6133,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 Z3091 128)⟩,⟨⟨Z830,Z4386,Z830,Z830⟩,⟨(R u93 Z1593 93),(R Z5290 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z6520,Z2522,Z2522⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,(R (R Z4916 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1998,Z5558,Z1998,Z1998⟩,⟨(R Z2810 u56 56),Z6850,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z290,(R (R Z4053 u12 12) u76 76),Z290,Z290⟩,⟨Z1348,(R (R Z4991 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2240,Z5954,Z2240,Z2240⟩,⟨Z3009,Z7612,Z3009,Z3009⟩⟩,⟨⟨Z525,Z4136,Z525,Z525⟩,⟨(R u93 Z1488 93),Z5113,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z6200,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z921,Z4490,Z921,Z921⟩,⟨(R u36 Z1725 36),(R Z5334 u20 20),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u113 Z2557 113),(R Z6556 u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1158 24),(R (R Z4935 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z2096 45),Z5644,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7003,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4070 u12 12) u76 76),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1370,(R (R Z5011 u12 12) u76 76),Z1370,Z1370⟩,⟨(R (R Z2292 u76 76) u100 100),Z6000,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3044,(R Z7741 u98 98),Z3044,Z3044⟩⟩,⟨⟨(R Z562 u76 76),Z4228,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1504 29),(R Z5171 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6364 u98 98),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R Z959 u20 20),(R Z4591 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u36 Z1820 36),(R Z5388 u20 20),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2612 113),Z6596,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R Z4953 u12 12) u76 76),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨Z2157,(R Z5731 u103 103),Z2157,Z2157⟩,⟨Z2952,Z7152,Z2952,Z2952⟩⟩,⟨⟨Z406,(R (R (R Z4090 u12 12) u76 76) u103 103),Z406,Z406⟩,⟨Z1411,(R (R Z5039 u12 12) u76 76),Z1411,Z1411⟩,⟨(R u109 Z2320 109),(R Z6062 u98 98),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3067,Z7782,Z3067,Z3067⟩⟩,⟨⟨(R Z747 u16 16),Z4316,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1553,Z5223,Z1553,Z1553⟩,⟨(R u49 Z2504 49),Z6420,(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3319⟩,⟨⟨Z1018,(R Z4639 u103 103),Z1018,Z1018⟩,⟨(R u36 Z1836 36),Z5441,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2682 49),Z6634,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),Z4732,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1972 u98 98),Z5507,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u120 Z2775 120),(R Z6808 u98 98),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z270 u8 8),Z3880,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1327,(R (R Z4977 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2211,(R Z5829 u103 103),Z2211,Z2211⟩,⟨Z2991,Z7541,Z2991,Z2991⟩⟩,⟨⟨Z495,(R (R Z4115 u12 12) u76 76),Z495,Z495⟩,⟨(R u29 Z1468 29),(R (R Z5080 u20 20) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),Z6140,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4400,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5312,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6536 u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z4921 u12 12) u20 20) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u36 Z2031 36),Z5578,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u120 Z2820 120),Z6856,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z298,(R (R (R Z4058 u12 12) u20 20) u76 76),Z298,Z298⟩,⟨Z1353,(R (R Z4996 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2245,Z5966,Z2245,Z2245⟩,⟨Z3021,(R Z7690 u98 98),Z3021,Z3021⟩⟩,⟨⟨(R Z536 u12 12),(R Z4160 u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),Z5125,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2396 45),Z6238,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R u128 Z3195 128)⟩,⟨⟨Z925,Z4506,Z925,Z925⟩,⟨Z1765,(R Z5339 u20 20),Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6570,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1186,(R (R (R Z4939 u12 12) u20 20) u76 76),Z1186,Z1186⟩,⟨(R u109 Z2116 109),Z5658,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),Z7045,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z343,(R (R Z4074 u12 12) u76 76),Z343,Z343⟩,⟨Z1382,(R (R Z5024 u12 12) u76 76),Z1382,Z1382⟩,⟨(R u45 Z2298 45),Z6008,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3048,(R Z7745 u98 98),Z3048,Z3048⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4246,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),Z5181,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6380,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z968,Z4602,Z968,Z968⟩,⟨(R u36 Z1824 36),(R (R Z5396 u20 20) u103 103),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2616 113),Z6604,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3505⟩⟩,⟨⟨⟨Z141,Z3852,Z141,Z141⟩,⟨(R u29 Z1260 29),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2178,Z5737,Z2178,Z2178⟩,⟨Z2962,Z7268,Z2962,Z2962⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4095 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1417,(R (R Z5044 u12 12) u76 76),Z1417,Z1417⟩,⟨(R u109 Z2324 109),Z6072,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3075 u64 64),Z7798,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u80 Z757 80),Z4334,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1557 29),Z5233,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),Z6430,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3325⟩,⟨⟨Z1029,Z4662,Z1029,Z1029⟩,⟨(R u45 Z1873 45),Z5462,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2731,Z6656,Z2731,Z2731⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1098 24),(R (R Z4907 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1976 u98 98),Z5526,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2785,(R Z6840 u98 98),Z2785,Z2785⟩⟩,⟨⟨Z281,Z3884,Z281,Z281⟩,⟨Z1333,(R (R Z4982 u12 12) u76 76),Z1333,Z1333⟩,⟨Z2224,Z5842,Z2224,Z2224⟩,⟨Z2995,Z7546,Z2995,Z2995⟩⟩,⟨⟨Z505,(R (R Z4119 u12 12) u76 76),Z505,Z505⟩,⟨(R u29 Z1475 29),(R Z5087 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2363 109),Z6154,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3102⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4414,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1659,(R (R Z5319 u20 20) u103 103),Z1659,Z1659⟩,⟨(R u49 Z2530 49),(R Z6542 u98 98),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1146,(R (R Z4925 u12 12) u76 76),Z1146,Z1146⟩,⟨(R u120 Z2070 120),Z5591,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2867 120),Z6863,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z317,(R (R Z4062 u12 12) u76 76),Z317,Z317⟩,⟨Z1357,(R (R Z5001 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u36 Z2253 36),Z5978,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3031,Z7705,Z3031,Z3031⟩⟩,⟨⟨Z554,Z4196,Z554,Z554⟩,⟨(R u93 Z1496 93),Z5142,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2411 109),Z6264,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3233 u64 64)⟩,⟨⟨Z930,Z4520,Z930,Z930⟩,⟨Z1791,(R Z5347 u20 20),Z1791,Z1791⟩,⟨(R u49 Z2587 49),Z6576,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1195 u88 88),(R (R (R (R Z4944 u12 12) u20 20) u76 76) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2133,Z5699,Z2133,Z2133⟩,⟨(R u113 Z2921 113),Z7100,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4078 u12 12) u76 76),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1396,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1396,Z1396⟩,⟨(R u45 Z2312 45),Z6016,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3052,(R Z7751 u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4261 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5200 u20 20) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6392,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z979,Z4618,Z979,Z979⟩,⟨(R u36 Z1828 36),(R Z5411 u20 20),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2650 u20 20) u56 56),Z6612,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3856,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u93 Z1287 93),(R (R Z4963 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2186 u98 98),Z5744,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2975,Z7493,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4099 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1440,(R (R Z5049 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2329,Z6084,Z2329,Z2329⟩,⟨(R u128 Z3083 128),Z7805,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4350,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1567 29),(R Z5250 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),Z6444,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3331⟩,⟨⟨(R Z1036 u88 88),Z4682,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5481 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2751,Z6668,Z2751,Z2751⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3619,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1042,Z4692,Z1042,Z1042⟩,⟨Z1940,Z5489,Z1940,Z1940⟩,⟨(R u120 Z2763 120),(R Z6721 u98 98),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨Z1307,(R (R Z4968 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2192,Z5810,Z2192,Z2192⟩,⟨Z2984,(R Z7524 u98 98),Z2984,Z2984⟩⟩,⟨⟨Z465,(R (R Z4104 u12 12) u76 76),Z465,Z465⟩,⟨Z1448,Z5059,Z1448,Z1448⟩,⟨(R u45 Z2335 45),Z6128,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3088⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4374,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1590 93),Z5284,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),Z6508,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1111 24),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1990,Z5541,Z1990,Z1990⟩,⟨Z2805,(R Z6845 u98 98),Z2805,Z2805⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4050 u12 12) u76 76),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1345,(R (R Z4988 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2237,Z5862,Z2237,Z2237⟩,⟨Z3004,Z7598,Z3004,Z3004⟩⟩,⟨⟨(R Z511 u76 76),Z4130,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1485 93),Z5102,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),Z6192,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z906 u20 20),Z4458,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5329 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6550 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1152 24),(R (R Z4931 u12 12) u76 76),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u45 Z2089 45),Z5607,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u128 (R u120 Z2874 120) 128),(R Z6993 u98 98),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4067 u12 12) u76 76),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1364,(R (R Z5007 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2271,Z5994,Z2271,Z2271⟩,⟨Z3041,(R Z7735 u98 98),Z3041,Z3041⟩⟩,⟨⟨(R Z559 u76 76),Z4218,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1501 29),(R Z5165 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,Z6352,Z2435,Z2435⟩,(R u128 Z3245 128)⟩,⟨⟨Z936,Z4532,Z936,Z936⟩,⟨(R Z1815 u100 100),(R Z5368 u20 20),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2603 113),Z6586,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1200,(R (R (R Z4950 u12 12) u20 20) u76 76),Z1200,Z1200⟩,⟨Z2150,(R Z5727 u103 103),Z2150,Z2150⟩,⟨Z2942,Z7138,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4087 u12 12) u76 76),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1408,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1408,Z1408⟩,⟨(R u109 Z2317 109),Z6046,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3061,Z7772,Z3061,Z3061⟩⟩,⟨⟨(R u80 Z710 80),(R Z4308 u20 20),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1535 93),(R Z5214 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2497 49),Z6414,(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R u128 Z3313 128)⟩,⟨⟨Z986,(R Z4627 u103 103),Z986,Z986⟩,⟨(R u36 Z1833 36),(R Z5423 u103 103),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u120 Z2672 120),Z6624,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),Z4726,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,Z5497,Z1948,Z1948⟩,⟨(R u120 Z2772 120),Z6770,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z265,Z3876,Z265,Z265⟩,⟨Z1321,(R (R Z4973 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2205,(R Z5825 u103 103),Z2205,Z2205⟩,⟨Z2988,Z7533,Z2988,Z2988⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4112 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1462 u76 76),Z5072,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2339 45),Z6134,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3092⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4388,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),Z5302,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6524,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1138,(R (R Z4918 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1999,(R Z5560 u103 103),Z1999,Z1999⟩,⟨(R u120 Z2815 120),Z6851,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z291,(R (R Z4054 u12 12) u76 76),Z291,Z291⟩,⟨Z1349,(R (R Z4993 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2241,Z5958,Z2241,Z2241⟩,⟨Z3011,Z7614,Z3011,Z3011⟩⟩,⟨⟨Z530,Z4144,Z530,Z530⟩,⟨(R u93 Z1489 93),Z5114,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2393 45),Z6210,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z922,Z4492,Z922,Z922⟩,⟨Z1729,(R Z5335 u20 20),Z1729,Z1729⟩,⟨(R Z2574 u98 98),(R Z6560 u98 98),(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1161,(R (R Z4936 u12 12) u76 76),Z1161,Z1161⟩,⟨Z2107,Z5646,Z2107,Z2107⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7009,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4071 u12 12) u76 76),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1376,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1376,Z1376⟩,⟨(R (R Z2293 u76 76) u100 100),Z6002,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3045,(R Z7742 u98 98),Z3045,Z3045⟩⟩,⟨⟨(R Z563 u76 76),Z4231,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1505 29),Z5173,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6366,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u128 Z3294 128)⟩,⟨⟨(R Z960 u20 20),(R Z4592 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u36 Z1821 36),(R (R Z5391 u20 20) u103 103),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2613 113),Z6601,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3825,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R Z4954 u12 12) u76 76),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨Z2158,Z5732,Z2158,Z2158⟩,⟨Z2953,Z7154,Z2953,Z2953⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,(R (R Z5040 u12 12) u76 76),Z1412,Z1412⟩,⟨(R u109 Z2321 109),(R Z6064 u98 98),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3068,Z7783,Z3068,Z3068⟩⟩,⟨⟨(R Z748 u16 16),Z4318,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5227 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z6424,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3320⟩,⟨⟨Z1019,(R Z4643 u103 103),Z1019,Z1019⟩,⟨(R u36 Z1837 36),Z5453,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2687 49),Z6640,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1091,(R (R Z4904 u12 12) u76 76),Z1091,Z1091⟩,⟨(R Z1973 u98 98),Z5508,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u120 Z2776 120),Z6809,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u72 Z275 72),Z3881,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1328,(R (R Z4978 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2212,(R Z5831 u103 103),Z2212,Z2212⟩,⟨Z2992,Z7542,Z2992,Z2992⟩⟩,⟨⟨Z502,(R (R Z4116 u12 12) u76 76),Z502,Z502⟩,⟨(R u29 Z1471 29),(R Z5082 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2360 109),Z6146,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4402,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5313 u20 20),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2527 49),(R Z6538 u98 98),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1143 u88 88),(R (R Z4922 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2032,Z5580,Z2032,Z2032⟩,⟨(R u120 Z2822 120),Z6857,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z300,(R (R (R Z4059 u12 12) u20 20) u76 76),Z300,Z300⟩,⟨Z1354,(R (R Z4997 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u36 Z2247 36),Z5968,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3023,(R Z7691 u98 98),Z3023,Z3023⟩⟩,⟨⟨Z538,Z4168,Z538,Z538⟩,⟨(R u93 Z1493 93),Z5127,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2397 45),(R Z6254 u98 98),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3209⟩,⟨⟨Z926,Z4508,Z926,Z926⟩,⟨(R u36 Z1770 36),(R Z5340 u20 20),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2578 49),Z6571,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1187,(R (R (R Z4940 u12 12) u20 20) u76 76),Z1187,Z1187⟩,⟨(R u109 Z2121 109),Z5675,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2901 49),Z7082,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4075 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1383,(R (R Z5026 u12 12) u76 76),Z1383,Z1383⟩,⟨(R u45 Z2300 45),Z6010,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3049,(R Z7748 u98 98),Z3049,Z3049⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4248,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),Z5182,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6382,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z969,Z4604,Z969,Z969⟩,⟨(R u36 Z1825 36),(R Z5405 u20 20),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2617 113),Z6606,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3506⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3853,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1278,(R (R Z4959 u12 12) u76 76),Z1278,Z1278⟩,⟨(R Z2183 u98 98),Z5740,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2964,Z7309,Z2964,Z2964⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4096 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1420,(R (R Z5045 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u109 Z2325 109),Z6078,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3078 u64 64),Z7799,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u80 Z759 80),Z4336,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1564 29),Z5234,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z6434,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3326⟩,⟨⟨Z1030,Z4667,Z1030,Z1030⟩,⟨Z1894,(R Z5473 u103 103),Z1894,Z1894⟩,⟨Z2734,Z6658,Z2734,Z2734⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1099 24),(R (R Z4908 u12 12) u76 76),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1980,Z5527,Z1980,Z1980⟩,⟨Z2787,(R Z6841 u98 98),Z2787,Z2787⟩⟩,⟨⟨Z282,Z3885,Z282,Z282⟩,⟨Z1335,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1335,Z1335⟩,⟨Z2225,Z5846,Z2225,Z2225⟩,⟨Z2997,(R Z7588 u98 98),Z2997,Z2997⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4120 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1476 29),Z5093,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2364 109),Z6156,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z883,Z4416,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5321 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6543 u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1147 u88 88),(R (R Z4926 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 (R u72 Z2072 72) 120),Z5593,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6866,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z318,(R (R Z4063 u12 12) u76 76),Z318,Z318⟩,⟨Z1358,(R (R Z5003 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2254,Z5980,Z2254,Z2254⟩,⟨Z3034,Z7706,Z3034,Z3034⟩⟩,⟨⟨Z555,Z4204,Z555,Z555⟩,⟨(R u93 Z1497 93),Z5143,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),Z6270,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z931,(R Z4522 u103 103),Z931,Z931⟩,⟨Z1811,(R Z5350 u20 20),Z1811,Z1811⟩,⟨(R u49 Z2588 49),Z6578,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z4945 u12 12) u20 20) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2136,Z5701,Z2136,Z2136⟩,⟨(R u113 Z2927 113),(R Z7128 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4079 u12 12) u76 76),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1400,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1400,Z1400⟩,⟨(R u109 Z2313 109),Z6020,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3054,(R Z7756 u98 98),Z3054,Z3054⟩⟩,⟨⟨Z671,(R Z4263 u20 20),Z671,Z671⟩,⟨(R u93 Z1531 93),(R Z5203 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6396,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z980,Z4619,Z980,Z980⟩,⟨(R u36 Z1829 36),(R Z5415 u20 20),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u120 Z2659 120),Z6614,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3857,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2187 u98 98),Z5745,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2976,Z7497,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4100 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1441,(R (R Z5050 u12 12) u76 76),Z1441,Z1441⟩,⟨(R u45 Z2330 45),Z6086,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3084 128),Z7818,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u80 Z806 80),Z4352,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1568 29),Z5253,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),(R Z6496 u98 98),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3333⟩,⟨⟨(R Z1037 u88 88),Z4684,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1920 u103 103),(R Z5482 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2752,Z6674,Z2752,Z2752⟩,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32189 ok32189)
