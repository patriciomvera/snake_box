import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s29810 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 57349) (lf 57349)) (node (lf 15772000427) (lf 954848888546983964) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485877828) (lf 138551351017536) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 1062968269717995608) (lf 7047274535) (lf 7047274535))) (node (node (lf 7305658333200028598407) (lf 3293529) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325255864357) (lf 12214255646) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448841) (lf 747682759421771784) (lf 5436448841) (lf 5436448841)) (node (lf 8855504637150434525356) (lf 8707836055084459556872) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182836931262867980292) (lf 3539327) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 963886874261880872) (lf 12953526455) (lf 12953526455)) (node (lf 1108004270019068054) (lf 1062934733740933134) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139104664461493) (lf 7969885233938512265236) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 990895282651873428) (lf 11678277678) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17248559295) (lf 9372080992216517935150) (lf 17248559295) (lf 17248559295)) (node (lf 1843297) (lf 137999850012710) (lf 1843297) (lf 1843297)) (node (lf 70927023841377) (lf 7305793459875714990136) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1335431) (lf 3178809) (lf 1335431) (lf 1335431)) (node (lf 11611185293) (lf 8264961085922410414108) (lf 11611185293) (lf 11611185293)) (node (lf 972888033719779464) (lf 139651399532616) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15503777959) (lf 1130537662727225452) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3342691) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025301) (lf 14227767326) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 1071941932593037320) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718439) (lf 738667310071709708) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136348821) (lf 1080949679992627228) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564827) (lf 7527082324569524437036) (lf 1564827) (lf 1564827)) (node (lf 15101272279) (lf 1044920335634071572) (lf 15101272279) (lf 15101272279)) (node (lf 140204310421719) (lf 6789149506826970382372) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 303139) (lf 12886237248) (lf 303139) (lf 303139)) (node (lf 97926681115943860034904130) (lf 8265096207105371308084) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 827427) (lf 138001057972280) (lf 827427) (lf 827427)) (node (lf 141304224686273) (lf 8560181070686570725444) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 11745452175) (lf 117658213859356) (lf 11745452175) (lf 11745452175)) (node (lf 51132727140421) (lf 123159530176596) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108541542600) (lf 9076437670186895654920) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918820095354028164) (lf 3375473) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424633159703) (lf 1008900880973791272) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771093) (lf 828747552983023628) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107241) (lf 9076473702282449567758) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782145159) (lf 112155286855710) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107741) (lf 116559775957036) (lf 8389107741) (lf 8389107741)) (node (lf 2056413) (lf 1130522263792844822) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 7969885242734605287460) (lf 2056435) (lf 2056435))) (node (node (lf 1026915284114751620) (lf 963886874261880867) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736542807803314182) (lf 7822338321638029361206) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892515) (lf 1044942876092203076) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 1062958370958999622) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543626759) (lf 3440973) (lf 1543626759) (lf 1543626759)) (node (lf 16107700398) (lf 1008900880973791262) (lf 16107700398) (lf 16107700398)) (node (lf 130305886822541) (lf 9372081019704308629600) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 7305793433487435923464) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 663567) (lf 3449251) (lf 663567) (lf 663567)) (node (lf 135801968320663) (lf 12885426216) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003799) (lf 1107970729880502284) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880275) (lf 8560172033800502018062) (lf 16577880275) (lf 16577880275))) (node (node (lf 118759605043336) (lf 112155286634531) (lf 118759605043336) (lf 118759605043336)) (node (lf 4228309039) (lf 105564793733166) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 137999715794980) (lf 8389369885) (lf 8389369885)) (node (lf 2089087) (lf 9076897052742051069988) (lf 2089087) (lf 2089087))) (node (node (lf 31338833174565) (lf 16912449603) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852103) (lf 8265060184905422045248) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564517) (lf 1130533262130511942) (lf 7852564517) (lf 7852564517)) (node (lf 3211543) (lf 9076843038133824847960) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155655) (lf 3506473) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 7527046286976412385308) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 8855355999663247949896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7986798663) (lf 1130538760896692312) (lf 7986798663) (lf 7986798663))) (node (node (lf 4899020805) (lf 3440987) (lf 4899020805) (lf 4899020805)) (node (lf 93091568025198314593337380) (lf 12885426206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192777) (lf 882790748243132424) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 8781713103371979554824) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645553156100) (lf 774708756574732316) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 499755) (lf 1135023662652096552) (lf 499755) (lf 499755)) (node (lf 53332287348821) (lf 1098963530759962638) (lf 53332287348821) (lf 53332287348821)) (node (lf 1103514964915290292) (lf 8707908119275567382548) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 34636696838159) (lf 963869282075697204) (lf 34636696838159) (lf 34636696838159)) (node (lf 1153027620231151800) (lf 8264961099116549947444) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8657838169) (lf 1130531060959739942) (lf 8657838169) (lf 8657838169)) (node (lf 70927023611969) (lf 7969885253729721565240) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 15906218125) (lf 7822284264148849655836) (lf 15906218125) (lf 15906218125)) (node (lf 1044953874296242312) (lf 9298113888429124780108) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 57731139051561) (lf 1099009161364930670) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1155085) (lf 3260777) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 1080987063388209182) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 1107970729612066824) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946281) (lf 8560181039900245147660) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47830836371475) (lf 1134992876326379548) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056371) (lf 9297969755648862617644) (lf 2056371) (lf 2056371)) (node (lf 14564368585) (lf 1071941933398343700) (lf 14564368585) (lf 14564368585)) (node (lf 135805189939383) (lf 8707610890496253411364) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351843) (lf 963880277192015939) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 8855446060660679245876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876611) (lf 1062950677531951160) (lf 876611) (lf 876611)) (node (lf 1157564759124345024) (lf 1044942872669454404) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 9371954881531346681884) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162573) (lf 9298239993616737894484) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 7305649318299359805448) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828892453707908) (lf 3178869) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730988573316399126) (lf 900818886352863272) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834406084) (lf 1130512367516958732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194345) (lf 7305649321597894688782) (lf 16175194345) (lf 16175194345))) (node (node (lf 14563860629) (lf 123158389325854) (lf 14563860629) (lf 14563860629)) (node (lf 16980123837) (lf 123156845821996) (lf 16980123837) (lf 16980123837)) (node (lf 1728667) (lf 1107970730551590934) (lf 1728667) (lf 1728667)) (node (lf 68727329366077) (lf 972867685371740196) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 30239724216359) (lf 14362001475) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512007) (lf 116560447045686) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 1071964473856475204) (lf 1990851) (lf 1990851)) (node (lf 3260681) (lf 8707908146763358076998) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764917767) (lf 3244369) (lf 4764917767) (lf 4764917767)) (node (lf 12282405043) (lf 963865983540641822) (lf 12282405043) (lf 12282405043)) (node (lf 1062970472097464460) (lf 139654889193596) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016382146554406048989228) (lf 8707745983091911983112) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 663561) (lf 3391869) (lf 663561) (lf 663561)) (node (lf 9076626847213796245654) (lf 963880277192015912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 1130493675953225742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 1062927584633421838) (lf 2007157) (lf 2007157))) (node (node (lf 1286299) (lf 123156241842216) (lf 1286299) (lf 1286299)) (node (lf 8523341871) (lf 109962840309806) (lf 8523341871) (lf 8523341871)) (node (lf 15101304989) (lf 1062939682415673380) (lf 15101304989) (lf 15101304989)) (node (lf 115457138711704186634747966) (lf 8560118003799113007142) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 57728185999399) (lf 774704900767727644) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964745) (lf 8265096213702441074752) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241477) (lf 1153059506604736582) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 9076861061328427384936) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532857727317475340) (lf 8264925057125391384604) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668906183) (lf 8265096218100487585864) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577798375) (lf 1130534363923857512) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004101) (lf 3375457) (lf 13490004101) (lf 13490004101)) (node (lf 101716973740197) (lf 954875276826345502) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396716473473078755400) (lf 85221278613512) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13503521126143666995246) (lf 6051171644292049518604) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516339626131) (lf 864776894858919964) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558540946620442) (lf 15033172008) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1549291054346977364) (lf 1130493676355878932) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 69826975260759) (lf 738672807629848598) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6509813789) (lf 12080144436) (lf 6509813789) (lf 6509813789)) (node (lf 680003) (lf 9371765743541136310324) (lf 680003) (lf 680003)) (node (lf 15101296856) (lf 1130534359494672422) (lf 15101296856) (lf 15101296856)) (node (lf 70926084087873) (lf 972878680488017976) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 109961632350236) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 9298167931624653324364) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 1153059509691744372) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5167620109) (lf 3244397) (lf 5167620109) (lf 5167620109)) (node (lf 9002857885867424645268) (lf 16107044894) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 698136016963354636) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 1098955282677628940) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256777031044682629126) (lf 94568939094046) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224227824150015983770) (lf 105564659515436) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761931) (lf 1153059503249293332) (lf 761931) (lf 761931)) (node (lf 1112522164304265398) (lf 8560118002699601379364) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1351717) (lf 954875276826345539) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 9298239976024551850036) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 1130538758749208632) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 8560262135479863541828) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959233624260750) (lf 139648446742556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 123159664394326) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 9002749773083725561864) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 3309941) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 12080021544) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 1044920335097200652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248952557) (lf 8707601871202370748430) (lf 17248952557) (lf 17248952557))) (node (node (lf 12416360585) (lf 548894) (lf 12416360585) (lf 12416360585)) (node (lf 12684992669) (lf 138550008840236) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 1130494776941264932) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 1098968476817162276) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100617059360903) (lf 15033720928) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430036103) (lf 123157516910646) (lf 14430036103) (lf 14430036103)) (node (lf 7315726437) (lf 1107993270875504708) (lf 7315726437) (lf 7315726437)) (node (lf 3260687) (lf 1062968266563715152) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 11208302727) (lf 11208302727)) (node (lf 16308953267) (lf 819754091852234782) (lf 16308953267) (lf 16308953267)) (node (lf 16040648847) (lf 698134917183275016) (lf 16040648847) (lf 16040648847)) (node (lf 130307900154029) (lf 8560181037701221892104) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5570224147) (lf 3506557) (lf 5570224147) (lf 5570224147)) (node (lf 35737953558581) (lf 1135017065582231592) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 1130504671069667342) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724936101522781798452) (lf 9003074035555431710734) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1946329101) (lf 139648916504616) (lf 1946329101) (lf 1946329101)) (node (lf 17114341567) (lf 117659421818926) (lf 17114341567) (lf 17114341567)) (node (lf 16980353229) (lf 1130537657895387172) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953199) (lf 891803991053746214) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 57727112224777) (lf 1008892084880654364) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 117660629778496) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 129752774836304) (lf 15906676901) (lf 15906676901)) (lf 3473695)))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 1335429) (lf 1335429)) (node (lf 11611234445) (lf 8264952078723155656732) (lf 11611234445) (lf 11611234445)) (node (lf 119310502109321) (lf 123158724870216) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 1130538761970434152) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885804043) (lf 3162467) (lf 2885804043) (lf 2885804043)) (node (lf 103916265447589) (lf 13690830878) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 1044920334828765192) (lf 14430150867) (lf 14430150867)) (node (lf 17114734831) (lf 9076437672385918910476) (lf 17114734831) (lf 17114734831))) (node (node (lf 12147925125) (lf 963856087935901724) (lf 12147925125) (lf 12147925125)) (node (lf 1548443) (lf 16912449576) (lf 1548443) (lf 1548443)) (node (lf 123709622509781) (lf 1130511268542185492) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975031351) (lf 8560181045397803286550) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 532509) (lf 1144014371850010678) (lf 532509) (lf 532509)) (node (lf 1728707) (lf 8265060178308352278580) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 1153059504457252902) (lf 843877) (lf 843877)) (node (lf 141304358904033) (lf 9445795916415010439224) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 2483134469) (lf 2483134469)) (node (lf 11142328842320922066958) (lf 112160655638556) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535388921925) (lf 9372081008709192351820) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404873) (lf 7231754255613330292744) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95118293049477) (lf 3244399) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508503) (lf 17046683678) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319301) (lf 738675560435449868) (lf 134704470319301) (lf 134704470319301)) (node (lf 70926084153425) (lf 9076861010750892507148) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 14429642899) (lf 100060054863902) (lf 14429642899) (lf 14429642899)) (node (lf 4094074925) (lf 7822338316140471222316) (lf 4094074925) (lf 4094074925)) (node (lf 680011) (lf 1130511268676403222) (lf 680011) (lf 680011)) (node (lf 1024123) (lf 7305793448880598712356) (lf 1024123) (lf 1024123))) (node (node (lf 99517413499013) (lf 13690830915) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 9371810780636921724982) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 107762542051396) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 9076843027138708570180) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3457353) (lf 1006706695) (lf 1006706695)) (node (lf 16174817453) (lf 123151745089566) (lf 16174817453) (lf 16174817453)) (node (lf 130305886871749) (lf 131956428636256) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478797) (lf 8707610875103090622472) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 122893) (lf 3252619) (lf 122893) (lf 122893)) (node (lf 135801968418983) (lf 963870381587218472) (lf 135801968418983) (lf 135801968418983)) (node (lf 52232775720983) (lf 1071941932861472780) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986913395) (lf 9445471634152094990350) (lf 7986913395) (lf 7986913395))) (node (node (lf 101165137297544) (lf 139646432993310) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362592311) (lf 98967723868206) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 1130511269615927332) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345131196) (lf 8707908128071660404772) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1035927981531652258) (lf 16107462768) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453701) (lf 138550679928886) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852630117) (lf 972886381565771846) (lf 7852630117) (lf 7852630117)) (node (lf 3195157) (lf 1108013059601662032) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (node (lf 31339638579221) (lf 12080021534) (lf 31339638579221) (lf 31339638579221)) (node (lf 15973531790) (lf 1130484879457419272) (lf 15973531790) (lf 15973531790)) (node (lf 132507057627309) (lf 1062924286098538504) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161207443) (lf 3408255) (lf 14161207443) (lf 14161207443)) (node (lf 1405158271937331240) (lf 1080976068271767592) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 118211661586583) (lf 137998239399950) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576213) (lf 7305649324896429572116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 103914386137229) (lf 1080958479508570156) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 9371954891426951331886) (lf 1581121) (lf 1581121)) (node (lf 8523620447) (lf 882796796832153638) (lf 8523620447) (lf 8523620447)) (node (lf 1153061709118554302) (lf 8707908129171172032550) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 3154485291) (lf 1144000075715035164) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 9371954901322555981888) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 138005219033168) (lf 1892455) (lf 1892455)) (lf 3260709))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 155653) (lf 155653)) (node (lf 11745452171) (lf 1008892084880736284) (lf 11745452171) (lf 11745452171)) (node (lf 99135164195684672269221896) (lf 139650862661696) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986864231) (lf 1130533263338471512) (lf 7986864231) (lf 7986864231))) (node (node (lf 1122313) (lf 3342681) (lf 1122313) (lf 1122313)) (node (lf 64325255864341) (lf 918839882200645662) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192781) (lf 1130494775062216712) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368015970476) (lf 8707908112678497615880) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10182981046450943836164) (lf 85766403506204) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953526453) (lf 1008922871206674472) (lf 12953526453) (lf 12953526453)) (node (lf 1108004270018969750) (lf 1130533258372415502) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1135041812513980628) (lf 8560181044298291658772) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 990895282651873420) (lf 11677491246) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559225) (lf 7379517383576880857140) (lf 12953559225) (lf 12953559225)) (node (lf 6510338137) (lf 972868789379727398) (lf 6510338137) (lf 6510338137)) (node (lf 70927023841345) (lf 882806687403638840) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1597575) (lf 3211577) (lf 1597575) (lf 1597575)) (node (lf 15906218149) (lf 8855256896282189807644) (lf 15906218149) (lf 15906218149)) (node (lf 1044945627757707400) (lf 8265096220299510841420) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870068535266164902) (lf 1108015261108060268) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 3178857) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 1080981565829988382) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 1130534357481406472) (lf 1744981) (lf 1744981)) (node (lf 17114718383) (lf 9002839847275296391180) (lf 17114718383) (lf 17114718383))) (node (node (lf 7822230220957683957892) (lf 10940022812) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056383) (lf 8264952087519248678956) (lf 2056383) (lf 2056383)) (node (lf 14564384969) (lf 1130531059751780372) (lf 14564384969) (lf 14564384969)) (node (lf 140204310421687) (lf 7305658340891777351716) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 319523) (lf 12885450816) (lf 319523) (lf 319523)) (node (lf 97926090784102505085681668) (lf 116560312827956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942183) (lf 1130522266074546232) (lf 942183) (lf 942183)) (node (lf 141304224555201) (lf 8707755023276515573828) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 8855446047466539712540) (lf 16040452267) (lf 16040452267)) (node (lf 59928820162629) (lf 9298167936022699835476) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957033582792) (lf 8707529810309797806088) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 918828891447050372) (lf 3408241) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93694038668630720082395158) (lf 900815587817930792) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206597) (lf 1130504670935449612) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363565) (lf 6125057700878335901710) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 963870385950048390) (lf 117653515821086) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559221) (lf 9298113870836938735660) (lf 12953559221) (lf 12953559221)) (node (lf 1810587) (lf 1044920335768289302) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 8560181053094384680996) (lf 2056427) (lf 2056427))) (node (node (lf 1026919682161262724) (lf 14228414548) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 8265060179407863906358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 1130531062973005892) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 8560262136579375169606) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 2617368583) (lf 2617368583)) (node (lf 16107700396) (lf 1080958476085461022) (lf 16107700396) (lf 16107700396)) (node (lf 1062970472097464516) (lf 138554572243056) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792233005) (lf 882780299124572168) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 106505) (lf 3187075) (lf 106505) (lf 106505)) (node (lf 7010591510958326464662) (lf 1144019866924613672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1153059502712422412) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 8707745986390446866446) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 112163272884264) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 9298023799943902789678) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 972867689868099620) (lf 15101305045) (lf 15101305045)) (node (lf 70927023792239) (lf 9445831934216913190948) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 22542605918217) (lf 17046986878) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 112163071557696) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 1130534361642156102) (lf 6778560549) (lf 6778560549)) (node (lf 3277079) (lf 9076861052532334362712) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548871) (lf 3375405) (lf 548871) (lf 548871)) (node (lf 59926403915789) (lf 8264916049926136627228) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 112163608428616) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798631) (lf 1153059507812696152) (lf 7986798631) (lf 7986798631))) (node (node (lf 4899282953) (lf 3473755) (lf 4899282953) (lf 4899282953)) (node (lf 93091568025198314593337364) (lf 1135012667535654942) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223433) (lf 1130511267736879112) (lf 6510223433) (lf 6510223433)) (node (lf 69826572574767) (lf 9003074032256896827400) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10537312403) (lf 774704902311346204) (lf 10537312403) (lf 10537312403)) (node (lf 516147) (lf 1008923970718318632) (lf 516147) (lf 516147)) (node (lf 48934106603593) (lf 1153006726288506894) (lf 48934106603593) (lf 48934106603593)) (node (lf 9298262528114529304756) (lf 9076861015148939018260) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 86441664369572064459407374) (lf 1008905283517022260) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 8855256909476329340980) (lf 565315) (lf 565315)) (node (lf 106390194929471084095537232) (lf 1062940781927301158) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70926889525345) (lf 8560181064089500958776) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 8265006121918684200988) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 117661435084876) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 1108016360619688046) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3020005387) (lf 3309929) (lf 3020005387) (lf 3020005387)) (node (lf 9002857885867424759956) (lf 15033171998) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610133) (lf 1130538755527983112) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926084202605) (lf 972854491232206860) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 47830836371463) (lf 1144003926019784732) (lf 47830836371463) (lf 47830836371463)) (node (lf 1400987) (lf 7527091331768779194412) (lf 1400987) (lf 1400987)) (node (lf 15101272265) (lf 1098963531162615828) (lf 15101272265) (lf 15101272265)) (node (lf 1144050111280365782) (lf 9445480653445977653284) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1368227) (lf 13422362659) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 123157382692916) (lf 117111747322053) (lf 117111747322053)) (node (lf 942147) (lf 1130533261190987832) (lf 942147) (lf 942147)) (node (lf 1157564759124213952) (lf 1062957271447371844) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 10000375941) (lf 10000375941)) (node (lf 12819226767) (lf 131951865233436) (lf 12819226767) (lf 12819226767)) (node (lf 59929625468997) (lf 138552693194836) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960523) (lf 738665111048454152) (lf 7449960523) (lf 7449960523))) (node (node (lf 1171471) (lf 3195253) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 954862082686615592) (lf 101717107957927) (lf 101717107957927)) (node (lf 8117540287063797563540) (lf 85221547048972) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248952559) (lf 738668409583337486) (lf 17248952559) (lf 17248952559))) (node (node (lf 12416376969) (lf 131952334995486) (lf 12416376969) (lf 12416376969)) (node (lf 12685058221) (lf 9298167914032467279916) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 1130538756467507222) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672658419804) (lf 1044925280483409956) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88859811084653856798556166) (lf 1144031961552699427) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 8265105215404137693238) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990819) (lf 1130534361507938372) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 9003056051943247773766) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 4765048839) (lf 4765048839)) (node (lf 12148170899) (lf 1008901980485435422) (lf 12148170899) (lf 12148170899)) (node (lf 1062970472097415308) (lf 137997836312584) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104396091627) (lf 9076680864566774104072) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1225023080049508360) (lf 3416479) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9076653869361651826838) (lf 1008916274136809512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 747682759824424974) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329415253) (lf 1107963581578215438) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269907) (lf 131952334995496) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 8265060175009817395246) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 1130533259848810532) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634616894) (lf 8707691956389057855526) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 57727112241161) (lf 864776894657314844) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 116561118134336) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 138003205521488) (lf 15638241445) (lf 15638241445)) (node (lf 3359007) (lf 9076870070726705397868) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856059404) (lf 95667980976156) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502125705) (lf 116561655005256) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257863) (lf 1099005862830047336) (lf 15638257863) (lf 15638257863))) (node (node (lf 109960357789828) (lf 3408225) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740181) (lf 963882476215304222) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 137997836746760) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 6124958620587021942796) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10537312389) (lf 878307490923020316) (lf 10537312389) (lf 10537312389)) (node (lf 1564861) (lf 1135030259721961512) (lf 1564861) (lf 1564861)) (node (lf 1549287205854937160) (lf 747682760227078164) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 69826975260727) (lf 7305793441184017317910) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 532511) (lf 1135006070465912884) (lf 532511) (lf 532511)) (node (lf 1614019) (lf 105565196386356) (lf 1614019) (lf 1614019)) (node (lf 140752589652184) (lf 1098969578946330662) (lf 140752589652184) (lf 140752589652184)) (node (lf 141304359002353) (lf 1044936275599687736) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 9298059818845317169180) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925323) (lf 131955086458956) (lf 1925323) (lf 1925323)) (node (lf 13282128667113555558440) (lf 1153059509825962102) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5167751181) (lf 3309933) (lf 5167751181) (lf 5167751181)) (node (lf 1499191) (lf 1135039055815114782) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1130481581190922252) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926084186217) (lf 1152998479011381260) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10256777044238822162438) (lf 95668450738206) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575925) (lf 9298023798844391161900) (lf 4362575925) (lf 4362575925)) (node (lf 778323) (lf 1130494776001740822) (lf 778323) (lf 778323)) (node (lf 1144050110474928310) (lf 8707691955289546227748) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 29140078370853) (lf 963882476215304259) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 138550545711156) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 1153059505665212472) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 8707836088069808390212) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (node (lf 12953444525) (lf 100059182333982) (lf 12953444525) (lf 12953444525)) (node (lf 100344827885064449117683724) (lf 131955757547606) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 6789149491433807593480) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3162487) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 1144013269854748712) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 1130531059214909452) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248952553) (lf 8781388847497343172622) (lf 17248952553) (lf 17248952553))) (node (node (lf 14563844233) (lf 138549404860446) (lf 14563844233) (lf 14563844233)) (node (lf 16980091053) (lf 139649520484396) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 828752501791981604) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719085) (lf 1107975676206120996) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 127005875364007) (lf 15033172035) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503777927) (lf 9298167919530025418806) (lf 15503777927) (lf 15503777927)) (node (lf 7852597349) (lf 1130538759554515012) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 1071975465952673872) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3473749) (lf 13355786375) (lf 13355786375)) (node (lf 8929043885775664726162) (lf 963869282075574302) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15973564614) (lf 1130480481410842632) (lf 15973564614) (lf 15973564614)) (node (lf 139104396091621) (lf 8707754990291166740488) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 1144024264971190312) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 882790748645785614) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724936101522781667380) (lf 9076861011850404134926) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 4093878293) (lf 963864884028997667) (lf 4093878293) (lf 4093878293)) (node (lf 12819292335) (lf 8855446057362144362542) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 1153059504323035172) (lf 14832738461) (lf 14832738461)) (node (lf 1153061709118619886) (lf 7969885243834116915238) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 57728185999369) (lf 1080949679992324124) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745221) (lf 8855446067257749012544) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 138004547862608) (lf 16443547845) (lf 16443547845)) (lf 3490079)))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (node (lf 15906218155) (lf 98966515908636) (lf 15906218155) (lf 15906218155)) (node (lf 128106595131529) (lf 9371954905720602493000) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 1153059508886437992) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033287691) (lf 3195235) (lf 5033287691) (lf 5033287691)) (node (lf 134702859493557) (lf 1135019264605519902) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309199059) (lf 1130531058946473992) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735727) (lf 666609716033650700) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295408773) (lf 963856087936163868) (lf 14295408773) (lf 14295408773)) (node (lf 2056381) (lf 17046683688) (lf 2056381) (lf 2056381)) (node (lf 119311441764553) (lf 85222083919892) (lf 119311441764553) (lf 119311441764553)) (node (lf 13798732086116386390102) (lf 1044917583902015510) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 794653) (lf 1144014369366499382) (lf 794653) (lf 794653)) (node (lf 1613893) (lf 8855355988668131672116) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 1130511270958104632) (lf 876645) (lf 876645)) (node (lf 141304358904001) (lf 9445804923614265196600) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 9298077833243826683932) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162635) (lf 117661971955796) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080992019110461640) (lf 630578719991365640) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112710479093893) (lf 3285391) (lf 112710479093893) (lf 112710479093893)) (node (lf 30239992635415) (lf 1144052852273938462) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 738667312957390860) (lf 117112149942421) (lf 117112149942421)) (node (lf 13577380161132323242064) (lf 9076897039547911536652) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12282159239) (lf 105557613084702) (lf 12282159239) (lf 12282159239)) (node (lf 8389107765) (lf 8265060173910305767468) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608356753915930) (lf 1130512368188047382) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 882795692287361060) (lf 1040507) (lf 1040507))) (node (node (lf 125905692565637) (lf 13691805772) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 7822320307239519846454) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 138001863278660) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 9076861041537218084932) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 3490121) (lf 1543577607) (lf 1543577607)) (node (lf 12886327468) (lf 327710) (lf 12886327468) (lf 12886327468)) (node (lf 112713566560397) (lf 9298240000213807661152) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478765) (lf 828737103596027912) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5435940877) (lf 3277175) (lf 5435940877) (lf 5435940877)) (node (lf 105015642742935) (lf 1008906378532012072) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254343) (lf 1130534357749841932) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 9445480641351349747726) (lf 16577896691) (lf 16577896691))) (node (node (lf 118757323341960) (lf 94560953106467) (lf 118757323341960) (lf 118757323341960)) (node (lf 4362592303) (lf 7379517380278345973806) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 90165322481691) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345000124) (lf 9003074047650059616292) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1035923583015338118) (lf 16107044931) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964805) (lf 139650191573046) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 1130522267014070342) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 1099008059235991632) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3178841) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864371) (lf 1144013269854748702) (lf 64325255864371) (lf 64325255864371)) (node (lf 130855441318030) (lf 698140414741495816) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104127590573) (lf 1071931485487497224) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405158271937314856) (lf 13690830888) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 135804116066455) (lf 972862741193359374) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 738671708118220820) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 121506572181645) (lf 11544059948) (lf 121506572181645) (lf 121506572181645)) (node (lf 8657575993) (lf 131953073193006) (lf 8657575993) (lf 8657575993)) (node (lf 8523604055) (lf 1130511269750145062) (lf 8523604055) (lf 8523604055)) (node (lf 1148555360443678910) (lf 9003074048749571244070) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3154468875) (lf 774704900767809564) (lf 3154468875) (lf 3154468875)) (node (lf 48933703852041) (lf 131954281152576) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944167) (lf 140754333728848) (lf 7449944167) (lf 7449944167)) (lf 3309861))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 286725) (lf 286725)) (node (lf 15772016811) (lf 10469310492) (lf 15772016811) (lf 15772016811)) (node (lf 99135754527523827993837576) (lf 9372081002112122585152) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927751) (lf 1071975468972752984) (lf 7449927751) (lf 7449927751))) (node (node (lf 2751537159) (lf 3359067) (lf 2751537159) (lf 2751537159)) (node (lf 64324987297813) (lf 954868679756480542) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223437) (lf 828747552714588168) (lf 6510223437) (lf 6510223437)) (node (lf 9298226494919463764140) (lf 9003056017858387312648) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10182981059645553156114) (lf 107212852936732) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 105565532897460) (lf 1080980466318344232) (lf 105565532897460) (lf 105565532897460)) (node (lf 1108003719927611542) (lf 1071941932995690510) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1135041812513980596) (lf 9002902902068126203924) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 8117414155484147122316) (lf 1144009973803499566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248559293) (lf 7822239241346715402292) (lf 17248559293) (lf 17248559293)) (node (lf 70925010280529) (lf 1130522264866586662) (lf 70925010280529) (lf 70925010280529)) (node (lf 70927023743073) (lf 7969876246530466807864) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1204363) (lf 3277113) (lf 1204363) (lf 1204363)) (node (lf 12684992653) (lf 100066027552796) (lf 12684992653) (lf 12684992653)) (node (lf 8560262138234951729288) (lf 8855392030659290234956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 1130538762238869612) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3211625) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 14362001438) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158341) (lf 1098963530357309448) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372026984762366017710) (lf 9445561705045130936332) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1237015) (lf 10469531676) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 8855247897879028072492) (lf 1466539) (lf 1466539)) (node (lf 123709622493385) (lf 1062934734143586324) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310323415) (lf 747687703466000420) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 352291) (lf 918844280247222339) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 8265105214304626065460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 1044936279022436408) (lf 843843) (lf 843843)) (node (lf 141303419248833) (lf 9002902928456405270596) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 10000343173) (lf 10000343173)) (node (lf 12819226791) (lf 123155772080156) (lf 12819226791) (lf 12819226791)) (node (lf 44535388872717) (lf 9371954912317672259668) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957033566408) (lf 6125057697579801018376) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 918828892453707914) (lf 3457393) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93696104730989123407855654) (lf 1008901980485435432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 882790748511567884) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194349) (lf 6789140487533087719438) (lf 16175194349) (lf 16175194349))) (node (node (lf 10134659209) (lf 117653516083230) (lf 10134659209) (lf 10134659209)) (node (lf 12953559213) (lf 8265105209906579554348) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 1130531059885998102) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 8707755005684329529380) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113556504708) (lf 14227767363) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 8265096208204882935862) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925315) (lf 1062957274601717828) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 8707836089169320017990) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3490125) (lf 4764852231) (lf 4764852231)) (node (lf 1466419) (lf 11543085086) (lf 1466419) (lf 1466419)) (node (lf 990904631520952460) (lf 139654083887216) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110016824881924623630630988) (lf 7969876220142187741192) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5435924489) (lf 3219847) (lf 5435924489) (lf 5435924489)) (node (lf 9076653869361651925158) (lf 918844280247222312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 698139315632504846) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16309182643) (lf 7969885230639977381902) (lf 16309182643) (lf 16309182643))) (node (node (lf 237595) (lf 116561319460904) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 9371810776238875213870) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 1044925283906158628) (lf 15101305037) (lf 15101305037)) (node (lf 69826975227999) (lf 7305739406784581795878) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 57727112241189) (lf 17046683715) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 9298077853035035983936) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 1130537660177088582) (lf 15906709733) (lf 15906709733)) (node (lf 3326231) (lf 8781713156148537688168) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3391789) (lf 155659) (lf 155659)) (node (lf 11068316684945203691532) (lf 8855211860285916020764) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147973) (lf 9371864833728054919240) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1062977065811017832) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205152082650513412) (lf 3490139) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93091568025196665124454420) (lf 1144019866924613662) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7583965257) (lf 891797947497889800) (lf 7583965257) (lf 7583965257)) (node (lf 13503584177088541573222) (lf 9076861008551869251592) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12147925139) (lf 783715955829489692) (lf 12147925139) (lf 12147925139)) (node (lf 516139) (lf 14362001448) (lf 516139) (lf 516139)) (node (lf 53332287332425) (lf 1153059502846640142) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041811574325428) (lf 9445831925420820168724) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 253981) (lf 1080962877555081268) (lf 253981) (lf 253981)) (node (lf 581699) (lf 100067638165556) (lf 581699) (lf 581699)) (node (lf 141302345474265) (lf 1130533259983028262) (lf 141302345474265) (lf 141302345474265)) (node (lf 70926889525313) (lf 8707755016679445807160) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 105563585773596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 8855446073854818779212) (lf 1679563) (lf 1679563)) (node (lf 13282160193960349040712) (lf 1153059509289091182) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42334217674763) (lf 3342697) (lf 42334217674763) (lf 42334217674763)) (node (lf 9002839869819446395028) (lf 1135030259721961502) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 1153006725885853704) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 1044912086343876620) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47832447049751) (lf 1144000075715338268) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 8264961094718503436332) (lf 2056363) (lf 2056363)) (node (lf 1008925627905638600) (lf 1130537656821645332) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1144050111280365750) (lf 7305739405685070168100) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1400995) (lf 13423108168) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 9298167918430513791028) (lf 125907840344261) (lf 125907840344261)) (node (lf 942115) (lf 1071957876786708536) (lf 942115) (lf 942115)) (node (lf 1157564758318907584) (lf 1098986069003206724) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 11074117765) (lf 11074117765)) (node (lf 16040452239) (lf 9298239962830412316700) (lf 16040452239) (lf 16040452239)) (node (lf 59928551661581) (lf 139652204838996) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 8560027915313891016712) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154370575) (lf 3228021) (lf 3154370575) (lf 3154370575)) (node (lf 135802102669491) (lf 963869282075574312) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 137998105182220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419347177) (lf 7969732108252646506510) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14563860617) (lf 131948912074782) (lf 14563860617) (lf 14563860617)) (node (lf 12685058205) (lf 9371954890327439704108) (lf 12685058205) (lf 12685058205)) (node (lf 1663131) (lf 1153059503383511062) (lf 1663131) (lf 1663131)) (node (lf 114852675792889672658288700) (lf 1062939679261327396) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88859811120682653817520134) (lf 1144031961552699459) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497927) (lf 117659958689846) (lf 118210990497927) (lf 118210990497927)) (node (lf 8929278100447367282850) (lf 1130537660042870852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 9076861042636729712710) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 9597689991) (lf 9597689991)) (node (lf 16308936883) (lf 11677319198) (lf 16308936883) (lf 16308936883)) (node (lf 16040681671) (lf 16844980251) (lf 16040681671) (lf 16040681671)) (node (lf 139104127639757) (lf 891787498379329544) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1080973869248479272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 1130494775464869902) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329169461) (lf 8560262105793049591822) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269899) (lf 1335336) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 8265096203806836424750) (lf 12953575607) (lf 12953575607)) (node (lf 16980353237) (lf 1071946881670430756) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186097745982) (lf 9445561719338782097446) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 31338833158153) (lf 918820090991067164) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852101) (lf 9298113881832055013440) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 127553751547984) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 9445831973799331790956) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856010252) (lf 6715425576528734748700) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147913) (lf 8265105225299742343240) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1130537662458789992) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 3490145) (lf 1138699) (lf 1138699)) (node (lf 99517816152213) (lf 1008918473160097822) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 972862740790706184) (lf 5839167571) (lf 5839167571)) (node (lf 16175194347) (lf 6789041407241773760524) (lf 16175194347) (lf 16175194347))) (node (node (lf 12147990677) (lf 900805692213452828) (lf 12147990677) (lf 12147990677)) (node (lf 1548467) (lf 1144037459110920232) (lf 1548467) (lf 1548467)) (node (lf 1549291054346977352) (lf 1130504671472320532) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 65428660084791) (lf 8707745990788493377558) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 794655) (lf 900819991971561526) (lf 794655) (lf 794655)) (node (lf 1630403) (lf 8265042163909842763828) (lf 1630403) (lf 1630403)) (node (lf 17181712604) (lf 1130537658029604902) (lf 17181712604) (lf 17181712604)) (node (lf 141304359002337) (lf 8707908139066776682552) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 11142112669538808283150) (lf 8265060165114212745244) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1663115) (lf 138552156323916) (lf 1663115) (lf 1663115)) (node (lf 13282160193960348811304) (lf 5239505895649074839560) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 95118293049483) (lf 3162479) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772698647) (lf 1144046255204073502) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726246480931749908) (lf 698139315498287116) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129722695761) (lf 8707908114877520871436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10256777044239291965446) (lf 98960543219742) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362575917) (lf 7527172396562072010796) (lf 4362575917) (lf 4362575917)) (node (lf 778315) (lf 1130504671606538262) (lf 778315) (lf 778315)) (node (lf 9372058511608756486326) (lf 9002839860469435924516) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274378863047984037892) (lf 1080976068271767619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 139650057355316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 891820488761327684) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 8707908145663846449220) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3375433) (lf 13221798021) (lf 13221798021)) (node (lf 16174669997) (lf 109955994943518) (lf 16174669997) (lf 16174669997)) (node (lf 100344827939109294114947084) (lf 138552827412566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930667) (lf 747672310303211528) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95667109314694) (lf 3211639) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669463) (lf 900819985864507432) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 1062934733606715404) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837160) (lf 9002749776382260445198) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14564139157) (lf 138546787147806) (lf 14564139157) (lf 14564139157)) (node (lf 16980091037) (lf 9372080991117006307372) (lf 16980091037) (lf 16980091037)) (node (lf 6510321741) (lf 1130504672546062372) (lf 6510321741) (lf 6510321741)) (node (lf 141304224653533) (lf 1153011673150914596) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 127005875298439) (lf 1135030262339436640) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486466154191170060422) (lf 9371954895824997842998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 1153059506470518852) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 1062977062656868432) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 10134610055) (lf 10134610055)) (node (lf 1482805) (lf 1008905279020367902) (lf 1482805) (lf 1482805)) (node (lf 13557612686) (lf 698136016694919176) (lf 13557612686) (lf 13557612686)) (node (lf 139104396091597) (lf 972852292208951304) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 954875276826345512) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415255) (lf 1130511268139532302) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724904574675183108148) (lf 9445804900524521013262) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6241361941) (lf 1008900885470511148) (lf 6241361941) (lf 6241361941)) (node (lf 17114325175) (lf 123156980039726) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 828753601303609382) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099734106302) (lf 8560181054193896308774) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10920940896786378424328) (lf 10469228572) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 48933166948361) (lf 123158187999296) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 138004682096720) (lf 16443547813) (lf 16443547813)) (lf 3178789)))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 130303739125901) (lf 7379517370382741323804) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906121) (lf 131954818023496) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781959) (lf 1071986464089030764) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 3228003) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 963886874261880862) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 1062934733338279944) (lf 16309215443) (lf 16309215443)) (node (lf 16175194287) (lf 6125057699778824273932) (lf 16175194287) (lf 16175194287))) (node (node (lf 14295670933) (lf 1008895937198424092) (lf 14295670933) (lf 14295670933)) (node (lf 1564851) (lf 1144052852273938472) (lf 1564851) (lf 1564851)) (node (lf 14564384981) (lf 137998642053140) (lf 14564384981) (lf 14564384981)) (node (lf 13798732086116386390070) (lf 9003056025554968707094) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 6510092317) (lf 963875879145463872) (lf 6510092317) (lf 6510092317)) (node (lf 46734412161093) (lf 112162266251316) (lf 46734412161093) (lf 46734412161093)) (node (lf 942181) (lf 1130512370469748792) (lf 942181) (lf 942181)) (node (lf 141304358772929) (lf 891820483728162884) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 8265096193911231774748) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551710789) (lf 9371909876321398472788) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957033582820) (lf 8707493781512778776584) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 112711552966797) (lf 3309935) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633258023) (lf 900814488306286632) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771141) (lf 747682759690207244) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577380161132323209296) (lf 6051198666989325418510) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14429642887) (lf 107215269134366) (lf 14429642887) (lf 14429642887)) (node (lf 4094009373) (lf 112161729380396) (lf 4094009373) (lf 4094009373)) (node (lf 1810643) (lf 137998776270870) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 8560172045895129923620) (lf 2072827) (lf 2072827))) (node (node (lf 810742502000967812) (lf 1135019264605519939) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 7896107283534492270646) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 972885282054144068) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 972886377069412422) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 2617319431) (lf 2617319431)) (node (lf 16107552940) (lf 918828887084204062) (lf 16107552940) (lf 16107552940)) (node (lf 130306960629957) (lf 138553498501216) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 8560117987306438590472) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 122889) (lf 3309943) (lf 122889) (lf 122889)) (node (lf 135802505322663) (lf 12214255656) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106488855) (lf 1098963530625744908) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 7305793436785970806798) (lf 16443662547) (lf 16443662547))) (node (node (lf 118759605059732) (lf 109962102112296) (lf 118759605059732) (lf 118759605059732)) (node (lf 4362592287) (lf 8264961095818015064110) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 90170356006948) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513899808129212) (lf 9076861023945032040484) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1035927981061849222) (lf 1144046255204073539) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 109964048269376) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 1044943975603830854) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 1108015258624950352) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3211609) (lf 13355901063) (lf 13355901063)) (node (lf 64324987412517) (lf 963870381587218462) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395977) (lf 738675560167014408) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167116) (lf 1107960283043332104) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 1135019264605519912) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108004270019068102) (lf 1044920335231418382) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 134706483601589) (lf 7305658332095684329492) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 846763051944411276) (lf 11543273516) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664705601592) (lf 138550143057966) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6376054815) (lf 1130512369261789222) (lf 6376054815) (lf 6376054815)) (node (lf 2105473) (lf 9076861025044543668262) (lf 2105473) (lf 2105473))) (node (node (lf 11745468587) (lf 819740897712603164) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 9298239982621621616704) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 1044953871208480856) (lf 7986815079) (lf 7986815079)) (lf 3326245))))) (node (node (node (node (node (lf 548869) (lf 3326247) (lf 548869) (lf 548869)) (node (lf 8633859947400709554314) (lf 6715389547731715719196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485877768) (lf 7822338331533634011208) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 1130537661385048152) (lf 7449927719) (lf 7449927719))) (node (node (lf 2751537157) (lf 3391835) (lf 2751537157) (lf 2751537157)) (node (lf 93089501971846011145191444) (lf 1008911876090232862) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7583965261) (lf 1130504670667014152) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007367613317292) (lf 9076842994153359736840) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10182981059645083369476) (lf 89620666974236) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516157) (lf 14227767336) (lf 516157) (lf 516157)) (node (lf 1777753) (lf 1130534357884059662) (lf 1777753) (lf 1777753)) (node (lf 1135041812513849524) (lf 1044916484390387732) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 2080563215) (lf 954862087988478004) (lf 2080563215) (lf 2080563215)) (node (lf 17248559289) (lf 7896026217641687826484) (lf 17248559289) (lf 17248559289)) (node (lf 6510288977) (lf 1044926383417786406) (lf 6510288977) (lf 6510288977)) (node (lf 70927023743041) (lf 891813886658396216) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1335435) (lf 3309881) (lf 1335435) (lf 1335435)) (node (lf 15906349229) (lf 7527136358968959959068) (lf 15906349229) (lf 15906349229)) (node (lf 1044953874296258696) (lf 116561923440716) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129454227529) (lf 1153059509154873452) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7453250302387237781643) (lf 3228009) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 1144031961552699422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610181) (lf 1130537656016338952) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 882782498147827724) (lf 1974385) (lf 1974385))) (node (node (lf 30238650327059) (lf 1134996726765027356) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466523) (lf 98967589650476) (lf 1466523) (lf 1466523)) (node (lf 15101272277) (lf 1130533258775068692) (lf 15101272277) (lf 15101272277)) (node (lf 140204310192311) (lf 8560036937906308562980) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 417827) (lf 963880282359513160) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 117659824472116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 1130531062167699512) (lf 942187) (lf 942187)) (node (lf 1157564759124345056) (lf 972885277557784644) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 11074084997) (lf 11074084997)) (node (lf 11745419407) (lf 9298167905236374257692) (lf 11745419407) (lf 11745419407)) (node (lf 59929625501773) (lf 131955623329876) (lf 59929625501773) (lf 59929625501773)) (node (lf 1925227) (lf 6789140484234552836104) (lf 1925227) (lf 1925227))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 819754091852234792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 1130511268005314572) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363561) (lf 7231862345302922264590) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416376981) (lf 123156241842206) (lf 12416376981) (lf 12416376981)) (node (lf 12953559197) (lf 8855446056262632734764) (lf 12953559197) (lf 12953559197)) (node (lf 2056403) (lf 1098963531296833558) (lf 2056403) (lf 2056403)) (node (lf 70926889558125) (lf 9002902910864219226148) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1368103) (lf 1080981565829988419) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 8855392018564662329398) (lf 14430052551) (lf 14430052551)) (node (lf 1925283) (lf 1130533261996294212) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 9002983994349209714758) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617434119) (lf 3178833) (lf 2617434119) (lf 2617434119)) (node (lf 3691421747) (lf 1135001672419213342) (lf 3691421747) (lf 3691421747)) (node (lf 1062962225558880396) (lf 9372081028500401651824) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110016824881924623630630956) (lf 8560172030501967134728) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 663565) (lf 3375485) (lf 663565) (lf 663565)) (node (lf 9076653869361651925142) (lf 954873077803057192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103366625961301253300994070) (lf 738675560569667598) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9224480056519836713138) (lf 8560181040999756775438) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253979) (lf 117653516083240) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 7896107279136445759534) (lf 4228243487) (lf 4228243487)) (node (lf 16980386013) (lf 1130531060825522212) (lf 16980386013) (lf 16980386013)) (node (lf 69826975227967) (lf 828753596270444582) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 31338833174537) (lf 1144052852273938499) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745223) (lf 9371864829330008408128) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 1130538759688732742) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 9003074085033454960744) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286739) (lf 3440941) (lf 286739) (lf 286739)) (node (lf 11068532865973856059428) (lf 94568469331996) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 110514274869385) (lf 7896161336625625464904) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1130533264412213352) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490004103) (lf 3318163) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025198314593222676) (lf 13422362654) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7584096337) (lf 1130512367248523272) (lf 7584096337) (lf 7584096337)) (node (lf 110621361578709332567834670) (lf 9445795890026731372552) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14295408787) (lf 810733699330375708) (lf 14295408787) (lf 14295408787)) (node (lf 417835) (lf 1080987063388209192) (lf 417835) (lf 417835)) (node (lf 12691792317210438565960) (lf 698140415546802196) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2023543) (lf 7305649325995941199894) (lf 2023543) (lf 2023543))) (node (node (lf 4362330141) (lf 12080930868) (lf 4362330141) (lf 4362330141)) (node (lf 614467) (lf 9297978767246163886132) (lf 614467) (lf 614467)) (node (lf 140752589652184) (lf 1071947981182058534) (lf 140752589652184) (lf 140752589652184)) (node (lf 70926889394241) (lf 9002902921859335503928) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 872488965) (lf 3473723) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 7896107269240841109532) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 123158993305676) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040680) (lf 1130538762775740532) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3020136461) (lf 3195245) (lf 3020136461) (lf 3020136461)) (node (lf 9002857884217955877012) (lf 1144037459110920222) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632900) (lf 1153059502443986952) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926084202601) (lf 1062926485121794060) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10256632915856606773254) (lf 10939072542) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056347) (lf 8265006130714777223212) (lf 2056347) (lf 2056347)) (node (lf 778333) (lf 1107970730417373204) (lf 778333) (lf 778333)) (node (lf 1144050111280234678) (lf 828752496758816804) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1466531) (lf 13422362691) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 131953475846196) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 1130537659237564472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563658807279808) (lf 1107993268392165444) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 138548935098396) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 9372081013107238862932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 8707601867903835865096) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961448981879698046982) (lf 3277173) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135802505339063) (lf 1008905279020367912) (lf 135802505339063) (lf 135802505339063)) (node (lf 9002984002601856041108) (lf 972862741059141644) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175177961) (lf 8560027918612425900046) (lf 16175177961) (lf 16175177961))) (node (node (lf 14564139159) (lf 1335326) (lf 14564139159) (lf 14564139159)) (node (lf 16980091061) (lf 131952938975276) (lf 16980091061) (lf 16980091061)) (node (lf 1126020867216195738) (lf 747687708499165220) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 114852675792889672121417788) (lf 1071946878650286116) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88859811120685952352403462) (lf 1080987066810892384) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909063) (lf 8855446061760190873654) (lf 15503909063) (lf 15503909063)) (node (lf 1876069) (lf 1107993268392067099) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 1044953867785797712) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 10134560903) (lf 10134560903)) (node (lf 12282388627) (lf 1144009971319816222) (lf 12282388627) (lf 12282388627)) (node (lf 13624729743) (lf 140754333728795) (lf 13624729743) (lf 13624729743)) (node (lf 139104127639725) (lf 7969885227341442498568) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1543675923) (lf 3473789) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 13422362664) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 828747553117241358) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724936101522781798484) (lf 8707908115977032499214) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1286173) (lf 1597480) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 116559910174766) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 1098968476816801819) (lf 14832803997) (lf 14832803997)) (node (lf 115457101795695841518534718) (lf 7305793449980110340134) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57728185999397) (lf 954848888546902044) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 9371900858127027437632) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 138004279394384) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 9445840980998586548332) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 1204357) (lf 1204357)) (node (lf 11611234469) (lf 7527082315773431414812) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906181) (lf 117661166649416) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 1108013062084804712) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573461) (lf 1080976068271767582) (lf 134702322573461) (lf 134702322573461)) (node (lf 102158438002440724053245970) (lf 1130522262853320712) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194343) (lf 8707502790911056789516) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295474325) (lf 918820090991370268) (lf 14295474325) (lf 14295474325)) (node (lf 1548459) (lf 16107044904) (lf 1548459) (lf 1548459)) (node (lf 1549291054346960968) (lf 882790749048438804) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 69826975162455) (lf 7969885235038023893014) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 6510092319) (lf 12214362166) (lf 6510092319) (lf 6510092319)) (node (lf 1663171) (lf 109963242962996) (lf 1663171) (lf 1663171)) (node (lf 17181712600) (lf 1130538757541249062) (lf 17181712600) (lf 17181712600)) (node (lf 141304359002305) (lf 9076861034940148318264) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852390) (lf 8855355975473992138780) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1679437) (lf 139651667968076) (lf 1679437) (lf 1679437)) (node (lf 13282160193960214593576) (lf 6051162634893771505672) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 112710479093899) (lf 3211631) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508519) (lf 16912449566) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307530437) (lf 1130484879725854732) (lf 119311307530437) (lf 119311307530437)) (node (lf 70926084186193) (lf 9003074034455920082956) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 12282159251) (lf 100066497314846) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 109962706092076) (lf 8389140541) (lf 8389140541)) (node (lf 778267) (lf 882790749182656534) (lf 778267) (lf 778267)) (node (lf 2056315) (lf 9445561718239270469668) (lf 2056315) (lf 2056315))) (node (node (lf 88255274414891845003001860) (lf 1080976073842098252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 105565330604086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 1130512371275055172) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 9003056050843736145988) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3408201) (lf 1105927) (lf 1105927)) (node (lf 16174817455) (lf 117653515862046) (lf 16174817455) (lf 16174817455)) (node (lf 100344827939109294114897932) (lf 139652339056726) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722712141) (lf 8560036922513145774088) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1006739465) (lf 3228023) (lf 1006739465) (lf 1006739465)) (node (lf 100617327796375) (lf 918834384642424872) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587159) (lf 1130533258238197772) (lf 48934106587159) (lf 48934106587159)) (node (lf 1990771) (lf 9076536752677232869390) (lf 1990771) (lf 1990771))) (node (node (lf 14564139145) (lf 139648916504606) (lf 14564139145) (lf 14564139145)) (node (lf 1564735) (lf 8264952088618760306734) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 882795697320525860) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 8560262117887677497380) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 819750800901554310) (lf 1144037461594194016) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 131953610063926) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 138001997496390) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 1099005860212703312) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579237) (lf 1080962874132037662) (lf 31339638579237) (lf 31339638579237)) (node (lf 15973564558) (lf 698139315229851656) (lf 15973564558) (lf 15973564558)) (node (lf 139104396091565) (lf 1044909887320621064) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423445291048) (lf 1008918473160097832) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 135804116164807) (lf 85221681266702) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936101521842143284) (lf 6125057704176870785044) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 85837127663780156267462668) (lf 1008913530458210348) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325167) (lf 9298167915131978907694) (lf 17114325167) (lf 17114325167)) (node (lf 6510338135) (lf 1130504672680280102) (lf 6510338135) (lf 6510338135)) (node (lf 1153061709118619838) (lf 1044926379995037734) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1400875) (lf 1134992876326076444) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 9298167925027583557696) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 138005084799056) (lf 15369543845) (lf 15369543845)) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 1204359) (lf 1204359)) (node (lf 12684992677) (lf 7527091322972686172188) (lf 12684992677) (lf 12684992677)) (node (lf 1044953874296258756) (lf 138551887888456) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577781927) (lf 1130534364192292972) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3309923) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025317) (lf 1008922871206674462) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 1130533257969762312) (lf 14430134419) (lf 14430134419)) (node (lf 17114718443) (lf 6789140486433576091660) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516339626117) (lf 1080953531236483100) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564843) (lf 8264925065921484406828) (lf 1564843) (lf 1564843)) (node (lf 123709622509769) (lf 1130522263658627092) (lf 123709622509769) (lf 123709622509769)) (node (lf 13798700558169410289718) (lf 9076861016248450646038) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 794689) (lf 12885426211) (lf 794689) (lf 794689)) (node (lf 55531042054213) (lf 9298077846437966217268) (lf 55531042054213) (lf 55531042054213)) (node (lf 827459) (lf 101165472284728) (lf 827459) (lf 827459)) (node (lf 141304224686305) (lf 7969885260326791331908) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 116558702215196) (lf 11745452199) (lf 11745452199)) (node (lf 59928551710733) (lf 8855446078252865290324) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080992019110461640) (lf 8707502788712033533960) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 774704907278172292) (lf 3342703) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 34638307581975) (lf 918828887084204072) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 1130494775330652172) (lf 119311307415701) (lf 119311307415701)) (node (lf 13577380161132188991568) (lf 6051207674188580175886) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14429905047) (lf 109955995164702) (lf 14429905047) (lf 14429905047)) (node (lf 8389107757) (lf 8265096202707324796972) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 972862741730230294) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 891802891542118436) (lf 2089211) (lf 2089211))) (node (node (lf 1026919682631049378) (lf 1144026463994478659) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027736550504451858498) (lf 9298059833138968330294) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892547) (lf 1130522266879852612) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 1044943972181082182) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 4764803079) (lf 4764803079)) (node (lf 131954281660588) (lf 963864884028997662) (lf 131954281660588) (lf 131954281660588)) (node (lf 121509793800333) (lf 139653010145376) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 8707691939896383438856) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435940873) (lf 3342711) (lf 5435940873) (lf 5435940873)) (node (lf 135802505322647) (lf 1008911876090232872) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426915254295) (lf 1130537656284774412) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 7969876223440722624526) (lf 16443662515) (lf 16443662515))) (node (node (lf 118759605059720) (lf 109964249595944) (lf 118759605059720) (lf 118759605059720)) (node (lf 8523358271) (lf 8265006131814288850990) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 90168208523300) (lf 8389369933) (lf 8389369933)) (node (lf 9335178535360133824700) (lf 9445795905419894161444) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8486322024707295297670) (lf 16912769148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 9298059838636526469184) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 1130531063107223622) (lf 7852564549) (lf 7852564549)) (node (lf 3162391) (lf 8707908156658962727000) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13356032135) (lf 3277145) (lf 13356032135) (lf 13356032135)) (node (lf 31339638464533) (lf 1008906378532012062) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 1130493675550572552) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167084) (lf 8560262102494514708488) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46732801187861) (lf 3506559) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 1144026463994478632) (lf 12416639157) (lf 12416639157)) (node (lf 972895731106496662) (lf 1130531059349127182) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139104664461525) (lf 7305739396888977145876) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 990878240020267148) (lf 1008901984982138926) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575609) (lf 139649654702126) (lf 12953575609) (lf 12953575609)) (node (lf 8523603999) (lf 91269867634726) (lf 8523603999) (lf 8523603999)) (node (lf 70927023841393) (lf 9445804913718660546598) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 11611234443) (lf 918820090991149084) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 9372026958916594040896) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 1130531064315183192) (lf 7047274567) (lf 7047274567)) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p29810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27401581af035a45dc1989179849644128bbc22502f2445a8bac67f0b861c0a8b9c38b0bbe129c1d35171906a214c86d50bb872a103c85d516f881e45aa8b6c13f207545ae0248092a2d31b6c2f985cca2cf12a41d35165a2aa455e8ab8132a2c717cc25e90bca0230e4c808516180b604cc001808ca2bf0b048a1515d906a22b4317515b87ae102c31985d51e7500be019802f1d4145661c683c30262455e158884ea2ab182427183c2a2a7447402f9151915602348a7c88f0f950bae30e807307a90ba6174831d05d545360219102a29701840c38130a293179c320514780c2025c008509f8342427a8a2c70304da1a1a8a1c1a3226d45060d182b703d207348658634a27f17242de913d89e60f5289dc1a303ce072c89cd0cf011944de3008067039944d60d180ef056a0734099913390060ac645d87e2855b0ac418a82aca2630f1c27e512f8ac6164281dc07f207544b62d7871b1136239446a512b8d321dca825c377209544a62fe85d30db218b445188e311a61c72893c1a9009a06f2892c42d08e91c363768a3e8e0f158c292c5250b211a1e38685b50e0d1a0e34385b30d05448e3cf8594a2431ce42af80b30a62198c109911f91de20464638810814b11e423980a501a944762ff8632a237228c47191199096437225dc4bb0a9d445e04e80bea22b1b6c2f98704a2270dcc17151118b9600aa80fd01f0661443e2d8910d8b661a92885c5ef08c21a1a7e9cfd31f9e1aa47e8500b84761cec8055109906a22b2883c6330f671ecc4514f718bfe18047b841b5834200e410581b4a20b027406a5103813a030a880c73f0e7a1eaa399c6db0e111cbe39785bd0e6543fe30f81dea1fb15942c850fb8b2243e629f8472a1ef0e4c2b18565077543d62b48590907b2404419c311107a20ca163c2c721e723ec40ec8e1103943c630b87710e5943be396872b05c213fa0c1c169030543b61b786a4a1d7027406050e982da05a4060449b89361b9a873c84d1197239446541ff835a07fc01550e58ee21eb2871c2b703991ece3d990e19096436a86fc0210b99437630690db871a0f0286cc38d00d60f0a86bc7f9119f22ec46750d584d20cc2869c0e901c63ab2868c1ab0c3617323dcc8050f7221441e250cfa01a1f12866c0f909de1282865d00d1145432642588e30f89431e1fe83e3191d43166d7827f1a59430e476887191c221c2860c6a3217f035423a50bd8726106485dc049077142e63728330a16f17343a086e10a9d42d602983b89487290c0c68aa8a167183c31e50b186b60df23a5c5570e9542be1c583a4a15b238c42550ab8a86153423250a9856e2b52853c1a103694296036807308e91d2e39c874aa14701fc23a46dd8e821b72850c38b0baa0fbc1d246dd8dba153a84fc27f0bae00f40db475d8baa0fcc31946ff85ee1ffc4718820819307f405180d4818b031400a80c88df31bfc37c85cc8a630cfc331874e88af1cfc1b8879d0eee185c1a485670eba1934849445388a614c422b509d8aa614342c550018abe1974800509b8e7e1e7484cc3710ef1425e62c877f18bd42562b8875ca1271cf43ad875d0db617b42e650918352011c2fa829f0385423e02983b4a11b0ddc3bd508b8bd20eca844c5d70369421e0d582d103b904063fd81010fbb1ee43ee508589e20f52841c4b90986153a840c61503b941fe0d5861503b541f62fd86af0c6941ee38f859d0c6541e61388330a0ef09a4172506f8fee208a004c2831ea10006004800120de0bda7f9cff3147202cc507477b8e7e1dea83ac8bb104941ce1c981a900aa00aa838c4990a9d41be0839069104541b62f7845d077541ae2b5854ea0cf419c319506991ca1f6245ac8e3116923463dc88d0a0cf1fdc45250658bee01541db5063911e211a830c87d0fef23943fb505f89aa144a82ec6db0e611ff607a83308f7b1ef43fe505b82da029a82cc245047e0cc282bc8a920ab22ec43f505385062e8a828c565085a1192827c61f03b941360d581de9feb15a47fa411b86a20602087c10f023600aa0c0c56f030140e60b49038a0971cfc3518778a09306ac31081dea06f05a481b5047908a411645d87daa0870e9443c86649163236445850418db61c0a81fc73d0eb940f64728840a07718840ee487991622364421487591ee21d2406c8eb10191efe3df8878a05f05a481750398ae640de1a381829fef15cc7fb50358b5e3fe67fc883ea05f15d481750338e7e1dd2818c84111ca2292817c355030540b6326867ea057231435d48f590362384476481791ea23dc40b50298bce1c142de863a8c8b16c439646438c8616c432248c591ea23dc46047c18f82231280cc33d2031409e7fd88e6a04b0c9412850238176060a810c1ad035e0cc280fc0f70055056e0ad829302bd405680a837c903323ac40c501d872e0e642a7501b8db61c1a7ffcfff0d7d40662b0865f0e9d405e0fe834b066140564748836a0270d3408a8ff0a02317cc1dc500f8fea403647187fe907724041be87c38f8620ea44cc7b3113216ba805d0070ed9402609d815ea00f23f440ac8c71029401611d88c1102723dc409500389321332800c6bb0e9e3ffe46188e991d623a23f5c8f70fd53ff647f87f3912e1fca7fdc8f711e93fe647188989fef05a405e8ff586a2060a7f9c0af01622cf20c0c169022e06027f8c1690301) (ReplayFast.packedGroup 6 0x1844306838d03463c448d684dd0786213442888e5111e226c42088bd234246f43968f3b23a617a431e5017a3be3d3430881e71e5e35846ae91ad202e0e0c1c3837f220a093412091bea02f477c7a68611013a0e340f38f2f1ac235741829105049609341208f4f0c92405c13186a70da63d5414d91bf8662410e37187790e590a6e1a6829b018a02fc7a88437009e1d1c8218f3aa02f184412a90170c861b8c2918730a35b35846ae82b3059a0b3c8cd91ad07060cc41209104a35b1844306838d0346096c131822f039e200440388e5106a226c42988bf23420f0c8e991aca25b46d40ed49aba3ae3cec1c58395082242148a483d50c82190c7a98f5109aa179436986030db23d347aa86490ec626ac89645a58b4a017402c92091e4916962d2913981c63a822d2d1fd1e7e48342d28f5323f23c9430581a322723c449058f49011a1f2c4478805039a0adc8df8f2ea273182c0d182c122720732905c613072a482a906c3951ac23574016803500623cec77d85e9081a0edc1dc845f08b612ea905c411227948267659207848e41fa902c5bf0b8200aa8fec05f0b4a3d4c8fc8f2523fa3c448bb920380be47e48ff8f24a3fb0e341609155235646568ca8850a3f341fc8dac2472301464623083b68b4b47e4792805d23223cfc8428f49236a169479791bf011946d61ca86111ac235740168035005e3cec2f4840d07aa0edc27b873388be116c2a745a5a10a3d2402e808d0f8e1f2c472888f1082201441391b500ba068c30881cd05ee169430382751e9e1ccc3648f3b239317a48e45191a3f23c9402e86110c1a47f47a4919101ba038c7658ea1011a000c01a91771e763c442f484dd22b22b7e31e8193032a1b4c882859704ae2b7a900c08d00623bea8ffd191011947f68fc8f2500ba46448d3808ca3f712b47a851f98c2235846ae81ab23f23cfc8428f4903b607748eb82d905c23cec788838b006a016c04687c711ca21043999173074e3d4425185e70db61c0c1a79058a10b0e543088411210947e60d5861100be077415982e11e2247e40468003234e3d2426e81330fc622ec42791f6a3f3017c3e6883510a647de7b891f59e9e47ce30290daa3e3162428a51ef8482086c0518206a3db0e4c20b84bd0c861c2484587030da60d3c84a51e38c7a190436986c9082e3d547a78f490ec6438426d885123c61c6a22cc4590a9d47ae02f90e0a3d31b7c19842dd85b20b7419851e7906a237a3bac5971eaa1dd42c4876318bd4796472889b0b5d478e44788dca3c317948e151df8bca18448e151dd83560772468c8d1108d476e47188d2a3b31d8c2cb858918bd475e309840d23ab17a432051af8db23d446b08417097a190c8d7870321161b4c14d90948543131c1508708a3a71d8435386c91e9e192434651d1909a43728d0c5b50dae18f42d786c92341473e2c48f54a39b179431e51cb83460174871c60b21c54726206863aa38f0b4c0ee51c5871600d41d351c38d9e18f28d2c3932349470636d87530e0546fe3e388e5108246fc577840d1e760e2c01a83a7095246f477d8f530582051c78851bd871646f28dfc05d03461f1c3e588e5111e210440281cd0b4a182c3038f531e9e46ec2068f3b237b00d41d3917309521ccc7a882a11df546ee3648642a36b0acc15a91b5237313ec78851b7840a0cc28dac613072a0f54398840d0db63cec7a891b3806a45ca399c035074e45cc2518f510bce1cca8d8c1871d9546be36b86d91ea2179c38451ad89aa1caa8d2c053234946ae0d1860d039946a630a9086a34f00b401a80311df63cec25f83930bd2469620b83b8a3471dc430681a3071a43c439785c309aa1a941e1822f10a246540e551a18c923d3a8c8c7cd22e320d442990dca1c30e3430484db07853dc6124907e8caf195c7b890e11c9601cc0388f3f1e4a0f9c7a481571e5e07a48b18f5100e23c940378f11233e054c77d511984ea0bda870c0dd07d63b2c03c8f3e9ee3015c8708e4b00e601bc038806d1e7e3c447928f711d96061c88c81e923263cba88cd11911c6228c31950e19e9a015c06e8ecb00ee01e403a8f251ee23cfc78881eb21c2238c45186310d4e1aa43598f4f1eaa45c48c8515da2ba201a8cfc2b505061bfc8a1519d8026008c2f984bd0771446e30082b52286432c8c346579e9a015c79d911b1c9600d41fb80dd1d9601dc03c80751e4a3dc479f8f1103d6454432b519b844a08641985133a07a213288dcf3b00ae01cc037807100da3dc47888f251d96446c001803f1df6061c89981511e5d45c68b88806a33320d4429513383460ad40f4812f2266073288dcf3b00e63cfc1ee806d1d9601c4792806f1e223dc47a68057223607a47979197830e464a8cac88f1009464e0ab81511e923bec26e80ef22b145f6428917d0c59446e1ee911b0caf068c1ee838b0c621a9c35486b31e9e3d548c88801100e239441a889b1082214c1d283c322aa195c26a8f530b5e185c3b886d70e5546460d181cd22be072c1598f53045e185c3b890f1231f170c352518d8452030c21b84611e7600d41d25189802600742e89188a317461c31991899e9a17541148f3b08c2030a8c3c5d10c654616725918380ea460606e8eca89df13bc2a7517fa2f618ca8bec88f115545ee85688a2a2ef00c477d80f3006a3cec1c9802f005a35846ae80dd1d96)) (q (ReplayFast.packedGroup 6 0x148429191590c8206548b88c109ff3184482e87311ea216d4320863d082e1b3c79d8f4d095a177c8d08ff9074d1a3e3088efb0c1a068c1c68d611aba0acc18082ff0536445c881826304b605bc2b986a70d921b3c1178ff11e9e3d340e783550c92200440388e5106a226c3ec8853117e040c1e1868f094613543b0901b0e563d442ec91a0a2e317a42f391fb1e7522ce4598e4a81573cfc055807100de01b47658057011e3c9430681a31e5e3c4415a838d0c8645c47a484dd07862144427888f117620143f181cf019a04d28b8cf251e5e3c4415a81531df6061c36480ef025e3d3c3f2919923e545961bc827505f50b7e26e82dea19f166486d40aba30a392c79f80ab1e210b7e1c682dea103138c15c9164815702ac0af42df83ce0b7a055cf2f00ae469c4598f2503ce023486780aa916701dc8c042df8c1a470c055c2b5235502167a580851c9602ac309841505be45240498f510296055c0a8804900863c447a48efb1e763a8484084d3a08e474a16fc613082a024c02286410bce22ca055cf4b010a392c055814b02ae134c049841b05bd134e0428e4b1e9602ac0a5815700920b7e8ea8f3a81573cfc055841d0836134c0a28f491e763bec8b88f250c1a01ac254920309b60b7c3088f52a4070e341e191fd9096238c43d851285bf3d2426a84db1ea6414c36d873105be47f2829cf491e763bec2548f2f1ea20ab42679052a3fb35842f386db0c7a1cac36486d30ef147e615983a4a2e30e340d5861503ba0acc1708f530c12136c8f144d39e5e3cfc0558f1109a610747a484dd00d20e348b88f250c1a0f0c425884f11c622ec43d87e3026a46460ca8514a2e33cbc78884d31e7e3d2426e8069232140d60c38aa489a70acc15a84d2815702ac788814d028a3d2477d80930092010c79d84a91df63a840b88d5d146246f460948b39df63cbc81a8f50874b01ac8b891aa8157024c0228efb01de010c75080491e7600b4034838d0c861a9c06c8ecb0d9e1b249038f4d1e9e3c9422685db0c92068c1d28847107e223c47188b30f6219a40558010a3ef06ac81d51e7860a1b6438f91e7100d40d61569034a10300b402491731e75134e79281ab2101133e267853d09a5478e254803f0a2621f444088e5111e210446e83a70b3a1c7a3bac06b0ee945c68b88806a3b3234437a51d59e9202147258f3f1e22475430684dd071a01a41e1884b11c621ec42688e50fb205448c98efb01de00fc25481030322143a8eacf3f1e923c4426e80691e960214725838d1e4a06ac30a81dd02a20acc1698efb1ea603bc8b251d3807603bc2548171020547461c983b8a38746541e151bd8ade05fa8dcc6110c7946b62a284fca32347dc903884f1d9622ec0c387e3026945e642088e500d64742871d1051d95410e0218092a06b0a0c5cb501f8c2a405e20d91d495bf00fc25480ef074e04cc41f88e30fbd02160428f4a8433475c79d4085810a086444fc6130b9e470c8eb889e8b4316842cc89ab856a073245ec4610775092e1c9804f2321086679f805f010a020c6b08d5d049647e479281e71e5e03740718ecb1d4202744d58f49117a3d4c87084db20862b7c4258f110b7e1704471887b23e23d5436983870c8609841318219084122f67a48f3f00be173c2cf85990b36358430891df0c7a3d3435386d30d9217647a78f510db622f478882d50e5a45e43bc49ab83ce3cbc79f805f135646b256fc05f0b9e16742cc91e123c6227e44f8f4c9357173c4d548bd89ba0f0c428888f220a22f41178690935718448ef86411e9a105c44fc5db1e75092e79f805f010a173c2ce85992406000c01791a704963d2479280dd22ee3b2c788904309ba3d4c8ac861115bd092e8d38f49006a3cec02f86150496478c7a94775a1c2465418245a5885a11da182c1a321c50b3676580d71d41092e308805f0356077415982e123ee3c44425884f09ba238c45d87c50fc64582112c2b7056a46e47a9415b908212a4472887d0a2d02160429138810f192433440858b4a021c6b091f91e4a068c0f38f2f044a184c8eb8f3b010a3d4c305815b1e920374765824b060a11c41c382cc84973d247a98d61049609347a7889f0c7a1b4c3ba489f8716179c2f28f511e9a1b648b986ab8c9240d2182cf491ea6358413084710da60b363b98f4f23b23d520adc613082226ac32186c91e9d02162d2822523ae3cec8fc8f2503ce3cbc04380850106477c8428f4d1e9246f4423888f113e201445e815b23010a6e16682cf2335056e3098d611aba056c1c1838706fe3d54882822f049a09047a783310c0e192435582cd0dc61a3c3b0872c82b7027484291d71e760e2c30981a3220a08bc125824d04823d3c30386492342073c15983050e620a6c27d815a844b16948fc8f2503ce3cbc0438085010635846ae8f3f01ba3b2c04e90171ea6410c78891d31e92438426d884b11c621ec8f88f550da60e1c32191bf04c6098421085bf0b82086611282190496013c80f51d39e7e46b67a99043029e3c42821c60d071a068c160915510a2223c40281cf045e441280bcf3f03ce3cbc041861123be3d3480b8f49235a46fc36986c92086095c8825043a3be3d347a7864903ce3cbc16a8611013a0e346b08305220a092c1209043053546fe31e86430bd2108214dcd611aba466c19882630d4e1b4c14d8f54a35b) (ReplayFast.packedGroup 6 0xffc0d5903b0eae0acc45c8f1111ab20d43e687e522c122e646f88ad00120acc1698f530bfa41ea042c05b0b5e0214007475783561d5a457c1ab20760b4c7a984df16192286068802a913f45dc046489d89ba0f0a42dc07d07a9202602e880903563c92404c05d00b63c94788875785a240ea302c5d322390a8636d85f30541180e30f91c68b5f00c40464407a0624472167c5fd22b507d688487cc81031a8c846400f81de04ca004cf4b0012003c1678e4b23ae02041eb81510c2645240fa84cf1e92190477d91710bca3d347a886431ac21b4c7aa874718961d5c2b38589188107d62d78081001e0b3c00482ef077a141c203885b112e20240fa45af9e9602041eb80090c26003c1678e4b0c8201cc0a88efb22e245248eb85af1e22482c44e45af9e9602041eb80090c26003c1678e4b0c82054477d91712292475c44e860300ce3d2c04083d70012184c1678e4b0c8217947a691d71e760e2c2da85cf22923d4432180730b5e4214302489d899e2c1a167c6030346003c7a580090c2602041eb8d612292475c32186411ea23cec35385cf0b6a179436486d307160fd47a68f4f1eaa3d243038649059e3d4c36c8763113916be30181a3001e3d2c00486131ac21b243698f4f059e181c3248f53039a1b6440385af106a228244dc07d24151a361ca807d09f60f52301cf25001e3d2c004861301020f5c8a48f5100fe06ac0ee82d31ea61b6415981db045e0e541ea84d50c861904353869d0bca3d3c7a686030c921a4445c88d911ae1c7a10cc067226902ae7a88f2f1df60ab426782831709003e346800f043202ac7a585e920a60114004808107ae1ee603980928d1b00247a5861301020f5c32042199e960024007807323ae086479d40ab9e960024309808107ae4522007ce4b0012455c0078f251e5e392c0f3805d03463d2c0048613072a02041eb83d509aa08943468f510f723d4c84284fb1e923c441fa8f3b0bd202ac35386c90da61b3c7a78f551e9a181c32487470bb2073489a88011df6239402988af076e10dc33247b983ce017430591e68d1b002404083d71e96184c1ca83d51e5e003c792822509aa392c0f3805d034635846ae85e70c761a9c36486d30d9e3d3c7aa8f4d0c0e19240e68807106a22fc348868d04661d8c7658f5308de421427d84f71e923c442a783f5226a3cec77d84c32169003e004808107ae3d2c309807f001e407c79d86410bce0864829845b808a024a10ccf4b01020f5c00486130c82179c7a8839507aa3cbc0a98efb055a0a0c256851d1745003e725800f1e9200247a5808107ea0862007cf4b001201fc797861301020f5c1ca83d509aa42149058f531e220ae402d889f1ee2475c32191491e9e3cec3678f5107163d3436c86030c921c7c46a88df11ca20d444d87e50b5e003c09941cf8d9218fa004c00900ae3cfc1c68f4b08b6392c037807100da3c447928ecb034618340e7860f0c223d3c7a9823309c60b043dc41cf81023d2c22d8e4b039e3cfc80b8f3b07b646960ab8f488c0b0b047a941cf8012116c72580711e4a01bc7888f2f056a3cfc004845b1c9601c4792860d034601b4765805701020f5c7a586430d4e1b243678f4f1e9a08cc32491a5039d116e00480571e7e02041eb8f4b07d20f7c7a48f3b233a20a47a88efb08b618543088f251ea6469c3028f2ea34f0a0c1e2519991ca22ba3dcc7b9039d465e216854ea30b177c25686f4878b079c15b86ff0609002679f838d01023d2c00491851e920fa41ed91991c963cec792901700d61834308814b02a23d4c7888efb09b603bc16081330fc622ec42783c4a30b02043028f3b07be055c72546059e9602041eb86430d923d3c3678f4d0c9218143698f550d4e0e346b083930bd219042de86150c2247b47928f531ea2068c3b191af0bb222762d7889d0d1a236445c40099e7e02041eb80091e920fa41ed8e4b22d63cea004cf3f230a3cbc04083d71e9635840048e4b0c861b4c36486cf1eaa3d348d386110c8245247a8874702a63bec156917105062e8c8cb8bb2a34f05347aa8f4f1ea61d8c7978f25056e3584174877317b5002679f80811e960f7c79d8829001246028d2c691100e20d445f48298bd220a2004cf3f230a3c947a5808107be3cec2f48f2f03ce469c03583d71df6116c2e086111ea60c1440088e50fb244e41c9804f013a0ee401584a3097a03b4004810688b73cfc7a5808107be3cec2f483d70c761b2489c8393009e0edc22d8472a3431e642ca400d801a04ba8ccc0811e960fa41ed8e4b203e3cea8c2cf4b0c2a02041eb92070c823b2c2f48f3b07be392c049804301b23a82414c4bf23491f2647b8829062102163f188bb0f91020604291850101465e2b68756859f13c4398872b059e1de28c2c0731c96455e03c91808157184c8e44081810a015c7a58f3f01560204037807100da3c447928ecb0c1a465a80dc0ef095200fc0834ff98956144a040cf4b01020212608c5bb0c791a3e36d872a8103392c8c18f3f11663c9430681a31c9602ac1c6805700263c44040868f1e9213741e188511096223c471880510f630447a982c123e2073c7aa822f070e1b4c1304c119e9218448df86d323e23d52347cf11071a469c0aa8efb01de038c750868f1ea6138c8aa82c122ad1a3e0aa8efb01de18340d1838d0c221a3c7fc84d50a3a))) (q (q (ReplayFast.packedGroup 6 0x26ac04280ef1ea63c941598131035601fc87f8247236107d61678f491c9600240ef84d50c4a3cfc213838d0bfe017c1e1845f10a2212c79d888f11c622ac3e28633230e02342e78f4d049600ba0efc1df05be051c0fa445d89b6305a0fac1f51ea60b7c0ef82cf1e92392c77d845d1e7e1d5c792805d0012392c1678f491df607d47a985fd08be3cec2d787cd106a22b431985cf230e3d3431a86a70ba63d443368ea101c6392a336c0090452118480f86810ea619347aa907d1e9d117602f90e1219216ba0fac2df03be07d40a38efa83eb077c16f82d51c96002422e8f3f0c3a01f482e90871ea23c942e9860100ba18cc0fa85ae88bb017c80b85ae85bf0b3c7a48e4b00123c4402d845d1e4a0b7c7a984df05822e1216fcf110d66392c1678f4903be016c22e8f2505be0234017802d000e16bc77d80090c02117c79d861d0cda2294472884120a6002478886b30c3a077c22e8f250c02392c1678f4900b6117c79d82df0b5e3bec046802d005e19b445188e30ffe068c0e5822f1c960374871466d872600248c580270cd91ace1678f490012189479f842709ba305a16fc0090c021f343e58835111e22b4402863322be174c7a982df1ea111761678f4903be002431288af1e7e109c26e8ae885bf002416f8f250c021f343e58835111e214c40291430566417430e8f3f06f30e3444e42df8c3e0b4c82e41df859e392c0048f2f05be0e54359807d03be3c94300805d08ba0de47a9861d0e390de6725805d0012180418282b72282201c3ff86a7106a238c45687c51042461c04682f906f23d3238ec0091e92117c79d871d1156223c3e5889e8e3b25b4336445f806a45443ae445d859e05820efc2df0d6601f41ca82cf1c96002431281ab0c420f54214871d00b23b2c0ef8efb01e6014c015809d2271077e35982df0c4201f40d58e4b0e3a0164765824703be0b5c16d82b3072a11c47a7846f0012209c7a985fd0c4a0b3c1ea84291e5e35846ae800108ba22a445d882505ee0a0c0718f511d4217cc872804f08be0eea22ec0091ac2357431991870c6a41f42e98f4d0d4e3d547a8918d0ea64394198845d044e1a0a000cd611aba128c000828321063d4238ec6b31c96235400488271ea617f431282cf05be1acc03e83950c420f542148e4b0f9a20d445688df0c66461c31a859d0ba63d343538f510e3a3d3c83e8f550ea6407c89c471d8356092432681df0d4a0acc3b0871ca1cb1b742a780f90941407e114910a904f002431282cf05be1acc03e83950c420f5421481ab1c963cbc85a9135048e3d3c76585fb00b2209c44f46b3859e3d247258f2f00123c4402d8f711ea61acc7928601056a26ac88d88070ffe3d3441a88e3115a1f144108635011a0be43538379805e0de411482629ee3137c87246b385be01fc7258f1100b61acc046802f1c9603747658b67848e4412359c0090c4a0b3c16f807f072a18841ea842903563cbc3e68835115a209c2cc85fb0c6e3d3c353824921fe1acc26248278f96223c41387cd106a22b40048633230e173c2e98f4d1ea21b6c8b4864d1e9e41f47aa87530e62407c38246b380121c8c3b8869f1eaa434435985ef1e9913168c7872a8977131425d466d80a6002431991870b9e174c7a68f510db6131c8b483bb0cda1c0a16fce4b1e5e3cfc02f82df1e22405c46ac08d230645da16fce4b1e7e017c16780090c4a109c7a482df09ba3c948ac8b67048e4462167ce4b00123dc416784d509e213cc7a98f1111aa462615982c123ee3c92872c2b911ab235446bc5fd11ad0b3e7b88e4b21ca20241675161834608cc0e542cf859e3c440a790e4874f0e2c1d342cfa1ca392c8b08f7100121f343e58835111e22b440282cf1e4a18048af91431ea60acc30e905d1ea2174c31942cf8f9a20d445690e51ee20e5400481ab00fe18841ea903b05a60b3a872d0e51c96456e02e8f2500ae0164765824701c6441475050e580123cbc8c48f530bfa3dc487286211e4a0c144038835115a456c57751899c96462402e805b00b23c947888ecb048e42d28c4cf710c3a43968728f71072a392c004808d006a00c40178f3b1df6102c25f908f07aa11848c48656a1cb3dc41ca8e4b00121f34872883500ae017402d8059115a3c947888ecb0c42091c1ea90b5059d43967b8839500121f343e58835111e22b440290e500fa46bc7a985fd060a456c792862107a946be004861d0d1a456c2fd86011e9e44d479241cd83460732872c7cb111e20143e68835115a3dc41ca80091e2226ac792807f0c4243941ea82cf859e3d4a4d5c1a30c0226aa872cf710c3a1f2c44788270f9a20d44568395001201fc1ea915b0b3217ec31b8f4f0492412415982f90d4e0de4295837b21ca3d528c6c64f23dd456611780090bfe0e34725805f0786212c47187c5109a2394420808d005a000c017915922e3414c06690e2a2c305549004f719e7e392c7b88851111e22ac8b091389ee3392c02f8f70a2c30024302911d1ea2175479d84bd117b013c45e515783ae186c1238478a26b092485a5119849211e2884c7710e5542d603d81ab05c243fa83dc24923e9414e7258009003a46248c68656917b0e4c00485ff223a461c2e788bd1e99407e1599118a02f1f3441a88531ee300247a5c5ff21b52e1630081a3039a201c41a88d7915a237c83d48b98012) (ReplayFast.packedGroup 6 0x238c43d8515109e22ec3f181511e5e3d4c15c81950269041e0178153014f002479f810707ce029c2ff838d005e052c78884dd23260f0c42588e310f646420fac42d08d104c630b9108820f00bc8d280a79e7e07d40538f2500123cbc0f48f4907ce3bec16680090bfe3bec7a483e703d20f0479d87751ea617cc36d81070c6a461c3538f4d05f604c445d882510fe145c2c085891eaa1d4c38291650f5d0bee0048f4907ce17fc8c38f4d005e3bec1e08f3b00920e4c6ae84a3117a41b4750817f02e22812083c009020e3d22166cf510c0a0a0c25588a91176209443f82fb033e145a083c3e70bfe1eca053cf3f03ea00247978f4907ce3bec2ff838d005e06ac03880a71e2203bc26e82cd07863d4c427861f11761f8c00782b303b9029e017807103563cfc0fa80091e920f9c77d85ff1ac235741658f5309b64384428884b111e238c45588dd10f6144c8f884a3095612a47aa8f511e7617cc1c980490776041c15982db05ae04dc38f802b0b3a1b5c31686a7014e098412e838503fe0cc2053c431072606ac0e98249047e091c2e680a708c21942083c02f00e206ac08343c1807e1d74818871c83eb3cbc77d80091e7e00bc0fa83d707ba3cec8b18f51029a3c441e08f2508b307a48cf43c1805e01241dcc071012507d601781f5029a3c4216fc1e9060a0b3e8658632859706ac170904e83eb3cbc77d8f3f005e03bc1668f5303ea3c9403882ca83eb00240f481f485973cfc30f82ca859b0e3484042cb835607740ed82b3048e41ec765884f030e22ec3f1812e854345ec31841f5801200bc4d5919f100e3d4441a9163115a3cec2ea911c826300242ff838d109e0f02017c0091c9600bc0f98f2f0262017c4048f3e8263392c004802f03d63c9409881ab00fe1884896413180123cfc2ff838d1c960fac09884d507862134472884103ea392c004802f03d63c948c081ab048e076c052c61b014907d60048e4b005e07ac792801300ee414c166413182620024725802f03d63c9403d81ab03e63cbc16891b503ad04c67258009005e07ac79288b31e2200247258f3f07d600bc0f58f2503e63cbc31280ed1ea6138c0988427182d077e21684728263392c004802f03e63cbc09881551df504c60048e4b005e07ac79288b31c9603bc0048f3f07d60e3401781eb1e4a06ac0f98f2f01da3d4c8aa84e3109e22ec3f181330566041e8ab81dc81db06ac301402f9c96002401783d707ee0fac1ff8f3b1e7e3d241c980ed00ae017402d8f251e22188489e40ed9c96002401783ff1e9203b40aa80ed1c96002401783ff1e92053c7258efb006203b4004802f07ee3cec1c983ff1e920fac79f8d5d1e2203bc08384d509e213b47a9918902661f8c45d880322863c940d5807f0c4240ec0ed82cb048e092407d8ecb08ee035c21a8ea1009e00aa083c0091c9600bc1ff8f4907d63cfc1fb8f3b07ae041c0048e4b005e0fac79f83d707ee3cec1ff8f4902623d4c2fe839307aa16c431086191e4a3d3c0d1915f1002201c47288350f6a22b445f81df0c5e166c2cf8691002208bc119809501aa3b2a0efc0091c960fdc79d83d70d523d34125913882630e4c004861d07aa041e03c919d1d963d442e9865701ae17bc1258ea081db392c004802f07ee3cec1c983ff1e920fac79f83d7020e12fc02983b90b6203b478884f310b503b67258009005e0fdc79d839307fe3d2408384bf07ae014c1dc85f31ea2423c1f58f3f1e5e35846ae813109aa13c42768f530bfa0ae436c871f11a6237c471883510421f9421682f70266153c13a80ed0ae6048a098ce4b001200bc1fb8f3b07260ffc7a48107097e0f5c02983b90bde16c42e783eb1e7e195c1ea4107805e0f5c725800907ee3cec1f58f3f07fe3d2479783931ac2357477d815909e601f41ea913f0b6218743108f531e4a0f148d382751ea212f41d9870b085a15c4872408591d621ba017ce4b020e3c9402e8009020e3c9430081f5072a077c1678f491c96021477d802f1e2213e422c845f001100be0428efb1c960b3c7a482df020e3c94004860108be3cec09886330c6a461c2e785d30d4e3d347a8866d005e02343e5888f100a457c1508f528263021477d80091c960b3c7a481df020e3c94300845f1e76014c0d184d5114a228c45588e511c6223c42087df0ffe1f2c0e5808d045e001c001802f22e204c2042ce4b059e3d240ef82df03ea041c79280090c0213542d787cd106a220c45688df0a2a18cc31a85810b3a1a9c0428f1109f63d4c38d87610f0a3d541c387ac810b392c1678f4903be041c79280090b5e1f3441a84d511063fe47a887cb111e201428a915f1ea602148e7410783ea0b7c0ef84d5059e3d2445c8e4a810b1b6c00480310b5e021407787c70f9a0acc472883521e221043ec88ad1e9e17ec38e8f3b020e3d342e886a90c61041e2f991c10ea6128c88a8275020d1c761c585d522cd0b7e725915b03ea0e541678f491c9600240ef82df0e3a13e427d8f530bfa117c22ccf3b08b222ac44787cb11a9116602980091ac2357431991870b9e174c7a68f51098e0eec83684588e3b0b3c0af42df9e5e07d4725800903be135477d85af0f9a1f2c41a888f100a0b7c27d8f53060a235c359cf25056647da16fc1df09aa0b3c7a48e4b1e5e002477d85af0f8a238c3ef87cb111e20140fa8f111ee2)) (q (ReplayFast.packedGroup 6 0x463d880108c0b1edc00846038f7600422eec7530bda45d22d6c5c30cfd167e03291f28a27146489744d980fa44fa26bc06b23550bae1ca82ea89a70fa48f5449b8e82126a0dac5dd03690e661cc90cc89871cfc89544bb80d6437225cc73d212912860f7909e87ab0e4c84743c18e7e42621dfc39321150eee03d9086876f05a47fa40fb82d603ea1dac7410dcd081e0d6820687671cfc3b942fb8e7e1dda170c73f0ef1076e0d581da83b306ac0ec417d82d205f20bfc16902fd06160b48184838b06a40e241c38352070a0dfc1a9037d07060d481c083af06ac0eb42df87260ed2165c39307750afe3a1865085771cf43ad42738e7a1d62122c39507a9089e0d78272844b0e6425041bd835206f20bac73d0ebd05ce1c983b682df0e4c1d9413580f60b2a099c61d0d1904be03d91a881f301dc90340ab80fe4122053c39320c90296032806b1d8500be192831f05c900362ff838d22fe0efa000c0011e7e029c0358f2500ca3b2c017800d00de040c12380a4801301bc0494001801a02ac017806f072a000431083d5035645b2000c0ab00020024797802f02960032004c0091e4902661f983c08013089400684f31e92357401780091ac2051409f80f9025e3cec1f9809881f33bec1778f51055a0a0c5c64001805e0034000814d1e910006055802f001a01bc1ca83d50c3216c40048f2500020fcc79d8049076e10b423b802f001a01bc1ca83d50b6201241db842d217615ac2e08d5d1ac204bc2a784bb1ea203e477d802b013a3a840a58f2f055a46f4141817114350006055802f001a0e541758f53001218040008ecb00c6052c797813305bd0006055802f001a01bc1ca83d50b620bac7a980090c0211bc099814b1e5e0adc16f800903d20034017814501323bec79d8001217504ce6ae802f001235842e985d51ea204bc79d40ab805e00340a2802f08263d240998f250c4204d4004840f1e760f5c77d84a90b5e2104472887d0a2613540b78f491e763bec254800d005e00242fe85fb1ea63d3c0ee90b505c21a8c05586db0e6905be00485af108e223c455862103561754017800d00de35746b0862d2076076c16b824920b2089c7a741358d6604ce017840f1e76104c7a483d701330024300800d005e05140a58efb1e5e07a41e0400d805e0264788800d00d2018479f8ecb0c42040e03881ab048e076a067c4350a9d025629f8476801b029c04c8621005e01c41ca80cf001a0f5c1ea84d51e5e06ac7888d5d0012040c7a4858909da054c7a98efb0bfa0ae407781330fc21f9447288350f6a237c09a871f0b5a1b647a891631e7600fc008809502de00ac0218ea103b6025c1238eca82df03ec13791f6825f01241ca85f321760edc26184b9232d040e01780cf001a00241f98f3b009202641eb83b8819f00bc8d28099005e06ac78880cf00d23cfc81d82b300e2002c0ee8f5309be054477d82fb012600242fe802f07ae103c8f18f3a819f026401781ab014e40ec159807103ba3d4c78884df0012054477d824522de3cea04ccf111e4a033c0048067014e00bc269840f1e760e2c1eb859f1e92068c6af8d5b02a2024477d80ef095216bc01f8847107e211444788e3117622ac3d887df0fb600448e98103012a3a840b7817502e602fc04c8ecb025e08a47a6412f80ce029c0048601001200bc2078f3b0baa0f5c2388f4f01371aa4316409980ce061c8a5809b013204bc26c84d705760afc22fc53b0622117c44644d38b3e3d2401781511df60bec03387b9014d0bee017804900860bec79d84d31d410bee0178009005a012479d83f30e3909161c585d507e62b7a09ac5ab0e3d033e7888f2500ce029c0048f2f001a07a415a83d722861ffc40188e3117620843f182451e920be406781930269033e1ca80cf005d09167888f251e5e0ad400481e92286200c45d87e30ffe238c4108067005e0be40a98efb01de064c097400d85f63d2478880a7072a00bc0048f2f001a3c940d1860103d20ad489b8807106a220c456875d0c663cec2e7840f2176128c28980cf89aa137c1758f52801b3c4401780a700e606ac31081db048e3b2c0068187151d00360d580a70c4200bc03981db048e3b2c122822f20760acc17d8f491e220e54048840f1e7600347a982e709be09bc0158095030e04d43f188bb0fa2033a006c0090baa06ac0538621005e01cc0ed82491e9e17ec1238ecb047e08bc81d82b31e2235846ae82dd044e18b445188e3030e0032113c0090d4e1aa43578f4d1eaa089c1c28262801b1f3c3ef800d019d16be01f871c85f70bec2cfc157005d0bee004802f014e16247a985fd08260bec7888073072a3cbc16f82b91e4a06ac31083d509aa054c81d81db1df60924122824701de11dc1738ecb026610d413787e10fca00ac4728835005a012402187b511be3cec750871f071616b48a3458988260e5427882ea89f314fc23a424b8bde092a22fc89710610bee01780090ba617547a891631e75077603880ec820f20d440340a7814e002479f85ff071a00bc0838f4907ce05440a28f2f1e2213741e18851111e20140ee8f25059b07a44d541dd805e01c40d580091e7e17fc1c681071e920f9c05381451e2213741e1884f11761f8c166861f03ba076c1598247236204d2166c02f020e3d240048f3f07ce029c0a28f1109ba17fc1c683c31096) (ReplayFast.packedGroup 6 0x1b4022809307ae05141d68f1f1f76103c20d8fdd1f9a21a47f443ad80da12447f480f91efa024c20a841d1f9a3f8c1d687d9107e0e8c78581451e3e140c26e859b05de0ba415a8ad8874700fc25483a3074e10dc2f1914d04423d72401c5f90c02040c7be449184c20eb62358fdc84c3200c7ee8491013a010c036809307ae0eb47ae85d704c23eec2078fcd0bfe18c445187d91efa1f8e12380d484c30eb47ae806d0086024c1eb88031fba124413087e31efa17e408143ad80da010c04983d710063f7404e8221018607042d883ad02063eec1308f7c9007027402188031eba088489380c3017e218e08a834d108315cc7f8480380da07945b38f7c8fc701042eb8631114a40f43fb90af214e10dc104914c8b3705447cb449180da1242130c60104c211ac049859b092220c22cdc8a5114640f480687d91f9a104c7f185af1e1605440a28f97059a3c7a248c6b11fd60934882446b81ce3ae2130c047008a010c7ae8f0b1d72206c0bc88490d621ae43de8feb1fde128412682611f2d119e30081eb0395101e233853f08d50dee2ea84071035093e127861b20990bae12787e282f3210440d40a580020bac1eb80a500e222046738ce910ce3b242098415081e18847668ecf1d8e175445f8ebf23ee076c11788030b0e1f9411f8ed306f617ec358815d0c5a166c24888a9086e110c82a8ed110c608a426f80c502f23b5a45fc40f1d8e105476784131d9a0f5c2c388be86f301a41bc46e78db245cc38f86e7108922fe766814502b63af210ec21d0c9e081a45ec8110cad22ee13482a69173187c0ed4205840a1732459d0310b3122be07d802a915b2294316489f8a9a11d2263c4c70595219e05280710fca0ef423c46d78b7619f22cdc5fb0b35081e04f820682f305e416e459b90ce1b5c45a88a70d22166c316489da06218b243dc60f0bca1b0431e48658ae6212a31bc443214102961758637082a22047618ec9014a183417584151d92107476683d7000221ec75f84dd10c921ee00082eb083a3b342c3841b1d8e105476483d7028a3af401f84a90a2e21f443d903d215a433c1d348978d9242ca445c22f04b91d762b2858e8c6f0bac000875d0c6e22047618ecf1d9a3b2441384191d8e17541eb88031116223c316911d1da21a9c35c81e904523b643ba8ec4912b08a4362825c84c30e1c36582608eeb0e1c13146378eba22047618ecf1d92209c05282eb07ae00042c387751d7e137431b477580020bac1eb814b1d8a07a43ba488f8ba21ad4316475d8eba223600080e11d851d76175840f08260f5c00088811d9e3b34763875d1d8a0dee0a8837b1d791d7630081e90eba02644518ebd201a051475f82cd80ce0b321bdc58702b7056c2d742f986f60be2150d0db0d620a823bad1f90eea222e45187d9a15a12ea3bac7751dae166435386b10d723b4c3ec8ed8911317fc86d85d522fd221e2b28462910b44cc40dc03b1035220e36d813090d7177c1d34853897e4742423c5e902e5209e300860d1e851f46308864085d71f4444082eb108e209c428804307723afc7618ec902ae3b144298ecf237611e2429c2b503d20e92425c3471fe11f4617588811d92211c75f8ecd09ba209c43546378786213c82a851485d7209c423800100e60bac3ed87df105e18dc0ab80e11d7e3b1476b8ecf1d863b4c03387d0905702840604637908e209c44086371d99209e000882710560004070884a905b1b1c31d482b80e61f6c070882a904f211c00088811d7e209c429882c904f01cc3ed87df104e3b3c761815302ae458c75e8ec508b23b52347c6110d1d2206070800090ff12a4603486f80e21f92435c0010b0e13e460a486980d213742ff88658786213c82a88638b0e145231bcebf05d63b5c26f8c168c6b180c45645998c6e166431a485f898e404242dc6d30c85216603987da90a717a40e78478886310c482d485190060002425cec907b23b1a423c0010012010c4014841a06220c241ac8310baa00fc452903d074d20c62ea8630905f1864122482d9d9e0f8c764482b9d9e0fbc76348279d9a0fe47674825a32a135a40dc4452141041e08384ba9013161c57548078ad205fa401c0e101ce3a42083c853020e072a3ffc6c70c85025604a85908fcb09243f1c61b03b51f4635887d08fc310d423b47df8c4209123edc613048913e627c85908fb3185c8d147d58c3e43ba3e8c60122811f3e02e913a8f9b0fac8a947cb8e724002262c61709890f1602e83c48f8b07a488d47bb867e44820e7c60f039d168603385a08f6f0e348aa41a183424222298c7390a61115e22b909a8f6b15cc81147518e721d420dbc1a1036d05de0b2817687430e2c1d043a387160e8a1d4c38b0751062e0b3818a87870e341e141cb8346072a3b4c73b0ed11dbe39d876e8ed71cec3b547b38e7240623a6c7390e991d3e39c874e8edb1cec3b645af87e616ba346c8970d191ec644b88948ef3225c4324603906a180a3bbc8350f99181644786048ee7223c440475f911e21423adc8c710c51d6646388588e3b231c3ea471b91c2206a336c8eb0cd9194647586508e1723ac42f46af91ee1aba373c8bb11b51b5e46c8868892f238c24b401191c6004229dc8890a751ace445853a8d5f221429d468d911a14ea336c8870a75125e4358496862320b41884657905e0c42328c82b0621)))) (q (q (q (ReplayFast.packedGroup 6 0x28c41a38ebf1fe202a407e8115172e422c5774feb8ad23d3260fca8f183e06347f54c1f85262a3c3538c1f0f460634518912d06920aec2f6816903023fc408a834921c61c2421686dc9fd715a47f5512d869240fa895c7a3183d448629e8590a23714f42804ffd8afe0dac38c8ffca2330d0c1818388a07740ec476510b8d1644261b5857f0ed943fe1b88797071110d621a905aa1e704540be50ef89063c42872c5f10381438e3d182bb207e43762f68d5f9abe1a02867c7a3207d43362de918ea197157c3a750c98dc2089285ac569212942c688f874ea13f1b8c712509b8ace1e8c2ca4ffd825a1dbc7fe818aa1333bec60e50958f3a1652847c7c91016083a845c33904ce0bcc0d98287209e0852605c5f1037d195e0e4836302ce0c4432b881d102a302a844c5690b29421e2b291a09d9f158c7675083868e03f40be5081868e0e22826c65f067e1ecc057904ca0fb17d42f88174a0f707e4109506f8cc6157c3a8506d86aa40fa833c55f0a6141962168462a0a70d540c0504f8e36203a826d11f0429412637688f4a07721c4259502b83a2444a811c2f52161407e19d86ed0e990a4e1498a8e9e173c4435d85351e16230a80cc68b0f953e5e2b383530f2a0dd481f82fb05c219bc7cb4f2586a63c9280bc77d0b2d400617a837c9ff31a2c3b64ff58bde47427f7d0150e993fae2b38a328ef31de42274fe9a1e61daa7eec5691fb93f8e32e844e9fbb0edc7f8804b016a042c01548f5867623d43a64fcd903a1fba792c5671e493eee30d81d885270a4c0c98bdc9f2f185c8494f258f3e3c92605c2c3030e08d2149cf5318163d341a281691d7e15a41498ff09817302c6104f7d868a1e5c7b8d02f0aea08a481f4f5d822a0aaa605cc0b1ea53d561e785cc858b07241624f53832a30627a8c5210b25302e6058f4c9e9f14842c84f4d831a28c27a4c5270b213cfe3458f109e770f4409e85029e5f08940bd4c0b8ad20d1475f8ff704b2094c1148f2f207e307460f877f18153cbe60e87a30efa307c605c57f06d62da4066868b0eda23f440a823b0612302c14dc4870f950a4e1a2873f06e21e748cd82fb07121b8c07a82930536089a40fc815103d3bee2b48efa9e4b19dc81f4f1f91e21ec42c54f11a0561db2785c70b08a93bee3d285949de71b7438448f591ea0a2a090c1211fe129363318a4c9db315a44254ed38e321daa768c2670f911ace359844e9d9f14642c947798ef223c2766c5f5037d3b2e26086869d8f01440de4ec38bd606fa75fc569206d3af60df81bd0b62004c0ed4eb98ad2060a750c36d06020e22748c05d07d2183404690c907853a3602381c090b3105442c48db91c20a0446d417b8096048c0b4817b0a9d392e30681ca88bf125422f4e2581ea089a127c077049d388e11d88150cad21ae256886a85d701dc17548978bd6225a6b0c6010c65357e2e187089abb1f244058212806300c41fa87dc9ab701340e04ae98bee2ba2475c05111d51b7e36f822699d301442fa82a50385305e43b84e4982b013c16f48538816214a603c5f700aa0b2a2d9c5c30b661c225c2c4f308161f7a5b3c29f03852ba602a91d095bf13b42a749ab8466119a4b6c4bf07a90a862fd82a090bf014c42f46b38eb61aca47bc46f0a9d23ae2f588e5853a070a470c28111c1238e2f190ae91c317840db442f885e0afa46fc6130c7d237613482e691b741bc17b48d98bd2105c32048d7856a2b52056cfdd015a03a474648d58c2610348a448d38c26104432048c78c42076a45fd0af206218c2442c067056a0732434c0691111219e438853a909b17d40e1482d8bd61054309864081f704e407d48038bd607023fcc7f7114a18c23dec8490f7a06da3eec4a9074d166e307882c89bb17dc0e144918bee0702235c22103810de61bc84dd23f90eb602381bc8747175c83340ad815a3f72130c0730203105404940ad815a038477940ad80da02b47dd886709223fa2056c10107ae02b47cb846b1efa05440ab814b1e163f8c78f83a3109a0eb4422904523a63ae41308fe9082a3f343068378875b02b47cb81511e16055c7f184a9007e04041eb85af074e3fa42f183ad1eb90e8e0568f9702963c7c0ab8fe302a23c2c08083d7207a41a41d191d31d7111ae0568f9702020f5c03680f90206091c7f4862103ae17547e682b305a23c7c034838b02a2055c7858fe309ba2b7a056c10107ae02b40368e251c46166c7ae8047075a3fa4130880303d23ae47be8103048e16c431081d70382070c7e68269043e085c19882db1e3e01a486d88851fb90eb602385eb1fba0704110846a87530ea44224101815a01b4049802d008e01140218f5d1e163ae42f18101075a3e5c2cdc1ef03c23fa407c8f7c875b055c0a58fe31e3e12a48e99047074d040603680ad0126011c7ae81011fd203e47be81e11f2e055c7f183ed1fb904060f783f31f2e055c7f140ad80da02b40808fbb009210640494101815a0eb40168047008a010c7ae8f0b1d72178c0ab814d1f2e3c7c13f817101de04040db40ad80da3f8c2cd8f0b09223fa407c8f7d10ce3eec01f84a9075a011c0218f5d1d72178c0568f9704fe06dc3fc83a9a08a05c408440ad8bc612a401f838b0346052c78f80ef00ce474c3eb87dd208a00443fd8845214e02b41d443ad80da024c1eb83ac90cf012420d80928b37) (ReplayFast.packedGroup 6 0x241470e893d1b4a032c2a684770bca15340e74c9d845202fa0e7c1cf082a11d24a4c5f104560702489c41d02d605a42a1816d0b22355c48e802b122625224a3cd6503c2361a49ec93d03de07a46a7493d9aa607946ba49058a92055c0a58cd5128e06ac076919f0a02327448287df1bb124160d5816b02d205b40489175005647741808913127a06644824913831a064c4894d5782d227aa64ec1570296152407685010a9a21648c949478296055c2a4918d128e179420a918f10b1251e66a918d072a46540ab919b193a46546c5816b0a8605b42c891bd05260244015891d0b0e355a48ec169123a06344a351bd87da0fcc6f6519b99aa055c0b48543233e16440c8c9d1124606444a7518d99aa43a68d7889e9b17362c6b14c9d993a35e2853d19b1bb9231e437854d118e429612384769c3b011c4b54e0d8d9e17943404e018d9e190a6f8c6cf0bca237a6abcd57000116de0b5816d0b6d371618c85430d061a042f682ba9b5305ac0b685c50b8e00aa6c5cdfd03ca360a6abcd7f03ca37b266ac54d214932766ab81e51b8125ae11190e4820337c42a6896b08ea362c64e810119aa013c8de840f02da05ac1c98073005616e48e8896b0a9a45d423b8245039e383428e83f91c01362e64e91bd081e0a4a680c16b02da06ac03f802a993b150c2a6846312d634040808cd521d2010c06f8c9c9ad31f9423b496b9b5235a40808cd50a9a150c0b6916f041246fc03c896b01aa3714231822f049a091c02085e321d238746c580430c0e32740f1805d231a429a8dfd1af00da46f60748c9ca35f15340b680d5049a11ca4b5c10119aa013c1c9916f1b5235a40b5816d00f203540159175049a091c12a8e1d1b16472470681e50d6225aa8b7c54d02d2150c0b680c5017e013c2314da982023354026816902da088405f4d25819611d2080c10101ca327243fc24700ee1f948d7410181b634042a68543015211a4195831902d201b48de824d048e38746c58473072a47046e28445232a08b46b491c31c1a46fc0f08da902ae38041f681011c0247046e285430a920114692916f099621fa8e1c6070d620fbc0f28178a2df011469291c11b8a150c2a484150826383470084cb03ca45ba8cac16b02da46528e0c0730092467c20785b902e52d9e5b381c3053a13328dfcabf015e27fa8dec16d00da03528ddc5d103d618c28d7c54d2375332e2a686c5235e332c12391bb99ee11ca8abc62d2062206a665c6d10d9e46bc36291bd2376150c2ca854d02d227ac66580e718e23344667815107f232d4149815b08e6103c6624ccb82d205b46658ded1afe3244036815101aa346c12a817122ae280c0f28000a37b055c8da91bb81d2038c66551b59922039c63851b18ac20d043a74dbd87ee0ffc6de4cf780fe231a658ccb119ee035c06d8c9099ef31c406f8cca996331d465880e519ed46be36291ab8a9a11da8d4cc8d07c632428d3d189193118fe2f2863e8433183410c4dd9852646a48d383dd07e637628d4cdb51b820f9c6de51a7a34e37722dbc5b70b7200aa8d3c3db1bf91fe62eb87f8a34b0f8c1f78db4a3470e542395157808e455a8cfc16b02da0e4c024802aa3370f646e051958352011c015519390f611ca8c8c6150c7934a66e488eb1b5a21ac8a88e2891d735b46d688eb1a51463e3e88500a31b403c0e5514180a245028c5c4250525462664683dd191136e68c483f71b71462664883ef1911461e2e18684a307153423951818a0210a43ef51118bfa18ca2e4c16b02da1724888517f80be45de0f6808ca2eb05ac0b69204981b1d8c60651718b761a128b7c4a915e9357e21b84a304ea357a8b6c2b7158d45a60b58321064e050c0a782e49d23136c74851678d5218ba8b2c0e50001456e8ad8055009231f28adcc89008e355a6dcc3fd1b71456627882e6a2af05ac0b681c1035216dc0155155a2aa11242218cc4a2ab332c2268db8a2a7136c8fe90e093d7067c4f55151853e06fa8a5c5ef0bda13228a3d02f009630828a0c2a5226d1c06339866b0b991bee37d87010b9908562de85b10e11084610a8309042144ae28e912a93d7066c0ca89eaa27f3ea473b83df1f7d44f61aa82baa0db15d48364c218aea308289dc11505590cd619a907aa273393c7ac81eb1e5144de2fa81c49e9b15d47a6512f87a211ea879c34d21e5413e03c82448a63155478f853085270a4c8978bdc8d371e6434d904ea25f064c547512b822e132a891c52121e9433e3be8594a13304f40af504f86ee0b827a9c56920253d3608a8c208f2b159c3ca859498430d547f84c1f8ace448a5dfc3710f3a44625ddc7a50b2d2e0e2b390ce85272a3c7a68a8f052642647a94a33a09e0832518c61f03b11eee0fc87ba85272a3c1498f52943b0dbc12e4293951e0a4c85a8f4c852730841498a8f166e2874518877f14660d1c0c085691d7e3fc40548115067e197c5cb8c130ab61d3c4778811042a06cc5774a339e9a2a3a518cb5b146228ca5adc3490f463a82519c18d146528c61a3912b1d412876547836b05262cdc518818d143a0d1c0c085691d7e3fc45dd80a9022a2e0c19c8c1f177e1e8c8968653225e0dbc5ad81f90d1644ce066907b0476204c405512f8f460e247f5c1550b2d307e19c865f0efe156c3a788ef102208540d98ad494632a3c60f818d05262a3c59b865f1fd6)) (q (ReplayFast.packedGroup 6 0x4040bc863118e22294114903d1b8a10dc0b1802d193903be3018c99002204041048229049d025e64680ef00c20f5c04b8c81097632b43018c9907ae00443af88ab0c17324435c8598849f088c6388c7d0072068204bc1010c9a01841eb8c8d012e1a94077860b0356193418c8543072617bc86890930e4619f41279124812f004404b40ef80c20f5c0088101024e025e1178249020e3202030c603193232443778cad0c8e32443018c990dde32b435c86cf020200446dc91a907f2092c0998471192a31c463d8c7509e2025c030882f002601fc8ce88531902329463b81a30c02174c01b80ef0c5e276c31a46ef8c0632640808127049a0a4c373cdb9049632c2367cc910c063264080854d0a8615242da85ef0bda32246dc8ca50c8e32b40938131049a11d42788c9522961b0e2538c128c8f1ae460e460b991a180c64c8011191246242ea911d11461f64640913510d231ea301c10110f6460c30991e1020102ae17380aa845705a40b6822b017d041e0358106875321ac14287bc85a310dc34041cf82d205b405f86790181062601190de820f183408341638baa42ba093c64d0ee21b0c3524031809a2522008c1010022477c8f0861300621a248c1403190f6049c01885e50822363c6ab8e051c56078c0f3896b044601646d688eb005a06fc6e4915104ea0fd471487d71a51049e2f286cf232100c636785e52322073c0188c7b1902104464a86cf0bca0c841938549237214041768ca901db0b0426f8bcc8063073c018814711a6035e028896a8063073c2088c950632150c193854918ee00c402c8c7d01ae0abc65284cd09560a145d140d78a9a23548c9405980aa25aa018c1cf18ee104464a86cf0a8615242658c89095200c40e78c950bca0c842a491b9195218f443d85bd0c2632843bd8703191a13f43a984db195a1d8c61e40318062073c2088c9518ee12a401f838b1902068c36785e5194a177c8b9883f108a233c8dc8ca90c161b648c286ef11320a143a2864719de31f2018c1cf082232541eb83db1be23232008c1010822073c0b587750eae06c42f8896b044601440269151002600b402a81bf04ea0044018915b1932325463b8ca50baa0fcc3ee84a9108a411482a88cf2036461463d86d919520b5482f81428063016406b8d2119a2384c6e084a90bbe0ea401840d783d636f465e8d131b2635e460891b280b337f40f58d82802304043ab85f1044606fc13a877522a210444b5805500a2133c0168013009a06c40e783210a920b4443f80ed0fca1dec280801101ae016467e8cfb19ca34246798dbd024e46ca06bcd431a6e343c69f8d491a8e175401884a90db2476202cc05901ae333a02cc05909be385c6e88d2f0baa00c4093d047203501660b1816900b206940d389731232250c4e5833d03121cec847405980b2035c670405980b2133c44f8d211a56345c65a8dbd0bfa46cc25386e70716025c4248a9d024e180a44fc0d719a233746628dbd23661f5e36c88d080231524280802d22b6325463b8c7118f631d4654838b203612a4077809700c2137c3eb89c100211d5e3ba8411039e33ac3ab887f18ea227c64a82d118f603b465484df0a92140481a489f839e33ac43f807f113d1d5e0e78ceb118e1d5c009807719ce035c64e8cd08eaf073c67588c70fc6339c06f8dec85a305ac2a4807b026a0b443ab84fd0285231e20881f1039e1dd44638905009e459465c4905882207c40e78ceb0eea231c1c981ab02d605b4015807719ce035c64e8cb8918f07c46b183ff19d615248c5807f0eae03b48c04775839e1dd448288c71ac92416642890519311dd60e7877512d5304625483a88eeb244c0098d528823073c2a685430eea10442f8896b0446013402a84651822244c43f8cca9227244c64c8c8103d23212665c54d082225ac0098d6888231dd40e7854d11a621fc6658c85120a104464c4ccb839e1dd4469887f0a9a332c2088d649997073c3ba88d310fe153446384118c7e104423a48d39a9e31f464081e119091dd60e7854d0eea35b42f288d28eeb153418c854302da17c44b58223009a4544009805508ca1dd415d86830d8a332c12b80d523551dd636887749adb1534675887f1ad215348518cea993b05a40b68c9c9aaf363c0f18d6c98231b3c6088e0c91a7234c8c94d538fca153443f847699d7355c6758c9891a323448c24ce799fa07c46734cef844619fa489c91319dd353e6a981ed03ce353a6a9cd7503c6354a6b2cda503e2354a463c1f3118d355e6ab8d8703c635926abc1eb03e2353a677cda503d635d2675cc8103ca31f266acddd07be3702489c1f303ce361a482c1ef03e631f2463cc9903da35920e7ce1d039e244c1498905035601c48cf863f118e188466a48c7920a21bc2a68103118e11ea66accd503de46940004cd5a14e37b2463c071118d251e09f815c8c7f1b3c30a863e920b244c0e78e1d120a24f470089469227073c70e8905122624f44a3841519aa0784000808f235e03846734cd59afe023c8d780e119d5244e4898395012234023f1c16d0fc5244e4379182839f24142a681cf10de11cc1ca8d011b3e010c0738cc081f303e423b41cf9c3a24142a68319064205b449e8da50d9e073c677806d01aa093448982630712216c20a8472922701b40b680d50d9e094c48980910c85244e4898092839f) (ReplayFast.packedGroup 6 0x1eda233c1690f690a5e1a3818081eb0a5c07a40ef8be603ba1e9c05509210ec61a48b82875f15d489e43a980fe1f7a1d1c183228e030a17cc36b0ed50b3e2bd8ed2857b0d447ee42a19ff61db43b48537057a1f22127c477220a01e4239424ba20237ea0e7c07f081613c43ef41638066175c3e640f581ea1b7a093c05d08cd03be02984c68137174404d406787d60fdc6da406180fa04cc1674039850a06da01bc16b02da180c64c8c9100ce0f5c6dc83f9192a00dc2eb85d318fa32948ce9072806f180c64c810100c2019c1eb8db919220f8c64683f9192a092c63885ef0d8a32842fd86a7002218bc45287f7006e32941278163007206dc4298126806f018435380110c06326408086c5194217ec03383d71b7232441fc8c950c5e22943fb824b18e217bc0b5816d10be467425e8c7720e605bc01b8c7d0cea06dc063c2750d0d019e3018c990202018403380ef039e46d2033c0110c06326403086a70b32228c806810119221b1465083210da20b84656816b0a8605b40338ca90ec6031c640915f012e31ec646807d059e0e5464a858f0b0a275c60d802b0852013c8da40c78202018436280110c0632643538599114642b42a682a1018e3232150c10100c232443628ca10c06326400882a080cf00443018c9900c21a9c2cc88a3215a040464886c51942019c64082f9191a0a86150859f00ae1f8c63a42f982020184362854d018f01fc3f1847680cf00443018c9900c21a9c2cc88a920ea228c80681010d8a32842fd8c9102da025c6468395074612ec08080610da232b4008816b00ce31ec27d814305660b5417c8c84812f01ac15040618c06326400880610bf2025c64680c700ae46a48838603193204042ea85d71912093e02c8c7c81df17542eb915a818f025c64680ef00c245d42fc86031932004464883e3018d03be0358065190221fc63a40c7a1b622243af915b1156175c88e409780c20f4c03086210c3a025c1678c950c3232842fc86031932324435883f90b92018464886031932188430e8097059e32541fc91750b7616c4080868100c2186430e86030022031c1498ca5075e093a04bc06122ea00b430c8ca1064218746548621190216ec2d88603193200440808169064e31ec17682c122be200481e87f701de1a0421b8c910d6242845118c8922b6014c1d885d7036e31dc07f8bc680c3180c64c809700c236e2115c4ad050a2b2a0e6c101044617c418c832701ae0aac0df4061812e0f5c3018c9902d605b403085d70ba631f46529073233a32441fc8c9480c3025c1eb86031932018465085fb002215340e68ca519220f8c1fc86b1191a32548ce824509e213cc23b8ca918f618bc3018c990022228c806915f10fe32020e6c39b00c232843018c99002207348ad81630fee229464885fb0d6218ba0e6c09707ae04041258c710726180c64c8061194217ec00891a91fea32441fc86b1192a12fc63b803700b231dc6808c810dd205ac18c832702da31f41578285131a06dc01587f500ae01e4806822a812f180c64c8061194217ec008810102d605a40b68c910d6217240638ca50ba618c445287f7012e32241c985ef039a31f41d18163005636a448f897907521a0225dc1cb045e08cc06a8c7487471ac42fd8631114640340098057054232346808079190208ae8b08c74839b016408040978c06326400886b10bf6174c31888a5207a040404b817918fa31c40e6822a818f180c64c8ca10bf6324435885c900220e8c6448179106231c4452903d0fee031c25d8c7c818f05a40b69141009a31dc063803f086e428225dc6031932175408085ed0022010485083a71abe06da1d1c3a30c0632646508c910d62004425d8aec8b93180c64c80110202088c07787f918f912ee2a6840b08e50e8e6508603193232443588543192a0e8c656858f0b0a31621d4c461015e31c21d1c1011942180c64c8c910d6200442cc88a50fee03bc3a98683183a17741d58428839b00b402881cc82c700b402981b7024f0a1463b409780820ea463b903d0fee45cc4708c9502aa3212030c127012e180c64c8061195217f4080864d0022058c2f687530cfe088c07783a318f9058e09386031932018465485fd02021934008816b02d20c9c2a4816d194a0ed42e986d90c6622943fb88cb01de058c12783930bde06242e686810cfe41cc00c83ab0e8a31f43788275050a048c63b424f993232a42fe85d30c66228c80688a5207a324464484230852206c1ca8c71049e3404640915f18f60b4603e82cf89e645a2127c02d009607364358c7682c70a4c093c1010c0632641eb91a908e21b9a04bc6031932018465485fd020219340088321195a0bec352822f049209346408c7500c6072c80688a3012e0f5c37340978c063264008860a80c3040432686031932004418c854300c20f5c04b839502c617bc2058c951922049c656858f0d7216142cc89cf114a424c3fb80ef0cfd049e030809707ae180c64c80110202049c1178249049a0f1c6408c75110618040318ca50396174c1674163812e01841eb81010c9a180c64c80111912175421484f108e20f2463a8163024e1dc409882490e5e16d42e48c81056600b43008063039a200481e87f7215e03bc1684163812e01841e486031932322464883d7020219340b186010fca32020b1c603193232b435c85d50022))) (q (q (ReplayFast.packedGroup 6 0x3e6407e822902f92c8e3bf8ac51aea2bda195c77f16ba35d45e1427994220b1c72282f3047b07243bf823d1f763db211dcc5904760c0c6c98c5d169209e414b868716222eac32f81b318821bb47b18c0b1fd909e65088e011c5108ee62e8c590efe09e4530818d06d615fc5058347052e0e2459f836f163e1a2c066876911f223f447488150c0608ec591830910c60a6c195427998b238146ee827906de44641c48a75068e383213cc33f0efe09e414b8e2b17122d745e288631a522f0a13cc33f0efe0b1c13c8e459442063453f4ddd9c0a316432f877f04ea09741b78389068e28440d98ddd209a0bcc5104e2b84f22dd2702c36d1d4244641a38e051c5329d4706c18d14313816750834718b21dfc5088e01836641345224a6ba23e0842508ca03031a2962163ca6b031a2842150c12d058d09e6345873b0cbe07e4150880b118241ec07386ba84ef04f4036815e82ef059413b827902ed37f60858c209bdb2c3c0d98b46943b28741c44ddd9f32302c79b4dd99d9a302c1394dd1817605fa6e4c22904bd371630e90b69b8307e419c86508ea30cec3a84dbd88661a026dcc1f9169136d6816864d1995355e46a8c311696198462d48d59aae197446a4d579aae2d1a11ac5f10cf90086013802101a9071e1878265038e08d26d6c3611da136a6372849f044d369613882e48513099c14446f38de62f426c9d09718b9363e374828c9b171a2c7fe4d87878e109a6c1c33b0fad030602180c09aff19746544ccb8b621a9254ec26f05cd22f61ba8a9c8fd3184c2e6427984fe09e445e820c84ef0ce413b47e78db6085439643118e360c42186cccb16ba0d945bc42778fce1fa43e48811061e09dc10642c786ca1c6416382ce847b1dfc3458f9a847308f4186823889bb015426e4d798bce1c126bac487203135b6026804b054d1bde5e88c5f0de71c6462844f78d4613da2cec6f70b3a1bca6b4c5d7036d359615580510551358e00e80130185357e02183b89ab70d3468b4d479a8e011c1534d17822a345c879432b865630b2652cca504a1355e3318c2c8863080c05b84309aa717ac2f382ac8d7f18ac24686be9a9f197c1094d498bda19fa398c61f0e6110d6101843485873f341614d47854e344c0e04d438e8646da69fc5bb0cfd13de27b847a9a6f012c02682ac8ad715ac8384d2f98ba317c3c18bf49a571b6c32287029a5302cc33085591951071e0e382e29a4311dc23c84331ea9345e6898d5b054d33f6833911f19f9344e15385f50555343e385808508a214e42574213867e084c88f87509a130aa42f888ea9a0302a481c4cfd8166198c1084cfb8dde0c7488c442f83f210ba679c5f120590a861b4881305411a661b8869899df07e41064ce7809e445a672c3710f364462656ccad17e933868828013222d33763d083888a9b15ac231442f867e153488f842e999f18743964ccb86c20da45ea4cc58c3e1cb265cc36706d22aba65ace531c8a07bc72b4cb18a8e150426546998f361a62656c78718bd32a624383690d163c2a652d1f708f532862ba902f045205d2453c8b1114d327611082a6993304ec8154c958c361a92646c0cd16e92f4e3088bd30e5932262a087bc990b0f74736434b890e115208fc34b023e02e40be4c8191ce3fec1674c7d8a7e11ea63dc3c708e531de066812d1d8131d60e48bce987b36cc70d81ef1ae5306e308872c982701b4049801501a93046112854e97a716d431e4295852a0cc25e6c3710711032603a80c894633eec5189032917301c445c4bc780e247725c2c3d70c652e0e2bd8768879b0f345e94a9d8e4e1dea3c3c78718b1220e44184fe94470f1c21049cfa03a424a34cc69905c112e633a84b8879b2c4c0e48b76821304f41e68502820b12041ce8452800704240018104939706bc46342a1854208da4e0c06d0125083e32f81f9041d25264a48b7293570584004c00902b9228606988a0931b08d418782c892f34414009910283b701ec0ed49778e060aaa43cc8790cd10446088811f005525ce25688349293033455446e1882611d2195c7d716761f343704205864a0c5c195820492870c9418b82a89233156c3a749058ab61d421dac26d07692346468858491d70aa415580510381238e4ba89770b99235632f8b3a918f09ac015489f82422fa2444c42d049d0eae08e83aa9107151423946e19846419c59f44f78e7e42342a7861d0dc213dc39848539fe2214c0c14205a0420814198486b809a200a434c04d222d214e02580c28ff3060c7f8804b22051f8e1cb91a28fbf013c16544cf80e2075a1d5c3ab0a52133a148c29106611f362ad865f0e9d10be33187cc8403080421747dd8d121aea19ac811066911ae026846a82430d3409047d98cba121c7ff87d78cba432a375c6eb23c91f3605982128d2b1a5434b85cc8f7b0d347f847b786d23cfa04bc3e3012d1ed630091ba8eeb0fa48bf437b87c60dea0bcc3ef02f1056e1f9815a8ed30da47fc409b8bf6026a3b1c5d3222100e62f080388eaf1264895406780ce4622377c34d1eb91b9e1a98f708dbf01744d546cf807e1f7224bc391092d0be62bf82f8859f0d9416746b98aca07d2323c04111c518d60358e4a8c1717d48a846038ab6407a2e4c34921fd167e1fa91b28b0b00fc435454d867e41ba090c56f0241131e0298852897701f45c2449180d2) (ReplayFast.packedGroup 6 0x1b0e26486c2a26b1d0439f861f0e5544ae3a0873f2255333e3a0873f199d44ce64983f9192d44ae30e84f10e5544762ea83f7238944561fb8dba96af1d0439e8b56a21b40c46b04b57853e2d5a883d0a71b8543fe87f8dde904b1d0439f872b0e5a13541598824a1ff0f946f74825904a40723f4c7430e820e543f450e3809a088488150df872a371286dc7410e7a1c0a86cc5f70e821cf485150d7a2ba472a865c7430e7e1a941178106a16f113485750a787e237ba851c4bd0e05427e2788734a12f17448b3508f9baa0f7c6574d35856e0b0469a4d4b856a352a60dc7410e7e306a83dcda307ce3672260c4c10e0541ce0c9818d145909e64f58278a0df41bc1f983f91b7541be6df83ef1bd541ae83583e307de36da835cdd707ba36ea82fc3e31bd541762e98df6a09b17d4381504b9b0201ac6eb50478b224402822c7430e8206a41c985f70b9917662ec84a708860e82821c5d50ba637327f4c3491fd140d60388d92a05b17541ee911ca0370d1c0be45df894e177c37a48238aca1652410c42d20d5168615a82f71042208c80685a09047208c41088cb201a406a815c32706420b8a37fc6ff09ad3c3613f82811e192b2e2558acaa03f08841e9486b844221aa80ec60d21b1406e37a85a31109406686b81b69bdb37b45d44e5583c23952803c19b13e5400e518845a9fff3db48214ff99ff2393c72f81e11cb13fe67fc81ed03ce3ca27fccf3303c63daa7f4c7a305753f762b1851920053f361a487a1097133ee178837c907b1cec0fc883d0ed1328630186ed207528ae1a98ca08f0f0c0c67d47758f121e1a0b1c1f102c510d60198774807b0d8c5154039807a00e2068c0d1086932262b390e2852305a414e8c8905213eee2798f709ccb39941f78e7e9f370aa442f82a681f7043407d4f998be60b2a720c0e901c23902775ce7d01ba3baa7bdc54b08ed250e07789429ee301f41224f6d803a004c05f4f5d8c4217323efcd6303050a962ba8c21054a3d72230c4610fbd3da609a84fc9ec716c41224f5d869e05d2012c025002e030a7aac57502e93cde2a584729e4f3c1c0b88eac893709b424d4f0b87ee3e9a769c5f10d0934de69b910281f7127c07d4ed1814e05bc1ea85f305593a362ba902f013a0e8a2dec8eb0b7a1c0a72ec5e70bd60aa21b2c5e923a10b261b282c89caf1c645f842c99fd20b22729c1951c97066c4fa4e47856e2b72608c26b182139162da918698230ca41368c10842707e4109454d885a15348eb84729c5717c474640fb84d603ea37ec5b122e1126e37e849a9c53005400980d49c4714a42134e0d9f7a3f3c1f58e749c0b45540804e01833a27d26d2c5ef02dd1f7e2f787de8e470dd43918da49bbb01cc6c9c047012535d65328299816602bc4f6429185320a4265acd751ba2364c0f281f1196937466ba81f303d232d26c9ce4703d63c826bacd751b2607840f68cb49b273da40f18e5c9aeb3cc479381e71c99350e08681191141231e81088c7066132762de85b10e0531d6552850915412dce122847296db155c2aa855318512c0e2a2847a95530aac36d89779a2625da518c01f0026048a515c57d025a062a4a4c3d31816449c2034895a166183c886481f8ed2409c3eb469fa04e1d3a11bc23716450b1609d81d105d108de11b837122320b122b7d1271d8e05f216cc2d920b10b1611b837120962db4518873f14220d1c0b4902105f60f0434f86a1139e1c3c344825d16060bbc7fb8895052e15bc1628bab16222dd45e88c5d185e31040e4865d0dda3dea162cb7312922c3c5548a2b179e2ea41b3823904ce207c162489582d2225410d817d213e0cc25b6c3011605273e0b489ce96d7060438449cf8aea273a3abc37105f515be2b7875696af17d43824b2386562fd23abc6db0e0a16c482e456f8d0e44542b78756960708dc5088a95868e2f3229bc0210a6e1732515cb7318ea2c3a41dc0b9022605f2407c025003e03523b7c2f317a114de0c4802901a908ee238841e844f1b8c113423798be0cac5fa823b046e1b9c508430d83ae133c03d8158846f08ec1a48ea118b228440b483af20da0a5c8a38c21205e3d342f6913701ea08dc1b78d4307121a0410a815102aa2d24230863d08520a4c246800117560a2e0d98b10846f08ec1a48ea1061a284481780a9184203f48368653075e1ba47a68c5914562eac5a48b750672099c39d868b03f241ec41d880b101e14dc7fd88130e361dbc11b82b7051528ae5968b5d171229fc34581f9067244ca508ca45031a2aaa41dc1f904ce0ce471180d91ab90f360b2816713e108ee195823b17e90cae0c98aaa858f15cc0898dd084f309e40cc819313e109e6515818d150d08f641d82ce8477317411e823b04a6316418082c71fee0c0c13c833b16d62d5c5818ace84f30cac5918b750efe1a2c0e4829b04f22a5211ec23b04a60d1462c838906da08f45568b77079a1a2c6c98278847b0d141c4836d063a094c11e82c71fee0a5c5b58a1116062d5c08a8b3f993a43ca581c77f0d16072413c8a75167e2a52508c77f159e2b145818af721e6156c5084b6b8efe2e245ae8bc3167f43cc2af8a118cba02a465442c78efe28441638e450d1607245558279819a44248038238847b094c1a2838906da1dfc19d82791fee0a5c195826716460bcc11e8b6d16d6156c376865d11ea)) (q (ReplayFast.packedGroup 6 0x22ac111888f1b8d088e3a1873d04450bae17b83bd083a366c0f482ea883b189417b83bd06f6322c0f582eb9af60bac79b437b808e01b40498157083d01960328f4a85ef0dec20e8cc705ee3464028846522e510761bd841d1b860bdc68c8ce91b9a01446dd8465077a1cf44b58dc708921ad457e8af90e8e37543658f36883b0dec232854d0e861cf40d485eb083a371c28d867c85ef0dec23287430e7a0bdc6e382238be2088a17bc37b1b7611942a6873d05ee2bc4572866308922af41108cc685ef0dec20e8dc30bfe15346dd83bd084616a42d885f50e26374c17b88251af50bde6e68dc30ba21ad431888a920ea03f40ee8bc712e60acc14182f68e270dec20e8dc30ba217fc2a68dbb0d6a18c44518465077a152c39e873f0caa45646bd869785d611d22d4c41d06f6370c2e885ff0a9a36ec35a8631114611943a187410e7a1cfc2d48dd322b219546bd896f21a11956856900d071a068c26b901d0e2a1c6444c8b1d0cb22bfa2d4c37b083a370c2e88dbb0e861d040d4896f0b9a187c30b8d7b012e372a20ec54d035217ac20e83bd0e861d044af85cd0923183c79b441d8bd60dec6dd854d0e861d040d4851b083a1ab46e5860f192a432c6bd441da16e2c5a1bdc46506f6456c2d485eb06f6176c65b803f01fa11942a681a90caa436c2518cb1074e20fc42490ad0eee1a5c649841d029a1f4469e84911bf11a5e02f808c8cab03f43a187410a821cf42a384d11bee2bbc2568afb1612259432e85cd0c722c122d4c37b196e00fc07e84650a9a150439e85470b5217d426886550bfe1a5c6fb84ad16122bd432e88348d2f18dc81888308cab37bc70a8443095a2bd22d4c37b0bb632dc01f8465071a15343a187410e7a1cfc0d485a90d2e37bc2218afd12c6258457f90af15f219542e6883f0d5a17e48068e111132434430b8d891c321c4c26b46978b520dec232869708861ad457c469786f6176c2a6846b199a45d401d45a986f6176c65b803f0a9a1d0439e86a70d2e17fc3188835114a128c256903d0c6e16a234bc6a706f6176c65b803f08ca0ef42a68741035237bc2218ae512c642bc2118843008e22c40e08209010e1a54708437b996e11942a687430e821cf40d4837b1be617c433e86a70a3637bc2ff8835094612b42d4c7031bed146e3a18741216e2bba1bdc37b0b5232dc07e837b19620ef42a6851b0c4a107c57384a9095a381a28dccb701fa0dec6588465077a153443d9167095a2b9c4b2841f15d645a21bdccb708ca153428d869706f621ec8b384ad15ce259457591691c1d2bae3a187410e7a06a401885f119a6173431c867c90f7111457a84ad1c42456443d8e1486f732dc28d86970a9a0dec816913722cd1a5e3a0873d2099146e65b80fd08ca15342a0854709a245f42a583bd08e606a43a0854b0e8615341de85f50a362d5c23a82eb06461cfc194917f161a2c6c387871905ca2b7228dc51b0a32257c5728aeb0b9a120c576869708e545fe2fa87430e7a45fc111c2230d0945fe39f8e0f0d1e02b28bec4a3007e17541d39175a07a229481648318bfe1ad441851679c4200c466f515b88862bea85bc63922cd32de8ad8cb700a2119485b8ccd22e708840de9165822a031285bd15b196e035c6f9844d1a4d00ee01d90b6a2b732dc6938443088a45948ad51718cfa1b0479b51698bd611ac66b516580a217ac2359164a2cf25bc2e6516592d6335a8add15b22bb1534149515b877a107c0a98422a2b30ef479b4cb79a3a32dc693c46515f532de22184451a4e00c465b51518c2220928a5c7410e7e187c169872ca087410c2ff917ca18f2bc457386ed1591364e452809a8b5317d42d44c958e861cfc1248c9491cb0144472467983ce472a2d4c7410e7a33a465887028a9b0f5c6c9854d014e16a433c83e507be36ea33ccc9307b2322a2d4cd9307ae153405385a9191e36dc1f88dd68a9b431c1eb846507a64114574860f0c8619e42a644658a961504232803108c5431e8638d930b5243fe87f8c9aa18f364c2d4905ea14f1cf439f87a6a0bf431c64983eb1bad364e6c9806d0b5241762a584749c13377c6e183d91bdd364e1eb8d92992f0fe41f08dde8b57376c82f8dfe8b530f5c2d58ddd0b5116ae853914107ae16ac6e188cd814e19a62a5854100b2407c23445aba14e0f5c1fe83ff0b5619a40f58dbb035217dc3758d808cd336ec82286191bea41142fc8669212e189a334c0a7086e0f4c10488a52332189c314c6490d5219a2313c0591be516ae853839507ae1d0c2a5832f0a8206a42e786290dd637146c08dbb06460ca426e8ae920ba0a7c25e82e51b46391c70445a9a14e45041eb8c9b19160f4c05385a90c5217443138c9f0cf22c5a2d4d0a71916411430c8ca307ae2ba425180a7086e137413a83d30412450464d91510b5216ac64983f90d62325c25e8ca70dea23344588669229545460d490a7191617dc3758c83208a186465183950a821d0c2a5832f1b8a32ac8a08c9b1926068c1eb8ae9094641142fc84dd04ea0fe464b84bd194e1b6437a88c9113219248a5c059193d429e85383ef07ee0f5c6ee8c92a14f45048538c9b07ae37728a0c1a90bd61fa284fc7410e7e187484f513da3ee45641d45137a06216124b9cda71b3636bc68a86b512e53d7601a86368dd71d0c3a083951eb919968cc86eb0cc9) (ReplayFast.packedGroup 6 0x18642e685f5007e0b4c17bc41305250b4e6ca85410e7a151c2648d85094e309461486cb0e8e366201fc4650c0200fc14ec1e915f500fe0d487410e860e5430c85cd0bea00ec2a6803f113a428201fc54d007e0cbc44e854d07420a742538d2d02a20b4a14ecda302a2347a002c1bb072a00ec232854d0e861d040d48c9b1946322c2e886b50c320e2c22185cd0bea329c20e8c73074e223c45288a3207a232c31b85850742001463c86650b4e0bdc6418221224e09d414e86f1190e07a41bd43a7874e326a20ec6b50ba2206c81e88a50c5a0e9e3008c8305ef01fc3f241bb807615340dd8c9b191617ec17b8c730896206a17bc68908ca438c7bd41c1813a43ac015810b1fe106ee17b85fb00761ab432484650a9a37740dd809b114622d40e08cf521c6039c66341c18d2208bc1198cf71af506ee2a6803b038217d417b85fb08260e9c2a6803b083a06ec22185d1008e1ab42328329233240f4043881b0b5e082466f8d2d037a054437780c4837706ec2ec441d8076110c2fd85d10a9a381c20e83a1089740f41d3441d88860e2c2fd85d10d5a19242a6809b114a40f433280050c6d070617b80470382088402381c10412174401d854d083a331c224809b114e18a220ec047038208242fd85d100761534221862923320e9e452888e85ef011c01d86ad0c9215346e185db08860bdc0e0846b04121ddc66942f78bea0bdc197c4131bb90bde70a803b1b86110c23285410a8e37fc26484a7184d0bae2fc860f0c2218546f18de71afa192436c81a311310b4e6cd8da31b5e16bc6748d14837740f46c941a7a25602b201dc4650076088c6f9403b85d636ec0328dd7228237bc2ea854d089a069c6d080651bae45046f782eb1b7617542a687430e7e18642ce81bb0d4e1a941108249199a3604886803a83770bac0328dd7228237bc0d38da10b3a36ec2ea854d083a16620d3c0651bae45046f782f71bee0bac1048dbb18da153439b81bb1b0247dc03f82b305a637e40d387e51be9069e2fe86d90baa0e2c32486a9013644a445288a30ece1d948cc903d23ca476c3148667034a00140d3871f087a112c3a4845f074d06ee0328dd705ee37dc1758dbb065e06ea226cdf5083a026a197d1411bde17542a6832f083b229481e803b0e250cbe6b081eb02a2324a0ddc32f037645046f785d5072a1534196854b0652151c0d48d1d0b0a40f4452809b1ac237d40f58c9308e20884039905b029622ba197d1411bde18040d185d507160e542a687430a961d0419785410352371447285cd1bf2347430c86d90b0a1aac6fa42f780ca375c8a08def072a36ec2a687430a961d041978541035217d467486eb1b8a173468e85f90c3237d43548b571bf236042ea83230652368417281e9056e435c56a80991926104c6f542eb9b7601946eb91411bde1754232854d06361cf419481a905d6333420e8df3089a00ec81e88a505ee37dc2fa8ce90d82182c76686eb15fa2afc6a38d810cbe1ed4649459d83e607a4649886f1b0110763a1873d1da50bde6dd873d089a30d46dd85d5007640f4452809b1bea11343a38dfb167a197c3658c3285d701946eb91411bde36ec232854d006201348938df3038209d42fa8df705ee0a7468e84ad0b0a0bac42288cf0b3a197432f8b3c85ef119417b437b86f62afc4ad865911310dee32d866312c22262175c5d50b0a234481e85a311590196232806505d633341de854b0e290bde02681c1224e0c6c19491651a250bae23282f705d6019420e8def077a18c4111837b1be617542ff854d0a9600ec81e88a510623b1c14e8da103d2360404d86971be920c62ea803b207a22942268df70a821cf42a38d1d09a212b459c8c290cbe18b21bdc20905d6019420e8def0baa15346f9837b1bea19243548221199a11343bbc87900750dee032837b0e270884666437b80ca10746f782f7077a152c34b8d8103d607a46498da106f6036467c46318baa15342a585f5044611ac6f98ccd089a00ec42188b10d8208243148df50d2e36040f581e90c611b062fa81c10c16011c6d081f3192518c664990911b4110761de88971e6d01968ac889700c90a463a1873d0d8219f2032c2eb0522110c222841d0d4e11942a682231c1e335c23590e30bea340c8218064883b11941de854b046a1c5466b4291a2b20bac23282910c6208d470785db0a9a32546c4841d21c61c4c66946318522456423283bd0a9a1d0c3a0831b0e7a1cfc19486311812107c2118047083a09341bd86a50b6214a40a98977038518c68ac8291192a119411a82f7077a152c35a8d8d03d607a464f8dab06f611d2148c63122b20bdc23283bd0a961a5c3bb88310522438c65f81eb03d231cc1bd8cc285230cb41918ced196607a41108cf1224e0a440624831877a152c6924777877a152c6698715809a088488184748c631a9c8ac82eb077a15342a586c90d2e18c47078d890bb61c4e8bc803a8c630bac2a686308d93119411146318bfe17548ab451b844206f480980c4846b1d0c39e823485d711941de87430e7a0bac6e185eb0a3645c46e3451b85d6370c6dd83bd0e86152c39f851b0d4e1ab46e5860f0d4a16a612684748a3745641758dc30bd636ec23287430e8206a430785cd0a36331c22486c9136d146e175886b1b8510761de905c85d736ec232854d0bfe0bac67a80650ebe))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc4819402987c60ff473040238fc60e8434e839500460e5c01490be8797130415343a78d3e44221d0c3a10795019e03383a6879716fc2e286a5072a0e5c2d443a799aa469a1d0c39500460e5c01490c108e50e4e1f58e6286f719d4836437985fa0e22188c57506aa41b425c867707450bde3d082eb8cee44b2169c311050d0a7e1aa8184853b1f5c32e88ef0eb6114a148c3371fdd08d619d90150c05088e13482fd06da0b8a104c2af02aa0aa20e0cdd507b237ea06cc0d901ba38f20ddce3f01c63a5a0d3c79d0b2d036e1fb8c84813715843bc91b0810f178402090190bbd016e02d803322ed019619f865f0aae1d3a02ccaa50a162a8202aca5b007f18ac558403b8c9a332c33e4035962231643158c188037159c7f44005800a00fc00d80351bd60014822854d007637bc8a086110c2a015201dc01b006a37ac00290450a9a00ec6fa86190c36185c02acdd72096454c6fc403b803600ec6748d1d000a137413a854d203e01646668df301362294834800382e2000a01dc01b006a37ac002904509ba09d42a68df70ba600ec6fa80db00361534002904509ba09d401a8deb1bee174c18d805506520aac31285f9114a232c37a86d91bf218746eb83791a7a051421388cc80ab00d400284dd0bee15042a3829f11ca1334032403b8c32186c30b8dd7209601546fc4035803600ec01a8df6807743640024035806a001426e831b06521ba415584bf00c900d600d80050bee0e4c2a687430e8200d4868803b1bea021c06dc09b0c4d021e00d800509ba0a7c6fb803b208a00d430f8df90ba61b6413a88a511961bd401fc4a300c900ee0029045006a185401d4035806a001426e829f007e00ec0028059003641142fc84dd04ea153439e873f1bee360446686691be637e42e986d90832102c6038c931bae128c0f586f50caa232201fc005082e233201dc01b1bdd00d600290450c22187400288cd0cd210647118c068037001401d801b0832233200dc005208a006c30e808680370014822854d0a8e036c00d8b0d15de0f2c27e401b800a00ec00d88cd081e3cda00dc035007e006c00290450c3601646c681e91b55036e00d8005208a036c0dd861900b2069a0ddc1bb0036001402c8e1e81b7001400d80591c0500d606d803b000a17dc2a08547212200d20ddc1bb007600142078ddc83771a2479b41a79bc2136c05640db800a01963348c0680ab1b6487090e70de900fe01d801b000a457420d80591c1d00ee00d8005203e016464f80e519ad006e0029045007e00143348c07119a150429280050cd200ec39e873f0f4e006c62c8485186500ee0028669180e2334294800507a6096401d86530a961504032869700a90196002803b208a0194043c6171e6d0196002803b208a17dc1c9874103521a54311403b800a19a4603901f119a03a42fb81a90dd6102c2078c83007631cc64d8c8708920a7202ad0470da900fe8a08490807700142fb80550a82151c5b3403591ca133200dc6b50d6e386a002c01b000a33dc03f837a800b00d400d9141000a00ec23280df01ca33fc8718cd2806b00d4002803b08ca00fc6bd81eb1a4e112466390e301be33d201fc03b006a1ad400d800508ca15342218f5d207a22943da803f03e635dc5ab888f0bfa17ec6cb8d9122560b4a01fc54d000a00d401d86b511663d7201ac6c9007600d46e3844519ae001423280df21c6340a01ac46505ee006c8a08465007e001401a80830036450401d80650852428481e88a50d921754043854d01b635846c640db8baa021c00d854d03521bac2fa8e210ec6069a043c01b000a00ec232854d03d6088c6c6912b00fe1f940568e1f0bfa1ac431640658036450400284650a9a152c57282231c1e07ac6c68cf700fe1f94852401b88ca019400d82231bc1006e0328db70036377c01d80050106108c232854d0a96110c7ae8ae5207a07ac4528d7d0d2e026c6f1401b800a01946db8035007611942a681a90bd6036c6f085db088642bc42188b10036082404381bb1bc5021e3568086803701946db803b01b637842218005006a15342ed90af107e40342f5838b0e861d040d48ec31006006c2e686110c2a0bac6f38d7d1bca19e414f8d9c800b00ec2328065035200142f591411b6e036c6f084431e6e06ee3a187410c1e26ec2e640db80ca45046db85eb007611942a687430e821cfc0d48031046a0a4466486cd1bc611146f489bb0b9a184431c8c0d1bcd001601d8065000a323c0e080e71991001623280050376036c1118c9e81b71b2406d8cd70383011c23285410a35036e0e086c91c3e00ec23880db1a05070623281c105ef088c6e341c18a9a17ec01d86b10baa18b4452903d103601cc023839508ca06a4111831b0a82335c0e080e11a0506ee0028465007f088c7074005872a00ec232854d0e861d042a08547035206ec002803f1b86384422186190b9a17d470a82f71bfe13242538dff0a8216442c38c22807f153401f8dcb05ee06a43a08743072a18642e685f51b9a00ec35a85d10a9a15042a38dbf099221bc6bd86010c5a22a482a83a11b3607a43e28d39028a366c18d83291a32344c1418aca874300ec2a681511a32161c2558516807f01cc01f8cf706f71f94197c2471ef500fe01f803b08ca03840738d0721c6336a01fc03b08861ad42e8839508ca15343a187410352) (ReplayFast.packedGroup 6 0x8a46f8903d1c3622942fe88bf0ec61a9c6a48e3081cb03946fd40f9810e382c076c15700b502666ea80991c360fbc6fd40999baa026465783f11bf502663098dd5010e382c0028d7306361504194854702a6452469882af1c621344115408780ea38cc19183290a8e141c0438dd50132353428084df0752366417682c1177a0fcc1fa8e1b10b232ba04cc0871baa146c01180751c66021c04c8e1b0c261d0c3a080ed135a1732076cdd50a0e15042a385e70d8638c204ccdd500b617f404c81471a61021e04386131c36098403a80870c42184c0768d99028203e465740ed9c66366428383230652151c6a6850105da03b2043c50700ea38cc0028d730a8e475c70d85d7010e4444451900d02c63534280915f075236620b1c07523ae021c02d80f9195e05041dd8d98828300146b98e331c36175c88880331156453c02e808c81f3052c02d4087a3ae0b3203ac29300ea386c8958e0b23ae149203ad12b1c160984149405b81f232bc02d80751c36021c119800502c635ca043ce3300ea386c02d80f9195e00146b981631bd247dc6d980051ae632bc0f68e471b3101d66d980051ae603e465781ed06360ca403a8e0b028238cc1598e3105520a0436c8b97131e0f1404383e91b3237546f485e90dd50ace01181411c6603e46578db300ea382c0028d7303da00cc3a187410bce0acc2e687e90c2a37a47488d988567050471980f9195e36cc03a8e0b00b600146b981ab1b320adc1e2899504fe0fd4698885f1ba9050602d8c1a80eb016c03a8c1b1c6501d60118db30b0a016c07c80050e861d0418d832907960aa45cb8b8d131e0adc15c8d991a9a18547dd85cd1bd217a4847405b81f232bc02d8e1b00ea06ac0a08de90dd600146b98db3006607b415988db1c6217cc6ea81d587ee0a4a02dc075035605046f486eb0c42016c6d980051ae603e465781ed00660c8c19485e70bd238c46ea88e10ff6418c2cf8e0b210a3eec1734141804601d40d587430e82050470d8615074a17320a0c0051ae603e40b18cae80eb0acc6d980051ae603e465781ed00660c8c39f83291b320b9417181331bd2135c40088050fee453c47084351c62382c26484f5036e1a3c2eb8e1a80b736cc0028d7301f232bc0f6803306461cfc194805b056601d40ea8d9905c6050403e8de909ae200440287f7229e238421a8e311c161a3c2648d691c35075602d8db3000a35cc07c8caf03da1d0c3a0807700fe07540e88d0d1bd206241d28e1b07d62b0c0668a54874b36cc0028d7301f232bc0f6831b0652179c2f48e5d1c62423c1408ac880eb0c8c19482e500f60b9a02dcdb3000a35cc07c8caf03da151c02d807f00f637a46a680751c66141415c84e315b101d63a0873f1989016e02d8e3300ea08ce6678de880eb36646d980051ae603e465781ed0a960ef43068233100a22146a6807508e908ce6cc860d00b638cc6d980051ae603e465781ed00661d0439f914f20c610d470583a51c6223843fa900d0c6a22146a6807509ea343439a82330c2e38b21d2c73d0e7e34ac8ce8c1b0946375488e8e1a80b7366402b8db3000a35cc07c8caf03da00cc15b8305100220143fb875f11c238c402d807d1bd2168c1d2405b9b6600146b980f9195e07b40198d9900ae0c1440087f711c238c4402875f229e353402d85a30b3a37a22d1ccaf09a6423c8ce8e0a8b3b01e468680df1bf50f2e002874106361cf419483ca8b0b00146b987410e7a09d41408d791c610f2e2f383cb1af113260028d730e7a09d4140827f1c623b2c69842cd9c3609861fc8dfa84170f846fd41798b621caa07ccdb3000a35cc07c8261187a386c2eb81791c6617f431988a50fee12846988153099105e60118dfb0e861d041668d990356357c437861f0b9a338c1058e2d0bde17ec35881791ba90b360028d730bae180431988a511461fdc80684a1059a34c40a28d4c8a53185c41244c99bf615042c788091c15098601180f91b6600146b987430e820c6c2a0873d0652151c2948d9903c225742a682611c6618442e685e71cba17a471884c9218d09866cc8db304c237a42a691511c65153619183290e1e0b9485445299abe18fc10542619b660c8c194889b0b1235341738e3305722b5207ccdfb1b6600146b9854b0646150419480f91b32078429482611baa0fb41ec8e0b1bd2226c2c48df11a9a0b9c7198e2708c60ae42218ad684c337ec07c85291b6600146b98d9903c201242a68e0b07c209846f4454d8bd236cc0028d7306360c8c194882922c605343e882a71e1a35341738e3305722b1a294cd991b6600146b9831b06460ca470d83e307f20fbc6f48e0b1baa16248b18e3305ca38c415482b705022e3207ccdfb06460ca443780f91c360f8c1fc8de91c16053489e40f98a9603e228bc0051ae6145c6d981ed03c232bc6cc8045077114966ea851b87da37ea28bc023000a35cc3a1874102a232bc0f881e31c3636640d586150b9a17a4234cdd51bf611261f882928417389c6fd80051ae60cb42a5831b0a8211a4671822d0892082c59a44c18932146426444a786e21dea248c73d0e7e1ea2232c1b30421117e199900088a70e747d6444d90e22182225c4e31c6511162b490ce883b15042ca440b86da102a20cc2fd20ed104e2bc876887831e5c1e0440b85fa23721d0c30322750e5e1b4883c872b)) (q (ReplayFast.packedGroup 6 0x13fc191832905c6001418d82a920f607bc02e805f1b0a376c6a082b50dfd017e1f38de51afa34ec2d082b50a162e1a02ec05f07ce017202fcda30502381a02ecde505023672020c04100ba2c8432e8b2480bb198c32f8b9a80832e7c59486611761003e655800518fe321c191832919060b940f0916c801b003c0064033800a00cc6aa8d7105063442019d0c505020a1468a400d800a359c0038da7001a326c0f680330082362402e805f00ea023470c830510021fdc4708e151bde0fec1f88dff0016370a046c74106461cfc19481330c3a0b8c396405f800e00340208d89000a369c6b38c9b03da0c8c194854d1c32017c0998d4505c6235a02fc0071b4e00340208d89000a359c64d81ed00ba00cc8ff8dde80830a4c64d804100ea441c19183291bde0fec06f8dff19fe073c12380aa8083326c02083a909e637fc14983fb1bdd01060028d67193600cc6d381ed0e7a377c02f8075011a1f1c81e87f711c238540638dc30bc601048e240c7800a1d0418d873d0652217c2f982a70e0901ae437806a801b001c6f780051ace369c18d83230a820ca40068145029a0a9c6918ff11bfe164413f8587172a286464b81710266334c70c8d5f1b120b9415b8b88801b00340038def000a359c6d3854b0636150419480c70da21b2c7078f7b138201140248043054e348c7f88dc308c6334c13f81710886285a063c293000e37bc0028d671b4e0c6c2a08329018e370c0728dff0b2205742c3885f05523854140848d175103960038293018e370c0248def000a359c6d3854b063615041948153054e348c7f8827f01ca270423a40e58a0e35140418da706461cf439f8329077a16242028e1905ce215442b82b91ff623a45388b9117162e3c50a91090d5a46c2063cd451bde00146b38da706360c8c194839b07da025c6ff858902a6386417382a71a460ae413f848d1715001e149800f000e37bc063815701d2326a063cdef1bfe0fb41fd8c971b86326c039916a80b7016c1fe83ef1915016e88a8c92800f021c0038d8100b60ff40ab8c82800f00341c380e5000a1cf439f8601000e00046fa85d703ca092c3d480c70d4e1b443178df3114a228c3fb900d036a33340ab905f19261b7c0938cf9045e01e48824007801a003c1c39101018e001c895815700e9001e00683872202031c1fe800702ae32aa063c5410b21001e006873f070e1cf43d486d107de0ff417780050a96150400386e90016118c6e38d5903ca2b8458d8b1915f60d7c223829080171d0439e85f32145001e006873f070e1cf43d486d101ca0bbc0638157194e1b6430081a3000a1cdc39e873f194631fc6358c9f03ca192484b88a511461fdc8f2900d000e002c4f289a313c206840db81cb0ece0cdc1be827d1b8220da072c3870d961242063c0050bae174c6b84099a2660ff41ff8dea810f003404386cb1929025e8358e08810f01ac79b4075a0be43fa035c32f19ed01a66c48d7d07c6360202dcd8107f23612020c1b70946031a007c85b001b00146b980411bd2003470d80990a2e34c40078dd50bc601a470583db0d9e20fc856805b1b3201ac80e90e109aa025c719405b80b601046f4800d1c3602640348e0b0a2e34c40028d73001e37542f183db0d9e20fc8568075195e12a42a38541099604bc04381dd1a9a112c6074075800a35cc0f184d31b32452c7194069801e03b42348cae801f02640068e1b00b600146b9800f11b218546cc81e300e9003e01180411bd2003470d809900b617a43e88e330c12145c69880051ae61d0c3a085471c1613f426d80e500d2269c42785cd056218546cc81e300d632bc0a58d4d0582003a072ce0b0082082c6f4409995de003470d80411bd2016c2a380990c22306c04b82d509fe23640e0409995de01046f48547013213f4282814d01c9026604c8b0c81cb32bc1f28dfa8133003470d80411bd2016c26a80971c66136c2718e0b029e353204bc7410e7e184439540878a8e021a034d01d07863664034812f1a99021e097914b0a0900360208de9000a35cc2eb80991c160f9c0438e3309b600340438099008237a47058e3309b60f9c2a384fd000a35cc18d85410a2e07940f88d311b3232bc6af8ce3030a05c4517408780b600146b9808703ca07c46cc81dd195d021e02d914b1b3201046f480871c5a00146b985d7012e37ea043c0411bd2026470587410e7e151c0438d990faa01046f480991c160f9c2a38e3309fa1172043c3e7000a35cc2eb81e500d6021c719911122f64382043c0051ae607941f38528808300146b9854b0082021c70d81e503e23664657886f0c42040c23b40878082145c69880051ae60c6c2a083290a8e184c8a48e31055e0a140438dd509a212b45d14087804634c40028d731c620a14194831b055e1d0c3a085410a8e17a446c85cd1c16133425589868083008c3a18741010e382c02080e51c36184c2f481890b9a1f6c00c851d23a103960438e0b0133016c1498dfb07fa01d60ab8cae808337ec07c8caf013237540438e0b00ea38cc63787430e6e1cf439f80e519c62bc4579804115ca110422184391c4e08a437e86850d0637c455e8fbb0bda1b1470d90671a9a38c471688f10db21d8c3b2868d114603c425284e1092d010604c80f9195e039467180051ae637542f1804100ea38cc3a1854b0a821cf421b84630c8e) (ReplayFast.packedGroup 6 0x197404d431b8dd2006a189c34321a90c2e697830b0f1e1e24634430b9a5e30043c08c0285c319dc3c9906c857f0e3c1c8866c857b1af44629108853f01e43ed4281975631043768c5c84fb0d54746418386a2060a130c55b05e608a6133904883130c74812401980320622097c019025d044600c8110801b0064006400f8032003a105c0190fd103c600c80f081cb006407241ff80320af20e7c01921bd037e00c80de818f006406340ab803202aa0ddc019233d021e00c808680eb006403a4069803201a202ec01900b9023600c808c80670064019402b803200aa005c019001506b68f482ba835715a48d041a986d2402a013d139004e3de40f18e82804f07c40f28e5880430c84170401984fa009c0108257003224cc0ca8efb12fd00660108019004e06a44a981951df627520d4c027004209644bd894f0042009c2e585b90b8e095c2e085370356065406683470352274414b8f530502082c4c781b31da906ae4978195031a25a477d89068323155c78f8602804300844d041178ac63d22013c9d9004e00644ef402780422684013834704f9009e4a780270032171c2dc811704a619fc0d681ab2042171c2e085b90b9606540c8896903fe238c0e782bf0366262a0d6c117004e0c2c00c85b90b8e094c33f81ab045240820d5c1690376040208bc027061600642e385c10b72172c29b8117019a06540d582610f3a342c0d642618b8e170435280cd031a08a4810816904c23412114c5410522001a0d5c0cd0b9616e42e385c10a6e24740d690210d4a275c3458d06822f045c0ca897e822f045c2e385c10f3a1a940c6890d02d23dec8104117871206340ca890d046e05a476c8303022e0a0481082291c61009e18585cb0b72171c2e0836f0a6e0dc41b6829f07020c4c18d81ab126e24bc013893286372604066868b1de90c4e0d5899912ae26144b880cd03923b6a185c77f13c606b40b4827c839f0d3408a81cf21e50c168fb8f6882eb15c40ba42db8c56022c20441b98372008a16bc2db05ae0cc2177c5c30d010bb61eb859885d70d547aa40db87de036a16ac7850825072e3c981ca859b0db420c42c18ac6130204bc31f012d08063388200857f00146b540658f1601920bbc33d02ed0af639e89ce838f0c2c0e342b986c22632159c34919110ac61938c10841f0cfc10742af85de374204bc32d012d0aa658b8785163506261a483710f2e06241e041af84de04dc88941ad835a06bc39f837106610a9e1bb8330853f171c2e0837121d90a462958590850b099c15041dd8a56165a013c68b03923dfa00cc027134200640cf89d0804f006401381dd03221e847e683490aea0bac42941dd80320a140ee829106de0dc41ab8575069216e42e5819512ae24cc4a585790d161e1424781811e9a3c44329870902e90a461c08236850b00640c842838a3e164200cc0190043064c4a7401980321e8c4d04019934209f41aa81dd0ace171c2e080271d7e0dbc1b886e70032008435285a507450a062dc85cb1ea62daa13ec923031a253a00cc79f00310986486891f0d1624aa0a5c14b02ae1402125c52721f908ce2ba829e84571dfc3b4422993be082e4c786ed138508163d2882283ff275432f8974837706ec0c689530cbe24c20ddc9270cbe242206cc0d90375006600c80271e4a12e406141dd82d21cf41aa9020839f006401380bf1082030a0e5c66b05c20c4c18f903f0a7e0afa0e0c725076506de13482ff055506d639c855b0cd9068e2288539096106862f390408313003c17d400d8e4a1c8400641638f3a1d5a0a3c39d089d05062b48592825f0244047800a824f0f4c7158406801f185c81f864d001d044632686190019043e7208eea8207013c23082cb01f317cc0ba40238046272a078c0231a8503b601188c681cb008c08840df80463482063c0230d2902ae01188a0812f008c102408d80460af2043c023021d01d6011870080d3008c37d405d80463e5a02dc02303fd00ce01186f88057008c22b400f8046424a006c0230b99002e011802a80131e9c11b4007800e00340048087011a0174002831b06461cfc194806900ea04cc7dd84f305ca16c40a6805b098e0a9c0058033158e003c5698acd07fa1c646fc407580d20c8c19482e3213e01d400580971bf20fbc6e940978016025c69a832306520b8c02e8adc812f36041f78d7a80eb01a4191832905c6427c03a8d771b2e360469983fd0572025c641407580d20c8c19482e3213e017403a805b012e34d46a58db0812f0014194831b05520c8c171854102a63fc40198a15031a29c203ac32906460b8c84f807502b212fc002832906360aa439e8ad116322b745838d350dda38ba03ac00506520c6c154854102a63fc40198a1b031a29e2034c00506520c6c82f8625012e458c15480690646053417180ab02a601d401983e3171a36746f382b91a7502ae3a0873f0e5a1cbc2d8851d21790236003800d010e0232052c4950133156c650406b80920b7a004c293001a002404c806b0c4a16aa04cc3e707f2375c035c06b01310026006800901320034003808d80ba2bba02fc0e700010026003800d00120a4a02ec00500ba017c6aa405d800a07bc0f48d50801341bc0248009028a217c04980050a8e01cc03684ff00ba0292004c049001101d66fb8da11a7a116468e405f83de07946bb405d8a8e))) (q (q (ReplayFast.packedGroup 6 0xc2621b844106ee0c245208ed902163afc7a982970aca3bec21682910716093c00390cd1e5d0dde21b8441089e290421b8441088a3afc0548efb06ee315c629857f1856197424387b716e1113e85a8a408897093c1c844478dd212d2220cbf103262a9221bc40118a110c61a8883a88331df434581a8881302ec81c4407a04e180a201cba70dda30ea10fc73f085a0204864854e842f085c10f83308803065455243c3822a05721e0c1130172406a1ddc74120f1026e04d91e48767026c30243a3896e20821c8c6b91fea41421a5c65d06950e3e2ad86ed0ea10c263ce8822860f1a2c32e84870f961aec184830720090e3619f87cc8717314c3bf8c5686ef2a9c5518a9314d21dfc2af8d7e86af30541ea880686831214298432f8862002a196c81705f10ca62ba82f6864317cc0b741cb8d26072a18fc31f0c7902ee05b80bb0015003e3b8800e863f179c2f282ea8637430c25a42e78ed61db4387868906410afe0fc81a8831f02a484141038aea006204dc09b032a2542077c3550aea040c119805301de0b2c2f782ea82cb01cc7b190ba8137274c20c809b065205940c789cd216a246a0c7c2e702ca0ca415f83b308320c7c0c7892d0ad23afc42580a901fa112c1c58391071e10da0c7c419216a10641d9802b02ca0afc18f818f122a24a44118699122e248432e83570dda2efc48742e782ca0afc18f818f0a0e0b9c285814112290b9e0b282bf0136050448d4165863e026c0c7816513520f040b283290136273418d831f0aba0e2c1c8832d05cd0c6e20c831f013603fc5df898885cf059404d8419065227340c789a907660e2c1c6885708021a644e3862b12cd059620c832906820ddc1d1857d063604b44cd836d024a0c7c2ae8165057e0c047508b5b062a279c22382e686370c7c2ae816508320e2c1c8838d09ce0cbc43b8739010a279c18d84ae874715f418f855d02ca10641c58391071a00ac0b1870f09ca0eec43b8739010a12c45df80ff13250dde18f818f0a1626ba1a0c18f127e0c7c19482bf076610644ac802b12aa208c34c8941129a19741ab86ed177e24d2194c18f05260ca422b831f0aba05941e1886d10aa0ecc20c838b07220e342858403088212c4041812501fa03fc0ac830313210ca615f88230652115c2bd82bf07660c7c0c7834106ee0e8c4d289170a1615a420443a38652115c20c831f031e0e2c1c8840702ce0e8c4308871120615a4425893f01fa113628584b087470ecc20c838b071e113c228865d0745101e19484570af61cec1d9841907160e3c1e1840710ba113c22883a38cc602a475f892104b2242a1bbc41907160e3c4de89291d7e02a44aa845102ce0f0c42e434188ae0afc1d9856706ee106400d86e90762194c18f838b07220e3c257886d10e60f0c3ad8167089e2502194c2bf063e156441189b8857f026c4e48329124a0d042bd873b08321e943d1877d063e05942ae83c3057e239c47c89e113b608ac3d9898304a625f21a0c34108310ca620c879d0ad2212c07e89e508ae0ca418f844d0ab61ce40c7838b07220e3c4d789510a16059c1d1444d88b210621d9c419063e0ecc2ad844d08b31e8c4f0444d876615442ca43b3876610643d2818f135e12344ed43b3831e26bc1d985948813106418f838b07220e34425834701fa3a84258886d10ea0f0c27281670e3224e21d9c5970a0e0ecc20444478e721c3c1dd44098aca106424089bf0d3210221d9c5690aca111c04d83b30af612044d943b3889a0494492831f07220e2c1c7873b0a7621c425880ff08ae0eec3878419063e128c04d83b30816264222bc09b1391113604d84411391111e0b28481122d0f0e1c8838f0e7615ec357431f8786268c18f89c5088e2792225c823137d111e2b1909487770e441c683ba86831e744f2431f88320c7c14b89c4863f0c7c4924329813615ec2bf8944863f10643b089c5063e158c293858f02ca1cec1c8838f0efa1e8c3d289e10ac20d0434688f121fa0ca2220c73b0af60cba21bc559086b114422684b08813120424689b48137148404d440787160e441c7855f0811026e87a809a863f0c7c4a8409b8786268c21a90fd031e104c492818d1776101c4aa877f013510d61e18435034e24b40c68958886b24440c6893a88330f0c4d144138ace1e8c2c944098cba1aca203c18d12990cbe1c8838d065d101628390fc87ef1df441143cb809e40421e2cff704bd0f0e0c989508783142c4e443bb857e305a1d9c9c5139215ec3b0873b031e0e2c1c8838d071e1cbc4cb871909ca21dc042866d096205946e780fd124a305440343a585be05bc0098f628747219c25843778a0e164a1abc38b07220e3c2ac850b089e1134257409b87160e3c49f8941120611fc04d4337878e13e2197c2bf10ee139a196c0850961063e4a8818f0ace0a42190c3c7235a31ea18fc57f13c9063e295818f063e165c3d289a2863f27840c7852b21fa0c8429585910e0e165c29e853f0aa215a4197857f0afa0c7c1968337137d0cb63ce832d13390cde1a0838b13ba121c19b432f8e72059c1c58391071e1abc42e832f031a24842438fe2865f26c448b8341065d0cde058829c865f1ce41c8838f0ab61abc4738328865b31ec3b891308653276c3eb89b8831f063c29585910ad22492191c2b51ee50c862959016863f24443ce892c8137) (ReplayFast.packedGroup 6 0x110622080c904bd120e3c584828913065453640658aae01942448f1e8b5b404c2a0811502d20c0c1a1836d04d2085c45d42bf8d160afa2bfc62b0d7914762bc868b0cc243ba164c57f025a1c6416440878a3a021a169c26706c20b4a161c12d058600f22d5c137153916a619d86ed0ab616a424a850b207516a637689048b0b3d7c1c38f3283e7125c2c24017802e004c0a141bf8b6206fa0f2c1e503e607bc0f08f7883e73d640f48f2883cb3e5479981e51ed5079e2d481e703d207cc72c41e79ef2079c74141ed8b5616b40f681ef1d0516b672f81f11f2916ae7998f5903e6393a24bc5ab092e15222d5c3ed07f20fec73345a99f2a397c0f58f6a8b4f39dc70683e71cd916167328e74804329842c28a74801f150c00780208b470a7428245a1996a2c422cfcacf04ce2b6a2cec2fd04d2397431e91910c220b322cccb7917aa072458a4593870e08da2c2c1b314b111fe3218f30828f11fc0a3400f801e0bea0e2c3550aea41f40e244f582b213d40b041c183662b6a006c793038200322c1c6730e1115c617f856c847b0d7c11e456d84d2356a086c10d0232002a2afc5752026414c83690dd075d157634582bc878f0f1c87c8282866b198c833833511dd153686682248a5f121c29743a78d160e9a18bc29f08ed080e18b820310a5152e3ee82508a5f1edc2978ca88a3f147c51145499f523f3c1fa8e76884310a430984208a8f197c0328539a23e119229bc0af165508ce1198a508a630bf445d45298406137a155c325062e0aaa292cab105aa29b228dce57176d145e36286cb20d9139e1678a8089cb2d4c3c28b4e89c3298c3318ab289bf0dcc86a44db8166281a249c58109261dd43c88c6489af296c0d98a648907120c29842338f0a292a063c73d09961b742a78233018e0f3c58144d38cc22932268c0b30162283a1e1c69915710ed632e866114cd0c1e3bf881e85b71dfc18342a3891a0b6a088d0cd02210a56151829486b70c0c1e1431386da0c4a139c56905210596207816483ff0d540ff407586b60d74536406986b60d7c1ae8a6e801b1e4c0e5834f046601a429e82730ce601d400683b484670d3c03482ba838b0714028804d0465132e2658ef28223443c08844cd89fa04fc5e9437986da0de2165c0490595070e88781c288af089c22b44bf95621e1455c449d893a140a0dcd05b037208b20e9c1d3097d021e043816089971cf42b690708993109c21085e92165131e6038942898316d432244bf8e520ba224ec49d0e59078e00084bf1cb6078c7b344bf83da395225cc0491f3112c600084b103de07847bb44b19f2607947b344ad8b621b5a252c5490949129e0b587fc894b151c6d48330892f0ffc1f98e6283831a840e0449398061e145fd4491878e220a23dc72705d10b9e1738ab6854f1cfc0fe82a680b70d4405c805b0226061222ece771cf61aa473c4139827a04e422e44698cde16cc17542e785ce2a82231c485153111865c98c010dda2faa22ec0b9205d0a560028294872744fc06d83931f39116658184fe889f02d414ec13d053902e605a80b8884b19ec384434b8aa6155454841098a460422064c195033627d40648253086d0b9e3768a78853b04e400540c9886e032412c877d032a1b9c10ccab70f162ac20c1c183156a1e2c55d41838f021e14559411f95721e0455b40ef8272042c0ae40c9886e032408f8121032a0d4426a90131e9a045418180fb21e614f405a818f00160a4c09e848b02b201c4039850515520c7488c82590442216c02a80011f7e3ddc78d8f931e0e078410c40c9832a10dc7fb82970782032481780ef06523df405a8a99052e0654550819515623084085800b032a060c536418f8a46113a0c1cc21021615542428195157215e434582d511fa23fc3e087b107a21af42c5909d0c4a141c149812f084903260ca8ab7032a3fdc54c8437052e0654550819514f210dc12c8ff7052e2db40ca833b0c0623bc3ad8ab105361f643448625019214d429985830696063c04c40c9886e06547fb829716da0b9c12c84851562180c47887b111de1d6c19d8191213a141c14983c7019202a405a829d06960e6c215842508f6203c09740c9894e1c8445e83710e7e0d440b4901b0306389429e8c7d0662032427f445780b60cc2173c195156e06547fb8a99032a11441738a6c88a3065455c42e7886e0a5c0ca8aa1032a29e4242836905cd113e005812f213110de0ca819f15110b9e2bc86030322239c283850d1ff60b9c14942f780fe11041a48575202640dc61080a901fa10dc8968ea10ca6113c17b859508a206545d28b451796422c585445194ae29f452f908b14e5113e03f8437075e11042ba912d052e404c227845110464372228c07f086e1b9a227c401046d0bbe429809f066203d471282eb0b6a0bba21bc07f08821e8c21b44478f3e0c42222cce720c90ece22382ea8717007c12243778766201205cc0b900150b7616e86e30e6101fe03f8c54861316d42d6407f80fe0634552407f886e11041848377148205a485a82971ea63afc76c8257058e3fdc1c580b7224e042c00580fd0aca10b487e829101564494283815502a6001c321807f0a9e32d42498b0101322b321bbca41086e110418490b504ae0e2c76c810b02260d1c75f8569052e05a41b78291000e094c061820301420cc42a786e50449)) (q (ReplayFast.packedGroup 6 0x3265fa800d833e066c006400f85e60a12006c1890b5e0644007800d1fee16bc0ce819508c60654007800d02362a84007800d04b2065400785570e8a0034064807f0aee14242c588911ff6047c0ff82d50b5a139a0cec19d001e003412c819d145a122c007800d065216ba0cece530b5e0a24007800d04a6067414b800f001a03240ca8579090a087463a858b11223fec2924289823e1142119c719150108762aa834b052e2a0a08fc11f086d0866055808181021a8c07f41ff8aee003c241419d801e3fdc0064191801e094c006411f823e040c7294189832a27d208fc11f1ca60a5c7fb8b6d001e032403f85770d32122c0ca83c318ea12142c5889311d22a8454c81910cba29e43a590f30dd208841d0411f801a003e0cf800f0b5d03fe07f8188801f0654007811f097d003e0ce8529001d06760ff811f823e06540ce800f832a003c53c411f8d32065408f420786060d0c08a91191d420de40ac831d1a8d003e2c0800f04320a24103821d0432003c3be82330dce1392119c219040e0d243be821d1d42003c244902f0152308407e906d0ca6422c154421d8432003c0cd8232843308647298169001e09d43be8581061615d41d7906d0622414c81785ed0e12028436e42199ca60d1c3be8ea10302065412b816904ea081c2ba83af20da0c448178329030a17b410a8709043a00748ee80a514da296c54084d703920bcc1bf8f20840f0654007811e83970d045204185a24e3b1c0c2400f839616cc3be8219001e1b9c729400f86e21df410c800f06921cfc13a848f1ca615d41d7906d1fe240bc2f680f50662193c1038243072a1b6c14b8708891f0d243be8ea0890b123c2428a968433072c0ffc1950431072e34c8493039609d43be84c313d60ebc0ff905304290cbe19784da892706542df417fa24e3b1c0bf44918e761ce4634448997b61e145eb42f186720bc21acc359180510d639d8d5c874f0ccc81142c384ce0bcc16143638efe0e9a086c2ff02190b0e1b182c286bb0d0c2ce42298ab608a21acc4d50a3503fe89a80fe85bb16e4521429986660d6210bc005042d0a262498cac838b0d74248400f8632003a0dcc325037106b61a88b3e81ff0c9416e40a58e8206b2006c195001901962838496801b10dc00682971c9500fe01f8a8e80ab04bc804800a801b0654532800d032a2a82006c00d00aa071414c80a51ca6019424586ed0c0623b438d8195086e03fc540828914b503fe1a38ea10d961222052c1c5086e003403f85770a1203fc2458065014a06440ca80fd090a10d2245c195156d03fe0e2800d032a03fa14cc19505310bae33080b308c9087e085821e85332ac421b8e530532003453c81c50d0e0d1c2b78a5b0b0e151c68086828533071455b41d7858e40e405b818e838b10dc1a482eb0f423f3414c902f04ae3a846b181d7032a00340e28a7909ae296c536852d15010a660ca82eb086e3f3414c80c50f422a642428eb285d70bac1e1c19515610bae0ca848f001a394c032800d038a135c000414788ca0834329830f1b1e0baa032c19514f101561498195001a0154245850d086e019455b8a79032215e41e14065801a015421b8e530a1a154c55b8ab114f2180c032865f11de14d4299875b0132051c07e843590ca2a6202ac195086e394c61080fd205e02a421a80551f9a2a6202ace53184200340e2850d14f2190c02a8a5b09ae022c7ab81531c99168e1e885a28b8303f443244db89b6287a2dcc195200d161e55b8ab109ae2a8432f86ed1eb515b6518815889cf2ae42738aa48a6f06cc7ad40ff94f22a8455289f5156e03fc052452d83923caa23ecbeb073a2f72178c1f905e10a2619c81b3051110d62aa847d073a14340d188930b1614d4299843483471c2c04281a286b30d6467d428985e60a22248c36b06ce2d92244c523027e1242178c26705e6195a16aca7714f60b54244423d86660bc411e43418682294228ec12f0a59029628480a4890714240c8400d801a10da1a0c7191449003672981152036404c29f8863024216e418181950b020d04006897909aa14dc1bc835b02b21b842964341a02614fc29e81152036218c090874506060d0c2c0836f04ae147468b856d064a299419f85c10682141c2c38c7515622a641ad87cb060a1a2424145c18e8a15dc3518ca500fe091c241d08d04a2453427a434189060d0454b448389062a622dcce53032a3d3455b4537860615b228ec3030686095c28e8a1c8a530c0c2e4451d8f56095c3d3410d84d23264200810c893b410447544419cba1902200c16d0a510de68798863004a358c0a1432f816214da0e8c24703a20cba1b4c3e51f850cd6134834320b2088a0cbc49d09fd060e1a18378801b10040068489032e060c0ca80c914ca1224672819d023e1eec55b419d9e9a392a0c1c195060603240c1819d0b9208640cd8334833b401c0ce8785033627e20cec19b0339060e0c18f4d01922adc3dd8a6483071df41818f4d152a060a19ac9e90f7627da0cec9e913f227cc1b4851c832f065454c88631c950036006819d032e2a920cecbf1001b06542208a89033a1e242df800d1571067654485b9091206742e089f5153203241a6811502fa02a419a8a648b832adc7a68e008b7f2a243c78ab68b73218c4f543a78cbe0cfc1d345b38b662ac40cb8bfa8b671e442d7c1951511) (ReplayFast.packedGroup 6 0x42d476c80fd16fe1dfc24a80990a1609cc5b440558256015402b8ab101123afc05490b5052e017455c857b03ee2a82044cab11fee017419d80890af60c1c54c4089a16a2ae202bca8900ab04ac11c829700ba01546238ed901fa125404483f7080a026202ac05d00aa3b640858ebf015242d414b857d035202ec02b81f7189a1dfc09441f78dda156c12f81f716a5097e0fc8d4e83533b6407e90b5052e03342be81670676097c137868b060e1dfc0d48b39061e0e5a02ac2971fee015462380899db203f475f80a9068e033424a86ed0ab630cc1398c1d0a160e7424080991a1e1df43f68ea1007a2f5a02ac08d00ae3afc05a8ff71db2042c08980fd015242d414b80cd0afa0cec12f826f0d160c1c3bf8ffd01122f04295830100a909be85a82971899097e2be81f7186e19742d4824f84e60a4a11cc2390236097a11cc12b00ba097c5f58bfb045715a41a88ff101fa3fdc5f1865d0b5208761398bdc83ef08ac3bf840682570034555800d16ea003411b805d0e8a04ac14b87ae825701740068367019a15f40b382370efa0cec3a2873904ea13540b48bf518b2310400490a705020d1c2ad860306e2239c47688f30fd6204c38d803d03162f440928301038e20cc0fb81f906622d241378ff7023e30bc58880fd0fb223d40f7828c823f0a5c80d815d02b202d428e405d80ba047c60f812a83ff003419541fb83262ada095c12b00bb2adc0c9805c8383064c556412b80ba04ac0c98a6c837b00345ba412b8aea017408f812b0b2a064c3be8ab1170624043e183a714b504ae02e811f03261e5455c411f801a0cac02ec05d023e04ac0de8efb031106f61a3902f18421e8419480a901fa41b47508653037a3bec0068ac5163e422c5ae41bd9df60034610810b068e1e8475084d5205e3f341948d63028641b432980fd015206f45308a7f211629620dec7a11f9a0ca42ba83470ff209d48a381bd1d420334006876109aa1bcc3978ec11dae04b40d2c1c1165904ae08f805d025607ac5be812b034a208c02e811f025607ac55b811f0efa017409581eb1fee15ec0668c63057e2d420f5c5731096042c81c82970ec213540b4873d03fd0696095805d001a06445ba800d1fee1df4555800d0af6033462c82bf169104ae08f812b034a2df408f812b034a2adc02e811f025606941a380cd03d63a846318d8b17b107ae02e811f0256069475f80a9052e1df40f581fb18922d0c61486610a5d07ee3be8c3518c634a45a841eb8efa3afc054808d00ae04a463141a584ea1e8c0cd412b801a047c14b805d0af61cec0958c3118b62ab45bb8c430ab208dc345848702ce0dac06684950efa44242ae8f1111f223f4336871d102a10fc075823903d62c4a095c00d052e2dd40068aab001a30bc0068167046e1df461080fd205e02a42bd873b025612542ac8c59221614bc47c8653010a0874336412b801a310208fc05d0af6135408f82c71fee04ac064819f1666208c3be824b16c607e454580cd03521a2421682730895067e3cf837a82573fdc16385730ec205a4095827321fa208c293877d07221ea40038dfd03fd04ae0068a8716be2cbc0c88bf3019a07e420c411f801a09d4095819f17ee15a47a4800d17ee2f945f6827317be0d5c240811e833f307c064412b80ba067c600902f02563724836412b815215ec3be8a8906d62fec5b080cd221623fc3f9818b02562fec5b0812984e60226066868b1ffa03341b5857b22161a2c47e88ff03520a4c38e88150f821fcc0d281fb091a15fc07582390d7a062c044914302520dda0cfc00d0af61cec5438bf717c22d7c0c88bf302ce0dac8298c21033e1df42438be901fa23e447f8f3f092a1564042868d0ca6087621e83b2833f00340c88bf30efa442a02ec05d033e087463490390ae6212c085829709aa05a439e8fcd03fd08767fb819d1f9a09720cfc00d00ba067c5fb8c05210e0f120cfc00d00ba15cc26a81690e7a0d540cf8bf920a63ae461080b70216111c0ffc42d0a9e07162a6824e833f00343ca8bf4833b003485a8c5c83370a5c37382b28323003411b40f59efa066a02ec00d00ba06440ce80f50d32067a07ac34702d21cf48178c21228e1e8406183af1d42027c07a833106e23bec0d1c00d155e2de42cc8b1517aa0334161419d801a067400681a3183e2fe20d1c1ab0191064612c8190833f3bec6304191801a06440cecbf7035630120c8c00d1e4a0b845fc405d84ea01740c88297033a068c0cf8c4e8347003414b819b056631120cec00d052e09d40ce8683033e318455d8b55170230e46338ebf0cc203341398979182a0a4c1ce8ee2833f00343418297216a355c6188aad16ee2d2c3438281019a02cc75b89791de1067614b827503360acc0ca419b8f2e157a0c8c25f00bb003408d805d0322066c62790b51885066e006811b1efa066c6224191801a046c5f48bed0f2a2fba02ec05d03223df40ca819b8f461b9a0cac00d18bd06460c490b518d106260068c5c80bb0174600800d03122a1c3ca8a8c8313308407e902f015215f406482730526142c3ca8bb916ca07145f38bff025a03342ac8487073a062c0d187ec80bb003408d835104ea01745fb8bfd17ca3ae4139848717be305408fc4610d0e114a02ed02f184202a407e80c904e601741498be717fe12041ce850b0ab2068c42b82a315c5)))) (q (q (q (ReplayFast.packedGroup 6 0x8c34d8c03176e0b3c47c88e906b21354397856900b23004301807480b315a41aa8f251842067c3cf87f9021d00f601180f5003e0dcc01e805903f6064c04d86031542046c1258a6520ce2a6204dc69b15720d7c19988f30f86051c1be4059804603d400f8373007a15a47a48a8902ce1a6c601836b0af612444cf8c0108c22fac24a855b0c06239c47688ef1ff61abc438875b0eda1dac32587110e2e0954598805917c61a9c117827321fa1a441498507116e12bc1cf809a80b3198c0598105043900f62b4816906aa414c792819f0f3e080c05283af0b0641b200fc01f007a041c01e80590e8a1ea400f80f517f62edc60182cf11f223a46c1882317c5016601e801f00b2041e0c9808d957208f45404059807a007c011822f06b230045db8c0320a6099c2bd82cf15122fac15082c911f604b424a82f30f7e13ac274850b020d00f607a85691e9203d43ca801f00b200f40c98aa10c0623cc3e18299150100f607a801f0f2a016439c8569004605a45f584950ab6180c4738a890fd62edc0b3857d007a1abc065842b09ed01660fd8c00803f03d400f808d00b205040c98ab915420d7c11a814785ea296a0a0c0f5003e023402c87450d0e1ea42308bfb17d608ac598865f1fda208c341408d8ad2050202cc08d003e03d426a814704c62ae41af8aa115623fdc54c8a5b08be20e41398759151e01641ce82a2828f064c046c01f01ea15a40468141a0a6149c3d4858e811b007c01180f51802300c39e8355184203f4085826315122fac24a857d02ce0dcc2b484d502d207f47fb83bb17c608942ac808d10da09cc23e844d17b9023639d86af0856153a00fc0f50046098c26a816906a2023421882a7003e086207ac00d175602ec011825701e904a60068bc517ae180c32f853881ff1bb42ad805c81eb003407a874501760a5c3438281068e05042b780ff019208dc09281b3070e1dbc79a40f5801a03d43be823681eb00340a080ff004602ec1b780f5030215cc81c884b015203f4064805500120ce426a8129032a0be447c880d103204940d981468303003411b8057a14e1e9c02b8c2081eb050401180bb052e13540b480f50ae6087c42540f5801a0d1c2b7829701ea2c4c5a586831aae0a0434385368283008c12980ba81ff008c05d8141001a1d141a38ea104ae094c2b78301052e13540b482810d0e1e9c06481810ae60b1c425810b0812074464c82c50e4604c407f806d024a06cc0f180e91ca1060600680c90e8a2354341828b1eb505060c480bb1842042c18083471d42008c26a81690282102464c82c504e204c406980fe828302ec011834704a6032412b856f024a0034617800d03663164095c487000104960068b10823f00345e840c9801a2d22044ce4913823b2202ac00d1555008e02a80231ea62d6400dc0231ea6015404490b5003629e45da80c91df62eba064c2971746156c06682db06c62e747fb8b268037008c04490b51ea601545da8bb30192307c00d410f8b2e054c087401b8046006c1d882971ea607ac86e40c980463d4c04487a31fee0ca40cd408980463d4c02a8089017b064c53c4089804601547a98b9280bb32043a64023801a2dd40068055011202ec04290f310c602f43a284d500461cbc094800904b20de410389790efa017463b8aaa817b00340428f4d18b90226006802300aa02243a280bb068e3a843d382590ae22eaa05dc00d1645022604480850b5a15c2011c00d00aa008c05d8297188102ee00680ba8113003404440bb810a0d3405d819303022a7a05dc00d113d008e02a8023010a07fc0648ce504b9008e00684a300aa135405d8745017a07fc06483c1010a045418190f3061a06b411080b504d609b401183a1023e1c0c03785e70b4102f6006874509460dd45d58351022a09a417f81b715520b9464e81db11b902ee05d8f7d033902ee0068055011303240428f4d038102160068baa80eb3d245f5406980da02ea02ec00d17861eec5964057a05e0d542ba816905dd015602a805d00ea021402b8ab914da1e0c0348aa10a4e046c044406980ae01d455c857b00ba01543c180850ad201a424a86ed0ab6180c47388ed1ff621c43b6868904e616445478507095e12cc1ce80fd153222244034075810a06ac02b808500ba01d4293811b02821df4536808994ca1eec87e8a9880eb015c02a808500ba1354558807514da2a843c68495046a02241398a8e81132a8430188ef102223b4438855b0dda016404c84af01fa09fc1ce8807041e2a6405e8a64810b003455580578326015604280571df60152042ca8904b6046c5f58b6100ba125402b8ff70ad20d447f880fd076e02a42be8167019a2f8c5708089010a1f4c13980eb0117022c149405780aa03240068aab001a0a5c13a805d0e8a1a1c1408259024a04ac0068b75068e09d426a86990e5e04a42b781a31ec2015c00681a4825700346464125801a0a5c1a3833b06da0c04750877d0f360494473860318810496006857d02ce1ce43f58813037a32e4066818b024a071c6dc87c88253003437b40898ab61bb439c80890a761abc43888e7096a110c1c740898ab61bb421d843906360e3a042c55b0dda021447481b5096a10f41c7405786ce059c19d8739025a099c38c803d1ffa1fb43f887ef0ca2205440e82310571015602a812b047201745bd829716de) (ReplayFast.packedGroup 6 0x3a4679809702b208e4095801101da13d43bd87a6847306340cf8103015e29ac8d842379d7a302c76183ad03cd04462169125022211da0dfc565088a1ae20ddcf6d105e4492078ca6d031a284a074c5b11a7d039e2b2906481c7282432f8a3a81a70ed452e865f1535031e2708a96806f28342698a36805b00dc016807984ae019e1c38190805b00b414980c7048e00dc01682570c860c0c069852102ae33ac033825300f206fc122406799d6137403340d38a861642063c169009728140c68a5a806f034c0168169048e094c12b90e9006e06ec7ff90ab0096038c008915503e5012e0b48fff2156377484d86430d06381457d893d0962039c668403781a600b42a1804b04a6095c87480e901c63d3c08b8037048a031c2d885bb21561a047028afa81d308e448980f11aa6237a025c16d02d6002c026804b11a643a401b80e382d202ae0bf818d025500de2a1859100c20562016c16b045e091c126825304ae02ac0b5816d025e150c016829103220e1c01b80e9046e038c64840e986320c9c0258d6d01d108e64698ec3122508de1eb8c91197a330466c86070f9d03a60b4886911a600046cf8d1b04fe062a01bc0e701d231c401b865322dd03b626f801701d901961a385750f4240fc33582bb0bda3f340b4801f205e019417b423584b20642022c0450086406a118ce3d01ce39e2115c01f05ed087e134801f022a0d340908f4d05ee22ec554813f128e0ba40ac85232069087620d804923a108661a782690ea61eb417e8d64801b00342cf4215801a0a0201ac00d0069083e0068dec840f00341e64203801a355a0ffc00d1971056e006815a83fb003462d41fb801a30c20fbc00d148d07ce0068c2e83db003428741eb801a14420f1c00d0a29076e0068a20838f00345e141c1801a308a0dbc00d13e106d60068a7e835b003453a41ab801a2e620d4c00d174106960068bac83470034596419f801a29820cec00d1675066e0068b46831700345674181801a2b020bfc00d14b105560068ada828f00345054141801a28d209cc00d143104c60068a3c825b003458a412b801a280a08dc00d15ed043e0068c2c8213003461f4107801a2f3a082c00d18b1040e0068aac81ff00345a640f5904e17fc791409d813a0302063c3d500a60e4205ec0bd13f602cc4ff40bd815e02c455f40b980e60912050c00d155e0634524409b801a284204cc00d14890206461854a80ef028423b4075827e11ea032c31104fa0284063405983e6019402c854907e23ec202cc3fd1e1500860068020808300f4129801f05ee448c01e805900ee016403a8041007a0f0400f82f7052e0ca409c8c21205e11a408580b5001602043f38a2a81030c04394815f04ee1a94039845880ef0964004c00d001101660068075008200f41e08ff7003e0bdc14b873f06e2096439380590b260d440b480ef031e007422b4075807a0964006801f05ee00f414b852300ee1a1c140807480ef28ac006803d1fee0a5c234902f003e0bdc02082370efa308408580b902a605542918643006a0f0402c84f1042a2134352847900ee32d45878a5915ee2c54562868b090e0af202cc00d02060964343828101010106006803d003e0bdc14b80410d0e0a0404d8059021602f405c90370a7a44c404c40bd8136007c79d82f68137003401e8041052e1a1c140801f05ee148c04cc25900e9023609e815300e63fc429e850480eb0f047fb82970101010600f82f7007a40bc610810b01720ca402080b50aea0f040b483d10b461514239910f099628aa020c00d007a0f047fb801f05ee0a5c081837104b21a1c14080750102148c08480412261020600682df006a190c7eb8fb705260f641f88fcb0f723a1203ac00d003e0bdc1b882fb0ef60c0409f82e910de33dc3f2810910b600d402ece851f963f5c02dc3e50525016621883511fe205f4227911a80830d4429e849f00b6129201ec0bb004715a400f8f4f05ed007e00f8f53007a008c1a688631e9a0c0c129857104ae0dbc88c87a7022a406c6ad84d502d20de40ac914d010100f6006801f1ea62c8a00fc02301ea003c00f8041068e0dbc01e8ed90216044c85a829704ae15a426a816917662ed45d7877f04e6001c21680ab0b4a153c12190b90449010601180f5003e00f476c81131d7e095c007856900b205fc6b1868300822b4402e82730b1e190c049838703d90176295815302aa190c0f640598046094c00fc00f017a2e4a007c00f0efa422407a400f803e0a5c01180f500b242d401e800f1db203f4046809b1d7e02a412b809900ea01746238bc90cbe422a02ec33b0dda156c301805d11de2f5c408865f08c9026e19d8add01fe2c1a04cc253004502365ed8c4d04c22c6a007cab716322f640078c6880b3007c14b802301ea00f476c80fd04ae15a4129817f00b201d40468c47160e06cc1398293091a0002046c4950132142c12740759682125404c850b04e62cda02cc3471d420c0401182531db2042c08980fd216a0dbc12b84d5156e2c646348b510366016403a840903a23264162832504e21cac098861104a201b4157407584ae318c0958c3480b32c641298b5103660ce418080590812326416282650e1e0cb4143405996a2318c61a86830cc2161201eced906de1e8c7f59080803f03d4011801f007a01640c9869b0119016601e80f5003e)) (q (ReplayFast.packedGroup 6 0x42200dc22f003503ee2f4821c81e30c540dc40d387da0a4a063ca83031a289a010c021015502f629383be8053034c063400981b23d4c12b80f101b2307c06c834306061e941c4831d1d42095c7a9811d0256002405e80cd1aea03647a980c50b2e00a40a98d468053038406e8e3a80131e940ee834306060e2418e80fb0526095c60985951776158c29080090882413c01440bd818a02f474a8e931d320adc512818d150102f619780bd03920452095c72f09823b3c24e411d83b20c3408e8008822b03147f98e9281b303240f980550176026c06c809721e6045400280190d4e1a0c2438661045e03344bc8ee8822b04543de855121e602a4331812b0efa1e1c00286e9042504ae3dd800480bf43dc02f40eb81d6016602c8429052504a62b380d881f70f4c7cd4075884e01d414940b5884600a4149408180160204092408d837e07d40dd85a48017026c1e08297046a0d14020801f1e9a045487990130b5a0c0c17b80b50a7e03ec14e800b06b60564046806d155209b4878912e82370d2466e410d868614c2007c10d020a312c10a82e7001e100c2908bba801f003c0c68a3e821b08543d281050dda0434527818d05cd04362b4800f1ea23152082c2e7042a2ecc0868403003e0412086cf4f0ad204160c68a1a81af1e940ee40b3975e318c3768c4680ef3a9474f8ecd046e1d1c751401983120414086800d04b204140c4810d001a03640208278801b036403b818b030200340aa811b067202cc05d87a1000a07e41b080ab0aea41b40bf80190ca6059c21a812c80ef035c2ba8355007a40dc3fc88530a2e01da06bc0d9018a035c05d87a1069200146ec8057040e008465d8129036e076c1788138825307e40c6833d036a06b41068dad101504360c481051f9a00f408281891f9a09e2081c1f7031a040a06dc063201a042206bc4d1021a067204bc2ff043d01d603a80d7012e036c737411382262c62093c70d149d04862da817882272c1c3768ad0821f15948cb410d816602bc0a040338066041a084c60722c1041e16080531fb903e60b78da501f103fe2b1907081df43e42ca40a5857640fc052842481db07e406440eb8c7a108432140db81ae0f8c73f40d780ea025c1fc83e11ce1025e1fe83fb06d101d62d38e0d07fe0fa47df405f8a260a0c8e8402980be0e4c06d802880d333dc3f290f880cf132487c405f8726017c1f883d91ce1017e73383e51f4100d67fa82df202205d2018c53f0b2100b60c68a4a801316c42de4005837a00b409282530192095c0c8877d00f20014129803500d20024018805f034a07dc0d9809680bf02dc12b81b300be197c0c8877d08ca204447787b3013100c60c481910efa0a5c033801f00fe0cfc32f8075035200c42ad88ef0e3a20443ad87c104221afc149852301de075c0d5848705361f6422a868903e210ac23b80cb01d501d60c8877d036604a484585c101ad019e05480b32072406c0fd81ab0382071c07e8260801300d412b807904a601d414b800900ce02cc0f940678312019c06bc1910efa33f406b407580d200d412b825303221df40108097013101a601a825703221df403c8253041e2ebc0fe8cfd021e01a408382dd0013095c0c88385003e119c2b9807f1096042c0e88075001101a60fe81910efa0bcc16e82970ae6042442580fd045100d612b8105006a026a026c1b5031a076a01ac257032204841c28079000a094c853804d0312197c43190f3074204546ad86831ac632748a291dd1aa60792018cbaf034a0e340d4402d837a049412b81910f2e1cf41c28079000a094c1b780350062039404d81691842007c089902f01fa0bdc054813f03a60c7c03480ed020a0654064808100aa03fc19c873d04ae06441c2877d00f20dbc38782d905f20b8c47c8265101a206414682eb08ca1ba4329802c81ff007c17b813f058a0ba400582490fc103b60188084809b095c1ae804c81cb05ac0d782d90b5501a6817824704fa01a465a40b7827206340d64057833e06340a34021804206340a381b3027100d6002825304ae01e40c880e50f2e0dbc064809b18423d3402b801f022640bc0858085016e0bdc0d9818f006a11fa072c0bf01b33d3404d40bf823e0bcc04240818192019e0d98084809b100445d826902d2039419a905900de32d2018c10d1175001612b8067000900b60ba81f2800b095c0c88253000a0e142b7809a802308fc16b4005806200441a180050362095c12981910efa00b4054886b009a11ac2d885f501020b7405580c51eda02fc04b8401028e07dc8ee865f067e079c1088fff10220eac4778919026102060c8877d03620dbc040819b033e04542b888630556080c69b8d63033a477424382510d121aec4608ffb22121a8c07f4081815206443be836f01b207f408a857110c60aac1018d371ac607ec10891dd090e203404040d9824206443be8cfd10c6035e19f8203038208442ad90b0805b095c018801104a600b487981910efa06c416e8097028e07dc32f8cfd01b2049c0a0402d86860dbc120802d052a05f404d4097847206340cf865f020500c600882a5013500461a1825304ae0dbc32990e501ae0e2400887970ea61d5410c81cd1c5643942f8800502b2058400b84ef085a36f2008c36f06860e243be80d7006205f412990e50026005471585f10ca600140d882570612) (ReplayFast.packedGroup 6 0x5d40d581391b4a361c09c81ab036e17bc0ba8da5033a060c0ea840d0d9a46e427e4139833a060c0db817502ee016436685e5095a288c31d412b825605ac0a0813882d73e0c0968f8682633f7c7da80d31fa904ae7c48f9102563e12073c0e71f4e3e7c0a38fb081cf039c7de81311f9d039e095816b1f85002e073800a8217042c00541038206002a0a5c14b0015035e06b800a8037006c00541dd8826002a05ec0bd00150236046800a83b7221c00541d9a1f6002a019c0330015041e083800a83af448c00540ff81fe002a087c10f001503be077800a80bf017c00541d5a242002a018c0310015045e08b800a834f069c00541d383ba002a0e8c3c70015073628f800a8393426c00541c784e6002a0e0c391001506fe5dd800a82c7058c00541bd9046002a0ddced9001506e63ae800a836f3d3c00541b596b6002a0d9cbbf001506c61d8800a835f0acc0054095812a002a0d6c4f9001506ae289800a835343dc005402b8056002a0d2d0510015068e28c800a833f149c005419d8a42002a0cdc56300150666295800a832b1e7c00541918f32002a0c4c7a3001506163ce800a8307165c005417f8b1e002a0bcc58d001505de2b3800a82eb1594005413981a63e02094c1671fbd049687e800a815704940558e7d02d63a1a055c1d5015504967dc8e6b022a3eba08fd125049a077a007c00b085a1594007808d1eda36d40748b7282371ae400540078016001c3be841c81db164400540c781da002a05dc5950015008e3ed8013108d00160118004812f17bc165403d8016144c01e4041818e047a01ec00b007a025c7a7403d8016148487e813f0176057c4a3900308b615a401e8041068e1f7a05dc301013d002e05d80058016001208ccf8b01f63e02002c0050012222a020cf530081042e3ce8bcc820714ac2938ed081db0cdc11d83c681c70ea404240cda0ae0642061c0cd0185036606c80e31f9204ac7ea40e382d604c47e040d99f6a3e8c0a38faa806f05d406c4029806e063401440c381c63eaa022c0450185038e7e081391cf103660bc8c32819b0334095805b1cd103367d184491ce5032608a80a1077e3f7a05fce8100b63f12007c565001e1ae41c880e9002609140ef40b79faa112474140af82d6075473c40ab88923f62054d1f7060a13fa050c44902ce3eca04dc16107aa016204cc4111c2e00860108b0c806f00dc507866101c5025e09480990ac6148409f853d0a02026c04b802481370bfc134834304462aa40af81190771026604b809a810b088c09982cc80ef1304320406580ca3b7c77281311dd901960328edd02fa3b9a032c12d02a63b8202bcea71d5a05f47554055a24a20ac23a40198b120062026c2950245008656e87191635006e2d2803f0eb900661d482e8801f36d40fa400d9fe63ad2004c00d040a0022006c00504b203b40928019001e09d400280091f9a09640108301129200342b9801b052e212c08582f700aa075c3438215081203340458ed500da3942006c69904ae0964004800d001e09d4010894906020064002809903fe015c39c8561015e05dc74f8ce111023b12010c1250032003400780091f9a096404d800500420cec39c8573052e212c81c80fd0152013405f82d3051e28cc0d1404d84ea0852010c275040e15cc1a38297030a1a1c10a8d6e8033049400781b304b20322007c09b0012218c042400d80123f340c44009801e013412c8183001a13440628257004200641e980091c7238ec07084431c6a08c471490e48013096400c804d075a09645df800880330134010801904b2060c00684d1018a38dc03287a504ae077460940658032096400680c510a10136002869903fe09640c1800d003202ac10384d1018a095c02b80a101b207e439d80b7067233bc4058dad0f9201341b683010236040c3dd842f0efa09ec03b400f801a003c055401982fe0062010c7a503ba022a00cc259001a0364010400d801a3bec002400d868e096477d82970306003475080650efa03243dd8188801b096406c81830d4e00640068215085e03220c1c1f302ff3bec007cc1f001e1e942cb85210a4e035c0bf400f8f4a165c2938259018a3fcc06b8b5b03061a1c0078eb10327055c0bc818d147105fe34c872f04b203147f98009001e1a1c75d8eb1039606340abc1791531054630c8f70807f17a42cd401f813e0e1c00f402d807e0544016401f82ae165c00f4171805a2ac20a8c03f02fe0634502403f807e296a0a5c40f224213fa022c18d0089031e0cc80c6823f031c0c989ec818728a40c989ee813f00f4012d07300490206230819305cd01e67ab8f43025a3cf2022c199150900964fa81991511007e00f83010175007e05d830300160eb4040801f023e04940a88079000a133c0e48ef7004a3a740b88098804b010c88b888c803f0c0c005815102d20d1c80d80451096007c432853d0a820bdc01280c30296089c04f837f06610206181808083230f5c316418f87ae07b20c5c3d703c506061fa829282ff18ac149417d87e60a4a0bcc481052505d6246829282d70fbc149416787f60a4a0acc3eb052505561f4829282a70f9c149414787c60a4a0a0c3e1052504e61ef829282630f74149412d87b60a4a095c3d9052504761ff8292822b0ff4149410987f20a4a05ec417017902fe13a80be81eb189407a406380c6))) (q (q (ReplayFast.packedGroup 6 0x16402b8ddd096228140588afa801300241158014801306740df809e800f001c0cf8013002e05240a6814f027608ac0a88ae9004a06d408686870fca000c65a811300b9001e00b8013033e001c00d8179001206d40ca81df01f20d4c1314009833e004c00381df029e08ac0cf8013000e053460a8da50642040c001802500ba0024059803721a6117200dc19f002603bc003c4bb09b20e9403085a5073205d400388f6802f067400d8013033e005c16f8ff50235008601b8fd88037004c0cf804f182a0f2c8e885b50732001c399819f23a20534574832702d20c642db8035041201ec0a78cb50226000c7094013829a067c05a84d9073213cc1d4813305a201f47b88007021e004c0e48009006e006c0a1822b010a32740018fd71cee022c089401b816a13cc0cf84d907320ea409982d1000e043c0098009006e058c05580f3037604dc0108003011639da009c0b509e60092005c0130016030c00d83bf06ca013c08d401b803600cc02d81551fa237cc00580c3096e040401180128067006c009800b018604047e08de102ce02fc25b8023821e02f200dc00b0186004c00d80231d1e00fc0ef40238efa06f400dc00b0186004c423804f0461004e00580131ce639e40a38e828027004c08a805b1f91004e7ea81591f81002e009800b015e02da009c00b002639e40698e8101c238fc0ce829e8027002c0c084491fa2067414f80dd1dd1002e08080490026008c00d8175085a046c005804f004e06e4019836520e21ffc18b4027801610b40ba83a315be019200dc0490036008e7078dc70bd2082a00dc01b00263eac050819d00263eac0248fb5053e3b8c050889b1e2a061c0ab401b80260124080801b004603fc1df8fd502ce017c064402382020e94011819b1faa153c0b384b71fbd006e0538013009211bc236801b07520e940118fd5004e059c7ef84bd12da3d647778fe51ef23f9c7848063201e00e200dc43308da11bc29f801300920f3c02f801b006704a47ea401b82fe17a442383bf01be00cc08386db09361b4c8144013809239a474185e9003605bc0b9819b00261f6c0d180ec803717a464f8101085a046c087804f23a212dc2b5829f003501260248e6900de3a040848e7880df017c03784ed193e0404087406f993e1894080806f0752396464f8101014e25b41d28e4f004e390c0cd84bd096e23dc745854f1c7e00e423687f501b63a22024c049022a04747e881150202017c6f9807109da043a038c10100be37cc037c3a300cb046c087804f23a216d42d8838b0449017e0cf819d0749012608a8faa808f06640ae40258456009200ec01d01cd011606b8041012200041de819d03aa069c27f813f01da075420f81a9098213f2020c001077a06740ea81a7099a13fa01ec16d019d00ee0ce812480030004024803b0c4a025a01dc00103ae000e0128009005900060ce8031009200ec0ed81d70002000c7d480970325005600480248007067402f81d5002a011c4168093000613f200ac19d002a10540324015833a03b40bb81d5009206ac00f84fd09fe3e0479c8135034205147b78fa5055a07840894001833a03b40bb8049030607540eb81ab003e000404b841509fa13fc0d08145027e000c156803d17a6069c00a403d8d8e074200ac04501023c142548fc6800717ac0b580d7237100060ce805f0062012401d81db03aa075c0d5801f007a0054049845b01520304023815d000613ec09c8131000200dc2218009008100060008f931eee3c1c793807880cb216c0c140038306075426a84fd0256000c3218611032201da02fc049003e0674037827700e6023c03884ff007a14f40bf805f025a01947ba8f19030e3e2c15a8a8080bf1894032808300be05f478980f51edd017e78b8f7300be061c0f48a5281073e040be8f8880f307844fe8a01056e12a47f040039f423f0c03c8f031d5209fc254800320d221f40f5405f86463c5a024c1ab0092020c2fb805e810703ec0a08049003e020c0638f431e5a033401e80150126022414e80711e1e3c8c07ac18703d2054a066c19d028203ec0638f431e82012426a8125029600ec0ea805f000212e40a2813f1e8a0c142e786b51e8e3be407a80cc818f06740a0839b003e13540638f890232175c07e8125029600ec0ea8f870972051409f8f8d060a1ad47c78eff1eca180406640fd873606740a0801f02323e240848f86818f03ec0a08049018e03f401e80151382024c14e8ee700e23c640c38f7503c2054e15a8a5281fb031c07e80fb033a050400f81250296075425c8145027e0c141568fcb1e06054c7ba40c781fa03ec0ce81410092007c26a85d703de031c4d5894702ba062c0ea8773060a22ac0c786011709031e0ce8141018d03f60ce814101fa3c04063c145018d03f60ce814101f63f0c0f78049003e03f425089ab0fee229401d8fbd1f8a1ad4176418f9eea3bf479184a120c2062a0a9c27f03c22b2a066c4ab019a063a0a0c04900e6103c049412d8c86140c3088191032d007600e810902a5007600e814101a63e8200ec12d1f51005600a801d012504b60968fbe82a7039c0a9817d1f3904e6321819d0da6060a063c1d509fd025e0ce80c68077067409c81b702ea06ac04b818302ee078c0b58009034e1a0c129803b018e304c04a41e38d9a12b48e6416b83ae009209cc19d036e) (ReplayFast.packedGroup 5 0x664001401d800200443978005004a00340cc819f0012009c4078e29003a386470b80210057043c21681c50381009e00881990012190c000872f000a009470c8e171fb2008e00680110332002401b91250222009a009c005001a00440cc819f0002002418183010c860e1c1bf838304ba008c0bb802b0362086c052802d0025008e1c38011001206643218303000a067c343802d003e06f401b400d800208ac1b78011033e0024006818904a644640de81ae80271cbc04c400d801a06f40ba801d002206640cf80010012094c1c3811f000e023407485dd002602e42b68244803f00d47eb401d8022066400e401382ea00440cf800106860c0c1298d09085a0ac2006c011033200241298643005a1a0c06280290019004600080090022007c1158183034e07741c08385024a03b42a08013006e008c1298683018a034409780e50e5e00a401280ac804700240928013000207740d3822b01c205c401d8487031a2a62009c12500020044115801f0026010c062809d00aa0884129885919ee00ca009c0ed0a8604940c1838103ba069c0188001002208ac00f8009002602540d6886f00e621644178091006638740118253042e03c40e140239fe600e2009c0ed0a86150408b8183070a0e0400080110456007c01180d1049a09040ec833102ca21640178012804703b40d38001002200247148c13004600f40ec841f221e06a201ec01100da03b4000801f04560774092811700d200240d3802303060e042a180d5014638a440780cb02ca11c40198171007a38740268fd31d363ab40ad8ea6807b05c401d818d01622a6201dca131472293c16d8a5080731a0c06280291d5d00ce258804a805f04bc25380f7008d008e42c889503b10046000822b0022049401180ed03a615042a1819b00b201d41c383c902c2057c07980530246050c26383128047008c0768001024a00440cd83a500b1008e03a801183aa004400e800900ce03b2008c0010012007420681c7034e004409080ea8023184c00491cd0002008c0af807d02c203cc0a18183070a008c0af807d01da150c2a08117024a058407981dd006200241ae817b02460144008802f045a00240148ff900950046008907e80470e1c0c1401d8012190a000c0010012190c00480010082008c0e84001822e00cc01c803300020ef40ce8045003900e601d804500d500ce0198387033a060a01ac2e7020a06340934033833a00ec01a819d02be04f4019819b093200f40434035813606740228d86806715040db40258396063455282331571008e32190b30bd2073200dc6fd1c8a1caa00bc8b9016900560ba842d039e077a009c1a50752)) (q (ReplayFast.packedGroup 3 0x140088199033e002400081850366042c3438035068a02ec0ba80370d0600a47ed40018002072403f8013000a00340088199033e0024001800b003a190c016800708160ba4343803519ee3c742718fca80170724002800d002206640cf80010012005400780150022000409081990012190c00181c9002600140cf801b005205bc005814d0032036200ac1c90022067c0008121208206640048643001a13140018013000a00b40038015006e05bc00f80e3002e088a00ac201002a169443f902a803b000c1b68013000a00340088199033e000400485ab0c8600b470c8e171fb200dc0118e290055000e0088005003a) (ReplayFast.packedGroup 0 0x4f81c90026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29810 : (runProg 6 (evenMask 217) (s29810,get4 s29810 0) p29810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h76 h79 h80 h84 h88 h103 h104 h111 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29810 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),(R Z5081 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1839,(R (R Z5750 u60 60) u124 124),Z1839,Z1839⟩,⟨(R u49 Z2579 49),Z6634,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z139,Z3730,Z139,Z139⟩,⟨Z1322,(R (R (R Z5255 u60 60) u79 79) u124 124),Z1322,Z1322⟩,⟨(R u8 Z2043 8),Z5978,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2783,Z6864,Z2783,Z2783⟩⟩,⟨⟨(R Z480 u12 12),Z3886,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u76 Z1445 76),(R Z5397 u84 84),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R Z2238 u111 111),Z6150,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2990,Z7258,Z2990,Z2990⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4410 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u88 Z1641 88),Z5586,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2435,(R Z6420 u104 104),Z2435,Z2435⟩,⟨Z3267,Z7688,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3581,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1133 88),Z5133,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1866 u104 104),(R (R Z5787 u60 60) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2617 113),Z6680,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1349,(R (R (R Z5295 u60 60) u79 79) u124 124),Z1349,Z1349⟩,⟨Z2133,Z6014,Z2133,Z2133⟩,⟨(R u103 Z2830 103),(R Z6951 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z504,Z4175,Z504,Z504⟩,⟨(R u93 Z1491 93),Z5434,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u76 Z2275 76),Z6210,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3037,Z7490,Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4542 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,Z5633,Z1733,Z1733⟩,⟨(R u49 Z2494 49),(R Z6504 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3305,Z7735,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1177 88),(R (R Z5180 u60 60) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1935,(R (R Z5844 u60 60) u124 124),Z1935,Z1935⟩,⟨(R (R Z2678 u84 84) u124 124),Z6746,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z295 u72 72),Z3826,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1380,(R Z5322 u84 84),Z1380,Z1380⟩,⟨Z2178,Z6058,Z2178,Z2178⟩,⟨Z2867,Z7066,Z2867,Z2867⟩⟩,⟨⟨Z558,(R Z4219 u79 79),Z558,Z558⟩,⟨(R u29 Z1510 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2316 109),Z6268,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7532,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z932 u84 84),Z4649,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1788 u39 39),Z5673,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2514 113),Z6546,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3335,(R Z7771 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3674,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R Z5217 u79 79),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1969,Z5868,Z1969,Z1969⟩,⟨Z2750,Z6839,Z2750,Z2750⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3861,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1406,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1406,Z1406⟩,⟨Z2205,Z6094,Z2205,Z2205⟩,⟨(R u113 Z2933 113),Z7131,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4277 u84 84),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2339 45),(R Z6372 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3211,Z7564,Z3211,Z3211⟩⟩,⟨⟨Z991,(R (R Z4723 u60 60) u124 124),Z991,Z991⟩,⟨Z1823,Z5720,Z1823,Z1823⟩,⟨(R u49 Z2531 49),Z6584,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3424,Z7821,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3514,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,Z5093,Z1095,Z1095⟩,⟨Z1844,Z5757,Z1844,Z1844⟩,⟨(R u49 Z2589 49),Z6648,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z154 8),Z3737,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1329,(R (R (R Z5265 u60 60) u79 79) u124 124),Z1329,Z1329⟩,⟨Z2047,Z5990,Z2047,Z2047⟩,⟨Z2787,Z6874,Z2787,Z2787⟩⟩,⟨⟨(R Z485 u12 12),Z4130,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u29 Z1470 29),(R Z5401 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2243,Z6158,Z2243,Z2243⟩,⟨(R Z2996 u124 124),Z7278,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z741,Z4447,Z741,Z741⟩,⟨(R Z1655 u80 80),Z5593,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u16 Z2454 16),Z6428,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3274,Z7698,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1137 88),Z5141,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1870 u104 104),Z5800,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2644,Z6690,Z2644,Z2644⟩⟩,⟨⟨Z247,Z3797,Z247,Z247⟩,⟨Z1355,(R Z5303 u79 79),Z1355,Z1355⟩,⟨Z2151,Z6022,Z2151,Z2151⟩,⟨Z2841,Z7003,Z2841,Z2841⟩⟩,⟨⟨Z525,Z4183,Z525,Z525⟩,⟨(R u93 Z1495 93),Z5441,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u76 Z2283 76),Z6218,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3045,Z7496,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4567,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,Z5643,Z1737,Z1737⟩,⟨(R u49 Z2500 49),Z6514,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3312 u124 124),(R Z7742 u104 104),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1181 88),Z5186,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1940,Z5848,Z1940,Z1940⟩,⟨(R u49 Z2682 49),Z6797,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3842,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1386,(R Z5342 u84 84),Z1386,Z1386⟩,⟨Z2183,Z6068,Z2183,Z2183⟩,⟨(R u88 Z2873 88),Z7086,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4236 u79 79),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1530 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2324 109),Z6286,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3176,(R Z7539 u104 104),Z3176,Z3176⟩⟩,⟨⟨Z941,(R (R Z4683 u60 60) u124 124),Z941,Z941⟩,⟨(R u103 Z1798 103),(R (R Z5690 u60 60) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2518 113),Z6554,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3355,Z7782,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),(R Z5229 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1974 u104 104),(R (R Z5872 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2757,Z6843,Z2757,Z2757⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3874,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1410,(R Z5376 u84 84),Z1410,Z1410⟩,⟨Z2212,Z6116,Z2212,Z2212⟩,⟨Z2946,(R Z7147 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4294 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2359 109),Z6382,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3233,Z7582,Z3233,Z3233⟩⟩,⟨⟨Z998,(R Z5058 u79 79),Z998,Z998⟩,⟨Z1827,Z5733,Z1827,Z1827⟩,⟨(R u113 Z2551 113),Z6600,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3455,Z7835,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1118 u24 24),Z5110,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1852,Z5769,Z1852,Z1852⟩,⟨(R u113 Z2603 113),Z6660,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3758,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1335,(R Z5278 u79 79),Z1335,Z1335⟩,⟨(R Z2051 u39 39),(R Z5998 u104 104),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2810 u39 39),Z6887,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z491,Z4147,Z491,Z491⟩,⟨(R u29 Z1483 29),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6180,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3011,(R Z7312 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4459 u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5597,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z6436,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,⟨Z3284,(R Z7705 u104 104),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1161,(R (R Z5154 u60 60) u124 124),Z1161,Z1161⟩,⟨(R u109 Z1906 109),Z5809,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2651,Z6708,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z262 8),Z3813,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1359,(R (R (R Z5307 u60 60) u79 79) u124 124),Z1359,Z1359⟩,⟨Z2158,Z6030,Z2158,Z2158⟩,⟨Z2846,(R Z7013 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R Z534 u12 12),(R Z4194 u79 79),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1499 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2299 45),Z6232,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3049 u124 124),Z7516,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z883,Z4595,Z883,Z883⟩,⟨Z1756,Z5648,Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z6528,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,Z7748,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1200,(R (R Z5191 u60 60) u124 124),Z1200,Z1200⟩,⟨Z1946,(R (R Z5854 u60 60) u124 124),Z1946,Z1946⟩,⟨Z2731,Z6803,Z2731,Z2731⟩⟩,⟨⟨(R u103 Z342 103),Z3848,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1394,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1394,Z1394⟩,⟨Z2187,Z6078,Z2187,Z2187⟩,⟨(R u88 Z2881 88),Z7090,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u76 Z605 76),(R (R (R Z4243 u60 60) u79 79) u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1534 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2329,Z6352,Z2329,Z2329⟩,⟨Z3183,(R Z7543 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z979,(R (R Z4698 u60 60) u124 124),Z979,Z979⟩,⟨(R u103 Z1809 103),(R (R Z5699 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2523 49),Z6562,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3386,(R Z7798 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),(R Z5235 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2022 103),Z5954,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2770,Z6850,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z421 1),Z3878,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1414,(R Z5380 u84 84),Z1414,Z1414⟩,⟨Z2223,Z6128,Z2223,Z2223⟩,⟨(R Z2968 u60 60),Z7164,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4310 u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1583 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2363 109),Z6392,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3242,(R Z7597 u104 104),Z3242,Z3242⟩⟩,⟨⟨Z1005,(R Z5068 u79 79),Z1005,Z1005⟩,⟨Z1831,(R (R Z5740 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u113 Z2555 113),(R Z6610 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1124 88),Z5122,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1859,(R (R Z5780 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2613 113),Z6668,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3765,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1344,(R (R (R Z5282 u60 60) u79 79) u124 124),Z1344,Z1344⟩,⟨(R u109 Z2110 109),Z6006,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2821 103),Z6899,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u76 Z499 76),Z4165,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1487 93),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2269,Z6196,Z2269,Z2269⟩,⟨Z3018,Z7364,Z3018,Z3018⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4510,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5620,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),Z6448,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3298,Z7726,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1171 u24 24),(R (R Z5162 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1925,Z5816,Z1925,Z1925⟩,⟨Z2660,Z6721,Z2660,Z2660⟩⟩,⟨⟨Z290,Z3821,Z290,Z290⟩,⟨Z1370,(R (R (R Z5311 u60 60) u79 79) u124 124),Z1370,Z1370⟩,⟨Z2170,Z6046,Z2170,Z2170⟩,⟨Z2857,Z7029,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z542 76),(R Z4207 u79 79),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1505 29),Z5474,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2306 45),Z6256,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7522,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z926,(R (R Z4611 u60 60) u124 124),Z926,Z926⟩,⟨Z1762,Z5662,Z1762,Z1762⟩,⟨(R u113 Z2510 113),(R Z6538 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3326,Z7757,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3656,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1242 88),(R (R Z5203 u79 79) u84 84),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1956,(R (R Z5863 u60 60) u124 124),Z1956,Z1956⟩,⟨Z2742,Z6813,Z2742,Z2742⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3854,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1401,(R Z5357 u84 84),Z1401,Z1401⟩,⟨Z2196,Z6086,Z2196,Z2196⟩,⟨(R u49 Z2895 49),Z7094,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4251 u79 79),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),Z6364,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3206,Z7552,Z3206,Z3206⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4710 u60 60) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1819,(R (R Z5705 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u49 Z2527 49),Z6574,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3413,(R Z7806 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1310,(R (R (R Z5244 u60 60) u79 79) u124 124),Z1310,Z1310⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z5964,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨Z2776,(R Z6858 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z447 65),Z3882,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5386 u84 84),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2230,(R Z6140 u104 104),Z2230,Z2230⟩,⟨Z2978,Z7206,Z2978,Z2978⟩⟩,⟨⟨Z714,Z4354,Z714,Z714⟩,⟨Z1606,Z5580,Z1606,Z1606⟩,⟨(R u45 Z2385 45),Z6410,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3261 u111 111),Z7618,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5072 u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,Z5746,Z1835,Z1835⟩,⟨Z2575,(R Z6624 u104 104),Z2575,Z2575⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1082 93),(R Z5083 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1840,(R (R Z5751 u60 60) u124 124),Z1840,Z1840⟩,⟨(R u49 Z2586 49),Z6636,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z141,Z3732,Z141,Z141⟩,⟨Z1323,(R Z5259 u79 79),Z1323,Z1323⟩,⟨Z2044,Z5980,Z2044,Z2044⟩,⟨Z2784,Z6869,Z2784,Z2784⟩⟩,⟨⟨(R Z481 u12 12),(R Z4123 u79 79),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1451 76),(R Z5398 u84 84),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R Z2240 u111 111),Z6152,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z2993 u124 124),Z7259,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4411 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u88 Z1643 88),Z5588,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u16 Z2442 16),Z6422,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3268,(R Z7689 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3582,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1134 88),Z5134,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1867 u104 104),Z5797,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2626,Z6682,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),Z3793,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1350,(R Z5299 u79 79),Z1350,Z1350⟩,⟨Z2136,Z6016,Z2136,Z2136⟩,⟨(R u103 Z2833 103),Z6989,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z510,(R (R Z4178 u60 60) u124 124),Z510,Z510⟩,⟨(R u93 Z1492 93),Z5438,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u76 Z2277 76),Z6212,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3038,Z7492,Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4543 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,(R (R Z5635 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u49 Z2496 49),Z6508,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3306,Z7736,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1178 88),Z5183,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1936,Z5845,Z1936,Z1936⟩,⟨(R (R Z2679 u84 84) u124 124),Z6759,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z296 u72 72),Z3827,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1381,(R Z5330 u84 84),Z1381,Z1381⟩,⟨Z2179,Z6060,Z2179,Z2179⟩,⟨Z2868,Z7082,Z2868,Z2868⟩⟩,⟨⟨(R Z564 u79 79),(R Z4229 u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1527 93),Z5492,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2317 109),Z6270,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7533,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4662 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1789,Z5675,Z1789,Z1789⟩,⟨(R u113 Z2515 113),Z6548,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,Z7776,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R Z5218 u79 79),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨(R Z1971 u104 104),(R (R Z5869 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2754,(R Z6840 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3866,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1407,(R Z5372 u84 84),Z1407,Z1407⟩,⟨Z2209,Z6100,Z2209,Z2209⟩,⟨(R u113 Z2934 113),Z7132,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,(R Z4280 u84 84),Z618,Z618⟩,⟨(R u29 Z1565 29),Z5540,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2356 109),Z6374,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3216,Z7565,Z3216,Z3216⟩⟩,⟨⟨Z992,(R (R Z4726 u60 60) u124 124),Z992,Z992⟩,⟨Z1824,(R (R Z5722 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u49 Z2532 49),Z6588,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3427,Z7825,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3527,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1114,Z5097,Z1114,Z1114⟩,⟨Z1846,(R (R Z5758 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u49 Z2590 49),Z6652,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z160 8),Z3738,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1330,(R Z5266 u79 79),Z1330,Z1330⟩,⟨(R u8 Z2048 8),Z5992,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2796,Z6875,Z2796,Z2796⟩⟩,⟨⟨(R u76 Z486 76),Z4131,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1473 29),(R Z5403 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2244,Z6166,Z2244,Z2244⟩,⟨Z2997,Z7285,Z2997,Z2997⟩⟩,⟨⟨Z750,Z4450,Z750,Z750⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5594,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2456,Z6430,Z2456,Z2456⟩,⟨Z3278,Z7699,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,Z5143,Z1140,Z1140⟩,⟨Z1871,(R (R Z5804 u60 60) u124 124),Z1871,Z1871⟩,⟨Z2647,Z6694,Z2647,Z2647⟩⟩,⟨⟨(R u8 Z250 8),Z3799,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1356,(R (R (R Z5304 u60 60) u79 79) u124 124),Z1356,Z1356⟩,⟨Z2152,Z6024,Z2152,Z2152⟩,⟨Z2842,(R Z7009 u104 104),Z2842,Z2842⟩⟩,⟨⟨Z530,Z4186,Z530,Z530⟩,⟨(R u93 Z1496 93),Z5445,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u76 Z2286 76),Z6222,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3046 u124 124),Z7500,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4577 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,(R (R Z5644 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2502 49),Z6516,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3313 u124 124),(R Z7743 u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1182 88),(R (R Z5187 u60 60) u124 124),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1941,(R (R Z5850 u60 60) u124 124),Z1941,Z1941⟩,⟨(R u49 Z2693 49),(R Z6798 u104 104),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z300,Z3843,Z300,Z300⟩,⟨Z1388,(R Z5345 u84 84),Z1388,Z1388⟩,⟨Z2184,(R Z6070 u104 104),Z2184,Z2184⟩,⟨(R u88 Z2875 88),(R Z7087 u104 104),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4238 u79 79),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1531 93),Z5501,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),Z6288,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3179,(R Z7540 u104 104),Z3179,Z3179⟩⟩,⟨⟨Z959,Z4689,Z959,Z959⟩,⟨Z1799,Z5693,Z1799,Z1799⟩,⟨(R u113 Z2519 113),Z6556,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3357,Z7784,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),(R Z5230 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1976 u104 104),Z5874,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2762,Z6846,Z2762,Z2762⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3875,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1411,(R Z5377 u84 84),Z1411,Z1411⟩,⟨Z2215,Z6118,Z2215,Z2215⟩,⟨Z2952,(R Z7150 u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4298 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1569 29),Z5554,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2360 109),Z6384,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3234,Z7583,Z3234,Z3234⟩⟩,⟨⟨Z999,(R Z5062 u79 79),Z999,Z999⟩,⟨Z1828,(R (R Z5735 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2552 113),(R Z6604 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3460,Z7844,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1119 u24 24),(R (R Z5112 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1853,(R (R Z5771 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z6662,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3759,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1336,(R Z5279 u79 79),Z1336,Z1336⟩,⟨Z2083,(R Z6000 u104 104),Z2083,Z2083⟩,⟨Z2815,Z6888,Z2815,Z2815⟩⟩,⟨⟨(R u76 Z496 76),Z4148,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1484 93),(R Z5410 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6182,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3012,Z7353,Z3012,Z3012⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4463,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5605 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6438,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3292,(R Z7706 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,Z5155,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5811 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2652 u60 60),Z6712,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u8 Z263 8),Z3816,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1360,(R Z5308 u79 79),Z1360,Z1360⟩,⟨Z2159,Z6032,Z2159,Z2159⟩,⟨Z2851,(R Z7015 u104 104),Z2851,Z2851⟩⟩,⟨⟨(R Z536 u12 12),(R Z4198 u79 79),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1501 29),Z5462,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2302 45),Z6244,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3050 u124 124),Z7517,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z894,Z4599,Z894,Z894⟩,⟨Z1759,(R (R Z5650 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u113 Z2507 113),Z6532,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,Z7749,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1229 88),(R (R Z5196 u79 79) u84 84),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1947,(R (R Z5857 u60 60) u124 124),Z1947,Z1947⟩,⟨Z2734,Z6807,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z345 103),Z3850,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1395,(R Z5351 u84 84),Z1395,Z1395⟩,⟨Z2188,Z6080,Z2188,Z2188⟩,⟨(R u88 Z2884 88),Z7091,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4246 u79 79),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1535 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2330 45),Z6358,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3195,(R Z7544 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z980,(R (R Z4699 u60 60) u124 124),Z980,Z980⟩,⟨(R u103 Z1810 103),Z5700,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2524 49),Z6564,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,(R Z7799 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1304,(R Z5241 u79 79),Z1304,Z1304⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z5956,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨Z2771,Z6851,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1415,(R Z5381 u84 84),Z1415,Z1415⟩,⟨Z2224,Z6130,Z2224,Z2224⟩,⟨(R Z2969 u60 60),Z7165,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 Z683 16),Z4345,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1590 93),Z5577,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2364 109),Z6400,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3258 u111 111),Z7598,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z1009,(R Z5069 u79 79),Z1009,Z1009⟩,⟨Z1832,Z5743,Z1832,Z1832⟩,⟨(R u113 Z2556 113),(R Z6612 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1125 88),(R (R Z5124 u60 60) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1860,Z5782,Z1860,Z1860⟩,⟨(R u113 Z2614 113),Z6672,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3767,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1346,(R Z5283 u79 79),Z1346,Z1346⟩,⟨(R u109 Z2115 109),Z6008,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2822,(R Z6909 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u76 Z500 76),Z4167,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1488 93),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2270,(R Z6202 u104 104),Z2270,Z2270⟩,⟨(R Z3020 u60 60),(R Z7371 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4511,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1712,Z5621,Z1712,Z1712⟩,⟨(R u49 Z2491 49),Z6496,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3299,Z7729,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1172 u24 24),Z5163,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1927,(R (R Z5840 u60 60) u124 124),Z1927,Z1927⟩,⟨(R Z2675 u124 124),(R Z6723 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z291,Z3823,Z291,Z291⟩,⟨Z1374,(R Z5312 u79 79),Z1374,Z1374⟩,⟨Z2171,Z6047,Z2171,Z2171⟩,⟨(R Z2864 u24 24),Z7034,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4211 u79 79),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1507 29),Z5476,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2312 45),Z6260,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7523 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z928,(R (R Z4612 u60 60) u124 124),Z928,Z928⟩,⟨Z1763,Z5665,Z1763,Z1763⟩,⟨(R u113 Z2511 113),(R Z6540 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3327,Z7761,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3658,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R (R (R Z5205 u60 60) u79 79) u84 84) u124 124),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1957,Z5864,Z1957,Z1957⟩,⟨Z2743,(R Z6831 u104 104),Z2743,Z2743⟩⟩,⟨⟨(R u8 Z357 8),Z3855,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1403,(R Z5358 u84 84),Z1403,Z1403⟩,⟨Z2197,Z6088,Z2197,Z2197⟩,⟨(R u113 Z2921 113),Z7106,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4253 u84 84),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1555 29),Z5522,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2335 45),(R Z6369 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3207,Z7558,Z3207,Z3207⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4711 u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1820,(R (R Z5706 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u49 Z2528 49),Z6576,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3417,(R Z7809 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3725,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1311,(R Z5246 u79 79),Z1311,Z1311⟩,⟨(R (R u103 Z2029 103) u111 111),Z5966,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2778,(R Z6859 u104 104),Z2778,Z2778⟩⟩,⟨⟨Z455,Z3883,Z455,Z455⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R (R Z5387 u60 60) u84 84) u124 124),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2235,Z6142,Z2235,Z2235⟩,⟨Z2979,(R Z7207 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z715,(R (R Z4358 u60 60) u124 124),Z715,Z715⟩,⟨(R u16 Z1625 16),(R (R Z5581 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u45 Z2394 45),Z6412,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3263 u111 111),Z7624,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u29 Z1056 29),(R Z5073 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1836,(R (R Z5747 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u49 Z2576 49),(R Z6628 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1842,Z5752,Z1842,Z1842⟩,⟨(R u49 Z2587 49),Z6638,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z147 8),Z3733,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1327,(R Z5261 u79 79),Z1327,Z1327⟩,⟨(R u8 Z2045 8),Z5986,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2785,Z6871,Z2785,Z2785⟩⟩,⟨⟨(R Z482 u12 12),(R Z4124 u79 79),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5399 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R Z2241 u111 111),Z6154,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z2994 u124 124),Z7262,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z722,Z4418,Z722,Z722⟩,⟨(R u88 Z1647 88),Z5591,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2452,Z6424,Z2452,Z2452⟩,⟨Z3272,Z7690,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1135 88),(R (R Z5135 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1868,Z5798,Z1868,Z1868⟩,⟨Z2628,Z6684,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1353,(R (R (R Z5300 u60 60) u79 79) u124 124),Z1353,Z1353⟩,⟨Z2144,Z6018,Z2144,Z2144⟩,⟨Z2835,Z6991,Z2835,Z2835⟩⟩,⟨⟨Z512,(R (R Z4179 u60 60) u124 124),Z512,Z512⟩,⟨(R u93 Z1493 93),Z5439,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2279,Z6214,Z2279,Z2279⟩,⟨Z3042,(R Z7493 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4555,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,Z5638,Z1735,Z1735⟩,⟨(R u49 Z2497 49),Z6510,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3310,Z7738,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1179 88),(R (R Z5184 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1937,Z5846,Z1937,Z1937⟩,⟨(R (R Z2680 u84 84) u124 124),Z6793,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z297 u72 72),Z3829,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1382,(R Z5335 u84 84),Z1382,Z1382⟩,⟨Z2180,Z6062,Z2180,Z2180⟩,⟨(R u88 Z2870 88),Z7084,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4231 u79 79),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1528 93),Z5494,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2322 109),Z6272,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,Z7534,Z3158,Z3158⟩⟩,⟨⟨Z934,(R (R Z4663 u60 60) u124 124),Z934,Z934⟩,⟨(R Z1791 u39 39),Z5688,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2516 113),Z6550,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3351,Z7777,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3677,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1254,(R (R (R Z5219 u60 60) u79 79) u124 124),Z1254,Z1254⟩,⟨(R Z1972 u104 104),(R (R Z5870 u60 60) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2755,Z6841,Z2755,Z2755⟩⟩,⟨⟨(R u8 Z366 8),Z3868,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1408,(R Z5373 u84 84),Z1408,Z1408⟩,⟨Z2210,Z6102,Z2210,Z2210⟩,⟨(R u113 Z2939 113),Z7138,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4288 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),Z5541,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2357 109),Z6378,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3228,Z7579,Z3228,Z3228⟩⟩,⟨⟨Z993,(R (R Z4727 u60 60) u124 124),Z993,Z993⟩,⟨Z1825,Z5723,Z1825,Z1825⟩,⟨(R u113 Z2549 113),Z6592,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3430,Z7833,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3528,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1116 u24 24),Z5098,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1847,Z5760,Z1847,Z1847⟩,⟨(R u49 Z2591 49),Z6654,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3739,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1332,(R Z5267 u79 79),Z1332,Z1332⟩,⟨(R u8 Z2049 8),Z5994,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2808 u39 39),Z6876,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u76 Z488 76),Z4134,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1474 29),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2253,Z6168,Z2253,Z2253⟩,⟨(R Z2998 u124 124),Z7291,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4454,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5595 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2473,Z6432,Z2473,Z2473⟩,⟨Z3279,Z7700,Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z35,Z35⟩,⟨Z1146,(R (R Z5145 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5807,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2649 u60 60),Z6700,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z257,Z3800,Z257,Z257⟩,⟨Z1357,(R Z5305 u79 79),Z1357,Z1357⟩,⟨Z2156,Z6026,Z2156,Z2156⟩,⟨Z2843,(R Z7010 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z531,Z4187,Z531,Z531⟩,⟨(R u93 Z1497 93),Z5449,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2289 u124 124),Z6224,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3047 u124 124),Z7513,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4578 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,Z5645,Z1750,Z1750⟩,⟨(R u49 Z2503 49),Z6518,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R Z3315 u124 124),(R Z7745 u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1184 88),Z5188,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1943,(R (R Z5851 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6800,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3845,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1390,(R Z5346 u84 84),Z1390,Z1390⟩,⟨Z2185,(R Z6072 u104 104),Z2185,Z2185⟩,⟨Z2877,Z7088,Z2877,Z2877⟩⟩,⟨⟨(R u76 Z600 76),(R Z4239 u79 79),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1532 93),Z5502,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2326 109),Z6292,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3181,(R Z7541 u104 104),Z3181,Z3181⟩⟩,⟨⟨Z960,Z4691,Z960,Z960⟩,⟨Z1800,(R (R Z5695 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2521 113),Z6560,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3359,Z7789,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z5232 u60 60) u79 79) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2015 103),(R Z5922 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2768,(R Z6848 u104 104),Z2768,Z2768⟩⟩,⟨⟨Z406,Z3876,Z406,Z406⟩,⟨Z1412,(R Z5378 u84 84),Z1412,Z1412⟩,⟨Z2217,Z6120,Z2217,Z2217⟩,⟨Z2965,Z7152,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),Z5567,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2361 109),Z6386,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3235,Z7587,Z3235,Z3235⟩⟩,⟨⟨Z1003,(R Z5064 u79 79),Z1003,Z1003⟩,⟨Z1829,Z5736,Z1829,Z1829⟩,⟨(R u113 Z2553 113),(R Z6606 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3462,Z7847,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1121 u24 24),Z5115,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1854,Z5774,Z1854,Z1854⟩,⟨(R u113 Z2605 113),Z6664,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z194,Z3762,Z194,Z194⟩,⟨Z1341,(R Z5280 u79 79),Z1341,Z1341⟩,⟨(R u45 Z2084 45),Z6002,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2816 103),Z6890,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u76 Z497 76),Z4151,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1485 93),(R Z5411 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6192,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3015,Z7357,Z3015,Z3015⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4474,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5612,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z6440,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,⟨Z3293,Z7718,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1169 u24 24),Z5160,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5814 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2653 u60 60),Z6713,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z281,Z3818,Z281,Z281⟩,⟨Z1368,(R Z5309 u79 79),Z1368,Z1368⟩,⟨Z2161,Z6034,Z2161,Z2161⟩,⟨Z2852,Z7022,Z2852,Z2852⟩⟩,⟨⟨(R Z537 u12 12),(R Z4203 u79 79),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1502 29),Z5464,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2303 45),Z6252,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3051,Z7519,Z3051,Z3051⟩⟩,⟨⟨Z906,Z4607,Z906,Z906⟩,⟨Z1760,(R (R Z5651 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u113 Z2508 113),Z6534,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,Z7754,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1231 88),(R (R Z5198 u79 79) u84 84),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1948,(R (R Z5860 u60 60) u124 124),Z1948,Z1948⟩,⟨Z2736,(R Z6810 u104 104),Z2736,Z2736⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3852,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1396,(R Z5353 u84 84),Z1396,Z1396⟩,⟨Z2189,Z6082,Z2189,Z2189⟩,⟨(R Z2887 u104 104),Z7092,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4247 u79 79),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1536 93),Z5508,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2331 45),Z6360,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3198,(R Z7545 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z982,Z4702,Z982,Z982⟩,⟨Z1815,Z5701,Z1815,Z1815⟩,⟨(R u49 Z2525 49),Z6568,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3395,(R Z7803 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1307,(R Z5242 u79 79),Z1307,Z1307⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z5958,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z2774,(R Z6856 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1424,(R Z5383 u84 84),Z1424,Z1424⟩,⟨Z2225,Z6132,Z2225,Z2225⟩,⟨(R Z2970 u60 60),Z7169,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z684 16),Z4350,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1592 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2365 109),Z6406,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3259,Z7599,Z3259,Z3259⟩⟩,⟨⟨(R Z1015 u24 24),(R (R (R Z5070 u60 60) u79 79) u124 124),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1833,(R (R Z5744 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R Z6616 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1131,Z5128,Z1131,Z1131⟩,⟨Z1864,(R (R Z5783 u60 60) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2615 113),Z6674,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,(R Z5292 u79 79),Z1347,Z1347⟩,⟨(R u109 Z2121 109),Z6010,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2823 103),Z6946,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u76 Z501 76),Z4170,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1489 93),(R Z5417 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u76 Z2272 76),(R Z6204 u104 104),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3021 u60 60),Z7385,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z793 16),Z4531,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1723,(R (R Z5622 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2492 49),Z6500,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3300,(R Z7733 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1173 u24 24),Z5173,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1930,Z5842,Z1930,Z1930⟩,⟨(R (R Z2676 u84 84) u124 124),Z6726,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z293,Z3824,Z293,Z293⟩,⟨Z1375,(R Z5317 u84 84),Z1375,Z1375⟩,⟨Z2176,Z6050,Z2176,Z2176⟩,⟨(R Z2865 u24 24),Z7039,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4212 u79 79),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1508 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2314 109),(R Z6264 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7525,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z930 u84 84),Z4615,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1765,Z5666,Z1765,Z1765⟩,⟨(R u113 Z2512 113),Z6542,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,(R Z7769 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R Z5213 u79 79),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1967,(R (R Z5866 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2748,Z6833,Z2748,Z2748⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3856,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1404,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1404,Z1404⟩,⟨Z2198,Z6090,Z2198,Z2198⟩,⟨(R u113 Z2927 113),Z7128,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4274 u84 84),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1556 29),Z5527,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2336 45),(R Z6370 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3208,Z7559,Z3208,Z3208⟩⟩,⟨⟨(R Z986 u84 84),Z4719,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1821,(R (R Z5714 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2529 49),Z6578,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3418,(R Z7810 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3726,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1316,(R Z5252 u79 79),Z1316,Z1316⟩,⟨Z2041,Z5974,Z2041,Z2041⟩,⟨Z2781,(R Z6861 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,⟨Z1440,(R Z5388 u84 84),Z1440,Z1440⟩,⟨(R Z2236 u111 111),Z6146,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2982,Z7218,Z2982,Z2982⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4359 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1628 u24 24),(R (R Z5584 u60 60) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u45 Z2395 45),Z6416,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3264,Z7625,Z3264,Z3264⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5076 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,Z5748,Z1837,Z1837⟩,⟨(R u49 Z2577 49),Z6630,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3506,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1091,Z5090,Z1091,Z1091⟩,⟨Z1843,Z5754,Z1843,Z1843⟩,⟨(R u49 Z2588 49),Z6644,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z153 8),Z3735,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨Z1328,(R Z5263 u79 79),Z1328,Z1328⟩,⟨(R u8 Z2046 8),Z5988,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2786,Z6872,Z2786,Z2786⟩⟩,⟨⟨(R Z483 u12 12),(R Z4126 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1468 29),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2242,Z6156,Z2242,Z2242⟩,⟨(R Z2995 u124 124),(R Z7266 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4442,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u88 Z1650 88),Z5592,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u16 Z2453 16),Z6426,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3273,(R Z7697 u104 104),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3586,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1136 88),Z5139,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1869 u104 104),(R (R Z5799 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2640,Z6688,Z2640,Z2640⟩⟩,⟨⟨Z244,Z3795,Z244,Z244⟩,⟨Z1354,(R Z5302 u79 79),Z1354,Z1354⟩,⟨Z2150,Z6020,Z2150,Z2150⟩,⟨Z2840,(R Z6993 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z524,Z4182,Z524,Z524⟩,⟨(R u93 Z1494 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u76 Z2281 76),Z6216,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3044,Z7495,Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4566,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,(R (R Z5640 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2499 49),Z6512,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3311 u124 124),(R Z7741 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1180 88),Z5185,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1938,(R (R Z5847 u60 60) u124 124),Z1938,Z1938⟩,⟨Z2681,Z6795,Z2681,Z2681⟩⟩,⟨⟨Z298,Z3830,Z298,Z298⟩,⟨Z1383,(R Z5340 u84 84),Z1383,Z1383⟩,⟨Z2182,Z6064,Z2182,Z2182⟩,⟨Z2871,Z7085,Z2871,Z2871⟩⟩,⟨⟨(R u76 Z594 76),(R Z4234 u79 79),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1529 93),Z5499,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2323 109),Z6282,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3169,Z7536,Z3169,Z3169⟩⟩,⟨⟨Z936,Z4679,Z936,Z936⟩,⟨(R u103 Z1796 103),Z5689,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2517 113),Z6552,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3352,Z7779,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3689,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),(R Z5220 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1973 u104 104),Z5871,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2756,Z6842,Z2756,Z2756⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3873,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1409,(R Z5375 u84 84),Z1409,Z1409⟩,⟨Z2211,Z6114,Z2211,Z2211⟩,⟨Z2942,Z7139,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4291 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),Z5545,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2358 109),Z6380,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3229,(R Z7580 u104 104),Z3229,Z3229⟩⟩,⟨⟨Z997,Z4731,Z997,Z997⟩,⟨Z1826,Z5724,Z1826,Z1826⟩,⟨(R u113 Z2550 113),Z6596,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3451,Z7834,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3530,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1117 u24 24),(R (R Z5099 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1848,Z5768,Z1848,Z1848⟩,⟨(R u113 Z2602 113),Z6656,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3756,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1333,(R (R (R Z5274 u60 60) u79 79) u124 124),Z1333,Z1333⟩,⟨(R u8 Z2050 8),Z5996,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2809,Z6877,Z2809,Z2809⟩⟩,⟨⟨(R u76 Z489 76),Z4139,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1477 29),(R Z5408 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2264 u12 12),Z6170,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2999,Z7311,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4458 u60 60) u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5596,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2482 u104 104) u111 111),Z6434,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,⟨Z3280,Z7702,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3594,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,Z5151,Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R (R Z5808 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2650 u60 60),Z6704,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u8 Z261 8),Z3811,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1358,(R Z5306 u79 79),Z1358,Z1358⟩,⟨Z2157,Z6028,Z2157,Z2157⟩,⟨Z2845,(R Z7011 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4190 u79 79) u84 84),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1498 93),Z5459,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2297 45),Z6226,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3048 u124 124),(R Z7514 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4579 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,(R (R Z5647 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u49 Z2505 49),Z6524,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3316 u124 124),(R Z7746 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,(R (R Z5190 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1945,Z5852,Z1945,Z1945⟩,⟨(R u113 Z2714 113),Z6801,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3847,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1393,(R Z5347 u84 84),Z1393,Z1393⟩,⟨Z2186,Z6074,Z2186,Z2186⟩,⟨(R u88 Z2879 88),Z7089,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u76 Z601 76),(R (R (R Z4242 u60 60) u79 79) u124 124),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1533 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6350,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3182,(R Z7542 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z962,Z4694,Z962,Z962⟩,⟨(R u103 Z1808 103),Z5698,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2522,Z6561,Z2522,Z2522⟩,⟨Z3382,(R Z7797 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),(R Z5234 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2016 103),Z5950,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2769,Z6849,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z408 1),Z3877,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1413,Z1413⟩,⟨Z2219,Z6126,Z2219,Z2219⟩,⟨(R Z2967 u60 60),Z7158,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z671,(R (R (R Z4304 u60 60) u84 84) u124 124),Z671,Z671⟩,⟨(R u93 Z1581 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2362 109),Z6389,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3237,Z7588,Z3237,Z3237⟩⟩,⟨⟨Z1004,(R Z5066 u79 79),Z1004,Z1004⟩,⟨Z1830,Z5737,Z1830,Z1830⟩,⟨(R u113 Z2554 113),(R Z6608 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3463,Z7848,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1122 88),Z5118,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1858,(R (R Z5776 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2612 113),Z6666,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1343,(R Z5281 u79 79),Z1343,Z1343⟩,⟨Z2107,Z6004,Z2107,Z2107⟩,⟨(R u103 Z2819 103),Z6896,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u76 Z498 76),Z4155,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1486 93),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6194,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3016,Z7363,Z3016,Z3016⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4503 u60 60) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5614 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z6444,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,⟨Z3294,Z7725,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1170 u24 24),Z5161,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1924,(R (R Z5815 u60 60) u124 124),Z1924,Z1924⟩,⟨(R Z2654 u60 60),Z6717,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z282,Z3820,Z282,Z282⟩,⟨Z1369,(R (R (R Z5310 u60 60) u79 79) u124 124),Z1369,Z1369⟩,⟨Z2164,Z6036,Z2164,Z2164⟩,⟨Z2854,Z7028,Z2854,Z2854⟩⟩,⟨⟨(R u76 Z541 76),(R Z4206 u79 79),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1504 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2305 45),Z6254,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3105,Z7521,Z3105,Z3105⟩⟩,⟨⟨Z907,Z4608,Z907,Z907⟩,⟨Z1761,(R (R Z5660 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u113 Z2509 113),Z6536,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,Z7756,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3653,Z88,Z88⟩,⟨(R u88 Z1236 88),(R (R Z5202 u79 79) u84 84),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1950,(R (R Z5861 u60 60) u124 124),Z1950,Z1950⟩,⟨Z2737,Z6812,Z2737,Z2737⟩⟩,⟨⟨(R u8 Z354 8),Z3853,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1400,(R Z5354 u84 84),Z1400,Z1400⟩,⟨Z2193,Z6084,Z2193,Z2193⟩,⟨Z2893,Z7093,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z611 76),(R Z4250 u79 79),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1553,Z5516,Z1553,Z1553⟩,⟨(R u45 Z2332 45),Z6362,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3205,Z7546,Z3205,Z3205⟩⟩,⟨⟨(R Z983 u84 84),Z4706,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1818,(R (R Z5702 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2526 49),(R Z6572 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3412,(R Z7805 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1309,(R Z5243 u79 79),Z1309,Z1309⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z5962,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨Z2775,(R Z6857 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5385 u84 84),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2229,(R Z6138 u104 104),Z2229,Z2229⟩,⟨(R Z2972 u60 60),Z7202,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z696,Z4352,Z696,Z696⟩,⟨(R u93 Z1594 93),Z5579,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2383 45),Z6408,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3260 u111 111),(R Z7606 u104 104),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z1042,(R Z5071 u79 79),Z1042,Z1042⟩,⟨Z1834,Z5745,Z1834,Z1834⟩,⟨(R u113 Z2558 113),(R Z6620 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1132 88),Z5129,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1865 u104 104),(R (R Z5786 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2616 113),Z6676,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1348,(R Z5293 u79 79),Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z6012,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2827 103),Z6948,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z502,Z4174,Z502,Z502⟩,⟨(R u93 Z1490 93),Z5426,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2273,Z6208,Z2273,Z2273⟩,⟨(R Z3023 u60 60),Z7390,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4541 u60 60) u124 124),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1726,Z5623,Z1726,Z1726⟩,⟨(R u49 Z2493 49),(R Z6502 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3304,Z7734,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1175 88),(R (R Z5175 u60 60) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1934,Z5843,Z1934,Z1934⟩,⟨(R Z2677 u84 84),Z6743,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z294 u72 72),Z3825,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1377,(R Z5318 u84 84),Z1377,Z1377⟩,⟨Z2177,Z6052,Z2177,Z2177⟩,⟨(R Z2866 u24 24),Z7054,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4215 u79 79),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1509 29),Z5489,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2315 109),Z6266,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7531 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z931 u84 84),Z4619,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1786 u39 39),Z5670,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2513 113),Z6544,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3333,(R Z7770 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z5216 u79 79),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1968,(R (R Z5867 u60 60) u124 124),Z1968,Z1968⟩,⟨Z2749,Z6834,Z2749,Z2749⟩⟩,⟨⟨(R u8 Z360 8),Z3857,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1405,(R Z5368 u84 84),Z1405,Z1405⟩,⟨Z2199,Z6092,Z2199,Z2199⟩,⟨(R u113 Z2928 113),Z7130,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4276 u84 84),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1557 29),Z5537,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2337 45),(R Z6371 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3209,Z7560,Z3209,Z3209⟩⟩,⟨⟨Z988,(R (R Z4722 u60 60) u124 124),Z988,Z988⟩,⟨Z1822,Z5715,Z1822,Z1822⟩,⟨(R u49 Z2530 49),Z6580,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3422,Z7818,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3729,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1321,(R Z5253 u79 79),Z1321,Z1321⟩,⟨Z2042,Z5976,Z2042,Z2042⟩,⟨Z2782,Z6863,Z2782,Z2782⟩⟩,⟨⟨Z478,Z3885,Z478,Z478⟩,⟨(R u76 Z1442 76),(R Z5389 u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2237 u111 111),Z6148,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2989,Z7239,Z2989,Z2989⟩⟩,⟨⟨(R Z719 u80 80),Z4402,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u88 Z1637 88),(R (R Z5585 u60 60) u124 124),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2398 45),(R Z6418 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3266,Z7629,Z3266,Z3266⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5079 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,Z5749,Z1838,Z1838⟩,⟨(R u49 Z2578 49),Z6632,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29810 ok29810)
