import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29079 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 57349) (lf 57349)) (node (lf 10551816850382935736334) (lf 112161863598126) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1613893) (lf 138001997414456) (lf 1613893) (lf 1613893)) (lf 7315693637)) (node (node (lf 11476787339) (lf 6420169578360718196752) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416805) (lf 1671244) (lf 59926672416805) (lf 59926672416805)) (node (lf 128656552321162) (lf 891820483057057800) (lf 128656552321162) (lf 128656552321162)) (lf 130307833233580)) (node (node (lf 44533509398541) (lf 6715398552731947221016) (lf 44533509398541) (lf 44533509398541)) (node (lf 3691421747) (lf 1071941932861472780) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 114360350015526) (lf 14295916691) (lf 14295916691)) (lf 17181884648)) (node (node (lf 84023517546408279848181778) (lf 98966650126366) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1548443) (lf 11141341222) (lf 1548443) (lf 1548443)) (lf 1728715) (lf 3277079))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927599370608644) (lf 109963242962996) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1026937276964839556) (lf 1130538759554515012) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1892455)) (node (node (lf 95118293049483) (lf 94567664025616) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707655931444491223180) (lf 85221546491912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 134149814779916) (lf 114912724033677) (lf 114912724033677)) (lf 1144045712696983726)) (node (node (lf 1543675923) (lf 112160387203096) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 882790748645785614) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 13153894456) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140203773386943)) (node (node (lf 118208171532423) (lf 117658348077086) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575901) (lf 16846258284) (lf 4362575901) (lf 4362575901)) (lf 14832804045) (lf 3326245))) (node (node (node (lf 1543577607) (lf 3244399) (lf 1543577607) (lf 1543577607)) (node (lf 12282355879) (lf 116560447045686) (lf 12282355879) (lf 12282355879)) (node (lf 5436416071) (lf 1108013062084804712) (lf 5436416071) (lf 5436416071)) (lf 16040911047)) (node (node (lf 7527046286980976582794) (lf 100065222246416) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318524477583) (lf 108862053597192) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449665551) (lf 140747018862606) (lf 7449665551) (lf 7449665551)) (lf 16443416757)) (node (node (lf 46732801187861) (lf 94568469331996) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772698647) (lf 85222083723284) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 135253218738246) (lf 135804653068487) (lf 135804653068487)) (lf 3219847)) (node (node (lf 31337759285257) (lf 105564659515436) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309039) (lf 1071946881670430756) (lf 4228309039) (lf 4228309039)) (lf 17114603743) (lf 3424565))) (node (node (node (lf 13745036271623) (lf 3408255) (lf 13745036271623) (lf 13745036271623)) (node (lf 15570616484) (lf 117660629778496) (lf 15570616484) (lf 15570616484)) (node (lf 114912455614661) (lf 11811553288) (lf 114912455614661) (lf 114912455614661)) (lf 1908937)) (node (node (lf 96217938911367) (lf 117657408552976) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189365777) (lf 698140415009931276) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912724066449) (lf 134150485868566) (lf 114912724066449) (lf 114912724066449)) (lf 16577781943)) (node (node (lf 117110136348821) (lf 7822320292945868685340) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558581) (lf 792718756635082774) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549285556453179416) (lf 7305793455477668479024) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3391755)) (node (node (lf 1286299) (lf 1409068) (lf 1286299) (lf 1286299)) (node (lf 9371810785588483047582) (lf 1130534359494672422) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 843877) (lf 3506497)))) (node (node (node (node (lf 1161938600137375748) (lf 3211609) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 86441664369572064459407374) (lf 117659421818926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11953940561512800755716) (lf 130852286480440) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 6778560549)) (node (node (lf 24740957888523) (lf 85771570872336) (lf 24740957888523) (lf 24740957888523)) (node (lf 90673421238059478307651596) (lf 1736788) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 1044949469739221000) (lf 59928820162573) (lf 59928820162573)) (lf 130307430383788)) (node (node (lf 10035389090457605750796) (lf 7379508360984463310872) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12282388627) (lf 1130538755796418572) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 135251071254566) (lf 1744981) (lf 1744981)) (lf 1007731)) (node (node (lf 100615582834835) (lf 7822239229252087496734) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564827) (lf 11812167728) (lf 1564827) (lf 1564827)) (lf 1663131) (lf 3440925))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 117659824472116) (lf 12148056197) (lf 12148056197)) (node (lf 127008023060679) (lf 1130531063107223622) (lf 127008023060679) (lf 127008023060679)) (lf 7047274535)) (node (node (lf 95117487743109) (lf 7379481334988652527632) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 85222083428360) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 936825693676175372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443662547)) (node (node (lf 14161191059) (lf 117657945423896) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 1044920335231418382) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 16509747256) (lf 1761367) (lf 1761367)) (lf 9445881521099197104318)) (node (node (lf 7895918115861830975622) (lf 95669054717996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559221) (lf 16510050422) (lf 12953559221) (lf 12953559221)) (lf 1826911) (lf 3309863))) (node (node (node (lf 2617368583) (lf 3539315) (lf 2617368583) (lf 2617368583)) (node (lf 15503646887) (lf 139650191573046) (lf 15503646887) (lf 15503646887)) (node (lf 4899528713) (lf 1130538762373087342) (lf 4899528713) (lf 4899528713)) (lf 15503777959)) (node (node (lf 25840603766799) (lf 105562780467216) (lf 25840603766799) (lf 25840603766799)) (node (lf 96218744414351) (lf 127553751547912) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920488879407022094) (lf 96766955749396) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 69826975260727)) (node (node (lf 117108257235091) (lf 95667980976156) (lf 117108257235091) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 1130512368053829652) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 134154378182736) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3350935)) (node (node (lf 10330428896601853558792) (lf 7822320301741961707564) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8523341871) (lf 792724804284579878) (lf 8523341871) (lf 8523341871)) (lf 17114587295) (lf 3211577))) (node (node (node (lf 9739988966106397196292) (lf 3539327) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745468587) (lf 139650862661696) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747652) (lf 13959299080) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 15906726091)) (node (node (lf 783713206245908618) (lf 139647641436176) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1369129474381430800) (lf 738675560435449868) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1008921229187940496) (lf 7674638250666331865110) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 140204310323415)) (node (node (lf 7822230220957885309074) (lf 116558702215196) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1405154423445291032) (lf 891797948437413910) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 761931) (lf 936857579513495608) (lf 761931) (lf 761931)) (lf 3195149)) (node (node (lf 1286173) (lf 98967723868206) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241712) (lf 1130538757541249062) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1892581) (lf 3195205)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 999886538786652302) (lf 139649654702126) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377215173) (lf 1130512371275055172) (lf 125908377215173) (lf 125908377215173)) (lf 15638241445)) (node (node (lf 42334217707533) (lf 7084261372214724771856) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577765) (lf 139652339056726) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 5534689831825006821388) (lf 114912724082885) (lf 114912724082885)) (lf 13503584176538450182190)) (node (node (lf 114910844559503) (lf 9371765728147973521432) (lf 114910844559503) (lf 114910844559503)) (node (lf 1482805) (lf 698140415144149006) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 108863462883376) (lf 64327135043605) (lf 64327135043605)) (lf 2056427)) (node (node (lf 118208171548823) (lf 105563719991326) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056371) (lf 16845930564) (lf 2056371) (lf 2056371)) (lf 6510321741) (lf 3408159))) (node (node (node (lf 11074117765) (lf 3211625) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 7527136373262611120182) (lf 125906229502117) (lf 125906229502117)) (node (lf 126457260597382) (lf 1107994370387132486) (lf 126457260597382) (lf 126457260597382)) (lf 7986798663)) (node (node (lf 112711552868493) (lf 95667175669776) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026184060943) (lf 2056200) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854107422429315212) (lf 96766553096206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16309182643)) (node (node (lf 1220629) (lf 139648178307096) (lf 1220629) (lf 1220629)) (node (lf 1098981675319574692) (lf 1098963530759962638) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5839052823) (lf 127556503011396) (lf 5839052823) (lf 5839052823)) (lf 17249067233)) (node (node (lf 7896026205551422750854) (lf 98967589650476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058205) (lf 17181925504) (lf 12685058205) (lf 12685058205)) (lf 6510338079) (lf 3457327))) (node (node (node (lf 4765048839) (lf 3277175) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652230) (lf 7822338327135587500096) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120437257) (lf 9529573384) (lf 44535120437257) (lf 44535120437257)) (lf 1621353597059760200)) (node (node (lf 3154370575) (lf 109960827043856) (lf 3154370575) (lf 3154370575)) (node (lf 7010555477762724118670) (lf 138004682096648) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448785) (lf 936830091722686484) (lf 5436448785) (lf 5436448785)) (lf 13798732086115580952630)) (node (node (lf 86321931657349) (lf 98966515908636) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418967) (lf 1130531059751780372) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839167513) (lf 135255500439656) (lf 5839167513) (lf 5839167513)) (lf 3547567)) (node (node (lf 10268885140) (lf 112161729380396) (lf 10268885140) (lf 10268885140)) (node (lf 12953575583) (lf 891803996086911014) (lf 12953575583) (lf 12953575583)) (lf 12987084341976450695248) (lf 3473723))) (node (node (node (lf 9740205143287027277830) (lf 6641512492847125954576) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15772016811) (lf 117661166649416) (lf 15772016811) (lf 15772016811)) (node (lf 127557309112518) (lf 17180917768) (lf 127557309112518) (lf 127557309112518)) (lf 9224444023324234301610)) (node (node (lf 9346855575561) (lf 7526983234382605828120) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953460911) (lf 85221546852364) (lf 12953460911) (lf 12953460911)) (node (lf 1008921229187940496) (lf 96768029491236) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17249001717)) (node (node (lf 1237015) (lf 1277980) (lf 1237015) (lf 1237015)) (node (lf 499755) (lf 1044920335768289302) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 9445669823322025230406) (lf 1810643) (lf 1810643)) (lf 3211535)) (node (node (lf 10478164998020038606860) (lf 100067235512366) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11806492703664571351088) (lf 936845489918836784) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 1990887) (lf 3211591)))) (node (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 105565196386356) (lf 1351717) (lf 1351717)) (node (lf 1026937276964864197) (lf 1130533261996294212) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16443547845)) (node (node (lf 81000834017446539126980612) (lf 86871082516496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 85221681618958) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 9395699724) (lf 112713566560397) (lf 112713566560397)) (lf 1144045712696983726)) (node (node (lf 936845489248256140) (lf 105563317338136) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 31339638464533) (lf 747682759824424974) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 130853695766576) (lf 121510330671253) (lf 121510330671253)) (lf 115457138711704186097745982)) (node (node (lf 100615985488019) (lf 7822338308443889827870) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 16846028880) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 6241755165) (lf 3522847))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 1324087980348203014) (lf 109963377180726) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 44535120453701) (lf 1071971070926241872) (lf 44535120453701) (lf 44535120453701)) (lf 16577798375)) (node (node (lf 112711552966797) (lf 98965710602256) (lf 112711552966797) (lf 112711552966797)) (node (lf 91276186993368266130636814) (lf 10402332680) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436399631) (lf 127552879132686) (lf 5436399631) (lf 5436399631)) (lf 16443662549)) (node (node (lf 15944596496389) (lf 7527046286976412385308) (lf 15944596496389) (lf 15944596496389)) (node (lf 1499191) (lf 738675560972320788) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 114362497499206) (lf 65426780905495) (lf 65426780905495)) (lf 141304291655872)) (node (node (lf 1677910037) (lf 100067101294636) (lf 1677910037) (lf 1677910037)) (node (lf 4362592311) (lf 882795697320525860) (lf 4362592311) (lf 4362592311)) (lf 1040479) (lf 3211569))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 15637815461) (lf 8265096213702441074752) (lf 15637815461) (lf 15637815461)) (node (lf 7047094345) (lf 10066509832) (lf 7047094345) (lf 7047094345)) (lf 15638257865)) (node (node (lf 87420906365063) (lf 9371864802941729341456) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959783715618958) (lf 140747891277832) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395921) (lf 108861718052886) (lf 53331750395921) (lf 53331750395921)) (lf 17114783975)) (node (node (lf 117108257235077) (lf 105563585773596) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220161190) (lf 10403102742) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510256201) (lf 135255903092846) (lf 6510256201) (lf 6510256201)) (lf 3227913)) (node (node (lf 237595) (lf 116559775957036) (lf 237595) (lf 237595)) (node (lf 17114325175) (lf 1044926383417786406) (lf 17114325175) (lf 17114325175)) (lf 123709958095056) (lf 3375425))) (node (node (node (lf 80396297311661228071944203) (lf 83572547584016) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 26941055131685) (lf 116561923440716) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996939) (lf 936845484885409800) (lf 5167996939) (lf 5167996939)) (lf 13429720636300764741676)) (node (node (lf 44531361898505) (lf 7822194189957278826520) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879686289) (lf 936833944040112140) (lf 11879686289) (lf 11879686289)) (node (lf 7718232147) (lf 135250937036836) (lf 7718232147) (lf 7718232147)) (lf 140753999134952)) (node (node (lf 47830836387863) (lf 7084333437505344225310) (lf 47830836387863) (lf 47830836387863)) (node (lf 94905178124558540946620442) (lf 1130537656955863062) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1827027) (lf 3490067)) (node (node (lf 990895282651873428) (lf 9371810776238875213870) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 140750441922748) (lf 1107982275759226928) (lf 140750441922748) (lf 140750441922748)) (lf 7315726437) (lf 3391821))))) (node (node (node (node (node (lf 155653) (lf 3539279) (lf 155653) (lf 155653)) (node (lf 10551960965571011592206) (lf 116559910174766) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412161093) (lf 114359611818040) (lf 46734412161093) (lf 46734412161093)) (lf 7315693605)) (node (node (lf 13624270987) (lf 6641530507245635469328) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416781) (lf 139651667968076) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 936856480001851400) (lf 1679437) (lf 1679437)) (lf 1067481769849749676)) (node (node (lf 44533509398537) (lf 95667712540696) (lf 44533509398537) (lf 44533509398537)) (node (lf 12282405043) (lf 1130534357749841932) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 127554489745446) (lf 16309215443) (lf 16309215443)) (lf 17181868264)) (node (node (lf 84023517546404981246148614) (lf 98966650126366) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056381) (lf 16845684774) (lf 2056381) (lf 2056381)) (lf 2056403) (lf 3424537))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 12148121765) (lf 7896125296833490157620) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 1153029267149291588) (lf 1630279) (lf 1630279)) (lf 7449944167)) (node (node (lf 112710479093899) (lf 94567664025616) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707709976289488486540) (lf 137998104625160) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 135249326424076) (lf 130306155323533) (lf 130306155323533)) (lf 7986913395)) (node (node (lf 82814444134824463330082835) (lf 112160387203096) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 99517816152213) (lf 891797947900542990) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 13288128568) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9445881521099734106334)) (node (node (lf 118209782210711) (lf 1294366) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 15973179502) (lf 4094074925) (lf 4094074925)) (lf 14832803997) (lf 3162407))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 11745419399) (lf 117659958689846) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874311) (lf 1130538761970434152) (lf 57729796874311) (lf 57729796874311)) (lf 16040911015)) (node (node (lf 7527046286980775231620) (lf 100065222246416) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403519221927) (lf 138001997414408) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322920488879407054918) (lf 7305793436785970806798) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 134705544077493)) (node (node (lf 83418980732527781374738436) (lf 9371720694350722990108) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424767508519) (lf 137998641856532) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 140750776959046) (lf 135804116066455) (lf 135804116066455)) (lf 3227907)) (node (node (lf 1677893641) (lf 105564659515436) (lf 1677893641) (lf 1677893641)) (node (lf 4228309023) (lf 1098968479434702884) (lf 4228309023) (lf 4228309023)) (lf 15101321375) (lf 3408183))) (node (node (node (lf 40133315338247) (lf 3441023) (lf 40133315338247) (lf 40133315338247)) (node (lf 15570698406) (lf 123158187999296) (lf 15570698406) (lf 15570698406)) (node (lf 128106595147973) (lf 458760) (lf 128106595147973) (lf 128106595147973)) (lf 1925227)) (node (node (lf 6420178585566483398790) (lf 123154966773776) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416622097) (lf 1130485979237498892) (lf 35737416622097) (lf 35737416622097)) (node (lf 123709085556881) (lf 135249997512726) (lf 123709085556881) (lf 123709085556881)) (lf 16577650871)) (node (node (lf 117110136283269) (lf 109961632350236) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813337) (lf 137998776074262) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549291054145536024) (lf 7674737344151785357360) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 3457291)) (node (node (lf 1302683) (lf 139649520484396) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 1098969578946330662) (lf 1581121) (lf 1581121)) (lf 942181) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 1106053) (lf 1106053)) (node (lf 105014031999119) (lf 123156980039726) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953940565910847266820) (lf 138005084799032) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15906709733)) (node (node (lf 42333143932939) (lf 85771570872336) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318390292621) (lf 139652204838996) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 1153035862406725640) (lf 59928551661581) (lf 59928551661581)) (lf 1957999)) (node (node (lf 10035389090457605750792) (lf 98966247473176) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16308953267) (lf 1153006726154289164) (lf 16308953267) (lf 16308953267)) (node (lf 5704933445) (lf 140748629475366) (lf 5704933445) (lf 5704933445)) (lf 1007723)) (node (node (lf 118207768879251) (lf 100066161770526) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056383) (lf 1269816) (lf 2056383) (lf 2056383)) (lf 9224371956932425629850) (lf 3473693))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 15369412773) (lf 1474612) (lf 15369412773) (lf 15369412773)) (node (lf 118210990497927) (lf 1130533262130511942) (lf 118210990497927) (lf 118210990497927)) (lf 7986864231)) (node (node (lf 112709673787525) (lf 7527055287578597376016) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941189349415) (lf 137998641561608) (lf 26941189349415) (lf 26941189349415)) (node (lf 8117504253868195217548) (lf 82472901722126) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443662515)) (node (node (lf 12013723795) (lf 123155503644696) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460757) (lf 1130531059349127182) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839151175) (lf 17180917816) (lf 5839151175) (lf 5839151175)) (lf 9408965512754617893054)) (node (node (lf 7896026205551489900690) (lf 95669054717996) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953559213) (lf 16509788278) (lf 12953559213) (lf 12953559213)) (lf 6510338135) (lf 3326247))) (node (node (node (lf 4764852231) (lf 3195253) (lf 4764852231) (lf 4764852231)) (node (lf 15503515783) (lf 139650191573046) (lf 15503515783) (lf 15503515783)) (node (lf 57729259986953) (lf 1130538762775740532) (lf 57729259986953) (lf 57729259986953)) (lf 9076870068535266164902)) (node (node (lf 2080514063) (lf 9371810759746200797200) (lf 2080514063) (lf 2080514063)) (node (lf 131403384971407) (lf 138004279394312) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 9932570644) (lf 1712209) (lf 1712209)) (lf 69826975031351)) (node (node (lf 99516339626131) (lf 7379508363183486566428) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 936833944576983060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 135253889826896) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3449251)) (node (node (lf 10268885140) (lf 109962706092076) (lf 10268885140) (lf 10268885140)) (node (lf 8523341855) (lf 137999849816102) (lf 8523341855) (lf 8523341855)) (lf 1144037465621446814) (lf 3277113))) (node (node (node (lf 79791760533807327459983364) (lf 5756068777307456864272) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611234443) (lf 112163608428616) (lf 11611234443) (lf 11611234443)) (node (lf 114362699792580) (lf 15570108424) (lf 114362699792580) (lf 114362699792580)) (lf 15906726059)) (node (node (lf 783713206245908614) (lf 7379400274593406222360) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879702701) (lf 747682759690207244) (lf 11879702701) (lf 11879702701)) (node (lf 114912656949392) (lf 891795194289520662) (lf 114912656949392) (lf 114912656949392)) (lf 140204310192311)) (node (node (lf 7822230218758660702340) (lf 116558702215196) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1405158271937331224) (lf 1130512368188047382) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 680011) (lf 1107999865461932088) (lf 680011) (lf 680011)) (lf 3244301)) (node (node (lf 10478020865789331144716) (lf 98967723868206) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11806492703664705601592) (lf 96767425577008) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1925349) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 999903581552459926) (lf 100067638165556) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111478853765) (lf 936856485035114564) (lf 117111478853765) (lf 117111478853765)) (lf 16443613413)) (node (node (lf 42334217805837) (lf 7379409277394614468624) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 1835104) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323595) (lf 675616913677795340) (lf 130306155323595) (lf 130306155323595)) (lf 140203773485231)) (node (node (lf 114910844559501) (lf 7379562404179991855128) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339638579237) (lf 1130485979371716622) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319301) (lf 114361021104176) (lf 134704470319301) (lf 134704470319301)) (lf 2089087)) (node (node (lf 100615582834823) (lf 9371810767442782191646) (lf 100615582834823) (lf 100615582834823)) (node (lf 1400987) (lf 13288824902) (lf 1400987) (lf 1400987)) (lf 6510321693) (lf 3440927))) (node (node (node (lf 13221601413) (lf 3228009) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 105565330604086) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575462789254) (lf 1130538759688732742) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7986798631)) (node (node (lf 95118293049477) (lf 95667175669776) (lf 95118293049477) (lf 95118293049477)) (node (lf 25841409253391) (lf 90170355646472) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898083468) (lf 107761669537806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9224480056519836713138)) (node (node (lf 15944596496403) (lf 86871887822876) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098981675319574676) (lf 1107970730014720014) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7986667543) (lf 129755526299716) (lf 7986667543) (lf 7986667543)) (lf 17249067201)) (node (node (lf 1253401) (lf 98967589650476) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 747687708499165220) (lf 12684992669) (lf 12684992669)) (lf 778327) (lf 3506479))) (node (node (node (lf 10134610055) (lf 3342711) (lf 10134610055) (lf 10134610055)) (node (lf 11879637157) (lf 112163071557696) (lf 11879637157) (lf 11879637157)) (node (lf 7047028805) (lf 882783596853706760) (lf 7047028805) (lf 7047028805)) (lf 1621353597059760200)) (node (node (lf 81604190059559036492267526) (lf 8265060158517142978576) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715651750) (lf 134150821412872) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223433) (lf 91269531746326) (lf 6510223433) (lf 6510223433)) (lf 17114783987)) (node (node (lf 99516339658901) (lf 7084369465202851627036) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642742935) (lf 1071941933398343700) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510272585) (lf 140753058660456) (lf 6510272585) (lf 6510272585)) (lf 3383707)) (node (node (lf 1253526) (lf 112161729380396) (lf 1253526) (lf 1253526)) (node (lf 17114341567) (lf 1130512369261789222) (lf 17114341567) (lf 17114341567)) (lf 141302345490641) (lf 3506491))) (node (node (node (lf 9740205143287027277828) (lf 7379382255796850196496) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15771984011) (lf 1638472) (lf 15771984011) (lf 15771984011)) (node (lf 127557309112516) (lf 891803990382395400) (lf 127557309112516) (lf 127557309112516)) (lf 1941613)) (node (node (lf 26939175854093) (lf 7822131139562495524888) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879702673) (lf 882790748511567884) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 108862657576996) (lf 1728595) (lf 1728595)) (lf 16577896681)) (node (node (lf 17044108140563) (lf 139648446742556) (lf 17044108140563) (lf 17044108140563)) (node (lf 516147) (lf 1130531059885998102) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 9445831958406169002064) (lf 1810635) (lf 1810635)) (lf 3408145)) (node (node (lf 85837127663780156267462668) (lf 9371765740242601426990) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 141300197728433) (lf 1044931880975925296) (lf 141300197728433) (lf 141300197728433)) (lf 1990891) (lf 3260743)))) (node (node (node (node (lf 872488965) (lf 3539291) (lf 872488965) (lf 872488965)) (node (lf 1315079681447600132) (lf 9371810779537410097204) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 954875284611965060) (lf 1071964473856475204) (lf 954875284611965060) (lf 954875284611965060)) (lf 16443547813)) (node (node (lf 86321394720907) (lf 86871082516496) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739076749) (lf 96767426125872) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 107761535320076) (lf 130305886871693) (lf 130305886871693)) (lf 131407344877742)) (node (node (lf 114361021636750) (lf 7822320290746845429784) (lf 114361021636750) (lf 114361021636750)) (node (lf 64325255864357) (lf 1130494775464869902) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 134152230699056) (lf 134704470204565) (lf 134704470204565)) (lf 115457101795695841518534718)) (node (node (lf 118208171532435) (lf 112160789856286) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 15570526312) (lf 1548349) (lf 1548349)) (lf 15101305045) (lf 3178789))) (node (node (node (lf 882795696851353733) (lf 3195245) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1324114369164197927) (lf 112162400469046) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 4899528773) (lf 1071984265065775208) (lf 4899528773) (lf 4899528773)) (lf 15638257863)) (node (node (lf 6346382602072256233604) (lf 7084369458605781860368) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91277957880799342247591950) (lf 16844783624) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7449747471) (lf 129751902421006) (lf 7449747471) (lf 7449747471)) (lf 16443662517)) (node (node (lf 29139004497941) (lf 7822194192156302082076) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796967) (lf 747682760227078164) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038389123694614) (lf 127556637229126) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162371)) (node (node (lf 31337759301641) (lf 100067101294636) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592303) (lf 891802896575283236) (lf 4362592303) (lf 4362592303)) (lf 778271) (lf 3244337))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 11812520100) (lf 116561118134336) (lf 11812520100) (lf 11812520100)) (node (lf 5436416009) (lf 747680004065902600) (lf 5436416009) (lf 5436416009)) (lf 1908967)) (node (node (lf 96216999387271) (lf 116557896908816) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 698136016963354636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750363153) (lf 114359276273686) (lf 53331750363153) (lf 53331750363153)) (lf 17114783959)) (node (node (lf 117110136316053) (lf 105563585773596) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220161174) (lf 738675561106538518) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510256153) (lf 140753461313646) (lf 6510256153) (lf 6510256153)) (lf 3260681)) (node (node (lf 253979) (lf 9371900847131911159852) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 1130531060959739942) (lf 12819226783) (lf 12819226783)) (lf 140752589668572) (lf 3408193))) (node (node (node (lf 9597722763) (lf 83572547584016) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131661) (lf 116561923440716) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772262603) (lf 1044931877552914440) (lf 15772262603) (lf 15772262603)) (lf 130307900154029)) (node (node (lf 44533509398543) (lf 94568200896536) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751766673) (lf 1044920335097200652) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151123) (lf 96768163708966) (lf 5839151123) (lf 5839151123)) (lf 140753999134952)) (node (node (lf 47832447000599) (lf 95668115193886) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 1107970730551590934) (lf 1564861) (lf 1564861)) (lf 1827019) (lf 3522835)) (node (node (lf 990895282651873420) (lf 109962840309806) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151792) (lf 107762541953080) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7852597349) (lf 3457357))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 90119) (lf 90119)) (node (lf 10551960982613777399830) (lf 9371900848231422787630) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 55531042086981) (lf 138004279394360) (lf 55531042086981) (lf 55531042086981)) (lf 7852564549)) (node (node (lf 7453250302387237781643) (lf 6715317483540607893520) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723173) (lf 139651667968076) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162629) (lf 1044942872669356040) (lf 59928820162629) (lf 59928820162629)) (lf 130307833036972)) (node (node (lf 10035244958226898321416) (lf 95667712540696) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12148170899) (lf 1130537656284774412) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 129753513033766) (lf 14430134419) (lf 14430134419)) (lf 2056315)) (node (node (lf 84023517546408279848181766) (lf 7084369466302363254814) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564851) (lf 11811553307) (lf 1564851) (lf 1564851)) (lf 1728667) (lf 3375389))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 112162266251316) (lf 11611185285) (lf 11611185285)) (node (lf 5839069255) (lf 936857584546742342) (lf 5839069255) (lf 5839069255)) (lf 7986815079)) (node (node (lf 112711552835723) (lf 9371720687753653223440) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 85221680726024) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 140746884644876) (lf 130306960629957) (lf 130306960629957)) (lf 111830139851395719213236274)) (node (node (lf 10134659219) (lf 116558433779736) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 1130512367651176462) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 13959299128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445881521099734106302)) (node (node (lf 118209782145159) (lf 139648580960286) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074909) (lf 16846323828) (lf 4094074909) (lf 4094074909)) (lf 14832738461) (lf 3227943))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 15503581351) (lf 117659958689846) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453641) (lf 1130537662727225452) (lf 44535120453641) (lf 44535120453641)) (lf 16577781959)) (node (node (lf 7527046286980976582788) (lf 7527136352371890192400) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131404458762415) (lf 114359611817992) (lf 131404458762415) (lf 131404458762415)) (node (lf 12322848423588385046542) (lf 8560172033800502018062) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1103514964915290292)) (node (node (lf 86321931657363) (lf 7895990175650529263644) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508503) (lf 882790749048438804) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951430) (lf 127557308317776) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3285391)) (node (node (lf 3825410069) (lf 9371810775139363586092) (lf 3825410069) (lf 3825410069)) (node (lf 8523341879) (lf 1107975678689460260) (lf 8523341879) (lf 8523341879)) (lf 17114587351) (lf 3424567))) (node (node (node (lf 13745036271621) (lf 3473791) (lf 13745036271621) (lf 13745036271621)) (node (lf 15570698404) (lf 1572928) (lf 15570698404) (lf 15570698404)) (node (lf 128107132035271) (lf 13153894408) (lf 128107132035271) (lf 128107132035271)) (lf 7449976939)) (node (node (lf 711647915559436422) (lf 1179664) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416605713) (lf 10403020812) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085524113) (lf 140747555733526) (lf 123709085524113) (lf 123709085524113)) (lf 140204310421719)) (node (node (lf 6641530511650192507012) (lf 112160655638556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 882790749182656534) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549291054011318296) (lf 8560181059691454447664) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3522827)) (node (node (lf 1269907) (lf 139649520484396) (lf 1269907) (lf 1269907)) (node (lf 70922862534705) (lf 1130537658029604902) (lf 70922862534705) (lf 70922862534705)) (lf 942183) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3293529) (lf 1138821) (lf 1138821)) (node (lf 122606218043535) (lf 1425454) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111747322053) (lf 138005219033144) (lf 117111747322053) (lf 117111747322053)) (lf 16443580645)) (node (node (lf 24740957921293) (lf 6420178585559972954128) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125925) (lf 139652204838996) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 1153049056546455560) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7449960495)) (node (node (lf 97316511015053) (lf 7379517368183718068248) (lf 97316511015053) (lf 97316511015053)) (node (lf 16308920467) (lf 698139315632504846) (lf 16308920467) (lf 16308920467)) (node (lf 7852433477) (lf 11811618864) (lf 7852433477) (lf 7852433477)) (lf 2089211)) (node (node (lf 87421443301511) (lf 9371765731446508404766) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466539) (lf 2056248) (lf 1466539) (lf 1466539)) (lf 1810525) (lf 3490077))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 15369281669) (lf 139650057355316) (lf 15369281669) (lf 15369281669)) (node (lf 126458200129735) (lf 1071965573368102982) (lf 126458200129735) (lf 126458200129735)) (lf 7449927751)) (node (node (lf 95118293082253) (lf 7822203192758487072784) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189316623) (lf 137998775795720) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 90169483231246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577880275)) (node (node (lf 14161207443) (lf 1245208) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 1071941932995690510) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376054855) (lf 108864805060676) (lf 6376054855) (lf 6376054855)) (lf 2105473)) (node (node (lf 7896026202252887867526) (lf 7527082324569524437036) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559197) (lf 16846340214) (lf 12953559197) (lf 12953559197)) (lf 794719) (lf 3375405))) (node (node (node (lf 2617434119) (lf 3162487) (lf 2617434119) (lf 2617434119)) (node (lf 100617059360903) (lf 7822320312737077985344) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436416069) (lf 9395339272) (lf 5436416069) (lf 5436416069)) (lf 1908841)) (node (node (lf 3154255887) (lf 7822320286348798918672) (lf 3154255887) (lf 3154255887)) (node (lf 131404458746023) (lf 138004547862536) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448841) (lf 114359142055956) (lf 5436448841) (lf 5436448841)) (lf 13798732086116386258998)) (node (node (lf 117108525670547) (lf 7896017197248293535772) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730988573316399126) (lf 1130517865612050452) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553853078) (lf 140751448047696) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3482023)) (node (node (lf 10268885140) (lf 9371846803936382615596) (lf 10268885140) (lf 10268885140)) (node (lf 12953575607) (lf 882796796832153638) (lf 12953575607) (lf 12953575607)) (lf 1843297) (lf 3359035))) (node (node (node (lf 9740205138888510980100) (lf 5829855753602429288464) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772000427) (lf 7896161336625625464904) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747652) (lf 15972810760) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16040943819)) (node (node (lf 783713206178758790) (lf 85772107743256) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783085) (lf 1130494775330652172) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159329734800) (lf 936831191234314262) (lf 123159329734800) (lf 123159329734800)) (lf 135805189939383)) (node (node (lf 7822230220957683957892) (lf 117658213859356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405158271937314840) (lf 936833944711200790) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 104576584825608356753915930) (lf 1153035862406725688) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293453)) (node (node (lf 10478164980977407000588) (lf 7084369475098456277038) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11806492703664705601584) (lf 882802294390292528) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 1990885) (lf 3342661)))) (node (node (node (node (lf 1204363) (lf 3440987) (lf 1204363) (lf 1204363)) (node (lf 999903581552459918) (lf 100067638165556) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125908377247941) (lf 1044942876092203076) (lf 125908377247941) (lf 125908377247941)) (lf 15906676933)) (node (node (lf 80999653353768227677749252) (lf 7526983229984559317008) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 2080894) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 90169349013516) (lf 114912724082829) (lf 114912724082829)) (lf 140203773452463)) (node (node (lf 96766755192972) (lf 7527136356769936703512) (lf 96766755192972) (lf 96766755192972)) (node (lf 31339638579221) (lf 10403037198) (lf 31339638579221) (lf 31339638579221)) (node (lf 117112149942421) (lf 127555160834096) (lf 117112149942421) (lf 117112149942421)) (lf 70927023792239)) (node (node (lf 118207768879239) (lf 7527172388865490616350) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056363) (lf 16845946950) (lf 2056363) (lf 2056363)) (lf 6241820749) (lf 3473695))) (node (node (node (lf 11074183301) (lf 3260777) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682631049348) (lf 105565330604086) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 126458200121478) (lf 1153030366660919366) (lf 126458200121478) (lf 126458200121478)) (lf 6912794663)) (node (node (lf 112710479093893) (lf 7822230214356251344912) (lf 112710479093893) (lf 112710479093893)) (node (lf 34637770711055) (lf 91269867290632) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436432455) (lf 108861181181966) (lf 5436432455) (lf 5436432455)) (lf 2007157)) (node (node (lf 29139004465171) (lf 86871887822876) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098977826827436180) (lf 1130538755930636302) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 47834326425623) (lf 135253084520516) (lf 47834326425623) (lf 47834326425623)) (lf 141304358772929)) (node (node (lf 13745439023113) (lf 9371756731943835041836) (lf 13745439023113) (lf 13745439023113)) (node (lf 864795044384964764) (lf 792723704772952100) (lf 864795044384964764) (lf 864795044384964764)) (lf 8523604055) (lf 3522863))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 15637733541) (lf 112163071557696) (lf 15637733541) (lf 15637733541)) (node (lf 4899512329) (lf 891790796242665480) (lf 4899512329) (lf 4899512329)) (lf 197919140266056)) (node (node (lf 87420906365067) (lf 112159850332176) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781442908838841073806) (lf 138005084798984) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436416017) (lf 96767089967126) (lf 5436416017) (lf 5436416017)) (lf 16577880279)) (node (node (lf 117108525703317) (lf 7379562406379015110684) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968320663) (lf 1130534358286712852) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272537) (lf 135255768875116) (lf 6510272537) (lf 6510272537)) (lf 3178761)) (node (node (lf 1253524) (lf 9371864818334892130348) (lf 1253524) (lf 1253524)) (node (lf 12819292335) (lf 936839992360697894) (lf 12819292335) (lf 12819292335)) (lf 141302345474257) (lf 3522875))) (node (node (node (lf 1138699) (lf 7526956208386795044880) (lf 1138699) (lf 1138699)) (node (lf 1053937981860438154) (lf 139651399532616) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1663051) (lf 882802288551657480) (lf 1663051) (lf 1663051)) (lf 59930564993069)) (node (node (lf 44531361898509) (lf 86871619387416) (lf 44531361898509) (lf 44531361898509)) (node (lf 106114751783057) (lf 891797947766325260) (lf 106114751783057) (lf 106114751783057)) (node (lf 5839167571) (lf 114360215797796) (lf 5839167571) (lf 5839167571)) (lf 17249001705)) (node (node (lf 17044108140551) (lf 139648446742556) (lf 17044108140551) (lf 17044108140551)) (node (lf 516139) (lf 1071941933532561430) (lf 516139) (lf 516139)) (lf 2056413) (lf 3457297)) (node (node (lf 846763051944411276) (lf 105564793733166) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115624304816) (lf 1071953478740197424) (lf 106115624304816) (lf 106115624304816)) (lf 133056612319460) (lf 3293511)))) (node (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 1315106069726666756) (lf 7527172400960118521908) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1026932878649892996) (lf 1098986071620747332) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15369543845)) (node (node (lf 95117487743115) (lf 7379472327789397770256) (lf 95117487743115) (lf 95117487743115)) (node (lf 6936768500368374268044) (lf 107762542403652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301381) (lf 114358605185036) (lf 121510062301381) (lf 121510062301381)) (lf 139654017663150)) (node (node (lf 114361021636748) (lf 109961363914776) (lf 114361021636748) (lf 114361021636748)) (node (lf 64325255864341) (lf 792718756098211854) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364932) (lf 135251742343216) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141304358953199)) (node (node (lf 118209782145171) (lf 112160789856286) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 16846225512) (lf 4362575925) (lf 4362575925)) (lf 15101305037) (lf 3195173))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 1324114368627269638) (lf 9371864823832450269238) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57729259987013) (lf 1099005862830047336) (lf 57729259987013) (lf 57729259987013)) (lf 15638257831)) (node (node (lf 7526974222789667537028) (lf 7527091316375616405520) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91277957943850287122169870) (lf 107762541953032) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449698375) (lf 130851414065166) (lf 7449698375) (lf 7449698375)) (lf 16443547861)) (node (node (lf 46731190542357) (lf 7895981168451274506268) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508531) (lf 1130494775867523092) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804116164807) (lf 129755660517446) (lf 135804116164807) (lf 135804116164807)) (lf 3187075)) (node (node (lf 1677910025) (lf 9371765739143089799212) (lf 1677910025) (lf 1677910025)) (node (lf 4362592287) (lf 1130512369127571492) (lf 4362592287) (lf 4362592287)) (lf 8523603999) (lf 3309873))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 127555161342116) (lf 116561118134336) (lf 127555161342116) (lf 127555161342116)) (node (lf 57729796874249) (lf 891795194289242120) (lf 57729796874249) (lf 57729796874249)) (lf 15638241481)) (node (node (lf 96217938927759) (lf 116557896908816) (lf 96217938927759) (lf 96217938927759)) (node (lf 1450033) (lf 698139315498287116) (lf 1450033) (lf 1450033)) (node (lf 12396644407632368042000) (lf 127553416003606) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 17114783927)) (node (node (lf 99516339626117) (lf 9371810766343270563868) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107986125593821334) (lf 747682760361295894) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5704851481) (lf 135256305746036) (lf 5704851481) (lf 5704851481)) (lf 3293449)) (node (node (lf 221203) (lf 117659287601196) (lf 221203) (lf 221203)) (node (lf 17114325167) (lf 1130533259983028262) (lf 17114325167) (lf 17114325167)) (lf 140752589668560) (lf 3440961))) (node (node (node (lf 11476770955) (lf 9371630615761105649680) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964965) (lf 9371900864724097204300) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980235) (lf 108856349229064) (lf 13758980235) (lf 13758980235)) (lf 130307497500845)) (node (node (lf 26939175837705) (lf 94568200896536) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953460881) (lf 1130531059214909452) (lf 12953460881) (lf 12953460881)) (node (lf 14430150867) (lf 107763280150566) (lf 14430150867) (lf 14430150867)) (lf 17181884660)) (node (node (lf 30238650327059) (lf 95668115193886) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548467) (lf 1130538756467507222) (lf 1548467) (lf 1548467)) (lf 2056415) (lf 3195157)) (node (node (lf 8117414155484147122316) (lf 7896125293534955274286) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441922736) (lf 138001863180344) (lf 140750441922736) (lf 140750441922736)) (lf 7047258181) (lf 3359055))))) (node (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (node (lf 10551960982613777399822) (lf 117659421818926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953868503918762827780) (lf 138004547862584) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 7852564517)) (node (node (lf 1155085) (lf 7822122127965194256400) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 117661971955796) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 1153030364848504840) (lf 44535388872717) (lf 44535388872717)) (lf 1067481769849749676)) (node (node (lf 10035389073414974177288) (lf 7084360455804573614104) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16308936883) (lf 1107970729880502284) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771796639890) (lf 130853024677926) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1040507)) (node (node (lf 87421443301523) (lf 7527091324072197799966) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564843) (lf 11812429872) (lf 1564843) (lf 1564843)) (lf 2056395) (lf 3391773))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 15369347237) (lf 112162266251316) (lf 15369347237) (lf 15369347237)) (node (lf 12027736550504451858438) (lf 1044943975603830854) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7047274567)) (node (node (lf 86321394720901) (lf 7084333429808762830864) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488437388) (lf 137998238859272) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 7674638245168773726220) (lf 130305886822541) (lf 130305886822541)) (lf 16577896691)) (node (node (lf 12013707411) (lf 116558433779736) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 936833944174329870) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653250196) (lf 15972810808) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9445881521099733975230)) (node (node (lf 6715326495144419672198) (lf 139648580960286) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094009373) (lf 16509747227) (lf 4094009373) (lf 4094009373)) (lf 1008927826794610844) (lf 3260711))) (node (node (node (lf 1543626759) (lf 3424627) (lf 1543626759) (lf 1543626759)) (node (lf 12282290311) (lf 1490998) (lf 12282290311) (lf 12282290311)) (node (lf 7047028807) (lf 1108016360619688046) (lf 7047028807) (lf 7047028807)) (lf 16577781927)) (node (node (lf 1171471) (lf 105562780467216) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 138002668584968) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920488879407054862) (lf 82473304375316) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 2023543)) (node (node (lf 99516071190675) (lf 95667980976156) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 891797948303196180) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 129756331606096) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293443)) (node (node (lf 3825410057) (lf 7527172396562072010796) (lf 3825410057) (lf 3825410057)) (node (lf 4228243487) (lf 1153011674963247140) (lf 4228243487) (lf 4228243487)) (lf 14967038111) (lf 3178809))) (node (node (node (lf 40133852274697) (lf 3506559) (lf 40133852274697) (lf 40133852274697)) (node (lf 3154485291) (lf 139650862661696) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 13288128520) (lf 128107132035269) (lf 128107132035269)) (lf 16040960235)) (node (node (lf 783705509597364358) (lf 139647641436176) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1369121227842879504) (lf 16845471756) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123159329734856) (lf 7305658333195195957270) (lf 123159329734856) (lf 123159329734856)) (lf 140204310421687)) (node (node (lf 7822122132367603810436) (lf 112160655638556) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953542169) (lf 1130511268676403222) (lf 35737953542169) (lf 35737953542169)) (node (lf 778333) (lf 9076734929752535203888) (lf 778333) (lf 778333)) (lf 3178765)) (node (node (lf 1269899) (lf 7822230230848925761582) (lf 1269899) (lf 1269899)) (node (lf 11806208975238779568176) (lf 1107976778201088038) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1594336947366314084) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 1204357) (lf 1204357)) (node (lf 855771350710796430) (lf 139649654702126) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 112713432342661) (lf 891820488761327684) (lf 112713432342661) (lf 112713432342661)) (lf 15638241477)) (node (node (lf 42333143965709) (lf 6715326490739862650896) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390243469) (lf 1753174) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 78074720927756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8523735087)) (node (node (lf 114908697059469) (lf 100065759117336) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089971177462849682) (lf 1130484879860072462) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5704818709) (lf 107763951239216) (lf 5704818709) (lf 5704818709)) (lf 2056435)) (node (node (lf 100615985504407) (lf 7527136360068471586846) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466523) (lf 13154607172) (lf 1466523) (lf 1466523)) (lf 6510321749) (lf 3359007))) (node (node (node (lf 10000375941) (lf 3178857) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 139650057355316) (lf 99517413499013) (lf 99517413499013)) (node (lf 117661167575174) (lf 1130534361642156102) (lf 117661167575174) (lf 117661167575174)) (lf 7449927719)) (node (node (lf 112710479126669) (lf 7895990169053459496976) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026184060967) (lf 1269768) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132620) (lf 91268994875406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577880243)) (node (node (lf 7748434236364146507923) (lf 139648178307096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846776247694688404) (lf 1130534357884059662) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7986667591) (lf 114362363281476) (lf 7986667591) (lf 7986667591)) (lf 70927023611969)) (node (node (lf 7896026205551489900678) (lf 7896017206044386557996) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058221) (lf 17181139072) (lf 12685058221) (lf 12685058221)) (lf 8523620447) (lf 3359023))) (node (node (node (lf 4764917767) (lf 3252619) (lf 4764917767) (lf 4764917767)) (node (lf 127005875364007) (lf 109964048269376) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 1107962482066030600) (lf 57729796874309) (lf 57729796874309)) (lf 197919140266084)) (node (node (lf 3154239499) (lf 109960827043856) (lf 3154239499) (lf 3154239499)) (node (lf 131403384938639) (lf 130852286480392) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223437) (lf 135249863294996) (lf 6510223437) (lf 6510223437)) (lf 13798700558169410289718)) (node (node (lf 117110136283283) (lf 98966515908636) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 1044920335634071572) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510272597) (lf 130857453863016) (lf 6510272597) (lf 6510272597)) (lf 3514795)) (node (node (lf 10268885140) (lf 7822338316140471222316) (lf 10268885140) (lf 10268885140)) (node (lf 12953575599) (lf 1130511269750145062) (lf 12953575599) (lf 12953575599)) (lf 8657838161) (lf 3391803))) (node (node (node (lf 9740205143286557491204) (lf 6420151563962208682000) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452171) (lf 117661166649416) (lf 11745452171) (lf 11745452171)) (node (lf 127556839325892) (lf 16509747208) (lf 127556839325892) (lf 127556839325892)) (lf 16040943787)) (node (node (lf 1187857) (lf 85772107743256) (lf 1187857) (lf 1187857)) (node (lf 97318524526737) (lf 792718755963994124) (lf 97318524526737) (lf 97318524526737)) (node (lf 123159329702032) (lf 91270471270436) (lf 123159329702032) (lf 123159329702032)) (lf 9372058511608756486326)) (node (node (lf 7822230220957885309060) (lf 117658213859356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516157) (lf 1130517865746268182) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 8560226106682844512324) (lf 1827037) (lf 1827037)) (lf 3162383)) (node (node (lf 10478164998020038606868) (lf 7822239238048180518958) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11806492703664705568816) (lf 891809493645049904) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1925351) (lf 3162439)))) (node (node (node (node (lf 80273610948740) (lf 3473755) (lf 80273610948740) (lf 80273610948740)) (node (lf 8191210140077751713934) (lf 105565196386356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747289221) (lf 1130531062973005892) (lf 117111747289221) (lf 117111747289221)) (lf 15906676901)) (node (node (lf 81000833945388945089052676) (lf 7822131135164449013776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 16844546056) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 96766418878476) (lf 130305886871749) (lf 130305886871749)) (lf 139654017663206)) (node (node (lf 114358941237388) (lf 7822284261949826400280) (lf 114358941237388) (lf 114358941237388)) (node (lf 33538930286629) (lf 738675560569667598) (lf 33538930286629) (lf 33538930286629)) (node (lf 134705007206597) (lf 129754184122416) (lf 134705007206597) (lf 134705007206597)) (lf 115457138711704186634616894)) (node (node (lf 118209782161559) (lf 109961766567966) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056347) (lf 13959913552) (lf 2056347) (lf 2056347)) (lf 6241820701) (lf 3490079))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 9371810780636921724982) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1044949473161969744) (lf 1646665) (lf 1646665)) (lf 16040927463)) (node (node (lf 112711552835717) (lf 98965710602256) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049777679) (lf 137999849668616) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449747527) (lf 114358739402766) (lf 7449747527) (lf 7449747527)) (lf 13724904574675183108148)) (node (node (lf 46731190509587) (lf 7379472334386467536924) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098981675319459988) (lf 10403086356) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 65426781003799) (lf 140750642741316) (lf 65426781003799) (lf 65426781003799)) (lf 17248821441)) (node (node (lf 31337759301653) (lf 7084369473998944649260) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564735) (lf 90170355810340) (lf 1564735) (lf 1564735)) (lf 6376054815) (lf 3178801))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 15637815463) (lf 9371864829330008408128) (lf 15637815463) (lf 15637815463)) (node (lf 57729259970569) (lf 9932275720) (lf 57729259970569) (lf 57729259970569)) (lf 197919140249672)) (node (node (lf 96216999387275) (lf 112159850332176) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 138005219033096) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510223377) (lf 10066788374) (lf 6510223377) (lf 6510223377)) (lf 16577880247)) (node (node (lf 99516071190661) (lf 7822284264148849655836) (lf 99516071190661) (lf 99516071190661)) (node (lf 855784546461073558) (lf 1130538756333289492) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5839069209) (lf 140753327095916) (lf 5839069209) (lf 5839069209)) (lf 3211529)) (node (node (lf 1269787) (lf 116559775957036) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 1130517866820010022) (lf 12819292319) (lf 12819292319)) (lf 1153045214564942032) (lf 3350935))) (node (node (node (lf 1006739467) (lf 7822104113566684741648) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 139651399532616) (lf 1417261) (lf 1417261)) (node (lf 630859) (lf 891809487940616200) (lf 630859) (lf 630859)) (lf 1639370194860933164)) (node (node (lf 26939175854089) (lf 6641602569237720039448) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460909) (lf 1130512367516958732) (lf 12953460909) (lf 12953460909)) (node (lf 5704933395) (lf 129753378816036) (lf 5704933395) (lf 5704933395)) (lf 17248985321)) (node (node (lf 30238650343447) (lf 94568603549726) (lf 30238650343447) (lf 30238650343447)) (node (lf 1007679) (lf 1130534358420930582) (lf 1007679) (lf 1007679)) (lf 1810587) (lf 3490065)) (node (node (lf 990878240020267148) (lf 105564793733166) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151792) (lf 1098975076504469552) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1876069) (lf 3342663)))) (node (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 1315106070263537668) (lf 7822320306140008218676) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1026937276696404100) (lf 1107993270875504708) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 9003074085041038983332)) (node (node (lf 112709673787531) (lf 7527046280379342618640) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709976289488486564) (lf 130852286586990) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323589) (lf 129751768203276) (lf 130306155323589) (lf 130306155323589)) (lf 139654017630382)) (node (node (lf 1204243) (lf 7822338305145354944536) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 85221681070094) (lf 64324987297813) (lf 64324987297813)) (node (lf 990909030104334484) (lf 140749300564016) (lf 990909030104334484) (lf 990909030104334484)) (lf 141304358887647)) (node (node (lf 100615985488007) (lf 116558836432926) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575917) (lf 15838961772) (lf 4362575917) (lf 4362575917)) (lf 15101304989) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3162479) (lf 1006706695) (lf 1006706695)) (node (lf 1324114369164140550) (lf 116560447045686) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 40136939708425) (lf 1130537662458789992) (lf 40136939708425) (lf 40136939708425)) (lf 16577847527)) (node (node (lf 7527046280383705464964) (lf 7822239221555506102288) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122137102) (lf 138001863180296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449862215) (lf 135249460641806) (lf 7449862215) (lf 7449862215)) (lf 16443547829)) (node (node (lf 46732801155093) (lf 94568469331996) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930791) (lf 792718756500865044) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 130855172161606) (lf 118211661586583) (lf 118211661586583)) (lf 3195139)) (node (node (lf 3825410071) (lf 7379562415175108132908) (lf 3825410071) (lf 3825410071)) (node (lf 8523358271) (lf 1044925283906158628) (lf 8523358271) (lf 8523358271)) (lf 15101321431) (lf 3391797))) (node (node (node (lf 891803995751956615) (lf 3383707) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 127555161342116) (lf 117660629778496) (lf 127555161342116) (lf 127555161342116)) (node (lf 7047028745) (lf 936831191234035720) (lf 7047028745) (lf 7047028745)) (lf 1908965)) (node (node (lf 96217938911371) (lf 9371900831738748370960) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416622125) (lf 1130484879725854732) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556937) (lf 130851950936086) (lf 123709085556937) (lf 123709085556937)) (lf 16577781975)) (node (node (lf 117108525670533) (lf 7527172387765978988572) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220062870) (lf 1130494776001740822) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510157849) (lf 140753998184566) (lf 6510157849) (lf 6510157849)) (lf 3326217)) (node (node (lf 221195) (lf 117659287601196) (lf 221195) (lf 221195)) (node (lf 17114325151) (lf 1071947981182058534) (lf 17114325151) (lf 17114325151)) (lf 140752589652176) (lf 3473729))) (node (node (node (lf 13624254603) (lf 5829873768000938803216) (lf 13624254603) (lf 13624254603)) (node (lf 26941055082509) (lf 117661435084876) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246155) (lf 114354578456584) (lf 15772246155) (lf 15772246155)) (lf 130307833233612)) (node (node (lf 44531361882121) (lf 9371720692151699734552) (lf 44531361882121) (lf 44531361882121)) (node (lf 864788446912544912) (lf 1130533258238197772) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16309199059) (lf 108862791794726) (lf 16309199059) (lf 16309199059)) (lf 16510779624)) (node (node (lf 47832447049751) (lf 9371729702649489375262) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 11007123492) (lf 1548459) (lf 1548459)) (lf 1826971) (lf 3162391)) (node (node (lf 1302559) (lf 112161863598126) (lf 1302559) (lf 1302559)) (node (lf 140750441906352) (lf 108862053597240) (lf 140750441906352) (lf 140750441906352)) (lf 7047258149) (lf 3408207))))))
set_option maxRecDepth 524288 in
private def p29079 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf5c109414381fa03fc0778043007e00f40a187451a2632dc680877d0f411d160a180fd00c2018c0778043007e00f43a2877d0f96341c3208cef0862118467e47cb807a192412b8df70f420d5465c8cbd197e1894218869b08c2199c6598ddb19751df63be8caf058e341a3bec2c3058232f23a2ccb119f6346416787a0828718ac07e80ff00c2018c0778043007e00040a18d13196e340416082571a8a094c3118d2519ea158e2ff836b8ca620c441a87410e8a1e743e5821d06d609dc1f182fe828703bc021803f007a050c2b1880b0efa095c3d08cb8901737bc681477d8582095c65c4563828618ac030806301de010c01f803d0ac61df46578cef01d633f4230842f03460644486477d81de00f4324877d0f4337dc32480eb034610d22b1c14301fa018403180ef008600fc01e87a119de38442308b2f085e341429485f90cae20d43a2880b0ac6173427747a18582192401e877d8862118465987a104a632b20a1c0fd00c2018c0218045007a33ec3248def086a10c468a852908c2188c68787a10efa050c67885090a1a332468d8125006a0cb40b58e37032e37fa28bc3d90e49144e28985170b1538fe31186548efb00043be4e3d86160e6271dc6c10dfd38e631d84329c5f0c0c1ac4e27806e05aa709ce290f91382e3a2880b0ac11cae386872a9a7b210c3e5462b81fa0104021803f007a0ce469e862b1956334c66a82c11bed34f619c80fd01fe018c0218045007e00f40008d39196a344467f82c104a217a42f786210c8618f41298d3f1a7633cc2ff87a10ca6382c41887410f3a087413b82871c5e34f2315c0fd01fe018403180ef008600fc01e8e391a022e046578cfb170618ac07580e7041a00340418cef19fa1184218842f0bd214fc20e849d0b1533be01e8def1a0603bc6778d070c8210d42a18e270c4a3422315ce39008600f407f8d01007e32bc6f78d0301fa33ec030806301de0aa41638d0719de38442308431165e1914682862b1a1133be01e8def1a06188c0778e27086a17a42f786451a12384c241848b0f42341467782910d05389e01e8def1a0617f429485431c4e342271cc33901fa03fc01f803d1bee38e468982c1196d38e601e83391bee192407e8043007e38e47088461086138e619c803d1bee018c01f8e3705860b0412b8253197a32e43d08cac9c6f192407e806100c603bc01f803d19620b3c6f784351a32345429485430bfa188c68e8e279c26120c71386529c6b17342764e338072005a718c4fd0b1538be24f86829c5b14242b04e2b88c6378a597c49f09d520fe39e865290572cbc596858a8e7b38a441846c98c3a00e420e462b8c5617e43328653105e1cf4415883f0bce1b2434847eb903a1faa0a1c50f000e00040a14e2990b21e72713c8350e8a13b440585cd0ac537be2328de38c7610c2404c50f12351e8631185fd000237bc3298091107208743a4c7490f4102160f380848efb17f43298dd70815050e2b08de310122164047877d028538960478091127d376e2458dda9c47210c4054e218106039270fc6411c3b19241694e1b9baa2c72702c225002d1d463cc85d10ea220a23c7ce050f1d386634582d69c2f13146cdc74d0f2920066cd88009c2b199c34b4e138c4a376a708ccb31a1e0b0467e4e0f8e1a094432186470e55383632484309c1734b46fb8cfc9c1304940d34e0789be17626bfc59f1afd381642f881e9c07057c0a680169c0305240ac80169bff34446fb8cfa83f3168c0fc4dfd8b42147a6fdc645086937e632484349bd707846f54df78c9209426fac3ad07f537ce1d583f89be313f4292476b909e1daa6f7c6231bb537a60f08de88ffb217c3fe483d909e20f26f6c8590fd1201e3bb88208e9b1d3440047538ea61ff4264474b8e96201a6f5c5a51bd30eb40fd4de78fd620743cf4de58cc211ca6f1c001080e15843f48859101136062d28d809bc31f0442a87889bbf06440e94ddd8cc21c02392c70d0e49376e00085fd081237663298dd78fd221644184dd583c6079c0724dd38cce1a026e8c26905a5373e134867d044e0a7a6e6c5f10be61a5a6e5c5e90bd61a5a6e4c163082e149a6e3c3ab07e9371605a81fa9b8709a415147e78f46215c3f34dc1919e0b944e54dab877236aa6dfc74d0eea04223c3c7db0eef216c3c3474f8e9e1dda6dec3af04d20bac1118dbb09460a7a6ddc223075e0a7210ac0e1042936e609682128f7f216c3df4db7816e08bc1524db58c82016c2184db3860636c613483af073136be1d8815307dd224e06888929b5b07ec0fb83b102d536ae180834a9b53056c0ea4da783c6063c1094da58c32107a6d1c79b0d3f215c3d1469d8d3a17bc34f4da1819232c2074c0e9002203aa6cfc86907d21f8e3a887e28f6b1d443da4d9d8e7a20ac2f34d979b2e1c626cdc84510c936660c981d29b2f21943d8c8450f611ebe42f87ae9b2b049400b4d9383c608526c8c4fd0a41363e3ec8d8d90be1e3a6c5c8670f2f209c3cb485d90be21726c4c3a907e9361e1d7829e9b0b0fb46c1c85d10be1f626c0c1e1017235fe1d981fa9afb0eec1d081d905be0fb404687e103e21e363a7878c9af7076404681f10ee704243c3885b0ee50fc62d685d083f307840aa81f887df07840fc436f87e20dbc1f74d7983b2164c1d081ee9aef076c2d883bd040935d61b283b907dd) (q (ReplayFast.packedGroup 6 0x1c8e38687228e4f1c3439347298e1a1ca20fac1e103e907de0f081f683fb07840fe46718e2219c2108c1e30421085e0f18216841f078c1074f0b8c8a3c2a65cc3d91971031638680c49bef01746fb4f51894210727a7c38d070e0d627a6c187002d3d2e06a80169e93114c6eb4f478c523cb411f42a7864e0e62150c2a106fe0a9a7a2c131039d3cee2b683791e762062795c4531e553d0e294842e9e8300ac7954f3f8c8210c279ec6670cfd3ba630a8ee89b670f546d94f3b904e1f4a3d5c7d70f553ce62b885449e6f0abc71b4f358b8a050a799c3e306d93cc631f86670be9375e0158cff1bae3caa3c1c5af0f053cbe72a8f2d9c22194a344c5a50d113cae2fe81829e531e1c1f34df980ba37e228cc1290b15145628c85149e4f18a47794f2581e201b2791c05906aa39ca790c01d038601ba78fc531084d3c763148ed09e3701fc2c54f1980ae10d278bc5fd0c46194278ac0fd00d93c4e2fd8e8e9cb3199c72c4e818ebe3a043284f119d021d7a787c6d100dd150672280688a7b150429e475d8eba0b9c40e87bc9e1b18ec21b84309e17016c2a184329d4b01347524f098b421482416c0430c6620b241dc85910753c1e1a18cfd1ca91dbe42b876e9083213c42047a38f460b9a782c0ed05520b9a781c01501d91f3642f87cd06f13c0632f85f4817302e40b34ec98a623b2277fc60b00e53bf62f9869a9d9318d47648efb86823b4a416ce550d461b3c41687aa8a4f1b8c1ae45238a4615c42934ef180a23bc277cc6e30a953b2676484269def168c0fb47b78b0215ec2a247a38f6e1e8a3bfc8570efd3bd62f08ef3868208fa774c0331dd13bc63188ec91ca919e633286789ddf0aa40734eed868e3ae47698ec99d921fd2775c60b0066118c774c4a7083914f629e858a9dcf065c0e94ee58d2e3b8e36985f49dc30114318482d8fae214a2f3c859105a179a426c85710993b7e03d810d01cd3b760218e558c663952039c6670d0501c6038800100e53b6e010840a9db3199c34d4e418eee1e423f4c27107311b4672087e88d9b1b442f286cc9daf00842a64ed58c660d1c11f4ed38c6a08fa3b0c76100f1391e0dd83411c8e01c2768c2ad04793b3e15480ec9d9b00bc67946318c6214bc2134ecb87be20e62e48212852720e43d5428b85260a2c1cc4ec9903a1ea2763c57b09513b1614a84a7017d3b0e2fc86528d4318fc37785f30d413b066d3882e9d7f0abc11e454d8c0a1434205454b8a9615e42a64e0d80ba383275ec4fd0a913aee35386190be9060e287840a800701040c1800300dd3a9e1a38ea690731f5c41c864e9d7318c429c84269d6f3a3c0228eb5906e3ace037835f903a1d721aec35d070a0d7a758c343047e384432a4eaf801e002c0d34ead801606a2755c23d1d5339140374ea78c52013411f4ea5824206dc1a0823f03061e9c3c0c8430f013a8e02b8430866f08a40b18335866e0df419a4ea18b7e176274fc1910b8e152274ec1550b46148274dca191d330e741cf89b2835f071c0e18cca835706bc00981aa8a2f1b7428b4e979d2e332c0df8cc69d2f07140dc8cd69d2b04940b24e938b361762344c015014636b2342c6890bd61a12748c1f7024a36b2747c6270ca53a3613382bc9d17187411a45158a2a162a744c07b01753a1e30e82350296058400b80a308413a161ea83569d0704940d44d97857a1c1c6cb4e818fae20e273fc025050e087273ec12502d539ee03d80e69cf301ec0714e7780f602fa73ac57d073136e60f18db90b1539960a68e649ce7191c1284e718e6e1772737c0e704d601ec15245df85ee0ff22eec5df0ade1772736c8690fab0de43f287d49cd70d2c734c8630f8b21543e24e678c3210842d1851b07dd39962d183ee83f707840fd4e638b861762730c07b0179397e0f381e10179397627f86b2909721644254e5b80f6039272cc71d0d2d395e13580169cab0d0c11f4e53879e0fd2728c051084d393e18183989c9b0e041c9829c9c9700dc0b34e498c8617d2723c23f1c8b1a7c3aa4c4f8202040c6274e4380da1e763ce8e4190b21d5a3ddc84f0f7538de328823d1c231a7c41747b790ae1eda6ffc06d0fdf1fbc42b87549bf717d438786ad0b150fa61dd83e89bb70e841f54da790ae1fba68dc5770b1212aa68cc2d10d353456121869a9a0b1c3c6824d0f8bfa113c2044d078d3609a41cc4d058d52162a681c3190bfe00a410f4cff8bfa114c3294cfd86d21e8c42b87c699e704940b34cef8322171c10b40c58b920f7c39440c1818200340624cd589b20422664c3d71b4d32ee2d0840d095532e638685c50dd61c9a657c1db078605dc1024cad83b60f1c0688206995717441f683ff904a209c3f0421383c6084a0b7c3d30e5105a60b4800f02dd0ff61ff837b07f92cbe01b841a8e831d5c39fc0090e821cfa405c66d09011f2e03f8495017d0dae02d836a8f431c3436987270af21aca3c1c5d10e321df642e881e8e8b0bb46e3462b90aa1e0a1b5c5431bf5050e1ee872a81d7183c20c40618082010c022803f01de018c03080fd0c5603ac65a8cd91a2233fc16081430c420daa2b1c5ff04390dae12b8d3b0002094c67985631a45050e01e82571a7600041288d2304a60d546798d410bfe18941b540eb81fa03bc0208043007e00f40a18b591956334c66a82c10c9203ac21a8df70b8e) (ReplayFast.packedGroup 6 0x418e2bc851ca0c316fc2ed505f81ba3b2282ec59b0bb5416e17e83fca0b3037416b47b58f6a200a82bc0ad03f5415614e826d0cfd414e17e8eb6a0a305c4363835aa09f0904168504d8b3e37a2825c59f03f5339e02d842e99ab0f341fc4c7381220324170820719aa316e3ba8794809f339c6398051009e316a639cce718e6013462e4ce78082010c0228ce6a093010c224863500de1fbc21350478c123efa437c86f01a221b2822cfd50636384a821c03f01ee01a2820c1c11f7a1e740384d9580a6365281fc635047940f67df80fd1c8540ee1af8070824f049c187503980aa3e6a781c0531e0606c281bc5ff003e1d5c3aa8e290d3e158c10f8f130746099c8185035803e03f4721900aa06701bc0308070a06318a40218f13047e0c041e08779857a1ec43bc502f8c523e7a816c06d06be20dc747502b80ae3cfa787c021038e1536787854c9e57007479086d11e553d962888f64a05300846d550278c52194a3d6c52908590ace0be873e851317fc00f8629007e1d5c3aa8e290d3e158c10f88471e2608fc18083a305660ad43e687ad05113bf62f88efca04b007422a8182a047117432a50218632086a7fec61d1ff913762e784dca03f181c18f8069203b1e7410f501b8b8e364a80cc6ab061d405e017851b002e1084051816ca02b0f941b65013899e24aa808c0330835403e036900d86be20dc783500b8bfe3efa804c61d00721082803cf6f00e140160368f6f86be3dba801c6270896007c7fcc5ff1ff1400633782749fff00840374f25803600fc7924ffd8072107a7fdc01b0c4603fc7fcce8100d93fde248858a85830b0476f4ff5856e3c4a7f9c1c700e13a1e74380ba9fe311847a84fef836a01ba7f6c5fd1fc93fae30481829fd31824204821d090609dc73b4fe78c1e119c7a84da5806e36927a8c0331ea13f9620584090b2a13d424787fb0fa53f8e3078fc49d7f18bc75f4fe184fe02627efc05d1c553f7631788449fab0c6c7ea4fdb80b6378a7ecc4831faf18242044fc78c763f1a7e5c62f003603c47e54fd58c0e087a405c60910153f4e23d86709fa30c0c1ad4e139c260da27d5c50f1f553f3e317823c9f9b18bc02180f91f970adc7e4c06d1c8a08f27e3c4651d453f16231841c9f87110c3284fc1876207d27dfc02504fe08727dec02b0632087a779c04d1de53e967d288309f770c0c1ea835a9f7315bc2a44fb7875e370a7dac18b025d3ece2bc85d89f6300b4304818306321fb43a4821e9f5f1b042914fad88a63eae304821d1bce102a41fc83f0ac5382e78f85311c161fca7d4cd030bfe20fa7d3ce291062193a7d2ce29043d3db61a08f6c9f47054c1d885a507dd3e8616380e69f3f17fc3294f9d858e3b7a3e1c7c3069512ce0218f20895b12b42b984b29ed71a7c7778ed3002a3daa777c63500a21a7c777823c9f370b3c32182509f3320c46f684d11a1d3c7e0278f1e9f2f0f341fb4f9584e217d27c9c5330d9d3e4628d84209f1f17bc33f4f8d8cde01f413a4f8b8dea17727c4c6c10a393e1e31b8ed89f0b0f641cc4f839b9a1bba7c0c37f03f53c9e0268f269eff190421a4f7d8b36147a7bdcded1ef320c432a4f7787be3dd62e48d929ee70ce47a34f718cce3aea7b7c8370ca93db62fe8f469ed70ce40d64f69829e04ba7b3c5fb0ca53bee0138efa9ecb18142054f638bfa21627b0c60f08393d7e1ed820e9ebb0eb41f74f5b87a2083a7acc305025d3d5e2d0851f0b0212aa32bc57b0bb1195632b85e10ca93d562e182109b4b146c6d24f418b92085a79bc47d01092ef65dd8bbd0b15202e2438408893301fc24c880a9e5f36341024f1d80923c72789c62904793c1e2fe86509df7121c6874ef58e061a9c3804eed8136005a764c5c31b253ade39b83fc9d63167c1d881fa9d57121c01385fd1bb2343a748c7310bb9373e2cf81f69b9317e43274dc58c523ac26d6c0431d5536ae2258eb69af70784748485f83c236b242dc3a71af521663148f3690af18a432a48558c523cba428c0431e0d213e0288ec89093111c7894847807e3c72416c343105921160218ed09087013477a482780a23bb2412c0511df520762d08dc883df07640f7420183b60802103c1db040d206e2d28dc483e307640f841f383b207ca0f5c1d903d507b60ec81ec90330d846d5420983b60822102c1db0409080e0ed8202842b0f6c10a471b8e0e1c6a38bc7070e2d205e1758dce8e331c1c38c47e588a63d02091c7e5024501e63f280788f331f943cc47cf904e1f3a3b1c8270ec51f5e41388248ebf1f5c3af4747903a1d1a406c81d10191fd640e87f48edb20743b64743908a1d0a3fdc8450ff51dd642287749027215440947c190aa1f023bdc85b0ef51d9642d87648ec3216c3b047f990b61fe23e8c85f0fa120564218850900b213c402476990b21da239dc8570e751a9642486a49027211c352456d903615b2408c8150ad91f4e40b856c8fa320442b647cf903215b23bdc8130ad90de63e983788ef31f441bc47658f9e0de2091c77b02451d8e3bc812280f31d9403c47438ec601e2004c74300111cee39d80088e8f1d1c0044f538be61a0277bc1e11ded398e2cf8e629da701447694ee188923b8272ec70f1cb939fe3018e7e99df078c6774cad8b7632b23a2c3cf0e8905be386816e9aff07846bf412f83ca04ba359c70f0d65))) (q (q (ReplayFast.packedGroup 6 0x44ac55284c11bde2b0218ecb871dca2a840f381e5002e0c745508b8704aa2acc13f86f715b10c76288831c8c0b13846ea451184aa2ae45698381071e2acc198827f22650c7655e8ad30c0a2b3c1c98381071215dc1c78585156a0b4c157912b154a0124288803515521494199831d1571144655a8ab31f7e368c75f431d8a220c744f34ad995720e041c48ad907ee44ea772d13d0cce3b94886900aa2fb007c00d8ae8a21b182c340500b826a2e6a7bcc03522193b9609a8ee5173537fe0228dff1dc13b9631b913d0cce15fc1c48ee51ef2161431b838107260a7489e86170cce0e3c37b86b30be93b9689e866707020e4c14e86170c6e3b925c5c4550892303a09ad13d072607941c081e7171604d4805917d1c660a748b7517d886e3cfc22f8ac1087a2af2805cb8b20161164562500b88be2e2a7d3cfa708ae11746094fa7958a113c55e41359716117c09a4e1d8b1215fc2bb8585177a38746164135826a2e1c5508acf1566387631185ff1f4e402a09acb8b03ca079c719813508a62af209ac1e703ca38cc21b8b8708ae112c5798c0f002e04d41c9838903ce078c0768e1d1d4504d601a8b4501fa006c60d839303c20e2416b8b2100ee00fc1588947045227a409a813b0e7e1d5c034517b89822c828bcc69f108d45be30a916ea2ef303c8018bb8a2eb040c07e8af8a2e703f45725003808a400a88fc0f701fa2b6a7bcc7270d2d2e2e5c381e503ce2e2c88f8aa1157a38cc7bc8ab2a23f447c5798655003620dc1af903322db071c5fd511f970e07940f081e71c6645b457485ff003e195441888371c520d7c10f911f062206cc0de81c315c22b748b8c0371d2945b68b68f79a01638a47bc516d83ce07947198f6f22d945be24f8072a2db006c81981c7176d45ae038903302062be25c5cb8b170d311e62386430c7e2f9a623cc470c8e2f7a8b3c045084d2e2e8b38b8aa2d30cb40b651679ef207940f38ded1c521f9432a883706be459c5508aa9208e2acc01a8016a2cf00840e39033223d45963338e48a2bb18548ae51638bfa17fc5f68039176945863128652a2bf08bc14e515d893e10728adc04522b3071c03751238da6448c35951578bde1a1a8aacbef096e2fc28a9c79d00d145068a08e7ea27b2e1c89e8b9ea2a30e040f0838f1272273c0a0832f1359453e03b80f30131453621e8e8ea29710dc32a513da27a2b928a4c04503ce078c07682cf15d6451e31a9128a05b01142fc844b2059451624584570811450e7b78f24a2831e7c1af9032a27f112422d8c24a27b0e041c982a30506278289dc3e5138144e6368806ca26f079c0f182cf01d944d60e08bb6a2670c6c4d85131856203cc173512f81da20aa896d12d05620ab45ef512d8b1215fc2bb858516320abc415512b83ce078c076512983ce078c0768dd5055203bc7e451279c8a01b2892c3bd07d5448e37b8726a24307940f38016a23f079c0f18071208603bc0728adaa23b024c0f8511b82b6074288cc5c70dc6068c2a447dd8f8a1f7288bc7110cda162a88ac5a3010601ec2c5838303f5444e2c990749f5f058c7d751118336068400b477b8b5e1c1c0ec85930ef5443e27e851ea21b0cb4879510b84de0b5a6cbc267019a365a884c3d70b8e068c109510788e611ac31d8434a1f3164c87c510587ae063c10751038b8e064410851018b8e06441094d9785c20f243478d96a1ff135c2d690fd8b2643e487dc8070ba143e61d3808d03e143de179811aa1330dfc1bd8243213143d632686fea1e7186c11a50f18486096a877c3dd05b31b6c2e2872685ab0b641c382d49def055477b47b587621ed2876c72d0bb943ae120835ca1ab1bac86a50e982aa147a873c24121cb3d3c16950e3832a074a394c3dd0e5136be2cf8daea1c302bc0fb50df85e6043c16b50dd82a6075286dc3cf075a436639b83f8a1af0b7475b42098b7a0f2c36582088e6b167c39a90d0a1ab065c1ad50d3879616f438c50d18b82176a867c3cf05ea0fd23dac15303e90af615e87b5098d42f61e790bc8d5b1ab428350cd87520fe2104c17f0e36362c1044e19818e3862865c7b3057943261e783f8a18f1b7439347b38f2e1eca862c59b20c1430e39983fca1830eb41fc47af8f5e0af26f5c0af1bd542fe1e28716a17b0bd46c450bb8b821cc42ed50b9849a3a1285bc3bf0e2d42d60b88f44a167016c0e950b189c616742ec409d8152027400b50af85f2088c12d50ad86060cca855c4ab2153185420f4e699cd21c5a853c0b1023942960ad8520a147167c6bf83ef005e02840a28016a1431f143c9509f8c32107284ec59f07dd425e1d99096a1371404097509981b60b4284bc59f20ad37ce1e987331be542561118330a0d70eac176906aa12713f42a35091815a07d2847c477098d423632b84aea117056c199508980aa005a843c737210b13ac2ee508380b638221a4c2ad0691366e6cd84c69f0718fc7c15081879a0fd283fc5c3199139b638386cb060239b282fc3db20bd41f61e587170fff362c10347998c8a10b229bc0d10b761c1c34784c70ffe200c3a6877b0f32219410485370e3541ee2dc847720e541e63478718a0ef0bec1fe5075827607ba839c7191002131a838c38d053d41be0b083eea0db1a3c50647cf8f9e219a736ce6d0e3541ae1e783faa0d31b2c38b50678e6e4172832c59b20ba) (ReplayFast.packedGroup 6 0x2c7a899c9cf143a130461c51318946397a897c63f0d3544ae211846ea21b0aa4886511f8a3645a2886c69f0479403e00d8f2500ee05f60be8754a0170ab40dd83412086391411c4da39b4608727fdc0330942397a7d3c1e503ce017400b4f9b8c1200b4721ce4304393c1616380e88edf015c238417d8ede1a7c11c80d302fa1cea772c45d0c523fe2767c2ad11552d3e2de820695d3015c89540ed801603b2567cfa7201e304a564cbf118723afc5ea4ac5985a2b065ba889f17bd2af66c783ea95732fcc2258bee956728744e74aa98fb60f9a550c45d0bfe3fea50ec4bb13cf12e461649cf8b1215fc2bb8585164e20ac25b8b2293933c4476149c787ca2c2a3d1c2af0f463afa4afc6411db1213e224884e913f06f42989048913b2e1c57280fd155d1ef633d85f48ebb00b4304875d208d1ee65e084c1162d1d766f384088c0b199c305867e880f101c60744cd832e1b8c1ad431d972e2e4c25b8ba285cf16242bf85770b0a2bd413f8bbc826f2ca41568bd8826b2ecc1568b16812b2ecc78e8bbe811312e4590400587260e240f381e3063a402c0028c251dca30e404482d301da13045934089863a0014562900b184a01144af8b8722ea2be40f281e7011233d413f8c03026a005c0228095006e10fc609413598062d2c55491532041025613f806d207a1d5c3048e291826408455c4089970e0c7409a900b04aa0222002c60512be04dc5c38135063a402c044913d099a001404a848715ea227444f4095981e011425b84b918362c8433386370d360b3c8a38bcc800b04dc302895f099a2e1c18e9175090604d48058089227a16241c981e5070215fc2bb858503ce38cc14e8eff113e1d745de8c2d04fe0b9c3dc87bd0ed238a41af821b00da45ac0028095002e04ec01b8b468ebb16242bf85770b0a079c0f18045096e12e45e0882b04fe03b403682a90eb9227e44f8af492bf07940f3917d1c661442302c13709062e1c09a831d2016022489e839303ca0e040f38aa11582121c55e8e33053a3bfc4e34137a27a2e1c09a831d201602242c481e50aee079c09b895f156638cc25589c90c0a3bfa4afc13712bd27264e38ac092bf402c560895f138f12dc567495f87020e4c10c829d170e44f409a831d20160224236c60b1ba504de18e900b227e04da173c1e703c644c41738ecf164504de5c3831d026a402c044813708da2bd244fc4b7160111b60f281e708da2ba47198511096e2c0444ec4b922922b6a236d13d0c160e4c1c08219053a12dc6e98b00826f2e1c09a831d2016022489e858907260e042bb801b08da08644f3829d026e12ac6078eff080d04de18e8137170e11b41c0839304320a748ba900b03c2227449c889f2242271c08c80370826273c8a8895f168d22760f281e7002e0e041c98219053a2e1c00d831d22ea402c0f08037081e105c44e8937139204644af8b47027a0504038879d0435257e00d81e703c6011425b903d00da17843ab8e29043603b4894814116762d4c1208f9a88db2e1c18e81352016022489e858907260e042bf85770b0a11b414e8bbd0c1612dc50e446d826e006c5c3831d22ea44f409a900b011216240f2857703ce38cc255895f04aa2f44021806d0eae1d543b4869f229e3afc236495f808a162418e857703ce079471984ab026e006c5c39175026a402c044913d00da12dc3ab8769229e11b612a81e503ce11b47028efe88db16241c9857f071215dc2c281e703c60b4c8974407896e306a09bc1370eaa1a7c3ab8b8704fe09dc18e913d026a402c044860b080e11b425b895f143b374c5e0495f896e37b413b801b0b1207942bf85770b0a079c71984ab1dfe306c20485e1097220ac894825517bd11b613f82770b1207942bb81e7177638cc2558eff185a3afc12a8bd0880f2e1c18e813520160224022804317a209545dd4137970e09fc18e9175201604dc0228bbb224200d45ff8b47038201c209bcb8700360c748ba806c811316240f281e10aee079c57d8ac9186e309c00d9175088a01147828a1d04fe2efc71984ab08da30544af8089002e00d45a781370eae01b209bcded0e7e04dc2034a1d95f62b2461b8c2722ea3c140228445003616240f281e10aee079c8868bbf1c6612ac2368c1512be271c00b8035045e2d3c50e813b028201ac3688406a21b3c1402284450036079c0f184b700da40f461d87570bc21da48a78b29225203b41678bd89e0b0114222801b03ca079c0f18487182a38cc5df827f00da1d643dd84b91e0a2ca2805c13520162e6a4f3c45113cd402e3308de29683071c5a04fbf832e0742579c06d1c8a3afa55cc03716952aa65a581c11805150602185411d7d2a960e1807093cf411c6f3880a863b04d418e8b9a937f2f7c5e884c1163118160f281e71c090c760f381e507020e4c18e8e050539144600d802115e50c7689e8b870a220c748b98ee5227a144418e8aa90c0a2e1c1c983891f7e0b4c16b82551f8e45f455c89e717162a945bf8ae5175e09fc1f289be93cf1bd44f34fbf957244ac5c3811515b118165c383930712138430282d7223e2ae456cc8b1118e2b4e16f88a095730e241c083f4956b01b47f9804517fd2aa6342913c954b2bc45ff8bfb176e0114304903c93cf3f1c5c589e71b82293a4f3c0ef175237fc5c94511893e1a1218ecee5159e0e4c1c4831d05a6)) (q (ReplayFast.packedGroup 6 0x79c25f80bd226202ec24184a717e209dc14d8bed1a1e2ed43f6873d8e92158a25fc0ef0c4e2a6c04381d703c200cc018916317da2ed425f80c104ee158c3cd879f1b4e1fac213840908ee16cc2688fec897f00cc5f68627173e128c5f88f991e0d04de02f8b9f026e03bc39e8bef17ea011441f8019097d20fe5fa913122a912fe3138a9b010e2e7c0eb81e1006600c45f68bb5096e2fc425180c104ee158c3cd879f1b4e1fac21384bf097a3fb239ec0ef173e16242bf85770b0a03dc081873d107e20ac61c91310016375241fc627173e078450e8ac51cbe030400c8033006209dc5dc85ff107d28763138045010e075c0f180211e2e17f4418882f1bda369c2048427090612fc25e8e5f1fda002c72d8a988e7b2e7c0f08c2d184a128c8988ffb018200640188c0f04ee2eec78b873d0ac504de02f81e1026e2ae450e8c2d0c462a7c78b85fd106220dc6f6835f081601b40388509008206cc5b48bff03823b345a34a9f973e07940f38c0f0066005c203803d1ff128760438b9f03ae07840f380450c4e01b43ab875506be37b47148da7106e109c5798a9f16c22bec60d8a1d094e158c13b80c295f716cc31385fd1f862bec2044b61953e16cc313808703ae00cc0188c1b178217f47eb8fc315f711dc7f24af3973e130425b8f1720062b94019803122ed2b9656281e103ce209c05e80c3021e0a6c67a4ac58946129c6094ab9973e07940f380190042007c50e84070982422441344078b1207842bf85770b0a079c5de8407181d28760f081e71836101c5e0482783c2079c5908407162d1fd600c87f48497043c6ea413780be0e4c1c482d3026e2fbc5fa84c104962c723fac021003e2fb45da8407894e0b9e14d80c28497078c8aa810f01d104de09b805f1746010c5cf81e103ce3afc42c87a30f5217f413b835f00da006406184a3094e101c609413780be2e7c0f081e717a22f7c8018bb3053600c406184a3096e2f5202fcb9f000a227401e813700be0154029824b05ce1fd44138aeb17a22d7400d8627165a01b2413c00500be01541258b9f026e0b9c3fa8053007a2274314882700362b847238af0904f0014029803d113a01b43aa869f1e26209c1578bef113e2d82413c00500aa014c56247f5800a00f444e8bf315f62f6461d801b15e5092e09b8b9f04960b9e55c84490fea309a125c05f173e199c002805300aa04dc01e889d04960b9c57a8bd116d2006c03687550d3e3c4c75382a9225e30c2173c89d000a00f409b805f00aa014c5cf866704962b945cf8667003601b43aa869f1b4e2fdc5ae8f13055244bc6ff8b7a8497309c57d8bd916e2006c31a882700da31043aa910d225d017e09b824b00be309c5918bef15ea2e7c3fa8f250eaa1a7c78e8bd1000a0b9c50e47f588ba1fd46124a1d95ea2c8c5cf8a1d184a450c3fac43708ae44ec607405f826e001401e889d00be112c31387f500b22db400d806d0eaa369c5fc8f1f16212fe60028059173e13045fb82e716e92fde3138f1e977f199c24f867e96db189c2258adb15c23aec596c75515df369c78f47f58c4e112c002803d173e0e4c1c482d1165a006c5778adb15d6211c26087a916021fd43338427225e14bc5834b2d87120e4c1688005089600f444e8b9f0b1215fc2bb858500da1d5434f8b2d163a2c6475f882b0cce37fc8978b32965b112c002803d113a01b43aa869f07120e4c1688b9f09822cb45fa8667225e37fc5fc4b2d88962e7c78e89bf0cce1a6c6ff8c46965317f4204405f800a00f444e8bf315f62ca400d844900da1d5434f805f16e201645ec88458c6a211202fcb29000a04dc0b8805f173e130461d82e78c86199c68a424b826e001401e889d173e0e4c1c4917d157201b43ab8e2905ce092c12182d085cf309c5f782e70ac62eea125c00504be092c44e8b2d16da400c3dc4b6d9db22e7a596c00504be092c02c889d007a45f45cf8137157201b43aa8da70eae38a45f98bbf15f62ca45b89047207a130475c8c150c0e30ec6208f7118792ae67268ab90892309c57a845d08ae3094607916f1c3904de002805d026e097a446c46122b904de1c4800500ae0e4c02e82d1007a2e7c09b895f115e22345fa8bed17922c745f98aef08ae3f2a446c88d16da2cb45948b191ec62c825b6cebb0eaa0d7c34f88371662211c7ee8c3a96632f645ef8f17179922be230913a911b2e7c21b913b08be0ab622a8c14826f001402e838900ae0e4c168889d02322fdc09b845f08b630da09bc05700b6017401e82ad15f62dc45948bd9026e403a156c03d00ba016c02b817d03c62cc4896888d115210ac45782ad16322c445968adb02f2006c2a042ad9d7612ec3aa917917bd05f65938b6d15f22f5475d801b00ee0ab40be4b31973e199c30b86410bea015c02d805d007a451c58c8b1115b618a400d806d0eaa0d7c34f88371d4e194459985fb0d4e2cc28a3c05d1d761d5434f8f1d17013aee7928ae497ef001402b805d00b62e7c5e48b1d17e62bbc5b08bf10c52006c22e8fcd1e4a2fd43ab875506be199c3208ded0d3e20dc77d8ea717da2fe475d8f6717ed44ee24f86c89c5b190434d4b5b8bde1a023f9c61508be16240f2857f0aee16140f380371f4e005c5de80590c4e2d6c0de85311e3e1fcc7118e2d2152108424f8470981344ec604513d8c860b0c76c513b8982) (ReplayFast.packedGroup 6 0x1a7c75f89e7159104d633f80b70d01025602f800b1bde025205dc1c31011025604a800b000a00c40178033026a040c05d413580be002c0028031012a00cc00c8135038601c43ab875b1bda38a469e824b17f63fac5db424b80160014019802f006202ec2c285770a3e00641258bb90a1e3d945e186f7070215fc1c4857707ee175c5e383e50b9e2962125c31903523f5460e86f7202a308a0ebc609208106a63048fbc826f04dc438813d110504de0a0813f10d504d60058005005e2cda05dcc13169633d47d88c02812b002c786805f812a117c04a805f173e10dc77482ac812b2e6c04a81a90176025402f8b9f026a04dc0eb824b026e2e7c5628fa7226e00cc017803116422fb45a28bb9007e03dc03681c30eae407c71484071839075e02f8095026a075c7d38033005e00c435341d780be025405d8135026e2e7c0f281e703ae38cc1448cf518722fc45ea85ff0d05075e5e6858900862fb459080f703ae01b2144c6151fe1075e5f6912d0e9104de5cf8ac5010e075c0f081e7001600f402e80570186397c3f5829b01de22345dc806d153a2f341448b20826b02ec04a805f173e0e4c0f0838903ce100425f8137001600f402b82d10fd6128c4af9131018603bc13b829b00da3e6c5da81350e911fae5f887f317a904de25f80bb012a017c5cf81370497092c5ea80430fd5092e1c9838912be092c16847eb8c521faa3f9cb2701ee449c42347eb973e0e4c1c4895f22520b4209bc4bf0bfa100405d805f026e2f240219121005e3cac59f41378b1244b409b803f0e921f9607b806c8e931d541af869f106e3c4c5984137963204dc341c04310b116260638dd5026e03bc087862317aa010c56744bf8176025402f805d1f4e00bc25f80ef170e03dc2c48dd5161916262c4805d01ee04dc3118dd68b133e9c018802f00ba44dc2c4868317e21cf607b8b268d0703bc5cf81e10946030413b8683007e3caa341cfab162d162659f80f7161912fe02f80951f4e00c4017805d0bfa02ec5cf873d097e2ce45a58f1709462d4c89b8b0d007e3e6c13b8684897f2a943ab8ded0fc9101e2b1861304ee01ca09bc5890afe15dc2c2882b049630e205dc05f080e02ec0058033005e00c409b84bf0d0644dc35385fd0caa1cf641888371bda38a41af840b00e22d0439e91348d4f2ee45a285ff1836188c32888311c52340c5fd4683801600cc25f8031005e2e7c3538bb9168a2c842ff803f00da1d5c1af8e29106e087c328831f0c4a188c60e8c1f0d06306a353c00b097e00c401784cb173e07843a48d0f0906046c06082770fd61d5c1af8e29106e158c78b8f07167218947b286a68fd701b401f8b148e93078c3f68ded0ebe20c403680711e0e00fc02081b30c4a2c4459983551d5d1cf609f821e8d4f2f045e28bc30d07199c35386131c9112fe0f180ef020603e472d8b1c826f02ec005813701de040c07c8e1a826f017c05d802f080e04dc03680710086070c59d413780be02ec018802f0066101c04a835f106e04dc25f80431dc912fe1af88370eae37b45cf8bcd16622cec33386411eca3c1c5f186250c262f9c35385f4826f2ee45d985fd204d02ee203809500be2e7c0f281e71f4e04dc24184a7017612fc341806d0eae1d546f6869f0fea343c5e68847002e015c413468383ca079c01e8016897f017c2038137017602547d38683097d02ee5cf81e103ce03bc08180bb0fd6379c3fa4683973e129c241875706be37b441b8d0f205e2f3209bc0951f4e101c02f81e103ce030c72f827701de04dc2b1879f06be12fe0368043170104de72f80ef173e079c0f080c305363e9c5da8bb3008618a4036875506be1a7c41b88471e263c1c09b4407812a06a600c8fa704c504de41382a915d1025602f8b9f026e12fc0d480190042007c00e8407012a132c341870b894e2e3a341c1e103ce030c14d8683177102565cf81e103ce2b1457280c305362ee459c86150842146c3f98bc3012a384442441a9973e07840f381a90e921c2c07780bd226202ec54c827705361fb439e8cf48e171d240d48b9f143a011403687571bda1c2c54cc48316522b12385c04500da1d5c7148ded173e199c04381e103ce030c13b829b0ac61c2c5dc86150cfd28765cf81e103ce30942519131021e030c5918277053600fc5dd806d0f3a158a3a4c1a902061d243ab8ab48e93040c0438b9f0b1207842bf85770b0a079c6f68e290e922e3c6878483018609dc14d85630e162ef23a4c4cb173e1a0e2388ee883532e7c333800b006600bc01887490d06120c05581a91bda2ca46078ac5177220fe08190028e9300c4017800b04ee02a40d48e290ac62dfa0d4c74903ca078c3ab87f100da01bc07b81b31726189c21385291baa06a458681b516211d260f381e3008a010c01f8bd116460b3c0714683806200bc019808703c2030407786830eae01b40228c0f168e2eec2fe904117fd1a0e5cf8e290e922d145dc85ff043e1a0c18f861318391d266f6870b0fca2d1a385c5fd03ae0114313806d0eaa0d7c6d38837084e2bec384870b1b3912fe5cf81e103ce2fbc02284bf0e9201b43ab835f1bda38a441b87eb0fea030c8b18e8e8feb120c25184a717e2343c5f647eb973e09dc14d856317691d260f081e70fe912fe0228b9f03c2079c07784bf0032008405e84a717d912fe0778b9f03c2)))) (q (q (q (ReplayFast.packedGroup 6 0xb47eb4a9980a240fa52cc2f32131287622a8ed693cf00ac7b249cf8766415a4e3c5a320dd26fe1e88ec89037078440d421583c608524afc3ad03f1129630b84a48513186414448bd80723a2a0b7c3d302de3cc4393489d8796363442e889c91530f44880489d8b7a209c10286c702e2152244ac3dd0d2a09146e848938b324472446c5c30bb521ae2cc83eb0f0e4472423c24704bd20ae0af81fc904f0f2c38b480984823a12402c5b520d11fd62e083d90e4d1fce2de8d8d10ba08141a287168a23166428847eb8d8214823f3c3b321451ee60578ef68f4705dc6bb477d8dba0d6a3a4c20718b6042a39ec5b702f20812385c77d0e2d1b661ea904e8d4f17241ef87268d3311dc2ca856c8d2315bc2bc86838d824292318c2d305ae01ec84445cf875e41c419845898db61bf22b2c0370a2a42a22a0c5a503f5144604781f08a1f16ec3938723076e1a2c6cd820689bb1b6477144bf87be3d02252c031053608d224bc497094a162a1b6c0210bfa36ac31385fd1d1e0084418882f1bda369c205855122cd0c76332869085cf16ec70b82028567007c2ff8daa855b010c7894289806e3e42125c02d0c12102a0bec00b086104d62e6873881131034239405f86823d1a002c005155d00f644988a8803300b4304821c800b2e7c00c803d000a017c5c58095227d00165c3801900be2e7c1c983891f4e0224002889d00ae0b441448135023244b4458413580323e9c5cf805f007a025409a8455179904d602f8b87007a00647d38089113a001402b8b9f07120e4c1688289012a092c22a8c1b22da1502044c03d086e2e7c7748455171d00f65c38019173e017c1c98389007a02247d384651f8e0b444af912d13f500f601e808981122e4a01ec01903ce079400b813500be2e7c77580191f4e2e1c1c981e10712079c01e805b00ae1cf41688289225a05f414d80c309060ab4010806d0eae1d546f6869f08122b242f0823d163212ec5ef42ad96ca2f3460d8bfb0c5e391a144c63b1db105f639e828902fa304c5648021224d0a260f081e71782306c00f8f9b00da09dc3ab80c31bda3f620bec1e103ce05f413b80c309060a2475f87a906be01b425d802116410a265d98bcd003e44e47eb417d8f462ecc7cd8bcc826b0a2400c8b870112001444e817d026a00f45cf805f0c162bd400d806d0eaa1a7c156805517a23afc79e8c2c855b1624559428980322e1c0448005113a05f409a803d173e017c305839307123e9c02d80571f8a0b4408c851100da1d5c1448aeb15c22b6c8058af085130e3c1c4835703c60a245e68b5d1632121c03b8895056622f2144c2e705122d941568b1085cf2fec58f82ad890e3b3a144c389071e0d0480583571642121c45e417d807a30947d3805b00ae05f209ac005113a2e1c00c8b9f00be182c1c9838905ce0a2431d8fa700ae0b4408c88a9225a199c34c81350be90a26002803d113a02245c3805f173e2bd4144801b00da1d5434f82ac85cf346c2418005007a22740448b8700be2e7c2318af5003601b43aa87590d3e201415686370b1201540298bd116d2137461a8e591daa30c2156c03d185a3afc5e88055156502265c3801900be2e7c0f281e1008a022400d801d04960ab444e8add15f22bc40e380710eaa1d6c6d38d3d0c622c1c31c82e702da0c4425b8b011cb2271c1b642e780be0ab4044801b008a227457881c700e21d546d38631160e18e43ad8e230d3e2e7c00c824b15f200145c385090ac2159429885cf15c22c2c02980591cb20c72156c089003e2dfc5cf8019011200840f081e705361c2c061424b803e00840f081e7012a14445dc84a305cd0226022801900be2e7c0f081e7097e02241258095094644c408780c301de09dc14d87b91f36143a125c08908462e1c00c824b226607940f39088849701141c9838903c60b4c12580e901de01b43aa869f0559092e21189cf1566092c5ea4089897e2e1c5cf805f0c16199c31b867f0d02128c13b829b0d062e7c25384a30c6e199c022869b05521a9c167873d1f360224609473d82061cf2353cb9f094e128c24180450d4e040c5ea8ac5207e1f9c7eb46a7808a01b47cd8755179a1a7c81f4683808a33d4081806d0eaa1a7c25c869b162e0aa4167903f176512fe0028b9f00be12fc2c4805300aa182c31b86670bea011444e806d0eaa369c34f869b0d2e0aa481f8b5d1d721b4c5f345898c6e199c1c983891a32182c33382551c9a1a0225fc045113a01b43aa869f000a2e1c02f84bf063a01642c485e10c5a2c0481e82550f711626022806d0eaa369c21385890a622dd22c4c4c10a622c4225fc045113a01b43aa8da70d3e001402a8053097e109c2c48ebf0a622d722c4c00500aa014c56044bf8c5a18d45ef431d884626fc896903e855b2e8c75f8b808513182c33386370bea1a5c09ac57f07120e3c2c29122812b119c8ae401980160014019801917da11540058005005e006459f8031176a00cc5f68fb117d500660058005006200bc0198019012a04d414482ad063a011460484bf0a1e101c3dc450fa2f6306a25fc00b000a00bc5a984c11619101e0d481c11d661e7a18ecc0f168e2eec5918bff0c1203dc82042ad8016001404a8135055a078c72d42ad821e0c72144c00b000a00cc5c5413580be002c0028b9f0c16199c09a424b808608dc07b806d0eaa) (ReplayFast.packedGroup 6 0x2d3c10280c702e2415e36c838d101141461848808971f140427f830e85970b2c5c74e6b878a1b2c7358804a09f0bc41fe504187962d1a72ec6b91cb90afe6c6885d18620e3461242bb857e0dd415d503f8c220a82819cfc30b0232ea3eec7dd103140be35e86b916751f763ee83e6a0431af43814597874a165c0a081eea03f0ee41f54c258796309258ec3c31639405e27e8e9ea02b061c18746398c721bba807c77703dd0d2e0bf85b706964284102500b8f821e4a6f0cde10641400e35e85f4a00315ec2554ffb81f2318259dc69316753fe600581669feb0ccc01a83309fe30b5c16980551cb53fb6008800b017d3fae2de83cb04091fce1e587f2969f0f2c5a74fe5882e058c6fe4fdd8b4212c42c085249fb338241f74e1d87d6363c70e4fd789761c627e9c26f01463cda7e5c3b907cd3f1627e8fc3881a37f20cfc19f21713ef630986809f630574119c23306692cc659887188fff434c1e585bd0ffd3eb630b86808e371b2c38d4fab8f1a1c627d3c3030d7e1aec12747e98e221fa27d0c4fd1f331684206851c9f23067c0cc80169eeb0f0c5a34b758e1e2dd27b8c02f00620cd2718c5a11c613d961ef8bf097e7002c0734b8f81024002585c17117e5206e1cf83ec8d13271c1d881e10b4a3e8c40d8689171e2c2a719c3d71c65316e36085a318b530c62de83cb1b1a21746184f6387b2431a7a6c32f0c360cca59bc4d1166d316e0b08d9084eb09d41cc410598b604127a3c3bf07d93d061b283e69e6b014c0d342518c7a0942798c5c7042d3cae1e9873321993c962428a9a9e2f1cb45604f138b8e068c10b478d8f1a219a3a0c74100dd3bae2688eea9e1b1e1c1f54eeb819a0422772c26905d60a7a76bc5971dad39e673c800b1cc120f62dc9072906720f44194ee38b2e0e8476bc13d03dd3b561d7822f1c8d3b461e883f8986f1b1c0b88c369d9f023c0f64ecd8af602840424cbd8d1e32f25dec5030daa1aec5de4c35879616f461a90d29cb30f2c72c4ec58426014c6c94ebb875e057405981f49d7315e41094eb3855e3562283c5070b153aae3cb8867104d3a2e2db83cb100a05fc61a432386460e62743c3030dba0d62742c66104c1396613482d11ba2031c3458e59169d39be11885ce9cbf0f441fa4bef8b922fba72ccd8b21a52ece1ee8bb29c9b1b743534e498e7234aa723c0b3053938ce37181a306b52cfe2d18b3e9c470fb43ec885d1a3138762de8cae9bff0c0c60e8db30e1e37fa70dc3b906ca0faa70cc5a11b212f562e483df17a938461828125065d383e375872a9bff0c0c6d983d50e22093a6f3c191039d056e360815b0669375e31f86ee9bab1b1c345871a97671a543498bb29b7f032c6094db997ce14426cbce410a211dce04787729a370e842884d198b7241e268ac053039931ce1208358988f19843814b31966221a2620c1950856152a61ec7d9187736345a34c39877a2d1a61bc827186b362c1024c31904e41441024c2d8ae216042584c278fb60fb2612d0d31c322d3a611cbaf176236ca60fc71104da0e6260ec3af04621afc1984c1b831a3d3260ac2310d7e0cd2609cdbf0f29303e0c3909a981303a46584c039b1e08125ffc4fd1d392fee1e3820697f307941828db0978b03845e24bf7845e055c19a4bf581920f1c5934bf3818e12fa5f8cd9300f62da25f7c3991b262fb60408b6897d7052c0ae801697cf1e1c1f64b4b8b422d2a5f1cd8f07d92f7e6c7820697b311f45b44bd59c1e01547ba4bd18fb22f366c68cac817300bc05c4bc984460cd25e3c38d06fe0cc25e2c0df002d2f0e238849f08dd2f061098db903592ef618386b2976b19745da4bbb803a07046d547a1860e1aec3d04bb98db63cd25dbc305002d2ed635f86fe976736c418385f4974716842068b190a392e7e65683c721952e6e0ad8b109727090c07082d4971f052c00b474f8e9e1f8213ac47b08fa09d25c3c3ef170e07ea5c5cf9507312e1e01780be970307ec1f7802f1ced2dfe3c3836e96f703fc64b4b75860e0e62100c17f04012dc61cc826d0be92db655e8cae96d3084c6c9805301cd1dbe3b78e6e96cb363c1f34b61806610825aec01503592d4e2768d4c969710342544b47819616ec1034b458d4e44bc0624b418b920f7c3954b3f82c207f259dc6950be92ce63608b10966f02440844b3384da3f4a598c7e307d52c9e2db820696471a4c7e94b218fc60fb258fc171039d271e1d889c6963b05fc2db8204963316042544b1782b6148a58ac22b04c92c462068522849f17d4370824f06b12c3619182a48dc31b5c37085f496170ec41f74b0784460992580c3c718e52bee30c901695f300e474347838e0e1e0a1b6c43d06d902ee22a80ba95eb010c8054af38c523b0a578c1e122292bae021915895d311248ad4ae5804a4502570c02d1f592b762278eaa8d1300343444adb8c463b0a569c5fb22c12b3e1718ad295930f6486a4ac589fa43a2560c5b91b2d2ae62de907c956b0e9483a4ab3803640ca557c3af212912ce22f84b2953f00a4810481382223e82405c0431fe9060e012880a805700ac0c1476380663b120eec0491da1048e0ee81228e1307743b146a58e12204a0efc7090d4901e60ef80788e87077c3a1476183be1d8244ac2eb1129224e1d38892904f16f44134805878a2012160c05505812a760888f049537)) (q (ReplayFast.packedGroup 6 0x30428efc43b08aa2b0a8eec6450a861bba8edc7110e1e18742fa51d98c4e18a45e951d79852305c21f8acaa3ab0a0410e4b6996ba2da28a6d0cd02d942de39790b69e2b17f48a64e51875a07d271bc6291c6d35c61de85b119552ece3868bb299fb032c26b917c9097170c1e882128f930084300840a8f3b0a043ce47c78042189c75a8f068f4b0ebc6d88c1f0d350da62208d42863f0d041b487c7063e1a7c421431f8f921f1c425869f063d1dae38787110be907760ee914f0ed61e92645ccfd1da5321e643844908b635c2643cc8b0882321a695c01b1e29334600f806c8d6f18d472845e58dea34aa18fc6b70bca3bca110c31f19a100b60168220a3a72f9c6bc51d18b3a41828bfc5af22fe42da8e7c72f1529473617a83fca39716042b9851c925715e42eb491d924a24ac2ac891ca35b16bc8d651c98b4214726b9ccf51ae60c6c6b64ff980263fe28e3d1ab21994716006800b22cd470e7208204a1170c0c84551c187b617247bb91bf8426061c5e2472587ba1c928ded109110911a632c8468a377164c44451b9874a07ba767c5991d9d2ba600f8ae893270e844c9420187860802607c149181d2c8e1388b229a330f2468c51138b3622327f4c3a522253dae1c980050ce60e041514e6d80a63daa526c02d1fd1245e1e28e6c8a6f0f2c29b4913922e29342ad8912922f157c2ac891693db0f144f651838742460a186c1e5061939be3068e6e94db15542af855b14d946de1df83bb077227ca8dac3a703e1466e0cb8ef893270e9c4e14985930a20144c9518f8022002c06151839e1a07c27dac1471f69186630c8420a2a30ef439e4ddb877a376a5fdc0c917f532c641085d08867016c2194c8fa3061742628c6490be9298652e854f14c103ee2d887850eee3634410820701f61742626d151189a314407e8c8e96c3129c5b048cda3362332338ccb1231e31440818cb684e709cc33851b38b5e32aa8d8cf0b042146be1d381eea2ff45fc43351ad8e1617428d5c38506f60cc28d4c015001e02fa8d3c48b193946961df8782a3473dc47304e538752394a8d0c08107312cfe1d88b3ea33f146c2554f698a023da2435c3a710d52336466887297d72fac1f7519d874207c28cdc55f0ab221da8cccf711ced3ed62828fb49cd318343088330950f183c20f434d878a39a41a64a059b1e206a494c55b1409249e49489270aaa2a1a494c55b0a9e24a2630c3cd079e37da44bc86d0ab6225a5bdcc6116f5141e1828391060e141a5dbc3b1176e2fac19951978b621d4410151958156005a7b4c3051ed1464e0a785249f6b0c147da51578bd2455a8c8c3bd07d9463e65880f701f631a28c6c6c30661462e2c9859112cd46262c888d681c7003400580e2a30f2d041ef8f0b04252dc61d78b7092d7164c2c7896a8e570dec3954b618c2a2d82373c3d90dce4262626c0f701e631328c2c3a1073e25027fdcffb230a32740788c68a30b03d407c8c4ca3071e3c1024ffb996e323c07f8c50996332c47fd8d129f0b1c341818f8498c3318464e80fd18d13186080810318992dee6898b7b18c126762c8899c94ab164452a5181976e0e628bfc7d70ba115060578540a2fb16c41de917b8ba21e3c1035179957a081a8bbc5910b1e29ea466c55b11992d760088b5ca2eb168c4e751738b2e390458e516d8026002c0b650038d72400a8b5c8930f0e206a8b3ce0103a9447635a911ca2c70c048915161832609341ae515d82aa07f2562c5a31589101e01084068f3b01bc3ce821ca2b7168c0fd515984823d3c36c5155917a08d430b84a8a28f0d441cc4f35a28e3cd2723c2251c8d454e059815103e944fe1ef8e4d05b206b21a8c351227d1f761dc87dca2a3325c63080f119612fce0068bf2a293003400580e4a28f005400980e2a28711bc2775141846a00d40ea513f82561aba3bcc33b0ef11abe357830ea2733c4c1fe434b86020f0c1a551218b72033489051378c261b12894c5a502a244a289ac18920a1367e6cf8804a2671b04845482b8b460ecc059882a830b0f140c2474981921d22898c3ab19a944be2e38ebc857f0f5415f4de186023782896c39d064144a605a81f6a24f19146fd4bd98af62f62891c26707461d92890c68f20f144760988320a22b0d8c190510d8d3a192a61bc3d504820f2c2de8809186e0d62874c3ad1da12dfe1b38b7f1569428611290a09b2f365c5a350e586c22d923eec3610fb942962d084b1214a12ba86ac29d0cce185c33f4de1874a37842cb4b8f971e0e62865c0150026039a863c6db1d7942e636e872aa14b103427750a38dd63af2850c0b705391ac63588505061d38761e58e1ca1330c2c1ac4e5985d609041ea8e589ba30bac12083d51ba12cc61df8b309b7313bc6a6430d8e1e0c341cc4c25802a003c05e471b9b1a217461240898cc202220c2c5b50e3506061d08db8800f06140038180a12b0d9c7868ab4a1130894132507d8dc61c0283cc47709a2131a6f0c1411bc141d611280b70541371e17b83d11b8d41ce184835aa0e3112431a8daca0d334946a4831b19e93c4e06282c71eed302617f8c089c1f0f647074dd586fa0d6a413c3d71e250fde1e585bd05e20f3c1209069104e1e5c396886707ee0df41bf83591baa0b4a837c66104c5209e1ea824105e241a43cb8867104e434c363868b21c941a617883cb0b7a) (ReplayFast.packedGroup 6 0x2e34027848b0c7d189622b85fd0c4a194c418882f1bda1a7c76e863f943a2f92027c4570bfa0084388870f0c3618fc3128653106220bc41b8ded0d3e0d7c76d84091dba142424186c50452088c1968687167a2f740e0804f00de01c4576803f01de39dc58d463f8c36115c2fe87110b0e1c3c1cb857d0aea192c2fa91270c42194c41888371bda0d7c76d863f0ccb142419686c48c97115c2fe802117a6409c41b835f091518fe5f48b57008607042a642938e22161c1cb857d0aea30848938c1085232e34326826305261e0431f82910c9617e42fd80bf1889192e00d81c71b5518fe3d3851b10290a465c6864d04c61e0431f81c7052118fe8ed85f90bf62c14622828f094e455a148cb8d0c9a098c14987810f4e1eb422580450846476c310800310aa409c418882f106e20ec34f835f047a01c415480cd01de192c31f87c704ee0a441478aff1606199433b47c7a04e20d469e88bd0622202a325c64b16122cd40298f9c8f5b112c8ed81c70f5a006c576828f117a3de45f28849105e20dc6d3835f1dc201c45f480ef0c7e2f8426084b716362f5c25091988f5b071c3e38dab052217ec7bc8be48f4f1e9c59e801d017e1f1a3d3c1c7089601148ed87ad0f4e112c00e8b4d1de22d5c31f84b716a91eb60e3844b23b600e4416801d0f5a044c14784a11de239dc5ab8b0f0c7e13045aa482d889601143d348158896011421191db0c42187401c864d0e1e10847fe86c508e20c44111832d0942127c27087ad0f8e071c0378dad0eb60aa469e880b9e660bfa3e3cbdd038e17e46d547ad8036007456f47a79d6a19523c0c293171a2adc02891db0c421c342238ef115ae18fc5688655105e1a7c11e877f8d1e2a522f1c039223d0a4e8ed86210c3a19341318b8d0e22161c1cb857d071615d4386839105262adc56191270c820d6456b8ad1068602fc5248acd1b9220bc34f868f04750a4e32682630526178c05f8c2a8bc70a4c5c6864d04c618743888587072e15f42ba9127017e2f746aa804308be3712149cb8d0c9a098c00185e323b619042be861d0aea1c442c38397224e016c2fc86210efe0a4c5c1477f8bf2476c3108be91892010c22f81c71d8638dc41b82b706be2cd42598ab300e22d5c3bf8b088bc717e45c6864d04c6476c310800317a60a4c619863f185e178c41788370d3e0d7c4058b2500a6117c0e384b3156601c45a48af70eff03bc147807b15f1178e8ed86211b910a4e1498edc8917117c5754345803603fc0364003a3c209640018abb179630145b180430c520d14606848b0bc62ff4783883706be06f42a645e395760964602848b0c521c442c383970afa15d430e912718022b8c55d8259180a122c314877f1816178c1488ec3180d1dfe3148f668bc715f42ba87110b0e0e5c30e912718023de45a1801d113d122e22b844b17fa300432291da868b000c55d8bcb00862d8c8f08259180a3a9c3d4869f06be20bc1a2845f15a6302c7bc8b43003a3fba1a2d1e104b2000c6028bcb16c63a9c34f882f0c520a446e48c06809f006c2fc9144800f122c2044003a3c20964388870f009e1b1c2f1800317b62dcc02183430c663b740dd87a70f521e041af8345182e0084037843723ae2144188877f0f5a089c00385f48f5b43cc11a8c3f0bd21eb4416477f801600d45a88f431d490d1612c8bdb1dba1ea41af87a70f0206ec1a186c723b6001c45e831110a1001e12c8bdb00861c3414782eb05f22bf400d8ab300d210dc0788b2b221a03a402b81ff085e14a40034003a3c2013c2f180bf068a2f742fc845f00050d1631285e31dba1a7c4178dc9017e2e82001c6250c9e000c0218854800720dc1af882f0efe2d7c1a281bb0a66000a05fc711017d178e12c8acb156e2ab4753869f105e1e9c40a83430c52193c2f18f92817f0a447d6404fa3c2096402780bf15962adc5568ad70c523c9c322869f23b620bc67f8abe817f1c442c383970afa15d405f8bdb16be2fa402081bb0c8a449c8ed861b179e2f94589854c817f010c05f86210c8a310c5be8f2703761ea434f835f105e117c3e3454d88ae3ffa05fc0430e221c3c8ed85f50bee186c05f854d0c52010c02f865316ce2de457788308a9b02fc5b98c17187e06ec010854c96271d5c577cded143902fe22f8455182d013e8f0825907220e2c1ab80bf23b6477c0278b2d15de2b2c55b8f6d157d2bbe5968b1315dd2cb6387870d16e62df45b58b6723b21bbc29484271d823c52589c34103762c4c4128f2718512c4e387870d0f4e1ea43c0835f000601bc29480210dde3082577cbdb16be2f4c5e781bb0bfa40a205fc04f23c2096431080bf17b62adc5af8bd308962cb40dd844b156601bc576801d051e2cf47bc8be51ece2b8e577882e817f188402791e104b202fc31f8c4315ae2df4619844b1e4e06ec3d4869f06be20bc3e3cab300de3d9c584801d18960a3c7bc8b56817f013c8f0825907220e2c1ab91e306822ab45b98b6b16ee112c2608b1323ca20c441788371bda369c1af86b7096e2dbc08887c716ce00e40e38ab315c601ec14784a1017d1f1e22585fd00421f1c2a8840aa3c715f42c185470c4208fc34f882f04b2478c6148c2f1c7e117c56151e38c4208fc34f882f04b2478c8f2caad16e62ddc2258e3ea3c714c452151e184c6196c13186110ed5477e8ef8abf0892))) (q (q (ReplayFast.packedGroup 6 0x33c467b827f1a2d33c6143828319e10d2e1b0834a99ff0d846f04cd1814202cc00b4ccb844a096a65ecbc51eed323e31d8f18919f134c4674c8b8b9a404c4904c5185ae459416840bd8022002c05e4abd957a0812625cabb0d92056a617c011001630ba5f1c3bd05c62f8c5fd4c4987b63b2226ac5b309aa10942644bcd979a1e12622cb4709ae36fa621c3db01ba083a602c3db180930fe23b84d10ff61d3424684c5080244aa61ac68b186930ce16f83e897fb1cc45fe4c2f8b86306c06c82109857163c614d0410f1e0fc2610c3cf05e2362260ccac11371305e0748cbc909703546ca46e9875a167c825884b07dd1b9637486e50be9212e4258be1137d30463978b3c96c709a41688dc316c60a723c3c3a10f0e1a82290c52122e21472606c6c1188d302e347878296872d0c3ec4c079b1a35da391c5c50e4530162e18ec91b2a084a600c5bf0f392ff62cf90d08533007c0218da3047d0a36146829907312fa62e0869c97cb0a0c04c4be180f600bc6ca4bdd88aa3fca5edcd9317af0dec0fd45f18bde0c0c2f885e9049d1fd636e87f48fcb00fc3f24bd380ae10ba5e7cf1d1c8a410a5e5cd050a261b1207ccd4b197e03e46374ba58312064c5b34ba1821e39da5cfc66900fe12025cec4511e49122e31480430bfe007c245823f173a01bc1b18fa5204d2e762ff8e80891718a42ff8f2c852b0a542454b95808640dc5b94b918b8a1b6c3914b838206401a3a3cb830e8e319a5c1c455089234b2561c2f10e710d1653983451706117c2238e0d15852e0e1a2864d000209825bec7e316f30d8480f4b77838e41c21a2cb9d0e1e1c441a246d186ca38721a2c65b1e01060e0c186d106892dce0218cd087e3135c1f840fb877a0e842c981f10eee03ec6134ad786ce2b5a5b7c2a3053e01ec7024b6b871a0dfc1974b67813e46525b2c0a71dd906d666b8c63036a332a5b1c61722c92d7e0078eac96af134c5354b559a32362c6564b5185ca206a5a6c4d719552cd61348b34969303748824b4390ba346259ec39d06ce0faa59ac3db20b12cb637190ea9657171c3674b258b821c8a350c3a10d412c6e176829c962f0f347e842b79a12356415b8cbe907716bc41d4b13874e3b5a587c2f115b91cf61e5873c96130eb4840483d87921a3c066883c95c70e545714b0581ba209a581c72f23492bfe5b2915095fb0ea47cb46cf81ba1b3a57cc487090a327a57bcd8109d92bbe1dd83ec95db34bc8d38d4695c7000414f4adf9826081a56ec3ad07e92b6e06e8f7695af45446c7912495ab164c1d08d70905b20b40624ad387a61ccc8604ad1899e1742566c68b09852b2e1ef82d890b7164c42d4ac7995a11dc06884cf1b351d261e38748957f0f5c0c78fd095771b0458b4ab785be2ab61338aab81a22e7a553ce410b2d2a8e2d280af03f92a5e1d490ac93cf0f7c88048558b4a43823bec30307b21df2428c43f18d51e1e3c381ee86af0c0c1e68356909b0f6474348498e721bf241dc4d90ba120d60b88d76906716bc85b482d8dea2d0240ac4e51d21204636287028f8f0f4480d47ad87ca34423d3c5c30f3b167c2ed478d87b644023c0c56f07dd1d761a18c8a8e8f10ec63247058b620f0c64746cf87b6364a352c4b71ab11a8e1ed821287f70ea41fd46a1877e0faa244c4891a651a3681c8f768d0f180c3ce46779df6113c6ec46658cce19ac16b464f81e201a231fc03f01f21174036461b8082186a312c045003e390a30dc01f037601ba308c4870eb9001e30080068a67184466c85331a811846298852f19c517de25c8cbe8bcf180c8ea44f989f235142238d3889f311642208d3a897b20cc56d44a588521512213c83706be071c559440b8f1a34621aac1c710a10ab60218e3684770aa4156402781fa010c7e44007804e001a018c1bf1c15000e022801d038201ba000c001006210dc7068002806300c4001c003172900c611d8ab10002095405f861b00610a4e02081bb0a990a4632a8f110a9900c65ce8031174908ee5c88003000218745ca80bf8e221c3c62840039562000c2258655000202fc8ed8647105e369c7708bac809f0cb425240498e1e1c3432383550ddd00c67bd8a1c80030004001cb9d0c22196c3b54001971a000c1c583910c9a098c148804f156e2afc31485fd05262b0c213800100922a9c1b5835915ae0d0c3278ad70bfa18a43878831105e37b434f884d04760aa401885290d9e1a8c2298f4915aa102c555861b0cc900c602d85fd070615d40188ac70222339c76f81fb01ce10dc87a800d002a2d7420581d50a1245a2018cadd1a1e2a8c2418031051e122e0868e76884f0a4c56186290e1e1c34213882f0d3e395411f8ad706724772213c5fd0c52193a149cf150bfa10f4028885515ae18a454b81710e0a1c34418882f106e37b434f8da7047a08fc21382a906720cec29485b30d422b4426084bd096e1a345538ac70bce014c76f81111dde13e45518075004e1d1c20584090b2a1a64408812313ce1a92027c291009e02fe1b68b90809f0a443268263171a000c0278bcf00860a4c76e869f105e117c3148ec3017e3062149cc110e1e1c3461082930a86191478585f70dde10dc7b9404f971a000c2fe8457009e18942458ded1062194c81391d906d62fa2245cb8d009e115c2fe848b06be20dc813863e8c97071c2a6448b8042) (ReplayFast.packedGroup 6 0x354210cc21918dd086e6a58103200908660148d51089600a46a88ccf025200e668484b306be20dc42b40278c52010c01c82af10b2009c2fc8ca31aaa129c14d8ba0825300a46a88ccf04fe35542fc81291ab2188c10c8d4108960114328883706be3c8210cc0291aa204a46ac862304fe35542fc806b197e333c324821b050619446a5883706be0862094c27f1aaa00a46a8806b197e333c3218d2903820ab46a0821b050604a2156c44b0c4e2724001428388c23a8a13fc0291aa2070c67c827f06be20dc14190231a950a0e8a5913a84ff00a46a881c319f2333c10c8d4b115e44ec6a08437008a3c8210cc45d02062a920e1c0290432070a10dc4371d4501ae035802903870b74132406b999e01ac00e8c6e80d731bc0148d51199e070c034c069086e01ac6a0846102532e0c6a5406b81ee187481684c1097235546ac8bbf1a9501a65e78d0901ee1b247068d41205a12e46aa849f1a9500a66678069197e01ac68e80291a8231bc00e8fdf1a1238ac02d8ce315ea34a2014c06b1a3a01a465f8ccf0252352c7f384671946008c0ee86c918de00a467c41dd83ba34247f38ca300ee03cc241849f1aaa2f943b6879f04aa39fc67c41dd9fce328c233863500f233e489d86c91aaa120c14181dc825301a42fb406b98de01a465f8ccf007e00740e1825904ae34a40ea8cf90632047c6a580f908b601ac25c87571a8238a4231821f10e6180c0948116823f342465f803f1fce328c32787570eaa38a434f821b043e39fc13b85e11aaa08f48b782b680d3333c034805700aa31bc6a08d09003a3bec224827f0fde1ada034c06919f238ac6a0811f0557096468e427f95d634a208fc06919f231bc12a8d09199e070c00e8043174e2eb45d5889f2092112467185290a5a14ac03787550d3e38bc54c8ed31ab20aa419c8f030416083408f8d4b08ce1b2424e849103aa2f0208fc04300de1d5434f8ed306722a641548f03041a082c15582dd018e132c25a81d5035a39b408f811d0e82021c24c8743178216343e94069999e0ab468482571a3a11146a58fe71f8e328c6a08c6f005309fc01480fd0386011403487571c522a7c6944445999e0ab46848ccf088a095c68e8c6f0206070c0ea8878888b132c12b8d1d0052183c222843708c631bc08e8d410386011425b86871ab2355433384a70cfd111612b8d1d18de03bc265802908b6070c08e80711dd21d5c6aa8e290bcd0ab663784451a82118c71c8fc71a9634a422d82ac888b01e468e8c6f005209e46a581111fce328c0e18449008601bc57287551aaa3bbc006809484f301e468e8c6f04f21114077810d16e612dc65187571ab238a41638f871cfe3552142cc6f003e014c02b8ce3113e350213ccc6f08b609e46a88c6f1a52071c00f804300de1d5c3aa8e290d3e3f546ae8479199e36942318d411dde2a6403d828488f301e468e8d2918de007c02181c700de1d6c69e87571c520c6454f821f04ee17846d682a910150ab6637801f0086071c03787551b4e14a435b8e2b1a810a1615484b7194635645728f871aa909e66378279194601e468e810d00f61d8c6aa85ff018e2e9c5d5801f08ba2bcc1568831105e0aa4714869f0ac6087c142827d206212dc6a080571cf509e60638079174e2eac637804308ba03fc5508b9482533ba46aa407985ba086411b825a8083007c65f807b010e2e9c5d58055002e380c5f0811f02522d846718d3500821144304806d1f3612dc3ab82791a8237b439f8edb153611e403c8c8f0b2a15242d4850b0ad93bee02980570a651b5e0e181bd199e2f84671435b9a5234746af83fd07ca293a185c6d706160d6a778c65f20412f5e108820f0ade2f5a776c4551e1d3b76007800b03593b5e17c90a683cb079404e8f6a9d7f171475f41b987421f643ed8d8d0eee35dc0dc81ee80bf013402f4e5589ae3952146c00105192c3e1e78b0e95af0e7456b4b57899e2d5a761c3a91da119e62fc86789a57010c6954ebf832e428a580c5b1160138be0218ebe973f0f34717402d8c1200b23fac7310fe9126e24d8b9e95c70e0c5714b338cf62cca5e0cec51781093e1ea824e97d70f547d349178b6a245a29bc1db0a6d141e1d88bea871f0e3c28347dd873a1f72737c025207937d62e491869643182c737484b879a37d2393c5c50dca1c9a41cc3bd16a1200e1e9873305b1159e41c884b1eed131e5f88ef6857b0eec2b38569098e0af440183711641304e1708c129d830f741cc4eb5969e0ac48694ead8d1e356a753c3bd21ca2c72752c77710420fc25efc3b90b5a32aa07ac3a1077a16c456a83ed01ea2f7a743c3a123a539de1718c129cab0b84066885a9c870efc7214e45874a1442721c72f23651dce3b98d1a982737640648c1299ef138c6e24cf18262403a64fc5c32161325e749859b20c532563bb8fe8850333dc64f8cf1192a0a0464b4e378b6232ba70ec3a11e1a3b8a709c5b10b260fac8c187d90fc2021c6c687d7040e174406384cb0231382e2d787189c0b1f843eb83f09bc31a3c06882089bb316c45fd4dc981ca3fea6e2c59d211936fe2cd90ba9b571cc456543218d6a0c826d1c6610dfd368626f85d69b3705c47f54aa9832e149a3b2c7651551363e1d290949b1717148634d3389be177268bc4df1cc5340e18c8d03038a384a688c2e11b41343e0df8c5899ef)) (q (ReplayFast.packedGroup 6 0x2a6c1258019043e3f542ca827706260c5c0188d4b000e3f1c6a08a991da61adc133833f09ea16cc23b8f3a800f35743068277003a34d454d84830496369c34f80031a1201e468e8609174e2eac65f803900e63554003827d0cea328c0898fed1bde350431a8a990d6e367415a84f50faa077a020c4f702461a6201ccd091ab20adc7e74031803a34d454d84830006342403c8d1d008600840c18b9d194635540178eff052a35647e68cbe8053000c684801d1a6a007c0108aea803f007422a8d348007007469a8c6f08aa000c667801d1a6a095467c860918de008469482571a3a007c6a080451cde328c01887571bda38a454d85e7003200a42418d5504ee352c77f86a48063007469a80210fca186c10c4029803a34d412a8cf90c12095c68e8c6f003e35040228e6f194600842f380191aaa09dc2518684803f007469a8c6f004234a412b8d1d04aa33e401887570eb237b471487bb1536179c00c8fd50906355413b8d5d0dee3bfc6af8d5907ca007c232835a803f095c68e825519f2007469a90471946000c6678c6f1a9600a400f82b105d100c60018ccf003a34d463780211a52095c68e825519f21f9430d8cbf19c63f1c5f08d4b0c22328a001c01d1a6a31bc0108d2904ae347412a8cf9038206a43cf835f208632fc0018d411f8e352c014845103ad000e21f80028053352c637810300d9007e00e8d350042182410e827708a210242418b9d1aaa3bfc6ac802f197e095c526807b1a3a03bc02080c2803b31bc0148d510062338c00e8d4100b638aa00ec01d0052354400f8cf91a522ea401b803119c609546848043024a071c0988ba7175a2eac2248039197e014c5f08d95194601d4041801b15661d045bb90490eae1d54294852b0ed21a7c7698339067e0cec0d88709041a14547fe900908ce120c6a580ff012e02641d3826706f100e600f8cf90052354412a8d09089234a40e382ab108a03dc81d87a8806300a46a8801f19f234a40188d41109e09546844031803a00a46a8801f19f205c40e98d29038e183c01b84631c563f7c7f18da5083e004c6848d5d0a120c7c18888bd1b02059200fc0291aa200c46a084631fbe34247ed8ce3037a007c1428de2803f00740148d51006235047ef84631b4a357400f80391a96047c18d8d28807300740148d51006235047ef8d090086118c6d28d5d003e116c03787571c523f5469440318052354422480450072007c02f8d090062338c0de806f0eae1d547148da71e3e18b46ac8069197e12e46a581dd00db095c68e406984ae0b3c68e8f870bce3552018c05f1a1200740148d510072120c00f8037024a0164694801715d200c403a87571aba1da46d284671a9617dc12b8be11a3a328c6278fe080bf00740148d51089200e400f860f006e2ea45d6889f0c6a338c02f8d4b1fce119c04a84911946107c6aa85150c0639fc1438ae50f360a6431281b30d3e0ce407780f1153232fc154820d1e69017e00f80291aa2227c67184b9197e014c13c4039803a00a46a880371fc635041448d5d1a5200c6303801f15d20c6c80e402980be342401c8d41005233e409482b2805301a4014805f1a1200e46a08627086e01b480480591a5214240188ce280d3017c68480391a8201a46a580f919f201b402a85f681f3017c68480391a8212e465f8055038620fc68e4069805210dc00e84a1093e328c6aa80f919f22b940d981bd00d2338a07cc49d094200a4206805f1a12007401b806d002601640e9885f02cd01a60928037081a128424e885f19e5017e0148437003a34a4034848b1a3a33e410d820b19460a3c45e8f791aba17ec02f8ce317c203e425081132012271c06040f9886e03e47f9421b8c5200a421b801d0eaa0d7c34f88371e4e3d9c6718d5d024a0a247bc8d810bc5082e00d843715d501a6694864d05ba082c6518263003600a421b80391a82011481a8cf900da015402c8cbf19c606ec034420b8436082c01cc05d0071086e16e864d04c508666718be1197d082e694820b00da015410c420b85ba1934132406d8386347401c8d41008a189c0148437003a2ea45d6861d1a52082c6ac821b1946006c07e902d00da35541af9165106e3d9c6ae82891ef21aac3548497051a1c84166869c843735043138029086e193410d8ce308e2128401885092011086e00e8be1043332fc07b8d410c4e00a421b864d003a071c238807109420d7c14488371ece3572105c627005210dc00e81c71c7e20bc41b8da706be3c7c2608ab319c6082c65f41c38072350469481c70566094c67c4039805210dc00e84611a9600e46ac8623038634741298cf9003e3e7c41b835f0c7e32fc69481c70c362acc671820b97c2328a0e1c02908c2352c21b8b830253071c69440399a5200a42308d4b086e00740e38b831a3a094c1618cf91bee17fc00f8339208a357489e8d5515ca19546518831106e38a41af821f0c360c44671812515f500a6326801d1b4a1bfa00ecd29025235040148d5118de117c00e8d1d199e00e467c848b1f52340c6848623067235641618df6807300a46a88c6f08be007468e8ccf04a600e2094cccf18de00a46a8845f1a523dbc001406b9c1a3422013c0e70416468200ec1c319f201ac65f80291aa2333c637801d025208646a0845f1a1231bc6a8821b0506009c3208d58843731bc68480430436) (ReplayFast.packedGroup 6 0x6b207dd1211002346207cc4d701f103d61b28b6c81e703ec07a80f3020245f22a6c3db237e312229bc68f099e41ea034c2df00d104ae095851e8a5b0efc1cf8d1905be361228fc05903591466267850b8d1e2c0a27bc3bd05be281465644c18b222b4225dcd8d055f217415744b985da394a25bc73719a912d620791068917191424544b3903e2b42253c1711b15128e3718b1689331b047d0448b886a0dac02b84be89131b7c36a85f482ff0e840bf85b71579121e0c88d8a84a70eec129436d87a2171c1b687c6890b138481944798b8e444410b44638d822e6a230c5790a0205645e28d92816b1b94393872307ba38b2051c0a3016a005a22ec40d09c2472c255445183f20dec880444585561512213c0331ccd10268718016867f07e477b837d06f6029c04d833e857b215405785a52252051415e440782a63ed43da8b65080b06540e6421d855e17420afc5c7138e13f42d181e102be36441f7851f03ee1af41bd838308262f2c109807f2221057e2e384fd029a057c2028af12222005c215821c880b171c27e85a303c208446c98bdb22220e2c78d42af855e1c621f2c3b321210db65f0821286bf1a2c17181dc86b706440a981ce829714140cd814b1eb10d4e2d684c4869f134424643418312064c5b2433f981e036460d820e867703645eb42bd83f60dec06c820f17b6063415e8c1a81b303647a542e982aa07e489482e8863f30ec40f431785ca0ef461e881a85d33bdc1be80a3181e306c00b837b1a2a083a166c3db178a083a160c2e500890a6e14d8f76857b15ec021429b81b20a6a15bc72f07d50ad60b88dd48567434c157c4bb169d0ab639b879c85573ddc8158df4853703547018854853316fc75e42959c02005c20b851e80d744a40354293868a162a148c42d085e17a4005841c851b19147514287876635fc05083ef01663012142c73101890a0e1b28e1c84ff0c0c719427d86062b2213cc59f0bb1094e1718180849716746d0423d8b3a381a11dc13103a908e61d08d96843f132c2ee421d8b8e424a10dc3a91c9d086606680cb12f5082e1a3829883bb03341dd84d70b5a0af465583f106e21ebc40f41d7877e1c1c133839f0ec9072e1ea824105a60e3461b41c39b1a217475a41a988ee14da0c1c4910a32389a07cc0f90ad220f2078c0f102cf201c722416587aa439a09fc0571c71010e5b28f81010901060208042825317ec5dd412185d61b6208fc65b0446361c59085cf04da1aec2fa410f87aa0bc48734103831e44140e580d501b2380207fcbe703e103e61e484d7181503c62c8883a819f0e7c7214097802e05940b580a122b502566c084f080f30ecc0fd40738e622c92037c06f00e623ac0a0891a80e704ec09f896080df252c484813d143d01b630986690be901ae2ce85d90af61ee405790ab19ed01a63478aac80bf1b6c5a0405d873a1b42027c59f1d41011e1d88540808b0e74753404395f2326a020caed15f2122201fc4d71a9900e65e883ec8063089c7724021a0060082015ca850a2225d2014c3cb0786292a010c5a31c06364200ec0e101be005c7c8905080330d4c1a78398800f0484023873a8007000c6a8801d1a6a114c001801d000e11cc00c801d000611bc00340198032347400e8d3518de000c6a880210c4218a43118d091ab234a4161805d038e37dc21a9109153a32fc01f82908043007469a80031aa217f47968c6f004232fc02b80290056328c0948ab28057006468e8c6f000635441608edf04763422014c01d1a6a000c8068d508043000c6a8801d1a6a17f47408c6f0006354400e8d35007e04a42a64019803a001c001801908e5007e3c08212803300646848c6f003a34d4010801f106e0d7c3f28cbf00aa000c6a888311bda2ca424185fd0056333c01480ef01fa13b4651807b1cb600bc60280e68053007c00e8d3518de20dc1af8bdd1a51007e00186551aa1006600e8d35000635442fe902718de007469a80031aa2010c41788370d3e0d7c78e854d1a5632fc36b8ca2800f31bc0018d51003a34d400c800706da350200cc0031ede3542003c0071a9634a400e8d3518de00840018d510bfa18fc1498cbf19c640ac6ac86230ca619dc4188ca31bda40945f08cce800f34a400e8d3518de00840018d51000e20c441b8ded1652120c1af80191946007c65f803f0c95007e08784ea803331bc2138007803a34d40018d510bfa3a3c3298d4100063544314806a800731bc69480031a12007469a8021003e001c3d4835f15d5001e0018d09003a34d4010800700621fb2003c00719f2000c6848043003a34d401080191a8200e4671805b1bde28746a58d5d00821784300823d00523552020c01d1a6a10240158485090e333c6aa804f194500e600c8d41000e33e40018d090086007469a802106823bcc42182390c5e10241548d591f0e35542428d4b04b23f1c68e8af5197d00660018d09003a34d401080190fee00c63af8aea804f014c0138f348033000c6848ed306762a641548825000e33e435b80191aaa3e1c6ac8e2f05550066021801d1a6a008430087c9081200643ab8aea80530aa40018d0904b23e1c7598d1c803316cc671801d1a6a2e9c5d584050056333c02080350e7e01d40678d95197d001e0018d090086007469a8021174e2eac304801f080e333c01487570eaa37b4714869f1b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc016809509b71ce46a6409593ce02540b48ccd00de15642af892488af295c50d8e4512b9112e26c864a888b13f439c84278db611121a3c347084e10f442844279a76115c63343479a5a34c42258c64847f1b6c39c404d99b614a4001854b1bee34040268633068e1b3442987ab047d091e3aa80a5002d04de09b888710ee04ec45a409589b629ca02ec55f123900b61d9805d012a00b42d1882b02aa07f405086791b15053638682691d8102ce1d9801719a205440fe402d812a017401681971552091c059402d812a101404a805d0db6279c2e2870d076607840168c410166062c6688d810bf2395c33c865101d20f740a1869301760b1c33f8dc2805b00b40af409580ba02540a6428f899e235a105cbf30eca11aa0a6c02d0f7502ee2f485ed0bd60c3c683402d80ba0ecc01685a31056362c04a81550cf202840fe40959b161b6c2e284fd0a8a016c2d18c5b10560ecc04a814d012d02561d983ee80f316c48bd403f89da00fa016c05d0db60ecc2e6802d00f2065405d407980ba1b6c016854b0166015c00584271c1a1ea42e68277012a360400180790ce2135c20d828f19b634046348d2f19ea18cc304820a884f017436d83b30b9a310405980bb8316334405d81f482d737dc13040bb831633444f385c502a219e472b8d810ca203a40a184ed058e2dea059c6db0b8a1ea42a485050f5d00b602e86db076617343ad8d810166135c274816b005a07d466690111a5e02ec634402d9b0217145978d2f005a016c79f8e0f1c1100b6634800304ee151469c85710daa3b8403c83110fe22f847148671005a1ed20b5c6db000636042e287a90a92152c66d80790daa3834808877d1a0234bc1a38c69037a115448640b39b02017436d85c507661e3c0b581f507de02cc2b885451bca109c3ea426b843232da0b5c5c50db6141c6c0812502d6389c01b826b0842382432e842b08e105ae2e286db0a0e0494235805b034e3344135816b001a37223c7cd811c69141e2a485070da91d6e02e86db0b8a2d043ad87d30ea2068479f878e8fa71f242a5475b80ba0ecc76587510fa607d234dcefd0eb61a6a3e9c05d0db617142e68ecb0fa62bdc6c08de5051200dc3eacfe30dfd1f4e3a8878f8f1e15123e4cb41205612fa3dac28f19e91e7e1718902810719b404184808e170984804846e8dd71364540426b87b21bac1d981e11d763e147e8826b034a067400b470989b2294a382c5191161184e5aa88ac80bb01743098d8102be20ac3cf88d10abe21ea327d19b0967383455443ff877e207c41487f30fc60ada0afc8dd0ab2234202ec61311d201743098d812312057c25988c9077e193c46b889b11720e741ff83eb06c2230c0cb90eb16aa22ca1ffc5af07fd08766c6885d0fae0872327c6c70dc620cc43487e311721c8446144b38b5e01743098d812312193c3828c410e1215c42b788d71136227425947058b5e4624363883310ce1f5c56888d68c9f01743098d812312078444887051bfe193a382c6131b021c2c3638c410e121ea40b8870482bf377c02ec61311d21f2462d882b0b46184c6c091890766057c73283ef012e10ac3da854b02e20694382887b113622e402e88c287ff0ffc56847059122231445d84cf0e091ed662d86c70dc61ed20afc15f0f911ed68c4870b077e20cc43487e30f691c2e2d788c511760f143858ad08f93184c3dd47bd90fa156c46f47bb90f6156c46e45078a961ea4215850700f11ed643d8b3d11711ebe66880788f3f1e7c56247098766054c7da87088f5315c47dc479fa13e2ffa3c7c57100f11e061c68b0c8edf19f43de47558eaa005a3b6c3bf18211da613482eb0539159627784ab0aca12ba3b2c4212012183c30a876e864700041914763877e0f244f6475181421d4232cc6590cba17d23adc30f183d1d6688b8b328eaf13f48018489082a47223aace571e6d1d4605991108e8715cc042474184d20bac1d98e468dcb09a41758dbb0e463b543724727832e3eea391c2eb044643c2390c39d16f119e60ca86788e1333440fe46e58142005a36bc59115051b561d985710a0a01e41f780b302d51aae545855914e90c7e2d8831f0ba1184e6c085cd09da184a354c3871d8a395a352c5c707b6364c109819b17891a7e2c7859113311a0e27e85a10d051a662fa86878d3a2cca33cc18b002d19de26788d88ceb0f1c0688536880b3aec20246699cae0e62327c8a7078e0344327440582a63ed43da80a1080a005a333c3c90a6d194e45485c707a2084c0cd87c707a23b141d980e717e2003404b8e508ca30284042857300f1141e05085068c9f229c465853711891936347907a8c9716c43a88dd88c8f3774275463f84824262317c4df081a11aa095c12b05a118a62c98cfc81ff0e8407f462789da032c0478c9d0bfe32da312c3bd1879188e414839d16f9188632386ee8c370f6c13483b30bf2007c1668bc518363b346c9401f830e051400f46138e7200fa308c3a503e1183639780f88c0f17b47a946018b3a174c26f82928bff02f472d408181022e3c2c545fd82b2073a2fdc18f0dba43aa2fcc3b322a517de1f8878f1ee9179e7918700897b12f433c45e39c8243e201dc40f007517863878e3c850f167c14345cf87524322020c04115d916ce0de8ce48adb40445978dce8ac72f147e940cf85ca033a0d6cbf91b66) (q (ReplayFast.packedGroup 6 0x9dc6ad8b330cb212f46a940b9875e36da041c04d003201741ed9101041500f6041802d826a1c3400c804d07ba2fe42e2805d005a2ef45dc86db167600f41818c1c807b1afc00185cd01722ed437f806f007a13bc307860b0ae22c6205cc6bf0462000c13483af007a19f41528d87016e0b1c12380950172305201ec5ad046246ec13b85cd09da0a3c2e88d4919ea208441487770fc600f430a860b1a5e35142868ae0807b09a41d782a51b0e021c16e82c3233a0dbc68083431109009e2e688cf1b710066013804d0b9a006401e8739175e2ec40798739047e3b9c1f0423f84462ef41d783270dbe08fc3b7826d054a029405b867903a50c9e37e87010d7e196c5b8832703a903ce0798687047d00f600c8027009a01742e68739041603a4660886f0ab6157c01e84990f7a184c44b420b884e1eea00cc027009a00647da89e701d2438c0afc24702ae075200cc04d0db617143868027075e057c27e84270d82362c04a8f09103a053c00c415f80ba1eea013c05d041617340268027088a01742098c4b02bd111613e8738882701342e684ed044619840b58470804f01741058413004e00b402e91bb0b9a1ce46c58171051e16b42e8881f1b1a35dc44c4413804e00b402e91bb0b9a03a4276828f0b5a32dc2e8889710de207c2ad8d8d195a22b2013c02701070174105402781061b6c363802d00ba46ec02685cd004e0a3c8bf87bc81070174041820b8b9a13b41478d4c810701342e68083004f009c39c4083882600b402e91bb009a0ebc2e684ed051e2e6404188d50e0a1ef2041c5c703c63ddc7658b410106169c2c5853f0415104e2e3804d00ba104c46684fd012a1b042a28de30df1104e2e385cd088a233211fc23f09121afc32f870281e73a7c28181910a961ce437e87010d7e18ec34c409589fa151402d8ebc80bb00b42098095096614148c5805d094a0e84079899b0a221ddc4d28821107512968c584a480bb173402684b3177a1b0427e85c51b161b6c5dc854509ae13b459d805b00ba2e5c11884111bfe056c70485228967013436084fd075e17343418fa11e1220742598345029e08fc39c85c51b16151402d80199cae005c70481e700322132282c5cd082613a637580e909da09aa213c5c703c61b0427e8fa11e1216848e4881d068a14543ac865c8827013404a85cd09d2104c39c84b3007d104e1ed85c709fa1c347bb8bf9178a109c2098fae89d3013404a827f005a173401391b70e7212cc4b883a10bfe00b402680950b9a009c39c84b323160fc2259c04d0d8217347d084d71b71009e13f85c703c61b0427e83af0e1a121c6c586db1eee0f7c5a085450c82009c5f88ed90f022f2204ac0950a0a164c07989a2845f3ed420441c1877e0ee44c640958a0a135c2c983f110461dd441487e310421ddc6bc919d010e02541ed82690b8e0e842c9804d075e09fc25986a51b2608bc063829d05ba0b1c1f6836f1c86042c5dc83b90382244204ac5050b260fc441487e30742013413f8095236e0fb40eec2e3141902562c983f110521f8c4108777103e1ff42d684d707421b6c04a8b410d1613a4771879f07da07741dc890089d313a41f681dd077227ba2ffc82110521ddc3f18d1b07da0b8c4ff4505805a25c2259c3db1f6a06446778bc502ae074222bc5ad08ee133c262404d809a239209bc0d122f90136026802d026e12cc2ff845712b6164c1f8881f104236343bb8e4523723fa40988fc5131e24546148f7514ae3afc5184457809a17fc27e84b3026e00b426b85ad0a0a164c1f8881f104221743fe87771c8a46e47f481311f8a245474f86c72232025451890bf08ad17fe09b84b30a0a164c1f888210eee165c52e4505805a04dc4ac44b3826e285a257c2e315dd04de026802d145604dc4b8859301e60fc441088290eee1f8c68d8d790b2e3fa43908131095e3f144788fbf130d12be4798fbf1311129667e8934826f013401681370b1a171c0f1896b231613f47d087590c661294801413794560fc441487e30e42442452340959eee031c0c886db1682152c34584230991013602688c9009a233c016804d012a46ec2d885d1103e36346bb817110521f8c410877722fa0ef409b839d0e422cf46b882dd095e35e409881cf10f512be063888501a21b8c8ac8880826f05c444183a11af2449409881b7039e21c204ac02d009a22dc04a91bb0b5a174441088290eee1f8c6bc8fe90e4204c409b886d1f7e223a09bc7210eee165c09b84fd051744644614137826e22fc0c884b31df102568dd888310fe16b42e888290fc61c848de404d89ae01342e6809500b9050e2c9895a80bb13f42778d4d0e72171436d8d8b0a8a016c79f8bb90d25013626b828b0b9a00b404a84ef1a9a1ce436d85c50e26017402681430d2a01bc2ff85710b02140c28281950ede12bc72d80b7048d01362e684ef01d201340c58195048e02dc7fd428b8b9a00b404a84ef1a9a1ce436d85c5068a1b341ee814300ba01bc14585ff8a96141c79f428b832e1ac414585ff1e0a2dea145c671172e0a2c7fd406f8a9215140ca8f3e80bb17342778169199a017403746cd8b9a13bc349c0e904d501362e684ef009a12cc2a5465d88fa4444328d12f0c671b7c3ab4609945e2a342cb89748a0f45b40e8409589ae173427785c7012a11146a644e985c6280a04ac4d70b9a) (ReplayFast.packedGroup 6 0x19da013c4d710e900662678a0d00ba006401e872d13461b6c2e280271501017602e8a0c81770d9c1ce8b3080bb02ec00c805d0dae2d544ce405d80ba02ec00c81370a16269205dc0bb01a616c41de813302be174440f88291b1a1f8c102817112061e8c59e89f10efa27aa099c0d30176171436d81370ad245dc27e8d8b02e2151421180d105cd034e00c89a2817701744fa408b8462361a02ec01914a616b42c885d1103e3634656899080970f1c02e4019803200f42788019950229940258019011602ec48285910b5a2b4441487e31422034c1df8c1104fe27aa05dc133077611fc05380ba826711fc1dd815c81170064532808b120a16442d68ad1103e20a43fe87e30692034e4d589f1073e386a045c01914ca012c04585910b5a034c568839f1d32207c41480a70ffa1f8c451834905c635d44dd408b8b2216b456888290fc6140c47e401994ca012c2c8801922ea029c884808b236e04cc48281390fc21f5c2e885af125104e659e89ea8267029c0ae80bb8b2216b428c8ad110521f8c59e8a2e811700644e78575076602b40fa9109014e078c1ef8ecb1eee159c02f819b006a00dc05d869b04d617bc088867f0081012e025808b120a25242c885ad15a220a43f188210eee2ad450889eb0d420d9413f89f08117022c1dd85910b5a146456888290fc625cc59e83a107d60d94517827f1495022e2c885191261012e025808b0b2216b456888210eee252444989aa8117461404580d3877616442d68ad11956207c41482df0ffa1f8c1a483eb06ca26e2045c3bb230a16442d68cab05be23ea025c01901de16440ff85ad08ee2b4440f882110521ff43bb87e30692017c34584c3061a012c2828903129235e48ce81390266022c069873f0ee11416496897107760e841f584cd86ca291a23fc3bb0b2216b428c8ad1104620a43ba87e308fe2cf428188a5136a0b8c13f84cc8a070eec281447f90fa11fc47f450385be206a278c72d159511fe04882e11dd50fa61e48c0a8693171c70788270d1613c20aed1090b8e029c487890b12620d841ce83010a6e3464063886310d208443e287e302e20d241f4414b873e30ca053c5c702960574053809b01b24444108415d8b8e052c0ae833b2222036423f44f1818e0c320aec3b102ba07d2274c9f505c22702266c8ff1aea26f223fcd93070e1d0c5ed427388fe09ca25ecacf05ca26a2259c0fd18c512968c280a51d35127e4c981f0812f025c47244458d5e19a2186c5ad211d088618d8220848f09a48508269102e090c59d830d048d109e305903e882715bc76343e184462dac6dd42c39e46151a04bc019012e0b0c1fe437191da156c4b4432783aa0a24237430b9fb615120ddc1bb18ad015602a8262812f025c3a28018835f06bc62b81c518c5025e04b80190b9a0c9c45480e905ee1984132822704c62c1c844880307561a741b8842b1bee31843718197099a368c18581d106121b1428d824709da37921b8c46f08e213b42508b33093e1224151854b1882062c72b4327812e0f8400c83ab05ee0dc4330826300aa420419343e1812e00642e683e0880b17a47c743e187560bdc840866104c637dc33082f708de11c427684a1189908be2c2822e86e30fd484083d11e690dbe69281c718d1025e00c8745012d0d0e0c581d0812f025c00c834306de22a4074436f85ee200c1d5836f0dee1bd432f865b0d32140c359838507e90dbe17b83ab04c601541fa908107a23cd4193434380320bdc2e684ef0ce109ae82a82a0812f00642e6809704d50c9e6fb8e730a9509ae27882f71b8e19c473c8b7a826b164449140f39dea204204bcd8101e61cb400c809721d212e42e684d709da03a43e3826a81e7360426b809718b645dc00c84b910060b0c1d5840521020fd41e880f3120604d44bd42c58dea11ba161c2f7003109b62b887a921061512126c2a30c2e0a7211fc4fd0da9025e6c08096817302e44be409780321d1404b41a5849a0694293422f8b061ac41cc4097812e1734274420b802e3344042415f8b22280209ac5b10ba2207c6c68caf185227ca079c4d70172192c066c591150102e607c89a4812f00641d585c707a222a41098ec50ea2066c7288097006a02e41348b1a8173194c00c40b5979a165a052c3a512b5020e180813b2229013622f84531905006600c88e4804f11dc068850e80330064013803da39e2992013c0a500321cb42e286db05b20e2401384fd0b421d642a280b90169009e36d85cd00321cb456580a51b0243bc2948cb905b20edc5c8868b019a135c01384ef010600f4026408394b6020c50b8aa712b1033652389a3141a086426b85ad18720b8c73b87490f2a3634555801b0f621d343ec8371057613241f38365209102e635e865f0df102960528a64804f00643968acb21de009a052c0190e5e2a5400c85cd09da135c3968acb21de1a4a041c9f51bb2264200cc01914c901760688078809b296c2ad8918804f03a4013403d93ce3ed462080e902bd00b63ba882307e1009e65b80cb019a25e200cc019005a01345de826900ba00f40418027026a12641d782a30172029411787ba8107017400c802d007a020c0268bbd004e03cc09ac67b0cfa1964244870081e710dc5de8bb104d20aa42948d57017203cc78282c505862fe468582470856350c35b87f70f562a62079c4370906))) (q (q (ReplayFast.packedGroup 6 0x24b447283e30b9a28341af81a303390d7e07c8a950aaa2a3c1af805e82972d0c0a546719886037487b8671030e2d9c2738661064e1bfa373c3bd15fd059612086dd0dce059459d865f04c51ade2e28bb90db640bc35b47618e5a3934118461583c61c341ef80c50d4e3ddc30a8eca8eb7098c12d865f22811d6618083c122461f0a3abc1d51ef21c0a14ac5a105291d5676c85e91ba50f661ec86dd0ea306248394743881a32ec23d84ad1f7a0d22097c37d025d1d06007800b03611cfe8018da28e5f04447bb46158596451a026c72f009a1852397c44d08b2116c6424729806e1072076c00d01d91c4e0928e4a8e0b06240e940d9a2063ed406c469b8746099c34d46f981ae442a376c3090292426a375c473117a099236fc4cb022d1b5e883805b08d51b5613d87cc8d9b0dac37f46c389c2103488346b79f4201ba359c7b31d191ac61c6830718a1061623b868f03091a6e347891686770bcc82b420b815a036419d818d041513d61d985f9015a07d433881450a6d07de0a881f6830b1c1c27a87cf03091a661df8d9e8d27306c0e940ff8b3203fa343c69d1d5919fe32f822704c90d0677b81550682073a08fc2f9023d19de1778241226a19dc090467d87b242e208fc11f160d09ae33481d4845b1b748b082f322b2090489a825b04d6059406b822d002d19de06d80d71996005a338c2f3022919a60a38157002d199e28b86dd205e1bf232ecb3b0e510f8617c83e0855b16fc15646538e5a4182321c5c31d960f7c3fa8dab16d1030e06181168c7f170c833462d87aa0904370909886af16f40ed870706ae22720e1c3bf0f0a1ddc0e18c268c270dfc1378b86885b184c21642bf91260afc3c246238d960d2a0ebc2df06c20c040eb4617979a224a0bfc36102fd18566b784551911184e5e986411c1a0b522ffc4730c7611aa039c6db00e50c761d7831c86eb07840a6830906e917d61b38a2a8be31b745a0884d0c860c0c0f183d90e1a1e922f7c367073a0f9a2c2c0d9022915a628189e08a3f0b8c472432986522b6228dc3df025612fa287c3df03c61c341348bf905de03746d984bf0a3e0b42286c5c907be2fb47bb45058aaa057a116c22d1675012e267804a89e70b8c507448f873e27921bac741178a048218ec2230ed10c363658a4685931d0400e8120856f00640cec555151d05760df8d2681eb143444940cf8dc60f540f083b102ba0c0c5de8fbb034a1fa42fa819d17d63d347d88017066209bc13f402d877a0e7c07a40199502002601680090b8e006436782e6805b24b42e68009005a033c0d1c72d159608c2067c5cd003200242e386cf09da00b458785c70d9e239404b89e101221cb41ed80c105e2068c1fd8a4719520d8c515402d925a00b400c800917721a2c7bb80c70b5a1414260402d899e0b2418680090b22033c016850f073e239c1728bdf149100b62c88827018e143c47382e5012200b408440cf85920c342c885af0ba220a43f1831d06ea0e7c06782b706ca23021abc4f30fa10b2618682e7091d068e0d18b2c8437086c1648356891f00642478b0f14c9123e18688e506ea25c487e85af15290dd6186809713c10c768848008861b00242e386cf00310ad62d68623098105d60ba88fa801300244964175912623b2004c0090e5a006487780090b9a05d4118427193c61cbc4e0417580121cb482780188013268c0048591003216c40ba84d90ba2207c3fe8bb90d16032c186400993460ad417382b504e2006404b88e70b2216c400485d084e316c42c885d1103e36348208175856a23920b9c24104c1019612086d905aa09c428d8f4e80130aa426c85b110461dd441087f9103e1ff46c6859113c611dc5a380cb20f2115c04883750406041c316848f0ec205d40b98065063a210400444f187aa393a15ac01909e21cb487784f1056a00f2278c4f1134514de06b80db002d13c62d884c10a6e16c427845378b62130429b8019103e36346bb81711659159e179854b848241ba29bc2b514c906e61d08537037244943c281bf180d14de6bc83a10372071489242b580320f3c17a8add0569146e3768696856b006428d89a312e20bd41e78803152a16c439683fb14563fa43c28d8d195e3fac15a8a468a37006417a89a310062a544b885b1079e146c6c6871b195e0e346188a468a3716443c28ab5112628ac25c89e089e3207c6c684f087d3031c3334019941a006440183e9152914662d88ac687d32a041f480190a32025c1e487070e5a24b447289e11602099c4d1855f14e6377462390e90dc625c452381d911260e9c2ad87850f9a2a2418086c1145514661f4872d20b60062288c3c90e0e458a1f4c3e915010ad67cb86e305690fa62678a0d00320fa44018a948a1f025c4f1450d900e1302285c68f1349141640f87fd061913c66578a4684671b0c0b1823289d30bf46c442c38586151225ec92f0ab62a2a1f4c59107d111fe2d684c088bb136443c420b9cae082a1f5c72f22fd0ade1df82b682ff0f0c0bf43498b4211720dcc59303710ca627480ef09790c36267830c8647135c4674083874a020a173c4d7051d09fe194832284d70f5431f421b879a086a118c03d152502961ce80a483830ef40e0415f812e2a3a090c269024105761ea85f082730ef455e413387760efc1de897e81a70eec1de897a80330064540405d89ae) (ReplayFast.packedGroup 6 0xf6c79881a1033611e4155cb670ec9086e1c6837f1fe906ee3108700836b103c23785430e0106b618881f90b9a06b4181819f0d1206d439c85c91eee2134167867c836b0c0c1ed81e307521fa45f58a971fea0cc467980010436083a0d6c31103f206ec7bb8adb0b9a06b437a86610cbe20b400182ab09de0c8c1678b3b1a4a340469c8bbd14da1d720d6c1bb062207e47658f7701be06b4163805f151e3b746ca81af06b506b618881f90b923b2c58a870d15b608540d68f771e5609941318229059e1a945a080d909ba06d459141ad87b6078c04b81ac8f5f1afc35d86f10f5d06ee18881f90b9a308439c41b785da1ce20dac5cd178613bc19184f91a2637044894129836a04a40db81ba8253338466e8cd918b204a466347bd89ae23923ddc3a70b2607ba3d5c2e716a50b566fc87ab05a9117615b81351916047e2e8811f1041009e22e80268a370e34181851a8f6b0e341838b3b05a51ece1d483db07e904ae1c6812a8f5f2cec5a047ab85a237346e586411f291e9606e83db03c60bbc13483af166a02c45ba8b628ccb19947de477185de09a41d7915e81b3016c06c476584de3cda377c4fd1fc91aa687f89e28d0317b42f486ee8cd719ac3404637951a3a2c52046178cc209920fcc00902eb1554496411f8eee05d2004ca8f023e07e42418009141a0e2431b872d0d521d9420389710c2e27823b2c8e516022782354d077012d086610c88e4893305c40e941f989320e2408f8a0d0c6e07e431ec72d20b507e654080970b623e8c4728bfb13c21e443bb81f88c6f047c1c48a0d10062d5454a44a3840a32bc0b884a3148d126600c892d0abe1de424c8a7289d32f840e943898056268a1c2c1310ec90b0e87f8934826f37dc161411f941a00ac08f8a8f0e5a04dc4d1803d065f2a045c8868b0a3104de396803d0e1a1b6c2e282d917220e141bd83890d161dc43bd89a314ca04dc4b887790b121c0435f86371db232b43c88777233a35e40438131065e08a4330841f185a01ba09bc779080e025c5678aad13c1047e5478a0d0056299408f8019134618f4354918b07761e9416e813709d22d5a3d2c56912e11aa60158a0d023e299431e86a913451e8e4b4855912c51aa68c2918b00320eec3c085691ae2133c4b2463d9346006420386a88ad30e8474383ed02621f646c6883503a1047e0158a0d14ca268c3d18bbd0d5215a45e887a505ba047c8578b070c7a1dba3d2c3bb07da0e844b8456997a215a23d1c02b141a29944d18c5b0d52101c3bc477b8b1e2a22354c5b10776025c06882071b1a1f642b4468396aa299a2f8ce690dfd0e7e1cf8be28b4f031c08c44e98cc22c1a25dc2e5011a3112257c5b1097500ae0158a0c87d30fa488141f58e663b42093c1e30bf20ecc00f8cc91d8a3d94354844503ea0e645a08efd024d00ae0158a2a81b3122c7bf8b40805703640158f2b14c908ae115918c82eb05d4490438f8b4e0e3a06cc02b095e17c406c83d109d1036606c8da914c117c62f88a9511ca0f44866872d01f117c601585f114cd185652d846388c6293a2f8c03d0ef512be01584af0be225c430a8deb056e1a0a30ac919056e011c4ac45f1895e00ac2f8872d1d8600ac257803d0be317c430a877b81f2231a30aca670be30ea42f8892f11da14ac43c89c7151e185407d854f123d18564e38d811582153c47c44b1896215e45f845f187520adc2f88615138e0db454780f90aa2236a30ac5f101f222222f8c2b7075206741b689728a5700641b6c5a51eba0db40fd44af895e1cb4761803c898711dc3bd852b098512be01584af0be224b213ac58704e917c6532859307a20ea434e83f505f62a543478d191a4e21840e2877703de0e9c4f044af91ca24b472a83e58a0a27821adc54f12490a0e1da861484170f944e785f9028a15cc105402b805628aa053c3af06b500ae506802b095e17241ef80a71eee3b1406a826a814f1e7c0538d8112e20dc42f885c90e1a078c36d805f0ee224b42e683e303460eec52382831511029e053879f856e24b2053c3e30b9a029c3bec1a306e3067449640a7808e1df405388ef0aaa25ba053c77d03c61c342e4805f0db61dc405383708f1f0b7c49f477d8efa0eec3c08e870262249c3608b11125a15542af8a708f030b7c4f0477d83c61c342e486db00be1dc43bcca890ab624b23b8ce310932025479f87b6833306647b4452d8a5a24fa257c3e3007a12ba3b4c96d0a9e25a2257c4af15291b8636086878a02053c784468391de029c306c9c7124d12be1f185cd0e721a1a06cc0d902ae379a247c2ff0652347a015c02b14190d7e1d781e307ae0c0c55f8c1d183e1b82015c02b14550d6e360913321161c0c37e83070c7100ae1af802b02be088c0ad82718a9e2a22015c8e514560b8c1dd835f07c6173401582ff04e21cb43b080c517aa291c4f0868b073e099c7bb8b89170a343467d80c70ef109c686e9185095e1f6c3bb89e103f343e44b8402b86be1834015827106b60ec454781f90a9e2a32138c3e304e239544ba402b8c1a123c17183bb0d0600ac1ad83b1151e07e48bb85ab195613642a78a7c8057461425787db0eee00aa341c60d1f46461425787db0eee1a0c547854f12ea164c6be8d790aa6276c0988b3913991a0e8c284af0fc21f5c341896b07e10586360816117911d963608e1886bf)) (q (ReplayFast.packedGroup 6 0xfc44634333877e1c1c1d081d9103e2084414885d0eee1f8c41981f10d42206c19e86d4858725d416189408657381439043258322164c7a28786863f3d147434305900a360c39042d791522a3a07ac03b01ea26ba161c88b15822522155c3610d310a9e49c83e912790a8e2a78a8e84ff063c0e9427d8f1e251a12acd19128d08ce4028a46807708cc188803b071108ce01690dd062200ec50683c7005a00242d5823304aa153c13e8969223605c41028d8d0fb2140c4ac427d862200ec0048a0d078e00b42d5852904fa446c0b882051b1a1f642818a6484fb0f1c13f8a6084ab3cac119825504fa00ec50689750a5a256a13ec3110076002450683c7005a16ac13e827f85be140c74387d90262363458f820484fb00ec3418a0c84ab0c4401d800904aa153c01683a9060644cc5444255862200ec004854f005a36a431b4233862200ec004802d1b5208ca122c5e317e900ee0168da9007508a641c88e484373a2c523403b805a437401d41b78b1e27620dac99f0a9e26820cdc5b10b260ffc2e883bd095d051e32f8b148077278401d8147134500ee4b8819b12d6086c0da8a890a9e156401683a70b6229944728a8f152a29cc1de8fb5036e291c1ff84c10ba22a04257812b0f0a1f648da91af1036021c09882dd0076074411486788437066c85e88e4836b2a242a7855914e606d454741a1a16a07ba0cdc1a112d6086c0cd893b0a9e156449e8937036a30a44a1419b8c5208ac0cd8a8f0467153c4ec419b805a200c13e819a845730a44f1421ba1fe086c3b481b50f45086e0d090ff12d6085e6148972834306840a382c2837707041f641b78dc61c9a0dacbbd0db62ee45da8b3a8343051c4bb419fa1fe254a0cdc5f7136d055e26b831e828f00b42e683db028e440456d8b491886063417981ad086a075433486f91f0619c20a3c02d028e053c7bb41358d7604d20a7c0df01c209aa0a3c02d07b630840f185cd03aa074c0a3815718362f141378d930afa053c0ccc739188e0d6a0a7c32b054d04a66c9826f1ce9033e1328261158606ea05bca41100a2a32045c66103a61b345e1402d925a0066016831103f2033c396814f056e022c00c8dff0afe3d8c01e408b804e00f200cc02d056e006404b81ab019e1cb4016814f0032057c18881f9007a268c1ee87a102f22d6417583dd0e1a2fe41348129016e18c434a808b1765053e067872d005a0c4483581f8819f00b418881f9056e033c28280278e1a0f745fc83af05de02c40138f6b029904a61ee83af04d23dac151824d053a05345ba876f0f6a0c9413f8e1f04aa04a2013c3af04d20bbc058812b0ee20a8c1268027002d022e3b7808a819f00b418881f90972173439c8c230b9a0c440fc802d09721ce400c8199019e14a40bc81ab19c9033e016815f005a0c440fc82ef04d20adc0588dba805b1e7c18881f9029e00b439680cf007a271c8778926819f00b40a7872d07620c4486481f8805b24b4016860d029d00b60a7819b03320c440fc80cf0b622994523802d13c1066e496819d029e37ac0cc880318b61dec2ad84bd1852236a0a7c31103f2053c39685cf007a43bc1b8414f925a053c0cc8971037229920ccc0191345053e496819d1e562a5400c89a3079616c44b889e109461e443bb8b130f760e14544403b8256138408c80db0076005a095c26f01ae11f404f8084823f138465d402781b61ac200cc79f062207e400c872d004e3c4c00c8027062207e4178803c804f1de42d080190e5a1b0418881f907b617341fd803d0ec203143d08b3b023e10547bb8bc50a02464a00cc31103f20684013819905d600642e6812b0a1e2cd40f18dff07b60ebc1348b751bae12e43608848825700640f18dff0d8204ac07080df029e20ac5db414f875e09a48d1915f029d04ae00c81e31bfe1b040954199862207e401381e31bfe068436083db023e06640cd86e11789066e3d286c107b617347bb8d93036e15e47cc835a83330c440fc80270f4a068404b83db0d82078c6ff811f029f0ebc13483db03c604ac06f80e1178a46047b480011c2104ae1ed820f02562aba08fc5a1082e058c6f885251dba3ae2013c0270342271c2074027862207e401382f3062207e40d08027023e037436083db0b9a066c0cc814f097e146c5ae819f018a1e847788b3a833f0f6c36080dd0336067c3708016833f29645c9822b16761c7472e414f87b61b0406e819b0332047c85e8739029e0e34182812b05a2085c121857b002e2d9c042414f87b61b0406e819b0332047c0cf814f066a0ccc1bf82d105ae095426e419f81ba067c52c81b4833f0f6c0f187e906660cc413f826f048a005a0ccc0dd060606640cf81b58556005a0cdc5a1082e058c119821b08f2149427f8c50823f1bbc0cd4027836a006415b8027151e16ac08f89c7034106d60d086c1062207e42e681b5066e150a0dac1b506220bc40fc44dd9f061bea0dac1b509b9150e2a187390d0e32f226ec31103f206842e684dd0a861ce43708cbc8a8730341ad44dd8d82207223cc41702c63dc47ee445d899602241914245972606b434b41358d7e091208fc2b7026a047a207c5ad08b909163d78b3b018906d618887b303f106b6122865b04c506863cf81ad062207e40d0835b124e19841ed85c70d4a06d4109435b8b9a13bc1918d4c83432cac493419b81ba) (ReplayFast.packedGroup 6 0x1f67bb803e80f700fc03d83a701ba17340f1870d0b920f7c7628ecb030e017427f85810e660cf4778816f17e2429203dc3a701ba00fc2e483df00fa121c03d407d9dee04bc5f8407b807e03741d3807b00fa132c191840d08e620b4379846d174501f603d83a701ba00fc03e8b4109960f7c191875517b22d2a03ecb4107be40bc03e8322819f30b46fe407b819e00fc03d803b076a037476583df0e1a078c1a88bee819f00fc03d848b00760ed406e803f07be172438683a70b9a3b2c2d081e3031a061c1a8805d0fd20e642c0826f1c02306c20b85230de63ef48a184a880f7037401f8a8f074e00ec2e680cf16820ed41ef870d03c61d5417f83291dfa040c09484bf00f6432c5f9830f1d120d74852824908f61cfa094c18f2029040e1cc82751f1a4292067c03f16820e9c817814b238101ee3e484ef1ac6359c29c8ce880bb16842c5847d052900fe01f82d7074e00fc54785c703223af4228810300ba01ec26b918b0d8e1b8c1f591ad078a067c4db407b820603741478103074e00fc06e8a8f0b8e064475e86c709fa151c211805d0b5e440c06391010f1a0edc38b88650e9a132434784571155017606e8103007e2a3c1d3805d08a2033c2d6807b1285033e01f8a8f074e114406790ff12e9040e1d3803f151e16840f185c7032213f42a38ebd0ca21c4423d853c819f0374473408186020d84735407b8b2600ec45289d5136a059c2e8403f81ba0e9c2e6807b019e257c39c803f0101033e03d80dd05ce173427680c10b5625c404090fd193a023c4e9408181ba239203dc3a705d201ec07a407d881a168458884610a3901ee19c83a700764714067807b21e601f4206866104c237dc237407d80f6037409483d1019e2f6401585cd074e471408185930672168401d84ef0646066403e8f5b039e3a248cf407da38a43cc2778cf5068a1af41d283d10a52078c0c38c1b19ce4064040808700fa07cc1fe83190de235ac2978d68810316840f181cd09560834289407d874a021c03e81f307320c641f98d6c80f7040c067802b01ba04a41e883a70b2601ec10981cf0af204c48e4840d0646075a03dc0cf0056037409483d117b20e9c8e281030b2614a40c68c1b0102397c1c1807b081a2c4409891070996075e0cc91b881170dac162407b874a164c2d081e300761734277832322aa33d40cc81d7041a01ec2b282211a9102061d380dd0252471460d83d1019e2f6401581030b420204206808b09621472040c3a507a2164c19c85a103c600ec2e6834509de0c8c8aa8d7307e606640eb820d0101075e6c985791e124724098841503e6021c0e641998b2616ac87d40cf8b9a0e9c09491c507a20ce4294803b0292061c60d8bc50eca364c043857903321ae487982f107fa1bdc0674199874e040c2c985ab01ba3c248e48131081a0c8c17881d71cbd04a606e85cd0e72123c1d383db0252083c07080df1c02073a094c03b074e06641da8339238a04a20ccc0dd0b9a06620ebc39b21f607ca081c0dd02060b0a0e6d0a50cd63cda081c5cd074e03740e691c507b6040c19c85a10a5200ec0e981d5031a061c60d8bc50eca11f46c9857903ae1ae48798afb03ee12a42778661019d07de178866483af00ec8e488bd081a12841919068839b0e9c19c803b039a0ed40eb814902530f6c0f1818718362f1480c812883af47141d341cd874e052c0eb8149859a05240e641d7874e052c1ed80dd0206061c60d8bc50eca364c22e8579239210342508d2506c2154c4aa414b82b2105c29141038076253a06ec0dd1eee03541ef85c91d8a459c1d340dd81ba03d613f8a4681bb040c0fb8a9501ba128c0a585af01ea0d8419289dc82970e9c19f893d16560a9c15e40dd820607dc54a85af01ea0f141d3814b03b203740eb82a90a22218438b86c7202e2a3a154cddf1411075e19c85cd16560b5452f40dd8b2607641e285af06c20c940eb918310d60ccc04389fd0ba2037436f414b83ee0e9c19f8479020607dc54a85af01ea0e9c1b082a902960af2154c33f05510af619f8ddf12890aa6595896c81eb0e9c19f803b00562cac4a680f5144507de08183a7067e07dc54a880510c221943a682a91282274c34784cf0b56130a154c3a7067e07dc1e082a900560c0454a880510c21c1c89181d912e107de15e8a0d03ee0c0436583a70b560f6c62180dd02e206341a6823722ce09bc17982d083ef201443387d710c21ddc2d58103007600ac0fb8385098226b21c2c94f1126289215ec529070a0af41c4827f13e50e265a48a48857b284419c81030b9a0b5415e89c5056a275215ec1f712e60ce42e682d5057a299c3ed872085ab310c0c680dd07b60bd472f82d5023604541bf86711f06437a15ec77711262a0a081c3a702060e9c1fd83e900560af41ff840f07123464430847903b2128c2888a45115228d2251c9df1152270a23cc95b115225ba1c4c3891521103e01d8e99236e1e047118a9487ff0e9c1f483fb00560af454a8a47100a21844b881d90a2227821fdc3e914190aae1ce82aa87d31b3c621812b0af206340c38294874f2a246ef82a2825f44a409781870ac6306a097c3db059a084c0a2801f0af204ba1c4c8a914d10e1601d8a2e86e3438c051435b899e274a0fbc6cf188603742b7857b031a061c5b2804303ee005a19ec73322710cde01d89b0866b)))) (q (q (q (ReplayFast.packedGroup 6 0x5600a804280d7138c035416580522782070c5b101c223a203cc40d039e11ac6478472805300a487f816511ca01e40d080292186059c17a83c7141905960d0802902ce0f2c54a402980f200a44af8970807f366400b40298052275c0b2858f005201e401f8ad3031208ac45041898052059401f807915a60eb46f590cf13a2278c33a89a8807f05940148079007e079c4508c2b13c500fe0b28079007e00ec0e6880307a61ccc1fc839b031107360148165066e24fc2cb87851b1a279424c8fea82cb0594014ca8900f2073456981a10b1e00a44728c291529073603c81e7039a43fc0d081cd0b1e085a0e6c079039a079e40182a2839b00ec01481a1116e16c42c788e9111203842cb41b5861e2e2a04dc4e903a900a603c8029075a37ac01f8ad3219e026c545899f14f219d4501409b805201e40ea8151028a0eb48678ad30076153c54a81a1039a1024773809b1bd215c42b781370369073603c8deb14fe19d450341b585fa1d6a0b3c5b103aa074c098817123861eea014ca89034206d40b3807910063b9c0e9817112e200a42d891c30b2d06d60da8167074600fc01d818992d61da42d881cd03aa074c0988171031205b401781ef0f0a1ddc6c688210406174406386de836b00fc0da41d7942a28a47458a2e839b07548b681d3036f04940d8407980f2299206bc59119f901e603c81a10b2216c426785d1103e363441a81d28097164402540799502299403c89e0815f06dc67e407983420c5c03c88e480f70f7436e8c7280f3299403d8541073602bc3dc81a10b620ef406b81b703ae031c10380791b1a132c3ec83ed05ba047206bc541073621540a29129015e1ee41de85b1039a1dec0eb80c7040e36343ec80d683af045c2658cab05ba04520e6c537022e132c08a82dd0ef635c2081c3cb078e27e203dc07b14c902262c8844a80f7022408185b100f6031c1de82070f2205be3bb823b1af102260448165807e25da044c089020600fc0e64089820601ec0d080890b62031c1de82070f22164c8be835b02971ddc4498a80811316c406383bd040e36343ec808901ae02241de83a10b62031c1038d8d0fb20fb43c089aa81af140c50640898b62031c1de82070f221ddc6bc81310b2636343ec8d1522fa035c04485930eee46740438d790262132c01d89b10b2e1c844eb8f57082e005c0cc89ba81130ef42d880c7040e36343ec87910eee164c3cb917d0b2646741de83a107da09ec16e8ddb1af207640a58721062a0de438384cb02ca05bc04484d314e9052e265803b09a6052c510419983121bb2081c07b018e00ec0cc81030b620ef41038d8d0fb2253c1ce83ed127e0b944444199820616c403d80c7077a081c3cb88671b1a1f6401d894f073a1c841f6827d033208b45234199877a0fb413e82dd148e25cc869868b0395064609785d081c31e143bb80e1196101ee03d8191033225640c8c07b0322075c31488e483af00fc4bb81cda1fe22620c8c191020506664e090ff118d064649f8317111104a68be8d7105622c0a03dc07b14c903760c981d080f727840d0807b09ee283203eca7516aa27ea02ec1e700b901ee0d08129007601ec06e807d136227440c889dd0332278c75f82b51371066601d89b1033226e40cb833a832300ec4d8855302fe272c2b389b880fb01f40c881cd03ae291c75f8a8e83af0e841de85b106c204e443581711b1629fa0e6c19103ee291c0e681d7086e193a0e6c3bd14fe073454841f7877a0d840cc886b150501f601d855300fa05fc0fb8a7283af075c0fbc567148d075e1de8a6b14ea28e40e6d16b05ba0afa03eca251442224c3c28d8d0ace01f206ec07b034200ec49f894f12ca037423f407b92e2068409481d700f60734547407b8256059c0bf81f709c21d0c52380ab0dba01ea0fbc55314e5075e09581d703ee073c54741f783ae059c54a8199151e193c52341d78aa629cc20684e11bc9073e20684e11f8a11ac2158e00839b13f435b41a1807e268a0cfc3c701a2134c03c4129825229920cdc593077a16c40cd85968097012c506419b8f0a1ddc6c68821055e17420ccc3a10e42066c3ec4191807604bc23f8a24825304a44b881670322275c2c983bd0b6200ec2cb81410ab21ddc743882105ba1744265814b13950646094897102ce06440cc83bd09ee280c0cf8d8d0fb2206c39082dd02c9067e27b8a0307420ef46bb8171033e0b7419d8e1306c228fa0cfc3bd1aee05c418f4199825225c40b381911516164c1de85b109ee280c0cc87d9043a1f820ccc3bd10361c8416e8a3f186e0e3436c41918b260ef42d8859702821e143bb8e870fb6208416e82df0e4217440c88a0d02cb059452341918b623634103885d03223f5c50741918b623634103885d1fae05be35585671491059e01d8a2a82971984375412f8742164c40f88211b1a1ddc0d08d7681bb0ef440f88291b1a1f8c6bb8721103605c406e4129807e00ec4c08103133e165c2ac87770fb625dc09487211316159c4cb41298a0625ea081c03f126503866c6885d0565037613e833b148d01f658e8a1280f745841ea8751002d00fe01f807d01ba01ec2e684ed05ce1ccc6a6407d807e0f7c2e480dd074e01f426380dd00f60b9c03d80dd018201f401f85cd09da0bfc1948ca711ca3ddc06389711c4a216c4e8407d80fa03841d380df22cd) (ReplayFast.packedGroup 6 0x8d474284ef064634046a38cf51a4a34e464e86031cfe0c6401280510c6a1e6c39d8d9d06260c6c27d812303bd05066ec80c9078e1aca097cad31be6200c547812d0e5a04bc4f089a312e243e43c2854f1b1a2a2458e8667148d04be4018a8f025a27844d18971048a2832096c05d11c902d626c899a81630bdc42540a98fba2c2c2d5836101521f743ec85310ea502a61ce8fca80bb18f4054872d0b9a08c454790ef00ba0024515405d8b9a02a454781a3134616c4118872d05b20dec65c8a470db61714058805d125a32bc2ad8791025e2a2202ec0b10e5a173411880a9151e02d416c837b1972291c02e8541151225c467f86b50b1102c639685cd046202a454790ef0162283205ac5cd01522a3c0d189a30b6208c439682d906f632e452386db0b8a04b405a892d195e156c3c88a5b025f1ddc6c580951fd238245518970816b04b439685cd046202a454790ef13ea0b641bd81a31346017452d8541016a25c2096c72d0b9a08c40548a8f21de27d4058c1a3065e268a054c72d01524734058803c8233006450b40b1816202a4396811904e228ac08fc3dd1576056c3d086910c3a197208cc02d145502c6054872d239a02a439680b1148e03563338270816302a456d89a301620e942c99173163a1e443bb81f1010e035454085530231035658e87950e9a02a439685ab099e29941a586c70a5e11dc5668724816302644b840a98e5a416c0ba85cd04621cb405480d50ec2145c4d1868b141a146454080b1023d0356054809912e21cb406a89a3148e2c743c887770aa629946bc8a7302620be433081d10bce41ba06ac5cd046217247bb83df1d8a03542a79167151102a604c85cd04621cb405489e1025a145c34589a314ca2adc506412d93c2026439685cd046202a44d189710b26291c58e87910eee127c4498087023e2a02094caad1419047e2a9854f02332a2408f8a72815302a4015405780ae0452054c311050502660ba854f151201f60aa81d480f3009c496407781a245e2036c02711e9012e0c4892280731e7c013c165000e0bec1d583f5076e012c2c985ad004e07540e9813102e208143c88d8d0eee207c0f6820d0ba1009e0b2800705f6430c1d590cf1cbe0fd41db804b0b26008c1058783134d008e285897a800f2994054804b02ca008c01c84830162001c013816f099601b43c887771af201c609884cb005240cc5448141145501b617783bd0b62169c103402989a629ca003c023015200e424183bd00960e842d88593005203bc0038029009602a401180390906059404c84cb01620ef42d8806d0232031c10387910eee35e40988a8902820f84515406d815200a402580230072120c0b28099099602c4506806d0b26067c539403982ca00e4177819109962d5c330889520de01f41218471086a1b6c5dc902f0dfd00e6025807105ba28341de83a1007101c603c821d00f2132c5ab866120de11c46fc8ebf1bed008e05483bd009616c40ff816500521734038802305de01dc24180b10e72026426581290232031c10387910eee35e409881d1025e02c4177811901b63dac0958269075e073c7db829d002e19e4000812d0b96125c883412f83d21824544819b145504a60b282ef0052012c241809901621aac2658119018e036c55c86c70e02378c6438a72813316c42c9812880ef059401182ef00e202a42d8804b0b2601dc09785d1099601f203bc5cd09ce2d5c26d402380e202a41de804b074216c42c9802901de085c241818b000f0b7474383ed0fb21f6c6c687771aee081c8ce80770046001c04c418b842e062c265816501620ef42d88119018e081c3cb8867141a346454a4217877a012c03c8217043b2d5c265816500fb19fc30b8de5044a108203cc04b0b2616c42e8881f1b1a32b450640718152059403c807d05de01c4058818b099604ac27e811901b60a5470083428317120c0b7c5b10096164c0148129a2fa2b542e8881f104236343bb8d77233a35e403b8023229e001e003876680fb01e405481650b9a01c434e8b330c6604a439c87010dfa1ae480186590c760da403e412980960e842c98a0d02522a52038c0a900f205bc21b85290a1206cc07785cd0ac2203c406875f106e1ce403886550cc232320b7cb57032101e605485cd02ca05bc058818b05de04ac39c81910996087403c8118843b05941778191099610b433b8c8714ea29bc7458a38831705940b780b101520ef4025818b05ba2b54743821d026212120c5c16502de02c405481910996088420686c303160462110c0a90322087605484d300f905be05483bd0096085c0548191099605bc5ab41918b62012c2c98190842f0b742b4416f8cc2098c6fc8470823f1384036c40d0692047c25685ff0d7201b2054c0a905f20592054c9a314ca02a4025816f1041083e3b189f9078228da054c5ad0096164c0b285d10996046c08e80d501521a4a106c08709960472105c4cb099e0474058899a84071a3c4fa406f8db601bc5c8404b92e205946c084f50406012c540420392e2059410589a28317015c235405d8e1a171427e8d8b0316065402e829483f30ecc1ba4015802200520fbc3ad0a55079e2f6862c82070ef408141cf81521dc20e6c3ad06d900a613b8028803306cc00c41a1862207e2004c311001106260d982b683070b3c1234167893a060a021c56f04d9)) (q (ReplayFast.packedGroup 6 0x2401381a1004300845154009804200ac02f801913020174010805f00322834004801b0b6201d474d8be3116d017e010802b1346008450680090036017c0af807511ca18a4044854f014e36044b840a7803618a44b3816114f501d60048021141a006c45b8629011225446c08a2680bf16c400d803b02ca23dc1cf88708013008402e801b0012009c0d08a168013008402e811900be0024294802100ba246450b855308c6298202fc0210056017452a80a88013008402e801b0012057c0b289068043029c08f80e70036164c6c783bb1fd21ddc3ed8721037215540108a0d151e268c5828a468043006c073818903660084188805d01d20d9c06b83df1d963ddc08f85930aaa04ec7f48d8f16fe2a3c0af878906e6156c02f9109076a0b2c3e0912d00ea08bc35a85a10a4103a602e80e70042006c0a180e91fd21ddc410833481cf24b400d805d000e039c053811f0b26048c2fd801b11ca0cac5234123823e164c00d816500ba001c1ce815f0b56006c4728a0d0a3e0eec5a6411f804225c2074c05d00422562028c0cb00a1039e06b80d9803601e206bc021014e268c00d88e50c5225c2057c01b0b9a1eaa010c01b004200e406b80d9151e006c05380d7004200e4057829b15ae268a06bc01b004203560138778815f006c03c8021815e03542e481e10e1a035c0c487790aaa2a3c36d8e3100be025423d847d0f6e190401040d7815e035449640af815e035c00d81651346029c00d85b1125a0e741b38ad70272129c54740d79b02029c4d188e50036035c54040af81ce025c05388e51346006c05786250451039e00d80e702ca249a073cd81014e45dc00d89a319fa239206cc6db0b8a078438684fd1c62151423d847d012a008470186410e562a8a06ac3df0b920c44386801b02ca186c09340a98036231c4c889f50e12192a053c05d14c9029600d8d8102c901d646d82e513ad01c600d816521fe23f202ec05d1006067202ecdf300b900f600d803c80bb006c0b2892c807b37ac01c401b80ea00f402e807500361cb42e68a2b134600b401581a3014d01865fb91c080bb01d401e80a900ba04b4038802d0e5a01844b880a521de029e08f8271151d029650680091cee153c0438b3f151101860308a81014e01760968071005a018403a872d150201740528075141a002458089e10a9e058452d405d80c22a0409681ff00ba17343138970814f0ef411c812c80c3017403888e5005a029c1de80d5076236042d2815313c207f4172806081ab01c402e897101aa27840af802d0a9e36a454440d5814e0ef402e84bb11c9029e02e8071005a01d4472872d01aa0ec46c085a502a627840fe8087014d035602e8071005a25c406a89e102be01d42a785530c29035602e8071005a01d4472872d011a029e6098a0d014b43bc08f8a6080eb01c439680751d86268a03ac071014a01d402e802d0e5a025c053827102bd0296038872d13c2173c02e807111ca00b40048a0d048a2c044b88fa3150101d679580719456006e00d803d00ea017449683e500ba239426b80710e5a43a44d183ad219228341e3805d11ca0b846ec87950f62032413382b9046e09dc2d88075125a06242d287491826019c0438a7303fa19840528260819f156c54440a980ba1ef2052cf79188d01d602e872d11ca01c44af90c107fa43a454483b7079e268c5068dd901921e543d8855914e601d42ef89e080eb0b7413b82670572075462382371ef23a12038c72d07fa0bc4396897100ba239450680711da20eac72a89e080e3268c2d8859300ba23943968a0d17f61e443bb8e45237243e43088597150204c44f080871512057c2a98a73081a3f0c06784ff0cf61dbc32c87010c8a11ba030c0871889014606888b2804b38944b2808d13a1007e7128a52803700942e6801b0efa006c496872d003e43bc0ce401f941a00944d1805d003624b43cf88e51bb21e443bb8fe912e236044f082ff01d2344200dc72d003639340128a470d4e0314369801f1676197c028868b0d8e01740af88e514ca135c05482dd044e1a3412e401f86221c34028801b0b921cb435383df1c9a01840f183b31d8a17e400f844480c300944b88593014a1cb400d8e4d148e031434586a70d8e0174028815f11ca0c445328a0d05c60ee41b083e70fb61ddc30891b91c8a021c54080710151006e396801b13460174028815f0b56239403a83bd168e135c06587950e9a03540308a4706961b1c392868b0a5e132206ac05d11ca01d44d183bd168e1e443bb89710b2608ec8dc4075804a2992030c3b303c209a41ee85171ec61b741ec85e122c215bc2bd8b3b19a202cc12682c7010901162d1915c803700944d1805d00a2057c2d581b311ca1cb45328a0d01a60b8c6ec80c9008a1e5452387b10e9a145c34584d7188a135415d874909923b4c030801b1d51014601285cd00a2068c02e8a8f0e5a031434586a70d8e39344f088e5148e299417284d70151014601289a313c20174472872d00a2291c03a90ef151e0b045324075804a278402e88e50e5a0ca403a8a8f17221a2c0a08a0c80eb00940228a6480a300943968cb90a2e2a3c34580d51346278402e832902510096396812f0d4e1b1c72680c50b92200c1e9831100ba17340fa833d151e0ff41d58ecb1eee3b145ea875502e2036476f8bf301ce2d1403a86630bd6) (ReplayFast.packedGroup 6 0xf5436c82d3229200b66e5823504b500ae0048007007600ac825837d005900ae004859f000e00ec309907f0a523fb472d802a80730f5412083590dea1ab4130860122a900b61ea82411d0a20241ac88bd011500a689a802880570f54120866105b63dfc38540278f5a348a003c0091b5e001c4f4800917fa36bc00380270dd20eb486c83cd145e260c6f08a14804f00e40048bfd0b3e36bc0038027111a00b45178f171365009e01c800917fa36bc0038529005600ec4c18a19004e1cb40eb402b807200246d780071306286474d802a80771f9c6bf85f90142004c01f4039801236bc00388b8804f00246bf808705c60eec2db80c9043e2b7a003c007004e00e483f86e90b3e22345fe802d13e227dc3968a1106520aaa01cc0051416009e0138007001241fc374859f111a2ff43968a6505c600b454a82ab183100b63f3818d03a5009e459802d004e167c003907f111a2ff4461851f0e5a0aac474402d800e009c37488c880570ef42db83e301920b8c01580871afe3022015c0c917c60b8c56f872d043d00a66cc80a2804f00144714007941a001c1ce800911ca00842da89a301922f8c396879d17d2305a010c00917fa2a52003ca0d000e29941d6801b19aa268c34780510412291a00dca6500331cdc004c0051525001e0038ad31529001e0028a6317fa29a2002c05d00320efc003802d0056006c00485930742008400288050d96218443491ad0eee1f8c8ce810107d90016003801b007600b4002835f148d008600c80090742164c02e83bf000e006c01d802d004209a40158027100a218443487770fc646741f6808705ba36ea013c007005a006c01d8027000a0d7c4604019800e006c01d802109722992002c9a30036001c01680050032086c01540058042006c003803b04d212e41d780050b9a1ce45d78bb109e1006600289a50032006c003802d004e00ec01084b9000a23a43148a68800f28ac00480070b26006c06c85551fd21ddc410804500ba16bc2e880291fd21ddc3ed805d0eda1e1400d8039004213842068a8f1f4229941e782f5165600f435e86b91f2a1c6c4d140458036035201ec42908d1001e02280070012164c00d803d02ea057c0388ea51fd100f62c98005003621ec2aa855b0abe3fa454788dd11a21e2427e8fa10f821ad407080830516226a003c05f008a00f4003801b01e2012a003c045000d00f60c4803c80bf011400c8005003623a4498855500bd011600d816500c2002402e88e50056153c00d802114ca0c1431489a3151201145234009801225c2030c745004101160c785fd029100f600488ec803301dc004c03d00120064515403d80360014004803d07c60d9c2e68e48807b299401e80450012062403685550abe2a3c0af806100ea291c1b18301134627840328a7280eb00841fb89a280cb38dc1d1900b00c901b6067800880cb3f1488e8fa0808b011403a800500120194525806d134e01840ce406d860200241b180ef000a06242d28e370ab61e4454687bf0abe29dc2aa840d02be2a3c88789e51f4204c41d1832080cb03bc00280090312008404c815f151e018437181a50ab62a3400285cd05e2043c0328dcb1ba6388472d90a4808b00144738005007a29a2004c92d0012011403c80a500da008400d81650c3600ac044899d077e006c05a830d2359022603680210036059430d80b5133a0efc010801b0f061a2c6e8406d814a008400d81650c36025c05a806d0111025e2c8869f12be263a044c02b0b56008400d81650c3600142e8881f10ba1d144c2406d8042006c0b2861b00da264203cc005008a008400d81650c362692022c0a50012033400d8c29003633f40ed802b00360594010800502ae135c06583f106ee0f0c8cb881f008a11dc52b8a3d00db0bb458440458ffa16ac3e8853506a5002600d807910f2008400d81650c36226c004801b00563a2c0368045148d01b6015801b00123a2c01081e102ca1d1403680891bfe153c45f40898a9e22d2036c01b00562324004806d008a0c145234045803605941d98045014205542d1819901ba02ca036c02b0a9e2372015c01b02ca009c0af4021941a006c02e80f900da0174010802b0036022404b897081130084044806d031207346f5855511c10226002869d00ba006c2e687391d5901b602e801b01f224b400d802711c9018645481f680bf057c3544021941a017c00d8021004e06844c0808900da01841e4805f000a006c0118e0b10c23254499409788163fa2044c0210036009c0d0805f130201b403085af00be006c0108089007a2642044c68f017501b6010805f003601b2030c05f000a269202fca0d00362d5400d8021004e0684030805f011200145164089979a3fa2030c06100ef00144b9406180362d54010803d0036009c0d0800500c201d60028a6680c3017c516801b078e16c41ce836700ed017e00d8027000a24ba010c0050036008405c889900432834010801b01f201760028a94804322c400d8b55001300144734007831221e2002c01b0012008401d802d00be0024010802d003600ec02e8007012e09a41d7870d07ba2fe42e682230e461b941758dbb1dca01840ad8e5b1fe219cc24d82d10e3e00140c1838f1b61018600d805d004200b40038009007609a41d783dd0e460bac6dd8ff11cb602bc0c182d080bf04d403040098036))) (q (q (ReplayFast.packedGroup 6 0x1fac0b18f891fc638ea0d0c0090b3629943298b3c833f170485840bb8176318a0afc19102be34ba0cec0af1a89066e69b81911aa5039665a816f1965025e2b980e48107025c041419988aa29ca0c8c45314e5018e0318a72831f113c539418d88b629ca0c5c55714e506262248a72830b111c5394183888629ca0bfc44114e505ee21f8a7282eb10f4539416f887629ca0b2c43914e5058622f8a7282bf1164539412f9c3e04ba041c4e3010501161f18044806303bc018403981de00e20aed1b7041d056e2f981e68017002c25a41358c1e1ca2073cb5f1d2902be2268a728087010c00440a58d7e17c2039c135014901be75e84fd0615010e2e286db0e621fd46d581410e02198403985d701ce01bc02140738db61cc4380866100e64744275407380e61cc436d9061015e20546da87a882b31574539409989ca02640278e9d02a2108436b415789ca074c0ea812908e60a2436641558bba00220a7c4df0011012e54a804b13450536330814d029e054e237812909be0a220a7c73706d61c020a6c7370e0502be2df80ae80cf019c539414989aa29ca0a2c59d0011050e5f081ae828307540d7892c826b071c09a413b8cb2099209cc09b02390136026847314e504d60df8c5e825f37e478c82d0825b1094539412988e213e45394127868e29ca091c40314e5047e3718afd0e02095c5cf4119a3a20022087d08700110406829800881f336fc00440f5a1da0022078c08f150103a612c91c681cf15c449540e58af6176a070c099001103762ec800881b316fc00440d79d22002206ad05f0011029e27280a6819f3b2c0298f76819b1c8451540c58b76081205dc1bd19ad02e623b834e816b24b4059c169035d029e053809b023502c600c83fc815f3ce42ed40ad815a33ac0de8c7c815b06fc0e38c5c815329440478956814f139408e40a599da06f463f40a3875e0c1c35d83308143080c533409d82ba337a04cc5711f65025e8548cf680bf017c0df81c718b102062de808081173f6c0e940898ae6195a041c59d200242c2040c3a1077a08143c88cf103a901f66d7892c80f7053c6244079875a12da03bc7371d8501c600382ad151d01b62f48b5a80d30bc4506405582f205ec4c540418dd20022018c6e90071001600282eb0a950016175803100aa3744038860500da109c20e806906fa09041ea83590dea00140208b7b023a1774469407180623744175806906fa01c4202807b1c2901c60188dd105d60154090902b05421b2427c804114d501b66e8803105d6089415082411e7a182c131405580620bac6e8824100aa089403682a080ab37442758677125a00c4175806907660df413482eb1b76202474a81ae806301c401882c9015a004c49682eb0242090472d805300aa43ac83786f509d602c403b85dd046101de37a85e5037e3392018c3d5076609a40f085e1015a0bac6e88121167607e472d82270062182c423407185d60904038829704b501d62d98c7080e30bac6e88121048209a41ea807101b6079404e8309029a0e646e58f3d15c501c605e8c251cc22dbc112806d9e7a182c12f406984d243546e1406587423ca477140619a1a12cc64c405f98c6335c0e981bd1259017633084ea808b00145498027008a01744d140458e6242ec2bb87f50e1a417c1ef8ecb0d4e03145a281870d5e19bc1cc8045076901764b880272176166c3fa8a8f151228ac8b98a46804f2a540138971151e017402f905f1345017e02e81d9134628ac506869b01e9017602e8a2b00be1cb42ee84e31502224c3c281d31b1a366a02fc17f148e074c1798171186a072a02ec0691419009e0138a8e80a3339c283842e80973aac7f54045a0be30bc13f81d505f2074c025818702da332c1289088804f009c4f084e31dad009e4b88027008a2a52025cc2f03aa0be40e9812502b202742c24045a0be09fc0ec85b514560114396888d22262a045068a470b1a06145444045a0be09fc8db805100960114506404b84fe012c4dc405184fe28ec025c4990101011661781d505f2074c092809d022a047406384cb0c99009e54a8971008a012c39685dd13c213941778a73085a1094013404b9456268c0bf89e10cee291a022c0450e5a17744d18a81141a132c2cc81a8808b2a041d08599134628340e1823b03dd00fe472803994ca001c54780090b3e004c01c910322021e34865837b20960dc45c040398026001c54780090b7e167c2ed872d13460c5c4f0402d855a0022009c007151e17e400487e70022004c20440298a3e22ca003d0dd1456002400390db001200a45328021000e07540a88145007200b201ec5c30a9900e65e28c48805b291c31189a280570bac837402980fa00a4004802b1a6644a46c0800707aa2ff429491350482366400b842f04de00b401c81730cbe107c01dc74714e500e612c8756805b00b4169402b801200a400390850076090474286610ead00a603e8009000e14a401591291b02167c0f091351b3200a400b904b08fa0df401c402b801200ac2b680210e5a001c1ea907f17fa167c29482411b321f9c21786850c2600f416e803f008a2e0407282c706fa09cc1ac81e7049e1bc437a861e808b16d416d868b14ca0e741df8d850e3100fe6cc824109d60f5412c81d503a60d1c0a88f79046a1bfc6e5835105b630dc72d8041132900f62cf86130482) (ReplayFast.packedGroup 6 0x175414940038016000c54740158b3e194a005c10114ca010c00485bf0016024c08082f905ba00542cf82792162194c0898a811d623a644d18a9523221b4423b87d9148e0d5c0b18595151100564b88093002a268c396801100160ef4396804305ba2a2454a8ee300ca1e141b28d8d148e3fac83e817104ae149a00ac2f9230a024c02180090b7e0b7400a84fd134646443ec889d152900564b882f9230a002c04982dd134646443ed87771dc62a22008d0c50011000e0058551002a000c4e38a888007000c008800b05f2057c4b8915113c2052c3c8402780b63a0c0d740038016000c00a86c1004e10340c540278012138c64b40038012005402384e3001614a40018027008a18ec0264003804e002c2948015008e37e40298311002205e40d981af0e26000c6698c5906aa335a022c1b30089014e00581b30c8a01160d78ff90869009e00a80470a52002c0d98093004e2d7c67981ae804f002427181290012138c7c58532802b002c008810105f20b745328e990bea1b9a008c0931345002e49680090022002c03e800909c642c400a841300a6027c0558da9004e04a43308a86802b0024271819f0bba36a40298b61009a182c17c86f704b204340438045216216a42ce8ea1002a074c8d58bc71ba6022c12b8ba505b604040ae81d302e23cbc08081d502620be43c2806b01a20392035c9f7230a07ac4a340538012138c6d4859d1d42024c17c8052808b00242ce84e31d42024c17c804500a7371408b805301da020c330847100da3c62029c00909c6045c09580db04d5011600484e30bba1cb485885a9033e021c02282f9230a024c17981d5004604cc0988933134a3eac0f54045812604044c8402783aa42cc334401588d642cc883400b801200442ce84e305f2022400a8ea10016455433081291bf23a1200ac0090b3a138c750806b008900460088015001201f4496815703a605c40ea8ee705e6339c0404015801200443fa892d0022057c0048d990e0a074c7738141004e0d045b28151002a412c20d801719ce0df41bd837f024e095c1ac8f8b0222021437a8096802b055c0044011801224b404982f9002a028c27281d503a602dc092874108d604a40d8860f0512004402980990185028e00a892d014602de04981d30282016c0db40a3925a00240a080150126074c0b882f305f2020403e8bfd148e057c4d18a951456076c3838a8f06c21b2c4f0875914190206040869d152a41b40b2408185f204c40048093217616340af89a312e246141de81ef0f0a36340624015802a24b2027cc030375005600481410262074c0b8809305f20b74021815f13462a5400a8971230a3fac3c88d8d0eee1f640f781bb0b1a194a00ac2f9012600244d18043152a16f40af804f02220404179815d03a606540b881410b7e167c3ce840702a2194c5158679002a160409b80a304c23de437f86c70e2e218c3e28819148d013e004804303a605c4750804f0b1a024c0af89a312e2020454a40a39bde1bd42a24045808a057a049c0a302f6002408082f91502166409780d5125a07546ef89930262278404981f30f0a217405b85dd1d221cb45478233152902de0bd80a31502166417c810100120354496899303aa04c46ef89e1012607cc3c587fb0f0a2174617812f03d2170c26584e502260444397815f1b26011407e83870cd2021423a8097091a1cb45478123016d035609780a301aa05ec00482f901fe139408981110e5e1a747aa815f1502060c04989a913c61a3c0ba4183899a326207fc17b01462a040c1809301fd060e17c89e081ff002409780a3150205ec06a810105ba3a442ee815d0e5a03fc0af412f80120f5c764811121da00242e183d71d920444749810d02f6028c54082f913c2024c83f821303d2329449680b5035e1c4c02686f50dee04ba0bdc9710012065c731417598da062469f8fdb02c2353a0b2cc6d031234fa0afc10114c9056e0c28c6680bb0174635412f8606096412b91ab06b104860cd85d502be0672079c0f3024234c40b28d3a8243063c0c18d2c81fb312c02240f39a7234bc0ba8d448147327c004409b8922145200ec2eb0242056c120801d20ea098c32d876e80ff06240b78c7480c7311c38081d306d60c9a030cc25036101760c88c64807b032c4c84035833206240b08cc31bc63312003c007151d00c603f81b8801f00242e18031001e03bc16e80350652377c547803d07be3ddc765818717e62fc42868dbb03aa36fc0b6403d801e077400d8529001e00d4077832900120b7483f803d111a177411180a30b3a191c31c8264807b22342ce85dd222641fc01e868100ba03ca01ec88d0b3a191c2ee4035a1ae0022007c00907b6078c07782dd0b86312401e9101001e09a4112812f151e19fc30b81ad03aa026c01b8b7b054213ac33d84930ede16746828dfb006a000c2978c66806b0b7407e806300c232847768c9a801f0b7475b83db007a003c624907f0062078c16e807b035a075404d83b5006a099432f876b036a181c14089e080c30184691803302f634820dcc495090106a60d48c790312358a0d4c17f031a31da0d2c23d0011068e2728008833b067469841a197a6046a0cbc0090b3e170c089811117b5055e330815682c7010c54a85bd09fa00242df8a65077a166c3718545053205c40cb892d040a36343ec81a11456)) (q (ReplayFast.packedGroup 6 0x1e602c8a9480d3016454a800311ca299406c8a8f00d23a2c18b8a4700e339644f0406981960f2c5a387950e9a1e4c3a58063804e1cb40aa84cb01b22a3c2d4802b025a052426287150ad6126429d402b816e018a013c02b125a0364027802700bd00ae044806900f203640278b5f00fe00ac3308128805700ac0a780710c321c0a03fc06900f2198404b407981b2013c5af803b150e0042034c0d900d224b40d7800300f203fc496836f0056198406d8c4680e3119c0754033800601fc472402d80062392005c04f03c601c401680470351000e0198003010600cc04580038066002c001811b02860472019c0331259027e1d08a64813700d449640858aa22a3a03fc9e305ca299a039c1e10942027c04283b10136059a034c06d125900f601a803c80cb05140824057874203f47a389a4809b03fc0a280dc806b00640518035014e013201ac0bd006a006437e81d503a603946d2803a806b02c4053807f0016001c02b8065079a09fc0ea81d3024a064c00c86f301ca02948a682f101c6086401a807280cb015c053807f0016001c00c86f3014a07540e98125015a0bc48b6816d00ca06c202bc07f0c1e119c00c806905e2015c02c80bb0efe059205ec0bd08ca01fa05ec63b014e10cc0e940ad803203a2053c10d03a60754019807f01ca13aa051c1d501ca074a008c123002100ce00180a7006500061c1800081273f6c7e3809280fb0ee47a0407398a605bc62a404d8e021c0c3cc8113012d007e00f804d03a6016c71c405580aa290c0bb89a080cb2fcc0514057812a044401f404780ca04d2022c023028a02f2020c00b09d500ce00580030236015c0058033008a01f402381291ec20104070815500061bdc09c8f09125a2f84056817f00e501f603a81452021015e005800300ae0554070801f0236011408b80d90dea15245f0814080af002c0798155008e1cb407740478016000c06e80d9034100b602381890059011e63b818518f5002e08a804700fa002c0d18056808f17a408a80470346049c02e41158016000c08a8fc70cbe011c0d1803b024f1ca40a040318b7604b470b8200801700c400581a300763f6c0e980888063002c0d1805c8017068c02380030016048c0d180471fce000c005801198d6062469d400b9ea217ac01885e91dd21b2480884310522036400884fd001607841c08393053e463a03ec047034601f202ec05d02c20664698412382c2056a090c0eb0832106c2f4817d0251045e001813f0235044e6d281d48223051420c410d828a0364082c019007d040600c870081ff2a0426888e481fb0e848c840ed89fa03b203ec003012e1b24132400980fa0022005c00b001103be090800881db3df400440e5829a002206dc153001103561258008814f029c00440d18c7e002203bc07700110326142800880f701ec00440c58c860022061c287001102fe3ce800881772fa400440b79a660022057cc49001102ae68b8008814b419400440a3937e002204fd04b001102668308008812b417400440939eaa0022042cdcf00110206749800880ff39c400440758b36002202cc5c10011013e2e1800880931cc4004403f8bb6002201bc5d7001100ae2e980088047167c004401f810234e40b78d2e802742ec00440018012007c2be83970b0e160c2ba85db001613941c5802300121c3c388857d0aea176c2c383970b06002c272801f0cb20fbc0fd80010056004c496826100be049402c8cd080570024015857d0aea176c1cb85870b06002c1c5870f0e221804272801f0cb207ec0008b8105fe3fb48d48ec902e600fc49681a700bd00ae004857d0aea176c1cb85870b06002c3878711000204ea011cadd0046239200fc009005615f41cb85870b0615d42ed800b0c02007c38787110cb200042ba85831d0a074c01b851d0dfe10442448048806f0c9c3249002803f0024015857d072e161c2c185750bb6002c27286010e5a0004388870f07221cdc32c81d303aa05c4092803700b60dac37f801f014a02fc742401f8e1e00041ca838b02da44dc362802f054a17a425284351dce440430b82dd11ca1c344d18a950b7a0f2c027801f15cd00de0ea81d3024a025c1938037066205b2015c92d010a2ac200accd100fd001600480050486090484b801307660a1c2cf8fd90125001600483b30b3e0fbc004802b0b7e001484b8013050e00547578e091cfa025404c8009180200aa00ac015013e028c03a8009005616fc2a480998dea0262051c0090056425c009823e802b002400a802b8012425c0098a8f125a00ac0c5409f8012425c009892c813b00241d9909c81330bac131409788de049a049c009212e004c044c05f125901fe6bf800880f318bc00440578862000c02b407180e201fc6b0407180fe066463b4041950e00ce0018032805b05846b24023801201e40168a8f001201c4496904d010e1cd416e8089008206ac178806901261a74011809c812703240828bf4811731640df80ba80e300240778070800b36040024089801203bc0448071125902261568079036601040d58082810b071c5c64083838e02ea014c1dd005102060c6817f015e320203ec73707521b041818afd0e06096419840638cc2018a019c0330239007600e800480db062c547406b8f4e0022032c491006e145454340538fea0022023c4e300110116001811c8017) (ReplayFast.packedGroup 6 0x872d000e0004002872d000624b4004802b0081000e03a8a890aa2000a004c0f500010016000872d028a001a001ca8f00021cb408c8a8f0086011400480010e5a000c540800b001a00140358971002e166400f878b0eea00540188661004216e454a400d8e5a031c00689a300d6209c7af8971148e05c400b8599003e0d943c587890eee1fec31587db005e00d42008011039204c409e80ed1511001602289a3077a00240058a81000600743c887951b1a1ddc3ba87d9003e25c400782dd0026006c00289e08027000439681b302aa010454780330cc2316c3808147188e185c196804e801f268c1de80130bde021c00c8a2b063a2782005c003008a002454780010e5a00a40058971004601ac00789a300ae034c020801d0f2a36343ba87d9002617bc0438a2b1f8219840198c4701b60cb40b5400b951e00a454080030012007c0168777018e015c3ed8827006a291a004c92d00122a3c0218001006e268c01289710e5a026477381451502027c00581c1004d00de6ef8a8e806b0e8403e40338cc241f2001c00301fd00b63b9802c8063019c016402f817200b2012c025005900a60018028804f365c0164021987e00b200fcd1b005900765a3802c80370b940164019812200b200bc08f00590056083802c80270424016401181ee00b2003c007007d003e00380368017000c0168a810b32023c4c880ff007a002c53383cb013e365a005c02d08ee16ec0218053151e28cc10080310f2a198461f40018002002a006c0cb005900060168001004a0222000c007005a0094008802301ba01040078013000205c44968661012e06bc1448da30d8e012a000c05b0002027409280148003001c016800300221a1402d836b004603740208465004a24b4007801303c2006c0008009035e1bfc09290831d0610a429f858b1c42016400b800d005e2e1c626837d05fe2a5461b89a2802f00b400380030046037401280170f9609cc8018034802300b4003802301ba009400d8001034a01cc496801100ba3f6c01d4011805a019c6878062801f0024532802d001e00841df8a8101f600b450680c3015e278406382e516a21d3c59b400f805a001c01180dd004a006c00080ab00e600e2005c0090032002c0088a67005a002400980f900863b2c067801f028a2a3c007892d004e1544054401180160064008801d12e6007e00980d70092010c02980c91d96033c7bb81451a3e204c020802b16b90076016800f125a25cc07c8043010a25a2008c02d000e002c00c8009074200440d280470366007c0788a811a361ddc3ed8e1b009a1a8c10a8027006600745244027800601240138c251949013600180c500d1007e0038003036600440d2801b003e0314026401f803e00b2023c0190016004400d892d000e00b400781a5008e00ac024804d80ca2a02023c007005a003c0d2801f815e031c3b98a808023013449680071bbe01540f1801b0002007c0ea80110076051402380dc809b006c02f8041028a004c54a400b805a006400d89710016003c022892d00a2017c020804d005a001c020806703c6318c0c5815906ca343c547910900da01bc51f405f805a019c6344051800e00b40d2866101e22a042cc8d1b0f1616e461f80c7015e017a026c007028a00fc0d286f5009a0a348d8404d800e0694008400b803225c40058044803f001c49680411bbe0204090801e808b0024532400b800e00b400d8001077e0e840c08f470fb21f7c42e87751a322a040d28a0d015e037c10a80c70212042c046806713c224b403d82eb1bbe07548b380510015006e00180070996013200cc9710032268c016800700120f2c04f8d971502051401f80dd003600b45aa8a0d208236343ec831713c239646de80cd148d00664b8802d0006006454a80130092010c02981d3028a2a040478ca5008a018200cc92d00e2006454a407192e2268c0048a65005a16f4004809f125a1b445f18a47141a0c5c03840198092010c0298a8f0356006202ac00700a901b6003814501ba0d14008805d0a7e3fda034c4f30059019603283bb14210196016818112e5018e016806718c5017e016825314190166336869680ab2f4c673821080730174049803a803314a400c4035804635ea013c049227d00060008b98804b00d401c401980aa3392004c0070032025400c904f000e009c08080091e46006401280d506d61c2a004c09b1d2e001c00c802702021c0c00480bf006a05a47fc832d0b9e39cc130405780060862027ce9706d63abc2108096804f1984012c003021e001c0324009806a24b4003801900121b8c0808ddd00de001c01a8019017e002408f80b28013001c04d80190012035403640098012001c0018019017e44c40604009803244c40038003004e026c0298019017e00240988a8f11ca2a544b889a30e7a1e443bb8ecf1501002600380270012026c00c80bf151e00944d1817919220714649402580060092013c007003202fc01a80d100ee02d2012c02511c9002604d81af000e00d45af8019017e039c0048cf2800f036454780070136062c003809b00be001c04d80e5035d001e003804f1345001e001802d00f20164034810301b2009c0038a8f009e08645938d8d0f2e1f64433806304aa1ffc05081dd00ad018e00180d9151e01640348103009e086459387930e961e543a6802d00c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29079 : (runProg 6 (evenMask 217) (s29079,get4 s29079 0) p29079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h56 h62 h68 h80 h92 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4713 u56 56) u62 62) u120 120) u126 126)
  have u81 := (R (R (R (R Z4714 u56 56) u62 62) u120 120) u126 126)
  have u33 := (R (R (R (R Z4715 u56 56) u62 62) u120 120) u126 126)
  have u97 := (R (R (R (R Z4716 u56 56) u62 62) u120 120) u126 126)
  have u84 := (R (R (R (R (R Z5413 u20 20) u56 56) u62 62) u120 120) u126 126)
  have good : Claims4 f s29079 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z745 u16 16),(R (R Z5557 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1712,(R Z6500 u92 92),Z1712,Z1712⟩,(R u49 Z2528 49)⟩,⟨⟨(R u65 Z232 65),Z4754,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1108,(R (R (R (R Z5812 u56 56) u62 62) u120 120) u126 126),Z1108,Z1108⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6839 u68 68),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z369,Z4967,Z369,Z369⟩,⟨(R u29 Z1255 29),Z6086,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨Z535,(R (R Z5243 u56 56) u120 120),Z535,Z535⟩,⟨(R u93 Z1487 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2322 109),Z3427⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z908 u17 17),(R (R Z5613 u56 56) u120 120),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1763 u97 97),Z6564,(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2575⟩,⟨⟨Z281,(R (R Z4809 u56 56) u120 120),Z281,Z281⟩,⟨Z1144,(R Z5954 u68 68),Z1144,Z1144⟩,⟨Z1963,(R (R Z6943 u16 16) u80 80),Z1963,Z1963⟩,(R Z2839 u103 103)⟩,⟨⟨(R u1 Z408 1),(R (R Z5025 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,Z6130,Z1330,Z1330⟩,⟨(R Z2185 u108 108),(R (R (R Z7434 u16 16) u80 80) u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3257⟩,⟨⟨Z556,(R (R Z5299 u56 56) u120 120),Z556,Z556⟩,⟨(R u29 Z1503 29),(R (R Z6332 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2360 109),Z3496⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3821,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z967 84),(R (R Z5691 u62 62) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u44 Z1823 44),Z6666,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u113 Z2613 113)⟩,⟨⟨Z297,(R (R Z4845 u56 56) u120 120),Z297,Z297⟩,⟨Z1180,(R Z5994 u68 68),Z1180,Z1180⟩,⟨(R u39 Z1996 39),(R (R Z7081 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z2988 124)⟩,⟨⟨Z478,(R (R Z5100 u62 62) u126 126),Z478,Z478⟩,⟨Z1368,(R Z6190 u92 92),Z1368,Z1368⟩,⟨Z2232,(R (R Z7459 u16 16) u80 80),Z2232,Z2232⟩,Z3320⟩,⟨⟨Z579,(R (R Z5460 u56 56) u120 120),Z579,Z579⟩,⟨(R u29 Z1564 29),Z6386,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u109 Z2411 109),Z3566⟩⟩,⟨⟨⟨Z146,Z3882,Z146,Z146⟩,⟨(R (R u84 (R Z1039 u68 68) 84) u92 92),(R (R Z5741 u62 62) u126 126),(R (R u84 (R Z1039 u68 68) 84) u92 92),(R (R u84 (R Z1039 u68 68) 84) u92 92)⟩,⟨Z1845,(R (R (R Z6781 u16 16) u68 68) u80 80),Z1845,Z1845⟩,(R u124 (R u84 Z2674 84) 124)⟩,⟨⟨Z343,(R (R Z4890 u56 56) u120 120),Z343,Z343⟩,⟨Z1204,Z6038,Z1204,Z1204⟩,⟨Z2069,(R (R Z7304 u16 16) u80 80),Z2069,Z2069⟩,(R u124 Z3034 124)⟩,⟨⟨Z504,Z5150,Z504,Z504⟩,⟨Z1414,Z6246,Z1414,Z1414⟩,⟨(R (R u44 Z2266 44) u60 60),Z7643,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3363⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R (R Z5504 u56 56) u62 62) u120 120) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1604,Z6436,Z1604,Z1604⟩,(R u49 Z2490 49),Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3726,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z750,(R (R Z5575 u62 62) u126 126),Z750,Z750⟩,⟨(R Z1735 u33 33),(R Z6518 u92 92),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 Z2532 49)⟩,⟨⟨Z255,(R (R Z4764 u56 56) u120 120),Z255,Z255⟩,⟨Z1119,(R (R (R (R Z5848 u56 56) u62 62) u120 120) u126 126),Z1119,Z1119⟩,⟨Z1940,(R Z6857 u68 68),Z1940,Z1940⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R Z377 u16 16),Z4981,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1292 93),Z6096,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,(R (R Z7421 u16 16) u80 80),Z2136,Z2136⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z541,Z5251,Z541,Z541⟩,⟨(R u93 Z1491 93),(R (R Z6303 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2326 109),Z3454⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z923 84),(R (R Z5641 u62 62) u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1799,Z6580,Z1799,Z1799⟩,(R u49 Z2579 49)⟩,⟨⟨Z285,Z4816,Z285,Z285⟩,⟨Z1148,(R Z5962 u68 68),Z1148,Z1148⟩,⟨Z1971,(R Z6984 u92 92),Z1971,Z1971⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z441 65),(R (R Z5045 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,Z6146,Z1350,Z1350⟩,⟨Z2189,(R (R (R Z7442 u16 16) u80 80) u92 92),Z2189,Z2189⟩,Z3261⟩,⟨⟨Z560,(R (R Z5427 u56 56) u120 120),Z560,Z560⟩,⟨(R u93 Z1527 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2382,Z3505⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3841,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z971 84),(R (R Z5704 u56 56) u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u44 Z1827 44),Z6696,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u113 Z2617 113)⟩,⟨⟨Z308,(R (R Z4857 u62 62) u126 126),Z308,Z308⟩,⟨Z1186,(R Z6006 u68 68),Z1186,Z1186⟩,⟨(R u39 Z2002 39),(R (R Z7190 u16 16) u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z3012⟩,⟨⟨Z489,(R (R Z5113 u62 62) u126 126),Z489,Z489⟩,⟨Z1381,Z6200,Z1381,Z1381⟩,⟨(R Z2238 u108 108),(R (R Z7465 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3328⟩,⟨⟨(R Z586 u16 16),Z5466,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1568 29),Z6402,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u109 Z2424 109),Z3582⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3886,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1070 93),(R (R Z5752 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1865 u108 108),(R (R (R Z6785 u16 16) u68 68) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z350 u103 103),(R (R Z4903 u62 62) u126 126),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R Z1226 u20 20) u56 56),Z6046,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R Z2078 u103 103),Z7335,(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3042⟩,⟨⟨Z508,(R (R Z5174 u56 56) u120 120),Z508,Z508⟩,⟨(R (R Z1437 u20 20) u60 60),Z6258,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2299 45),(R Z7697 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3373⟩,⟨⟨Z671,(R (R Z5517 u56 56) u120 120),Z671,Z671⟩,⟨Z1628,Z6444,Z1628,Z1628⟩,(R u113 Z2506 113),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z772 u80 80),(R (R Z5586 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1752,Z6536,Z1752,Z1752⟩,(R u113 Z2552 113)⟩,⟨⟨Z263,Z4773,Z263,Z263⟩,⟨Z1134,(R (R Z5859 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1951,Z6901,Z1951,Z1951⟩,(R Z2809 u56 56)⟩,⟨⟨Z389,Z5001,Z389,Z389⟩,⟨Z1307,Z6106,Z1307,Z1307⟩,⟨Z2156,(R (R Z7425 u16 16) u80 80),Z2156,Z2156⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z545,(R (R Z5264 u56 56) u120 120),Z545,Z545⟩,⟨(R u93 Z1495 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 Z2331 45),Z3462⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,Z5654,Z927,Z927⟩,⟨(R (R Z1814 u97 97) u103 103),Z6594,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u49 Z2589 49)⟩,⟨⟨Z289,(R (R Z4822 u56 56) u120 120),Z289,Z289⟩,⟨Z1158,(R (R (R Z5972 u16 16) u68 68) u80 80),Z1158,Z1158⟩,⟨Z1975,(R (R Z7070 u16 16) u80 80),Z1975,Z1975⟩,(R u113 Z2939 113)⟩,⟨⟨Z459,(R (R Z5056 u62 62) u126 126),Z459,Z459⟩,⟨(R Z1355 u92 92),Z6158,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2198 44),(R (R Z7447 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u124 Z3296 124)⟩,⟨⟨Z564,(R (R Z5439 u56 56) u120 120),Z564,Z564⟩,⟨(R u93 Z1532 93),(R (R Z6348 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u45 Z2386 45),Z3540⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3855,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z988 u81 81),Z5718,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1831,(R (R (R Z6733 u16 16) u68 68) u80 80),Z1831,Z1831⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨(R u39 Z320 39),(R (R Z4866 u62 62) u126 126),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1195,(R Z6016 u68 68),Z1195,Z1195⟩,⟨(R u39 Z2034 39),(R Z7240 u92 92),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R Z3024 u60 60)⟩,⟨⟨Z496,(R (R Z5125 u62 62) u126 126),Z496,Z496⟩,⟨Z1402,Z6212,Z1402,Z1402⟩,⟨(R u44 Z2246 44),(R (R Z7477 u16 16) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3339⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),(R (R Z5477 u56 56) u120 120),(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R u93 Z1582 93),Z6414,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2459 u16 16),Z3594⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4738,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1083 93),(R (R Z5777 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R (R Z6792 u16 16) u68 68) u80 80),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,Z2731⟩,⟨⟨Z354,Z4928,Z354,Z354⟩,⟨(R u84 Z1232 84),(R Z6058 u92 92),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2082 u120 120),(R (R Z7399 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u124 Z3079 124)⟩,⟨⟨Z512,(R (R (R (R Z5188 u56 56) u62 62) u120 120) u126 126),Z512,Z512⟩,⟨(R u29 Z1470 29),Z6270,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),Z7775,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3384⟩,⟨⟨(R Z695 u16 16),(R (R Z5530 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1632 u16 16),Z6462,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u113 Z2512 113),Z3644⟩⟩⟩,⟨⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨Z883,(R (R Z5606 u62 62) u126 126),Z883,Z883⟩,⟨(R Z1759 u97 97),Z6552,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2556 113)⟩,⟨⟨Z270,(R (R Z4780 u56 56) u120 120),Z270,Z270⟩,⟨Z1139,Z5883,Z1139,Z1139⟩,⟨Z1957,(R (R (R Z6935 u16 16) u80 80) u92 92),Z1957,Z1957⟩,(R Z2835 u120 120)⟩,⟨⟨(R Z402 u68 68),(R (R Z5008 u56 56) u120 120),(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1321,Z6118,Z1321,Z1321⟩,⟨Z2180,(R (R Z7430 u16 16) u80 80),Z2180,Z2180⟩,Z3235⟩,⟨⟨Z550,Z5278,Z550,Z550⟩,⟨(R u93 Z1499 93),(R (R Z6320 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 Z2338 45),Z3467⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5668 u56 56) u120 120),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1819,Z6614,Z1819,Z1819⟩,(R u113 Z2603 113)⟩,⟨⟨Z293,(R (R Z4836 u62 62) u126 126),Z293,Z293⟩,⟨Z1169,(R (R Z5986 u68 68) u92 92),Z1169,Z1169⟩,⟨(R u39 Z1984 39),(R (R Z7076 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z2975 124)⟩,⟨⟨Z470,Z5093,Z470,Z470⟩,⟨Z1360,Z6178,Z1360,Z1360⟩,⟨Z2209,(R (R Z7453 u16 16) u80 80),Z2209,Z2209⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u44 Z569 44),(R (R Z5450 u56 56) u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1554 29),Z6362,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u45 (R u39 Z2396 39) 45),Z3546⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1028 84),Z5733,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u44 Z1835 44),(R (R (R Z6764 u16 16) u68 68) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u124 Z2662 124)⟩,⟨⟨Z331,Z4875,Z331,Z331⟩,⟨Z1199,(R Z6026 u68 68),Z1199,Z1199⟩,⟨Z2045,(R (R Z7298 u16 16) u80 80),Z2045,Z2045⟩,(R u124 Z3030 124)⟩,⟨⟨Z500,(R (R Z5144 u56 56) u120 120),Z500,Z500⟩,⟨(R Z1408 u92 92),(R (R Z6234 u16 16) u80 80),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u44 Z2253 44),(R (R Z7484 u16 16) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3353⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5492 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1592 93),Z6426,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R (R Z2483 u80 80) u108 108),Z3614⟩⟩,⟨⟨⟨Z218,(R (R Z4747 u56 56) u120 120),Z218,Z218⟩,⟨Z1096,(R (R Z5798 u56 56) u120 120),Z1096,Z1096⟩,⟨(R u45 Z1880 45),(R Z6821 u68 68),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R Z2757 u56 56)⟩,⟨⟨Z360,Z4959,Z360,Z360⟩,⟨(R u84 Z1239 84),Z6070,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u45 Z2095 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z519,Z5224,Z519,Z519⟩,⟨(R u29 Z1483 29),Z6284,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2318 109),Z3408⟩,⟨⟨(R Z720 u80 80),Z5541,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1655 u80 80) u92 92),Z6486,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u49 Z2523 49),Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3688,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z746 u16 16),(R (R Z5568 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1723,(R Z6502 u92 92),Z1723,Z1723⟩,(R u49 Z2529 49)⟩,⟨⟨(R u65 Z233 65),Z4755,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1111,(R (R Z5813 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1924,(R Z6840 u68 68),Z1924,Z1924⟩,(R Z2783 u120 120)⟩,⟨⟨Z372,(R (R Z4975 u56 56) u120 120),Z372,Z372⟩,⟨(R u93 Z1281 93),Z6088,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨Z536,(R (R Z5245 u62 62) u126 126),Z536,Z536⟩,⟨(R u93 Z1488 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2323 109),Z3434⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z920 84),Z5619,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1765,Z6566,Z1765,Z1765⟩,(R u49 Z2576 49)⟩,⟨⟨Z282,(R (R Z4811 u62 62) u126 126),Z282,Z282⟩,⟨Z1145,(R Z5956 u68 68),Z1145,Z1145⟩,⟨Z1966,(R (R Z6944 u16 16) u80 80),Z1966,Z1966⟩,(R u49 Z2895 49)⟩,⟨⟨Z429,(R (R Z5027 u62 62) u126 126),Z429,Z429⟩,⟨Z1341,Z6134,Z1341,Z1341⟩,⟨(R Z2186 u108 108),(R (R (R Z7435 u16 16) u80 80) u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3258⟩,⟨⟨Z557,(R (R (R (R Z5308 u56 56) u62 62) u120 120) u126 126),Z557,Z557⟩,⟨(R u29 Z1505 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2362 109),Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z968 84),(R (R Z5694 u56 56) u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1824,Z6668,Z1824,Z1824⟩,(R u113 Z2614 113)⟩,⟨⟨Z298,(R (R Z4847 u62 62) u126 126),Z298,Z298⟩,⟨Z1181,(R Z5996 u68 68),Z1181,Z1181⟩,⟨(R u39 Z1998 39),Z7128,(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2992⟩,⟨⟨Z481,Z5101,Z481,Z481⟩,⟨Z1369,(R Z6192 u92 92),Z1369,Z1369⟩,⟨Z2235,(R (R Z7460 u16 16) u80 80),Z2235,Z2235⟩,Z3321⟩,⟨⟨(R u44 Z580 44),(R (R Z5462 u62 62) u126 126),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1565 29),Z6390,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 Z2412 109),Z3574⟩⟩,⟨⟨⟨Z148,Z3883,Z148,Z148⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u92 92),(R (R Z5745 u62 62) u126 126),(R (R u84 (R Z1040 u68 68) 84) u92 92),(R (R u84 (R Z1040 u68 68) 84) u92 92)⟩,⟨Z1847,(R (R (R (R Z6782 u16 16) u68 68) u80 80) u92 92),Z1847,Z1847⟩,Z2681⟩,⟨⟨Z347,(R (R Z4894 u56 56) u120 120),Z347,Z347⟩,⟨Z1209,Z6040,Z1209,Z1209⟩,⟨Z2071,(R (R Z7305 u16 16) u80 80),Z2071,Z2071⟩,(R u124 Z3035 124)⟩,⟨⟨Z505,(R (R Z5153 u56 56) u120 120),Z505,Z505⟩,⟨Z1416,(R Z6252 u92 92),Z1416,Z1416⟩,⟨(R (R u44 Z2267 44) u60 60),Z7652,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,Z3366⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5505 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,Z6438,Z1606,Z1606⟩,(R u49 Z2492 49),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z767,(R (R Z5577 u56 56) u120 120),Z767,Z767⟩,⟨(R Z1736 u33 33),(R Z6524 u92 92),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2549 113)⟩,⟨⟨Z256,(R (R Z4766 u62 62) u126 126),Z256,Z256⟩,⟨Z1124,(R (R Z5849 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1943,(R Z6862 u68 68),Z1943,Z1943⟩,Z2787⟩,⟨⟨(R Z378 u16 16),(R (R Z4989 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1293 93),Z6098,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2138 44),(R (R Z7422 u16 16) u80 80),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z542,(R (R Z5254 u56 56) u120 120),Z542,Z542⟩,⟨(R u93 Z1492 93),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2328 109),Z3455⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z924 84),(R (R (R (R Z5648 u56 56) u62 62) u120 120) u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1800,Z6584,Z1800,Z1800⟩,(R u49 Z2586 49)⟩,⟨⟨Z286,Z4817,Z286,Z286⟩,⟨Z1149,(R Z5964 u68 68),Z1149,Z1149⟩,⟨Z1972,(R (R Z7053 u16 16) u80 80),Z1972,Z1972⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z446 65),(R (R Z5047 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1352,Z6148,Z1352,Z1352⟩,⟨(R u44 Z2191 44),(R (R (R Z7443 u16 16) u80 80) u92 92),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3263⟩,⟨⟨Z561,(R (R Z5429 u62 62) u126 126),Z561,Z561⟩,⟨(R u93 Z1528 93),(R (R Z6343 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u45 Z2383 45),Z3506⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3843,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z972 84),(R (R Z5707 u62 62) u126 126),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1828,Z6704,Z1828,Z1828⟩,Z2626⟩,⟨⟨(R u39 Z309 39),Z4858,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1190,(R Z6008 u68 68),Z1190,Z1190⟩,⟨Z2030,(R (R (R Z7191 u16 16) u80 80) u92 92),Z2030,Z2030⟩,Z3018⟩,⟨⟨Z491,Z5117,Z491,Z491⟩,⟨Z1383,Z6202,Z1383,Z1383⟩,⟨(R Z2239 u108 108),(R (R Z7466 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3333⟩,⟨⟨(R (R (R Z612 u68 68) u80 80) u92 92),(R (R Z5469 u56 56) u120 120),(R (R (R Z612 u68 68) u80 80) u92 92),(R (R (R Z612 u68 68) u80 80) u92 92)⟩,⟨(R u29 Z1569 29),(R Z6408 u92 92),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2433 u103 103),Z3585⟩⟩,⟨⟨⟨Z163,Z4733,Z163,Z163⟩,⟨(R u93 Z1076 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R (R Z6787 u16 16) u68 68) u80 80),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z351 u103 103),Z4911,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u84 Z1228 84),Z6050,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z7344 u92 92),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3044⟩,⟨⟨Z509,(R (R Z5176 u62 62) u126 126),Z509,Z509⟩,⟨(R (R Z1438 u20 20) u60 60),Z6260,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2306 45),(R Z7710 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3375⟩,⟨⟨(R Z692 u16 16),(R (R Z5519 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1629 u16 16),(R Z6450 u92 92),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2507 113),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),(R (R Z5594 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1753,Z6538,Z1753,Z1753⟩,(R u113 Z2553 113)⟩,⟨⟨Z267,Z4774,Z267,Z267⟩,⟨Z1135,(R (R (R (R Z5864 u56 56) u62 62) u120 120) u126 126),Z1135,Z1135⟩,⟨Z1953,(R Z6921 u92 92),Z1953,Z1953⟩,Z2828⟩,⟨⟨Z395,Z5002,Z395,Z395⟩,⟨Z1309,Z6108,Z1309,Z1309⟩,⟨Z2170,(R (R Z7426 u16 16) u80 80),Z2170,Z2170⟩,Z3211⟩,⟨⟨Z546,Z5267,Z546,Z546⟩,⟨(R u93 Z1496 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2333 45),Z3463⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z929,(R (R Z5659 u56 56) u120 120),Z929,Z929⟩,⟨(R Z1815 u97 97),Z6596,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2590 49)⟩,⟨⟨Z290,(R (R Z4824 u62 62) u126 126),Z290,Z290⟩,⟨Z1160,(R Z5974 u68 68),Z1160,Z1160⟩,⟨Z1976,(R (R Z7072 u16 16) u80 80),Z1976,Z1976⟩,Z2942⟩,⟨⟨Z460,(R (R Z5069 u56 56) u120 120),Z460,Z460⟩,⟨(R Z1356 u92 92),Z6162,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2199 44),(R (R Z7448 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u124 Z3297 124)⟩,⟨⟨Z565,(R (R Z5441 u62 62) u126 126),Z565,Z565⟩,⟨(R u93 Z1534 93),Z6350,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3542⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3857,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1016 84),(R (R Z5721 u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u44 Z1832 44),(R Z6738 u68 68),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z321,Z4871,Z321,Z321⟩,⟨Z1196,(R Z6018 u68 68),Z1196,Z1196⟩,⟨(R u39 Z2035 39),(R (R Z7294 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 Z3026 124)⟩,⟨⟨Z497,Z5127,Z497,Z497⟩,⟨Z1403,Z6218,Z1403,Z1403⟩,⟨(R u44 Z2247 44),(R (R Z7478 u16 16) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3341⟩,⟨⟨(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108),(R (R Z5479 u62 62) u126 126),(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108),(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1583 93),Z6416,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2469,Z3595⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4741,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1088 93),(R (R (R (R Z5784 u56 56) u62 62) u120 120) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6809 u68 68),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,Z2734⟩,⟨⟨Z356,Z4930,Z356,Z356⟩,⟨(R u84 Z1233 84),Z6062,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2083,(R (R Z7402 u16 16) u80 80),Z2083,Z2083⟩,(R u124 Z3080 124)⟩,⟨⟨Z513,(R (R Z5189 u56 56) u120 120),Z513,Z513⟩,⟨(R u29 Z1473 29),Z6272,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z7816,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3393⟩,⟨⟨Z696,Z5531,Z696,Z696⟩,⟨Z1647,Z6470,Z1647,Z1647⟩,(R u113 Z2515 113),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z904 u17 17) u20 20),Z5607,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1760 u97 97),Z6554,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2557 113)⟩,⟨⟨Z275,(R (R Z4782 u62 62) u126 126),Z275,Z275⟩,⟨Z1140,Z5907,Z1140,Z1140⟩,⟨Z1960,(R (R Z6936 u16 16) u80 80),Z1960,Z1960⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z5014,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1322,Z6120,Z1322,Z1322⟩,⟨Z2182,(R (R Z7431 u16 16) u80 80),Z2182,Z2182⟩,Z3237⟩,⟨⟨Z551,(R (R Z5281 u56 56) u120 120),Z551,Z551⟩,⟨Z1500,(R (R Z6326 u16 16) u80 80),Z1500,Z1500⟩,(R u109 Z2356 109),Z3488⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3811,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5676 u56 56) u120 120),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u44 Z1820 44),Z6658,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u113 Z2604 113)⟩,⟨⟨Z294,Z4838,Z294,Z294⟩,⟨Z1171,(R (R Z5988 u68 68) u92 92),Z1171,Z1171⟩,⟨(R u39 Z1987 39),(R (R Z7077 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z2976 124)⟩,⟨⟨Z471,Z5095,Z471,Z471⟩,⟨Z1362,Z6182,Z1362,Z1362⟩,⟨Z2215,(R (R Z7455 u16 16) u80 80),Z2215,Z2215⟩,Z3317⟩,⟨⟨Z573,(R (R Z5452 u62 62) u126 126),Z573,Z573⟩,⟨(R u29 Z1555 29),Z6366,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3547⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u84 (R Z1036 u68 68) 84) u92 92),(R (R Z5734 u56 56) u120 120),(R (R u84 (R Z1036 u68 68) 84) u92 92),(R (R u84 (R Z1036 u68 68) 84) u92 92)⟩,⟨(R u44 Z1836 44),(R Z6766 u68 68),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u124 (R u84 Z2663 84) 124)⟩,⟨⟨Z332,(R (R Z4885 u56 56) u120 120),Z332,Z332⟩,⟨Z1200,Z6030,Z1200,Z1200⟩,⟨Z2048,(R (R Z7299 u16 16) u80 80),Z2048,Z2048⟩,(R u124 Z3031 124)⟩,⟨⟨Z501,(R (R Z5146 u62 62) u126 126),Z501,Z501⟩,⟨(R Z1409 u92 92),Z6238,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u44 Z2255 44),(R (R Z7485 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3355⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5493,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),Z6428,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R Z2484 u80 80) u108 108),Z3615⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4749 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1098,(R (R Z5800 u62 62) u126 126),Z1098,Z1098⟩,⟨(R u109 Z1905 109),(R Z6823 u68 68),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2770⟩,⟨⟨Z363,(R (R Z4962 u56 56) u120 120),Z363,Z363⟩,⟨Z1241,Z6078,Z1241,Z1241⟩,⟨(R u45 Z2096 45),(R (R Z7411 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨Z522,(R (R Z5231 u56 56) u120 120),Z522,Z522⟩,⟨(R u93 Z1484 93),Z6286,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2319 109),Z3410⟩,⟨⟨(R Z721 u80 80),(R (R Z5547 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1656 u80 80),(R Z6494 u92 92),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u49 Z2524 49),Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z747 u16 16),Z5571,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1729,(R Z6512 u92 92),Z1729,Z1729⟩,(R u49 Z2530 49)⟩,⟨⟨Z244,Z4756,Z244,Z244⟩,⟨Z1113,(R (R Z5816 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1936,(R Z6842 u68 68),Z1936,Z1936⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R Z374 u16 16),(R (R Z4977 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1286 93),Z6092,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3105⟩,⟨⟨Z537,Z5247,Z537,Z537⟩,⟨(R u93 Z1489 93),(R (R Z6301 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2324 109),Z3451⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z921 84),(R (R Z5621 u56 56) u120 120),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u39 Z1770 39),Z6570,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2577 49)⟩,⟨⟨Z283,Z4812,Z283,Z283⟩,⟨Z1146,(R Z5958 u68 68),Z1146,Z1146⟩,⟨Z1967,(R (R Z6945 u16 16) u80 80),Z1967,Z1967⟩,Z2916⟩,⟨⟨(R u65 Z434 65),(R (R Z5038 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,Z6136,Z1342,Z1342⟩,⟨Z2187,(R (R (R Z7436 u16 16) u80 80) u92 92),Z2187,Z2187⟩,Z3259⟩,⟨⟨Z558,(R (R Z5309 u56 56) u120 120),Z558,Z558⟩,⟨(R u29 Z1506 29),(R (R Z6340 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2364 109),Z3501⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z969 84),(R (R Z5696 u62 62) u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1825,Z6680,Z1825,Z1825⟩,(R u113 Z2615 113)⟩,⟨⟨Z299,Z4850,Z299,Z299⟩,⟨Z1183,(R Z5998 u68 68),Z1183,Z1183⟩,⟨(R u39 Z1999 39),Z7131,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R Z2997 u126 126)⟩,⟨⟨Z486,Z5109,Z486,Z486⟩,⟨Z1370,Z6194,Z1370,Z1370⟩,⟨(R Z2236 u108 108),(R (R Z7462 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3324⟩,⟨⟨(R u44 Z581 44),Z5463,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1566 29),Z6394,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u109 Z2420 109),Z3575⟩⟩,⟨⟨⟨Z152,Z3884,Z152,Z152⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u92 92),(R (R (R (R Z5748 u56 56) u62 62) u120 120) u126 126),(R (R u84 (R Z1041 u68 68) 84) u92 92),(R (R u84 (R Z1041 u68 68) 84) u92 92)⟩,⟨Z1850,(R (R (R Z6783 u16 16) u68 68) u80 80),Z1850,Z1850⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z348 u103 103),(R (R (R (R Z4899 u56 56) u62 62) u120 120) u126 126),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1215,(R (R Z6042 u16 16) u80 80),Z1215,Z1215⟩,⟨Z2074,(R (R Z7306 u16 16) u80 80),Z2074,Z2074⟩,Z3037⟩,⟨⟨Z506,(R (R Z5161 u56 56) u120 120),Z506,Z506⟩,⟨Z1419,Z6254,Z1419,Z1419⟩,⟨(R (R u44 Z2268 44) u60 60),Z7654,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3370⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5508 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1624,Z6440,Z1624,Z1624⟩,(R u49 Z2496 49),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3730,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z768,(R (R (R (R Z5582 u56 56) u62 62) u120 120) u126 126),Z768,Z768⟩,⟨Z1749,(R Z6528 u92 92),Z1749,Z1749⟩,(R u113 Z2550 113)⟩,⟨⟨Z261,Z4770,Z261,Z261⟩,⟨Z1128,(R (R Z5852 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1946,(R Z6873 u68 68),Z1946,Z1946⟩,(R u39 Z2803 39)⟩,⟨⟨Z382,Z4992,Z382,Z382⟩,⟨(R u93 Z1299 93),Z6102,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2150 44),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z543,Z5257,Z543,Z543⟩,⟨(R u93 Z1493 93),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2329,Z3456⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z925 84),(R (R Z5649 u56 56) u120 120),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6586,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u49 Z2587 49)⟩,⟨⟨Z287,Z4819,Z287,Z287⟩,⟨Z1154,(R Z5968 u68 68),Z1154,Z1154⟩,⟨Z1973,(R (R Z7068 u16 16) u80 80),Z1973,Z1973⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5052 u56 56) u62 62) u120 120) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,Z6154,Z1353,Z1353⟩,⟨(R u44 Z2194 44),(R (R Z7444 u16 16) u80 80),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3264⟩,⟨⟨Z562,Z5434,Z562,Z562⟩,⟨(R u93 Z1529 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u45 (R u39 Z2384 39) 45),Z3527⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3850,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z979,Z5710,Z979,Z979⟩,⟨(R u44 Z1829 44),(R (R (R Z6716 u16 16) u68 68) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2628⟩,⟨⟨(R u39 Z310 39),Z4861,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1192,(R Z6012 u68 68),Z1192,Z1192⟩,⟨(R u39 Z2031 39),(R (R Z7194 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R Z3022 u60 60)⟩,⟨⟨Z492,Z5121,Z492,Z492⟩,⟨Z1386,Z6204,Z1386,Z1386⟩,⟨(R Z2240 u108 108),(R (R Z7467 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3335⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z5472,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1580 93),Z6410,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2435,Z3589⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4734,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1077 93),Z5768,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1867 u68 68),(R (R (R Z6789 u16 16) u68 68) u80 80),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z352 u103 103),(R (R Z4917 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1229,Z6052,Z1229,Z1229⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z7345 u92 92),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3045⟩,⟨⟨Z510,(R (R Z5179 u56 56) u120 120),Z510,Z510⟩,⟨(R (R Z1439 u20 20) u60 60),Z6262,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2312 45),(R Z7711 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3378⟩,⟨⟨(R Z693 u16 16),Z5521,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1630 u16 16),Z6454,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u113 Z2508 113),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3737,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z774 u80 80),(R (R Z5596 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1755,Z6546,Z1755,Z1755⟩,(R u113 Z2554 113)⟩,⟨⟨Z268,Z4775,Z268,Z268⟩,⟨Z1137,(R (R (R (R Z5871 u56 56) u62 62) u120 120) u126 126),Z1137,Z1137⟩,⟨Z1954,(R (R Z6932 u16 16) u80 80),Z1954,Z1954⟩,Z2831⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z5003,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1310,(R (R Z6110 u16 16) u80 80),Z1310,Z1310⟩,⟨Z2171,(R (R Z7428 u16 16) u80 80),Z2171,Z2171⟩,Z3216⟩,⟨⟨Z547,Z5268,Z547,Z547⟩,⟨(R u93 Z1497 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 Z2334 45),Z3464⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3797,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z934 u81 81),(R (R Z5661 u62 62) u126 126),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6598,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u49 Z2591 49)⟩,⟨⟨Z291,Z4831,Z291,Z291⟩,⟨Z1165,(R Z5978 u68 68),Z1165,Z1165⟩,⟨(R u39 Z1978 39),(R (R Z7073 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z2946⟩,⟨⟨Z465,(R (R Z5071 u62 62) u126 126),Z465,Z465⟩,⟨(R Z1357 u92 92),Z6164,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2204,(R (R Z7451 u16 16) u80 80),Z2204,Z2204⟩,Z3300⟩,⟨⟨Z567,Z5442,Z567,Z567⟩,⟨(R Z1552 u126 126),Z6354,(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u45 Z2394 45),Z3543⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1019 84),(R (R Z5723 u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u44 Z1833 44),(R Z6739 u68 68),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨⟨Z328,(R (R Z4872 u56 56) u120 120),Z328,Z328⟩,⟨Z1197,(R Z6020 u68 68),Z1197,Z1197⟩,⟨(R u39 Z2037 39),(R (R Z7295 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u124 Z3028 124)⟩,⟨⟨Z498,Z5138,Z498,Z498⟩,⟨Z1406,Z6220,Z1406,Z1406⟩,⟨(R u44 Z2249 44),(R (R Z7481 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3351⟩,⟨⟨(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108),Z5480,(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108),(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1590 93),Z6418,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2475,Z3596⟩⟩,⟨⟨⟨Z194,Z4742,Z194,Z194⟩,⟨(R Z1091 u81 81),(R (R Z5785 u56 56) u120 120),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1871,(R Z6819 u68 68),Z1871,Z1871⟩,Z2744⟩,⟨⟨Z357,(R (R Z4933 u56 56) u120 120),Z357,Z357⟩,⟨Z1235,Z6066,Z1235,Z1235⟩,⟨(R u45 Z2084 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3083 124)⟩,⟨⟨Z517,(R (R Z5192 u62 62) u126 126),Z517,Z517⟩,⟨(R u29 Z1474 29),Z6278,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2316 109),Z3395⟩,⟨⟨(R Z718 u80 80),(R (R Z5538 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1653 u80 80) u92 92),Z6478,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z906 u17 17) u20 20),Z5608,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1761 u97 97),Z6558,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2558 113)⟩,⟨⟨Z276,Z4803,Z276,Z276⟩,⟨Z1142,Z5915,Z1142,Z1142⟩,⟨Z1961,(R (R Z6938 u16 16) u80 80),Z1961,Z1961⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R (R Z5017 u56 56) u120 120),(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1323,Z6122,Z1323,Z1323⟩,⟨(R Z2183 u108 108),(R (R Z7432 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3242⟩,⟨⟨Z554,(R (R Z5283 u62 62) u126 126),Z554,Z554⟩,⟨(R u29 Z1501 29),(R (R Z6328 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2357 109),Z3489⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨(R (R Z959 u17 17) u20 20),Z5679,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1821,Z6662,Z1821,Z1821⟩,(R u113 Z2605 113)⟩,⟨⟨Z295,Z4840,Z295,Z295⟩,⟨Z1172,(R Z5990 u68 68),Z1172,Z1172⟩,⟨(R u39 Z1989 39),(R (R Z7078 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u124 Z2986 124)⟩,⟨⟨Z472,Z5096,Z472,Z472⟩,⟨Z1364,Z6184,Z1364,Z1364⟩,⟨Z2229,(R (R Z7456 u16 16) u80 80),Z2229,Z2229⟩,Z3318⟩,⟨⟨(R u44 Z574 44),Z5453,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1556 29),Z6368,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u45 Z2398 45),Z3550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R Z5736 u62 62) u126 126),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1837,(R Z6770 u68 68),Z1837,Z1837⟩,(R u124 Z2668 124)⟩,⟨⟨Z334,(R (R Z4887 u62 62) u126 126),Z334,Z334⟩,⟨Z1201,Z6034,Z1201,Z1201⟩,⟨(R Z2056 u56 56),(R (R Z7301 u16 16) u80 80),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u124 Z3032 124)⟩,⟨⟨Z502,Z5147,Z502,Z502⟩,⟨(R Z1410 u92 92),Z6242,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u44 Z2257 44),(R (R Z7486 u16 16) u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3357⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5495 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1594 93),Z6432,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R Z2486 u80 80) u108 108),Z3616⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4750,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1102,Z5801,Z1102,Z1102⟩,⟨(R u109 Z1906 109),(R (R Z6830 u68 68) u92 92),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2779⟩,⟨⟨Z365,(R (R Z4964 u62 62) u126 126),Z365,Z365⟩,⟨(R u84 Z1244 84),Z6080,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u109 Z2110 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨Z524,(R (R Z5233 u62 62) u126 126),Z524,Z524⟩,⟨(R u93 Z1485 93),Z6288,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2320 109),Z3413⟩,⟨⟨Z722,Z5553,Z722,Z722⟩,⟨(R (R Z1657 u80 80) u92 92),(R Z6496 u92 92),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,(R u49 Z2525 49),Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z748 u16 16),(R (R Z5573 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1734 u33 33),(R Z6516 u92 92),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u49 Z2531 49)⟩,⟨⟨Z247,Z4761,Z247,Z247⟩,⟨Z1114,(R (R Z5841 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1937,(R Z6855 u68 68),Z1937,Z1937⟩,(R Z2785 u126 126)⟩,⟨⟨(R Z375 u16 16),Z4980,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1287 93),Z6094,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u97 97),(R (R Z7419 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z539,Z5249,Z539,Z539⟩,⟨(R u93 Z1490 93),(R (R Z6302 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2325 109),Z3452⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z922 84),(R (R Z5623 u62 62) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1789 u33 33),Z6578,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2578 49)⟩,⟨⟨Z284,Z4815,Z284,Z284⟩,⟨Z1147,(R Z5960 u68 68),Z1147,Z1147⟩,⟨Z1969,Z6974,Z1969,Z1969⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z440 65),(R (R Z5040 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z6138,Z1343,Z1343⟩,⟨(R Z2188 u108 108),(R (R (R Z7440 u16 16) u80 80) u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3260⟩,⟨⟨Z559,(R (R Z5312 u62 62) u126 126),Z559,Z559⟩,⟨(R u29 Z1508 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R Z2381 u126 126),Z3503⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3837,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z970 84),(R (R (R (R Z5703 u56 56) u62 62) u120 120) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u44 Z1826 44),Z6694,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u113 Z2616 113)⟩,⟨⟨Z300,(R (R Z4855 u56 56) u120 120),Z300,Z300⟩,⟨Z1184,(R Z6000 u68 68),Z1184,Z1184⟩,⟨(R u39 Z2001 39),(R (R Z7173 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2999⟩,⟨⟨Z488,(R (R Z5111 u56 56) u120 120),Z488,Z488⟩,⟨Z1380,Z6198,Z1380,Z1380⟩,⟨(R Z2237 u108 108),(R (R Z7463 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3325⟩,⟨⟨(R u44 Z585 44),Z5464,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1567 29),Z6398,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u109 Z2421 109),Z3581⟩⟩,⟨⟨⟨Z159,Z3885,Z159,Z159⟩,⟨(R u29 Z1044 29),(R (R Z5749 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,(R (R (R Z6784 u16 16) u68 68) u80 80),Z1856,Z1856⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z349 u103 103),(R (R Z4900 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z6044 u16 16) u80 80),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R (R Z2077 u103 103) u120 120),Z7323,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3038⟩,⟨⟨Z507,(R (R Z5163 u62 62) u126 126),Z507,Z507⟩,⟨Z1425,Z6256,Z1425,Z1425⟩,⟨(R u45 Z2297 45),Z7665,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3372⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5514,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1627 u16 16),Z6442,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),(R (R Z5583 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1751,Z6534,Z1751,Z1751⟩,(R u113 Z2551 113)⟩,⟨⟨Z262,Z4772,Z262,Z262⟩,⟨Z1133,(R (R (R (R Z5858 u56 56) u62 62) u120 120) u126 126),Z1133,Z1133⟩,⟨Z1948,(R (R Z6886 u16 16) u80 80),Z1948,Z1948⟩,(R u39 Z2807 39)⟩,⟨⟨Z383,(R (R Z5000 u62 62) u126 126),Z383,Z383⟩,⟨(R Z1304 u81 81),Z6104,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u44 Z2151 44),(R (R Z7424 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z544,Z5259,Z544,Z544⟩,⟨(R u93 Z1494 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2330 45),Z3460⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,(R (R Z5652 u62 62) u126 126),Z926,Z926⟩,⟨(R (R Z1813 u97 97) u103 103),Z6588,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u49 Z2588 49)⟩,⟨⟨Z288,Z4820,Z288,Z288⟩,⟨Z1155,(R (R (R Z5970 u16 16) u68 68) u80 80),Z1155,Z1155⟩,⟨Z1974,(R (R Z7069 u16 16) u80 80),Z1974,Z1974⟩,(R u113 Z2934 113)⟩,⟨⟨Z455,(R (R Z5053 u56 56) u120 120),Z455,Z455⟩,⟨(R Z1354 u92 92),Z6156,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2197 44),(R (R Z7445 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3274⟩,⟨⟨Z563,Z5437,Z563,Z563⟩,⟨(R u93 Z1531 93),(R (R Z6346 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u45 Z2385 45),Z3536⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z980,(R (R Z5713 u56 56) u120 120),Z980,Z980⟩,⟨Z1830,(R Z6729 u68 68),Z1830,Z1830⟩,(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨⟨(R u39 Z316 39),(R (R Z4864 u56 56) u120 120),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1193,(R Z6014 u68 68),Z1193,Z1193⟩,⟨(R u39 Z2032 39),(R (R Z7200 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R Z3023 u60 60)⟩,⟨⟨Z495,(R (R Z5123 u56 56) u120 120),Z495,Z495⟩,⟨Z1400,Z6210,Z1400,Z1400⟩,⟨(R u44 Z2243 44),(R (R Z7475 u16 16) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3337⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z5474,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1581 93),Z6412,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u44 Z2452 44),Z3591⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4737,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1082 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R (R Z6791 u16 16) u68 68) u80 80),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R u113 Z2720 113)⟩,⟨⟨Z353,(R (R Z4919 u62 62) u126 126),Z353,Z353⟩,⟨Z1230,Z6054,Z1230,Z1230⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7398 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3051⟩,⟨⟨Z511,(R (R Z5181 u62 62) u126 126),Z511,Z511⟩,⟨(R u29 Z1468 29),Z6264,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z7742,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3382⟩,⟨⟨(R Z694 u16 16),Z5525,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1631 u16 16),Z6458,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u113 Z2511 113),Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3738,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z776,(R (R Z5604 u56 56) u120 120),Z776,Z776⟩,⟨Z1756,Z6548,Z1756,Z1756⟩,(R u113 Z2555 113)⟩,⟨⟨Z269,Z4777,Z269,Z269⟩,⟨Z1138,(R Z5874 u68 68),Z1138,Z1138⟩,⟨Z1956,(R (R Z6934 u16 16) u80 80),Z1956,Z1956⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z5005,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1318,Z6114,Z1318,Z1318⟩,⟨Z2179,(R (R Z7429 u16 16) u80 80),Z2179,Z2179⟩,Z3234⟩,⟨⟨Z548,(R (R Z5273 u56 56) u120 120),Z548,Z548⟩,⟨(R u93 Z1498 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2336 45),Z3465⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,Z5662,Z936,Z936⟩,⟨Z1818,Z6606,Z1818,Z1818⟩,(R u113 Z2602 113)⟩,⟨⟨Z292,(R (R Z4834 u56 56) u120 120),Z292,Z292⟩,⟨Z1167,(R Z5980 u68 68),Z1167,Z1167⟩,⟨(R u39 Z1983 39),(R (R Z7074 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R Z2970 u60 60)⟩,⟨⟨Z466,Z5092,Z466,Z466⟩,⟨(R Z1359 u92 92),(R (R Z6174 u16 16) u80 80),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2205,(R (R Z7452 u16 16) u80 80),Z2205,Z2205⟩,(R u124 Z3309 124)⟩,⟨⟨Z568,Z5443,Z568,Z568⟩,⟨Z1553,(R Z6358 u92 92),Z1553,Z1553⟩,(R u45 Z2395 45),Z3545⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1022 84),Z5724,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1834,(R (R (R Z6749 u16 16) u68 68) u80 80),Z1834,Z1834⟩,(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨⟨Z329,(R (R Z4874 u62 62) u126 126),Z329,Z329⟩,⟨Z1198,(R Z6024 u68 68),Z1198,Z1198⟩,⟨(R u39 Z2039 39),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z3029 124)⟩,⟨⟨Z499,Z5141,Z499,Z499⟩,⟨(R Z1407 u92 92),Z6228,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u44 Z2251 44),(R (R Z7482 u16 16) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3352⟩,⟨⟨Z618,(R (R Z5490 u56 56) u120 120),Z618,Z618⟩,⟨(R u93 Z1591 93),Z6420,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2482 u108 108),Z3613⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4744,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1095,(R (R Z5788 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6820 u68 68),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨Z359,Z4953,Z359,Z359⟩,⟨(R u84 Z1238 84),Z6068,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u45 Z2090 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u124 Z3089 124)⟩,⟨⟨Z518,(R (R Z5218 u56 56) u120 120),Z518,Z518⟩,⟨(R u29 Z1476 29),Z6280,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u109 Z2317 109),Z3397⟩,⟨⟨(R Z719 u80 80),(R (R Z5540 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1654 u92 92),Z6482,(R Z1654 u92 92),(R Z1654 u92 92)⟩,Z2522,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z907 u17 17) u20 20),Z5610,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1762 u97 97),Z6562,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2574⟩,⟨⟨Z277,Z4804,Z277,Z277⟩,⟨Z1143,Z5939,Z1143,Z1143⟩,⟨Z1962,(R (R Z6941 u16 16) u80 80),Z1962,Z1962⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z406,Z5022,Z406,Z406⟩,⟨Z1327,(R Z6126 u92 92),Z1327,Z1327⟩,⟨(R Z2184 u108 108),(R (R Z7433 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3245⟩,⟨⟨Z555,(R (R Z5294 u56 56) u120 120),Z555,Z555⟩,⟨(R u29 Z1502 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2359 109),Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5689 u56 56) u120 120),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1822,Z6664,Z1822,Z1822⟩,(R u113 Z2612 113)⟩,⟨⟨Z296,Z4842,Z296,Z296⟩,⟨Z1173,(R Z5992 u68 68),Z1173,Z1173⟩,⟨(R u39 Z1994 39),(R (R Z7080 u16 16) u80 80),(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R u124 Z2987 124)⟩,⟨⟨Z475,(R (R Z5098 u56 56) u120 120),Z475,Z475⟩,⟨Z1365,Z6186,Z1365,Z1365⟩,⟨Z2230,(R (R Z7457 u16 16) u80 80),Z2230,Z2230⟩,Z3319⟩,⟨⟨(R u44 Z575 44),Z5454,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1557 29),Z6378,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u109 Z2409 109),Z3564⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3881,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u84 (R Z1038 u68 68) 84),(R (R Z5739 u56 56) u120 120),(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R u44 Z1838 44),(R Z6771 u68 68),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u124 (R u84 Z2669 84) 124)⟩,⟨⟨Z340,Z4888,Z340,Z340⟩,⟨Z1203,Z6036,Z1203,Z1203⟩,⟨Z2067,(R (R Z7303 u16 16) u80 80),Z2067,Z2067⟩,(R u124 Z3033 124)⟩,⟨⟨Z503,Z5148,Z503,Z503⟩,⟨(R Z1411 u92 92),Z6244,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u44 Z2260 44),(R (R Z7488 u16 16) u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3359⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5497 u62 62) u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1595 93),Z6434,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R (R Z2487 u80 80) u108 108),Z3617⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4751,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1107,(R (R Z5803 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u109 Z1917 109),(R (R Z6831 u68 68) u92 92),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z366,Z4965,Z366,Z366⟩,⟨(R Z1251 u120 120),Z6084,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2115 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨Z531,Z5234,Z531,Z531⟩,⟨(R u93 Z1486 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2321 109),Z3422⟩,⟨⟨Z724,(R (R Z5555 u56 56) u120 120),Z724,Z724⟩,⟨(R (R Z1658 u80 80) u92 92),(R Z6498 u92 92),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,(R u49 Z2526 49),Z3682⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29079 ok29079)
