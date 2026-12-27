import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s33623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 127556503011396) (lf 57349)) (node (lf 828746454143238280) (lf 7822131135164449013776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12684992669) (lf 8264952087519248678956) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 1130531060825522212) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13356032135) (lf 3342675) (lf 13356032135) (lf 13356032135)) (node (lf 1324114368157466630) (lf 819747501359153176) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 126457193447558) (lf 112162400469046) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911015) (lf 1044943973456347206) (lf 16040911015) (lf 16040911015))) (node (node (lf 2080497671) (lf 864770297789153296) (lf 2080497671) (lf 2080497671)) (node (lf 1071961176328683662) (lf 7822194192156302082076) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 12322920488879407054918) (lf 882790748243132424) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7986913395) (lf 7674737322161552801800) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626117) (lf 12215148598) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 7527136360068471586846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 828747553519894548) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 115457138711704186097745982) (lf 7674737325460087685134) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1335435) (lf 3227943) (lf 135255768875116) (lf 1335435)) (node (lf 103914386137229) (lf 7084324422609508073488) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564831) (lf 11543314476) (lf 1564831) (lf 1564831)) (node (lf 1925351) (lf 936839992360697894) (lf 1925351) (lf 1925351))) (node (node (lf 92919001391241) (lf 3162467) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160357) (lf 7822230218754297856024) (lf 128105521160357) (lf 128105521160357)) (node (lf 4899512329) (lf 9371900858127027437632) (lf 4899512329) (lf 4899512329)) (node (lf 15638241449) (lf 1153035864219058256) (lf 15638241449) (lf 15638241449))) (node (node (lf 44533509398543) (lf 83567716098072) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339638464533) (lf 864776895194464284) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432081) (lf 698136016963354636) (lf 14027432081) (lf 14027432081)) (node (lf 16443547829) (lf 7231763265011608305676) (lf 16443547829) (lf 16443547829))) (node (node (lf 30238650327059) (lf 112163272884296) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416639145) (lf 9371954882630858309662) (lf 12416639145) (lf 12416639145)) (node (lf 680011) (lf 891797948437413910) (lf 680011) (lf 680011)) (node (lf 17249067201) (lf 7231952420594004721684) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 9463472261) (lf 3178809) (lf 1044943972181000240) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 8264961079325340647440) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922744) (lf 864790089333997620) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564549) (lf 138002668585008) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957888523) (lf 3162479) (lf 24740957888523) (lf 24740957888523)) (node (lf 1400971) (lf 7896125281440327368728) (lf 1400971) (lf 1400971)) (node (lf 59928820162573) (lf 9371909871923351961676) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 81372987424776) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114358941237388) (lf 954849988058832926) (lf 114358941237388) (lf 114358941237388)) (node (lf 103915996881045) (lf 123155772080156) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852433477) (lf 1044920335097200652) (lf 7852433477) (lf 7852433477)) (node (lf 16577781975) (lf 140746884644876) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615985488019) (lf 15033720928) (lf 100615985488019) (lf 100615985488019)) (node (lf 516147) (lf 864791195288076342) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 2056240) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3449251) (lf 9076843001849941131286) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543626759) (lf 3227973) (lf 9445669823322025230406) (lf 1543626759)) (node (lf 99517413531813) (lf 139647641436176) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 7896161325630509187124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 891820488761327684) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460010125) (lf 86871887822876) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 1130480481410842632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960233) (lf 7305649318299359805448) (lf 16040960233) (lf 16040960233))) (node (node (lf 46732801155093) (lf 810742501865848876) (lf 46732801155093) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 94568603549726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839151127) (lf 85221681004558) (lf 5839151127) (lf 5839151127)) (node (lf 140753999134952) (lf 8707754992490189996044) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1677910037) (lf 756690508969115664) (lf 1677910037) (lf 1677910037)) (node (lf 1400987) (lf 954875282463555660) (lf 1400987) (lf 1400987)) (node (lf 778271) (lf 16510050422) (lf 778271) (lf 778271)) (node (lf 3162383) (lf 13153894448) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155655) (lf 3440927) (lf 114362497499206) (lf 155655)) (node (lf 237595) (lf 810740301567524880) (lf 237595) (lf 237595)) (node (lf 4362592287) (lf 819749695013699628) (lf 4362592287) (lf 4362592287)) (node (lf 876645) (lf 1071946881670430756) (lf 876645) (lf 876645))) (node (node (lf 9739988966106397196292) (lf 3359067) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503532199) (lf 954855490180513816) (lf 15503532199) (lf 15503532199)) (node (lf 57729259987013) (lf 9371900852629469298742) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 1071965573368102982) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365063) (lf 954842291477438480) (lf 87420906365063) (lf 87420906365063)) (node (lf 167130062790672) (lf 810733699665920028) (lf 167130062790672) (lf 167130062790672)) (node (lf 1712209) (lf 936833943771676680) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 9002902895471056437256) (lf 16443662515) (lf 16443662515))) (node (node (lf 6641530511650192507012) (lf 107215269199936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 918821190503039006) (lf 31339772813337) (lf 31339772813337)) (node (lf 5839167561) (lf 1130512368053829652) (lf 5839167561) (lf 5839167561)) (node (lf 9445881521099733975230) (lf 82473304375316) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1089541) (lf 3162411) (lf 140753998184566) (lf 1089541)) (node (lf 990895282651873420) (lf 94567664025616) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 70922862583857) (lf 9371864818334892130348) (lf 70922862583857) (lf 70922862583857)) (node (lf 1990891) (lf 1062940781927301158) (lf 1990891) (lf 1990891))) (node (node (lf 756688309476966532) (lf 3178857) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1044936279962468516) (lf 819738699897421848) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874249) (lf 139650862661696) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 1071984265065775208) (lf 7315742763) (lf 7315742763))) (node (node (lf 44533509398537) (lf 10939990040) (lf 44533509398537) (lf 44533509398537)) (node (lf 93089501971846011145191444) (lf 9371810766343270563868) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 738675560435449868) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 7305577262904345001996) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279848181778) (lf 1597512) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 12953526453) (lf 94569274867756) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 1130531059885998102) (lf 1810635) (lf 1810635)) (node (lf 17248821441) (lf 9445624759837960749076) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 7674728341350577111096) (lf 10000375941)) (node (lf 417827) (lf 105562780467216) (lf 417827) (lf 417827)) (node (lf 614467) (lf 9371810779537410097204) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 138004547862576) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 3277173) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 117657945423896) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386380) (lf 123159530176596) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1067481769849749676) (lf 82472499068936) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5570224147) (lf 1144001175226966046) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424759972) (lf 92369580523550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 1130533258238197772) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310192311) (lf 7231871351402665394188) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118208171532423) (lf 17046683715) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 105564391145536) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 16845930564) (lf 14832804045) (lf 14832804045)) (node (lf 3408135) (lf 107763145932836) (lf 3408135) (lf 3408135)))) (node (node (node (lf 4764917767) (lf 3211591) (lf 9445804931310846591046) (lf 4764917767)) (node (lf 125906229469349) (lf 702645109585575960) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747289221) (lf 123157382692916) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986864231) (lf 1044942876092203076) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552835717) (lf 3441023) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 819747501627588636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 1130484879457419272) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040927441) (lf 891787497708060680) (lf 16040927441) (lf 16040927441))) (node (node (lf 86321931657363) (lf 107213927022636) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 7527082316872943042590) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 47834326425623) (lf 936833944174329870) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753999036600) (lf 9445408583757311688718) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 31337759285257) (lf 7084252365015470014480) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 14228455508) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 17181925504) (lf 15101321375) (lf 15101321375)) (node (lf 3490065) (lf 15838576688) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 135253218738246) (lf 1204357)) (node (lf 1302683) (lf 918826692624613392) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 9371765739143089799212) (lf 8523341855) (lf 8523341855)) (node (lf 843843) (lf 1107975678689460260) (lf 843843) (lf 843843))) (node (node (lf 9740205143287027277830) (lf 3539291) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8486322021408760414342) (lf 1144006674530418712) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453641) (lf 954868679756546112) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621353597059760200) (lf 1130538759688732742) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10671480967) (lf 1144003925214478352) (lf 10671480967) (lf 10671480967)) (node (lf 12148170899) (lf 98966515908636) (lf 12148170899) (lf 12148170899)) (node (lf 6510223433) (lf 1062934733338279944) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 9445669789237164769288) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957683957892) (lf 12886237248) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405158271937331224) (lf 7822338308443889827870) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 5839069209) (lf 1071941933398343700) (lf 5839069209) (lf 5839069209)) (node (lf 70927023611969) (lf 107762072190996) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 9445624769733565399078) (lf 4630585349)) (node (lf 10551960982613777399830) (lf 810727102596153360) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806492703664705601592) (lf 123156845821996) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 1130537658029604902) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 3309929) (lf 2885787659) (lf 2885787659)) (node (lf 1044936279962452104) (lf 864774696171208728) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15772262603) (lf 14227767368) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1130537662727225452) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605750792) (lf 954848888547205148) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702591025331) (lf 7822338307344378200092) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430150867) (lf 137998104920076) (lf 14430150867) (lf 14430150867)) (node (lf 13798732086116386390102) (lf 9395634188) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 100615582834835) (lf 963886874261880899) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288604825) (lf 11544100908) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827019) (lf 1130537656955863062) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 127553416003606) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 9445669815625443835960) (lf 13221666949)) (node (lf 1466531) (lf 9664266256) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 1008905279020531764) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 1130511270958104632) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743115) (lf 3228023) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403964965) (lf 6346391615862070296604) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 139653010145376) (lf 112713566560397) (lf 112713566560397)) (node (lf 1648386740300103782) (lf 9127198728) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 14161207443) (lf 100066832859171) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 11275583518) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 1107970729880502284) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896633) (lf 828739301008605196) (lf 16577896633) (lf 16577896633))) (node (node (lf 7895918115861830975622) (lf 6346364587667236257808) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056381) (lf 1008911880922333248) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 16846028880) (lf 6510338135) (lf 6510338135)) (node (lf 3260681) (lf 129753378816036) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 9445831973799331790956) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 85772107743256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276495052932) (lf 8265006136212335362102) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798631) (lf 1071964473856475204) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046280383705464964) (lf 3178881) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11476983951) (lf 954855490448949276) (lf 11476983951) (lf 11476983951)) (node (lf 5436399631) (lf 738675560167014408) (lf 5436399631) (lf 5436399631)) (node (lf 17248919761) (lf 7305739390291907379208) (lf 17248919761) (lf 17248919761))) (node (node (lf 117108525670547) (lf 13087637548) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669479) (lf 9371756724247253647390) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038389123694614) (lf 1107970730014720014) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007723) (lf 114358739402766) (lf 1007723) (lf 1007723))) (node (node (lf 10330428896601853558792) (lf 85771570872336) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094074925) (lf 15033761888) (lf 4094074925) (lf 4094074925)) (node (lf 1144037465621446814) (lf 137999715532836) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3162391) (lf 108863999754296) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 140751448047696) (lf 1204359)) (node (lf 10478020865789331144716) (lf 11275468816) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114341567) (lf 7896071249239915102252) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 882796796832153638) (lf 1925349) (lf 1925349))) (node (node (lf 92919001325703) (lf 3473761) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168335497) (lf 94568200896536) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436416069) (lf 112163071557696) (lf 5436416069) (lf 5436416069)) (node (lf 1908967) (lf 1130533262801600592) (lf 1908967) (lf 1908967))) (node (node (lf 26939175854093) (lf 810737553325326360) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308920467) (lf 7822239228152575868956) (lf 16308920467) (lf 16308920467)) (node (lf 44535388905489) (lf 1098963530357309448) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662549) (lf 9445795890026731372552) (lf 16443662549) (lf 16443662549))) (node (node (lf 17044108140551) (lf 1144019866924638272) (lf 17044108140551) (lf 17044108140551)) (node (lf 106115288719529) (lf 9371900839435329765406) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510157849) (lf 738675561106538518) (lf 6510157849) (lf 6510157849)) (node (lf 2105599) (lf 135249863294996) (lf 2105599) (lf 2105599)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 891820483057057840) (lf 2483200005)) (node (lf 855771350710796430) (lf 7084369458605781860368) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624304824) (lf 7822239241346715402292) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258149) (lf 138001863180336) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3244397) (lf 11476787339) (lf 11476787339)) (node (lf 10994736873683535806474) (lf 918817891968155672) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1679437) (lf 17046683720) (lf 1679437) (lf 1679437)) (node (lf 1639370194860736556) (lf 7305541231908302716936) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 114908697059465) (lf 864780749256523806) (lf 114908697059465) (lf 114908697059465)) (node (lf 103916265447573) (lf 7896161312436369653788) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 891797947766325260) (lf 14430134419) (lf 14430134419)) (node (lf 16577880247) (lf 114358605185036) (lf 16577880247) (lf 16577880247))) (node (node (lf 118208171548823) (lf 14227767363) (lf 118208171548823) (lf 118208171548823)) (node (lf 7084382990303170461848) (lf 918833291304992820) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 2056403) (lf 16845668388) (lf 2056403) (lf 2056403)) (node (lf 3318163) (lf 9445561710542689075222) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 8560226106682844512324) (lf 1006706695)) (node (lf 10773132750418740527108) (lf 116557896908816) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042086981) (lf 7896125296833490157620) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 1130531062167699512) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321394720901) (lf 3342711) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926403915789) (lf 711654507863588892) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 114359612170320) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958119) (lf 114358336749576) (lf 1958119) (lf 1958119))) (node (node (lf 29139004465171) (lf 11275624520) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508519) (lf 7084324430306089467934) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098995421161226388) (lf 10403037198) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248985321) (lf 7305793435686459179020) (lf 17248985321) (lf 17248985321))) (node (node (lf 7896026205551422750854) (lf 7822104113566684741648) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056383) (lf 116559507521608) (lf 2056383) (lf 2056383)) (node (lf 778327) (lf 15973179502) (lf 778327) (lf 778327)) (node (lf 3178765) (lf 107763280150566) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3408207) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 7084261376612771282968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 12214403126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1107993270875504708) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 702640711203520528) (lf 1171471) (lf 1171471)) (node (lf 130854635782310) (lf 6715389547731715719196) (lf 130854635782310) (lf 130854635782310)) (node (lf 7449698319) (lf 85221278351368) (lf 7449698319) (lf 7449698319)) (node (lf 140753462198480) (lf 8560172030501967134728) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 117108525703317) (lf 12080144436) (lf 117108525703317) (lf 117108525703317)) (node (lf 7010591510958326464662) (lf 7822239229252087496734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068439) (lf 1130493676355878932) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089087) (lf 9445480641351349747726) (lf 2089087) (lf 2089087))) (node (node (lf 101715094446217) (lf 6641539514444890226704) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 810742495758942252) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474257) (lf 1130511269615927332) (lf 141302345474257) (lf 141302345474257)) (node (lf 3424537) (lf 135252279214136) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 130855037943876) (lf 90117)) (node (lf 101165338640520) (lf 86871082516496) (lf 101165338640520) (lf 101165338640520)) (node (lf 864795044384964764) (lf 98967589650476) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 140752589668560) (lf 1062939682415673380) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 7305658333200028598407) (lf 3424599) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10847144912192639614982) (lf 864783497632940056) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575395639430) (lf 9371864823832450269238) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 1130531063107223622) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961376916589078724614) (lf 79169669586960) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 35737416605713) (lf 94568469331996) (lf 35737416605713) (lf 35737416605713)) (node (lf 12322848423588385046542) (lf 1130511267736879112) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7852679251) (lf 8560181037701221892104) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108525670533) (lf 12214362166) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 7822284265248361283614) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 1130504671472320532) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 115457101795695841518534718) (lf 8560181040999756775438) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335443) (lf 3260711) (lf 135255903092846) (lf 1335443)) (node (lf 846763051944411276) (lf 774698305577123856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2089151) (lf 1144008871808401452) (lf 2089151) (lf 2089151)) (node (lf 1990887) (lf 1130517866820010022) (lf 1990887) (lf 1990887))) (node (node (lf 6198790635083801870468) (lf 3195235) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 7896017195049270280216) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 117660629778496) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241449) (lf 1153059507275825232) (lf 15638241449) (lf 15638241449))) (node (node (lf 26939175837705) (lf 954846689523949592) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864357) (lf 7822284264148849655836) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206673) (lf 698139315498287116) (lf 15101206673) (lf 15101206673)) (node (lf 16443416757) (lf 7305550241306580729868) (lf 16443416757) (lf 16443416757))) (node (node (lf 47830836371475) (lf 116553870278723) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416639129) (lf 139648580960286) (lf 12416639129) (lf 12416639129)) (node (lf 12765696389844098957338) (lf 1130512368188047382) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 2105569) (lf 7305739396888977145876) (lf 2105569) (lf 2105569)))) (node (node (node (lf 10000343173) (lf 3211577) (lf 1153030364848504880) (lf 10000343173)) (node (lf 303139) (lf 100065222246416) (lf 303139) (lf 303139)) (node (lf 140750441906360) (lf 7527136372163099492404) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852564517) (lf 127553751547952) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957921293) (lf 3285391) (lf 24740957921293) (lf 24740957921293)) (node (lf 1925291) (lf 112160387203096) (lf 1925291) (lf 1925291)) (node (lf 59928551661581) (lf 123158993305676) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676941) (lf 7305577260705321746440) (lf 15906676941) (lf 15906676941))) (node (node (lf 114358941237384) (lf 10940039198) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702859460773) (lf 139648446742556) (lf 134702859460773) (lf 134702859460773)) (node (lf 5704818709) (lf 1130531059214909452) (lf 5704818709) (lf 5704818709)) (node (lf 16577781943) (lf 738667307924226060) (lf 16577781943) (lf 16577781943))) (node (node (lf 118208171532435) (lf 15033172035) (lf 118208171532435) (lf 118208171532435)) (node (lf 1007679) (lf 963870387090407478) (lf 1007679) (lf 1007679)) (node (lf 15101305045) (lf 12349300792) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 9445804904922567524374) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617368583) (lf 3293509) (lf 9003056051943247773766) (lf 2617368583)) (node (lf 95119098552453) (lf 756690509505986584) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 116560312827956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 1130512371275055172) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 9371657643955939688476) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 698136016694919176) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248936173) (lf 9445471630853560107016) (lf 17248936173) (lf 17248936173))) (node (node (lf 29139004465157) (lf 864785697394393132) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855654) (lf 9371720695450234617886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7986667591) (lf 882790748645785614) (lf 7986667591) (lf 7986667591)) (node (lf 1153056760913526968) (lf 9445624755439914237964) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 31337759301641) (lf 6346382602065745772560) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056363) (lf 13691584588) (lf 2056363) (lf 2056363)) (node (lf 8523603999) (lf 16509788278) (lf 8523603999) (lf 8523603999)) (node (lf 3375377) (lf 13288128560) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 127556637229126) (lf 77978150488493595035746308)) (node (lf 253979) (lf 819747500822282256) (lf 253979) (lf 253979)) (node (lf 8523358271) (lf 7527091331768779194412) (lf 8523358271) (lf 8523358271)) (node (lf 827459) (lf 1130534359360454692) (lf 827459) (lf 827459))) (node (node (lf 79791760533807327459983364) (lf 3391835) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875314855) (lf 963862689435271192) (lf 127005875314855) (lf 127005875314855)) (node (lf 40136939708425) (lf 117659958689846) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 1130534361642156102) (lf 1908841) (lf 1908841))) (node (node (lf 9731956871) (lf 9663963152) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 7822230220953321111580) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 1130517864806744072) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 9076689871766028861448) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822122132367603810436) (lf 954868679756505152) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558553) (lf 954849988058873886) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839167513) (lf 936833944576983060) (lf 5839167513) (lf 5839167513)) (node (lf 9445881521099197104318) (lf 91269397528596) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 872488965) (lf 3375405) (lf 9445615761434799013924) (lf 872488965)) (node (lf 8117414155484147122316) (lf 9371720687753653223440) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738222010417) (lf 116559775957036) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925283) (lf 1130533259983028262) (lf 1925283) (lf 1925283))) (node (node (lf 756688309946753158) (lf 3211625) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1044928033423917192) (lf 7822239225953552613400) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7047028745) (lf 954875276826345544) (lf 7047028745) (lf 7047028745)) (node (lf 16040960235) (lf 1130534363923857512) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035244958226898321416) (lf 10201096216) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93091568025198314593337380) (lf 918820090991411228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7718215763) (lf 1130493675819008012) (lf 7718215763) (lf 7718215763)) (node (lf 69826975260727) (lf 82472767504396) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 84023517546404981246148614) (lf 954875276826345539) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973658265) (lf 918828893258481708) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056413) (lf 1130533258909286422) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 9445831925420820168724) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3506491) (lf 8560172056890246201400) (lf 11074117765)) (node (lf 1351843) (lf 9371810759746200797200) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 918833285130944564) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 130852286480432) (lf 16443580645) (lf 16443580645))) (node (node (lf 80999653353768227677749252) (lf 3309941) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 123155503644696) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 139652204838996) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 7305586267904576503816) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 94569275613228) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 918826693564137502) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 1071941932861472780) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372058511608756486326) (lf 7305658327697637818380) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782210711) (lf 5756068777307456864272) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 918839888374759488) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 13288824902) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 108862657576996) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 9445831952908610863174) (lf 4765048839)) (node (lf 99517413499013) (lf 7526974227183351070744) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276964839618) (lf 9371954894725486215220) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449927751) (lf 1130531062973005892) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552966797) (lf 3473791) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062952877763674252) (lf 864783497901375516) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449747531) (lf 1130485978969063432) (lf 7449747531) (lf 7449747531)) (node (lf 17248936145) (lf 1044909887320358920) (lf 17248936145) (lf 17248936145))) (node (node (lf 99516071190675) (lf 918828892922937388) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730988573316399126) (lf 7822230222052832739358) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426781003799) (lf 1044920335231418382) (lf 65426781003799) (lf 65426781003799)) (node (lf 140753864818872) (lf 9529851918) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1677893641) (lf 702640711539064848) (lf 1677893641) (lf 1677893641)) (node (lf 4362575925) (lf 1144030864859971668) (lf 4362575925) (lf 4362575925)) (node (lf 17114587351) (lf 747687708499165220) (lf 17114587351) (lf 17114587351)) (node (lf 3522833) (lf 16509747248) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 140750776959046) (lf 1335429)) (node (lf 1269907) (lf 954855489643642896) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 864785691287486508) (lf 12953575607) (lf 12953575607)) (node (lf 876611) (lf 1130538757407031332) (lf 876611) (lf 876611))) (node (node (lf 9740205143287027277828) (lf 3318163) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 101716168335525) (lf 6641602569237720039448) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047028807) (lf 12885491776) (lf 7047028807) (lf 7047028807)) (node (lf 1621353597059760200) (lf 1044949473161969744) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 711647915559436422) (lf 1143993478645571600) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308936883) (lf 9371756723147742019612) (lf 16308936883) (lf 16308936883)) (node (lf 5436416017) (lf 1130533257969762312) (lf 5436416017) (lf 5436416017)) (node (lf 64329148440629) (lf 8781695088973470040072) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7822230220957885309060) (lf 12885450816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107974313) (lf 112160789856286) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510256201) (lf 1130537656821645332) (lf 6510256201) (lf 6510256201)) (node (lf 211114890608736) (lf 108861583835156) (lf 211114890608736) (lf 211114890608736)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 9445669805729839185958) (lf 1409392645)) (node (lf 10551960982613777399822) (lf 7527082309176361648144) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806492703664705601584) (lf 139649520484396) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7315726437) (lf 1107976778201088038) (lf 7315726437) (lf 7315726437))) (node (node (lf 80396297311661228071944203) (lf 3342697) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1400875) (lf 7822284261949826400280) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 14362001480) (lf 13758980235) (lf 13758980235)) (node (lf 59930162339885) (lf 1130537662861443182) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10035389090457605734408) (lf 10940022812) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 99517816152213) (lf 7896125283639350624284) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309199059) (lf 828747552983023628) (lf 16309199059) (lf 16309199059)) (node (lf 13798700558169410289718) (lf 101164465455116) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118207768879251) (lf 963886881576763476) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526441) (lf 819754099502661684) (lf 12953526441) (lf 12953526441)) (node (lf 2056415) (lf 1130538756467507222) (lf 2056415) (lf 2056415)) (node (lf 3260675) (lf 135249997512726) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 7674737355146901635140) (lf 13221798021)) (node (lf 1351717) (lf 7822338300747308433424) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 12080185396) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 891813891691561016) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787531) (lf 3252619) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941055082509) (lf 6641539521041959993372) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 85221681618958) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718443) (lf 101164197019656) (lf 17114718443) (lf 17114718443))) (node (node (lf 7748434236364146507923) (lf 100066833752118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1144006674933071902) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 698139315632504846) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249001705) (lf 936825693676109836) (lf 17249001705) (lf 17249001705))) (node (node (lf 7896026205551489900690) (lf 6641512492847125954576) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564851) (lf 12886278208) (lf 1564851) (lf 1564851)) (node (lf 794719) (lf 15570526312) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 135250937036836) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 9371648634557661675544) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670172895966150788) (lf 105565330604086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 1130534361507938372) (lf 6912794663) (lf 6912794663))) (node (node (lf 7527046286980976582794) (lf 3211649) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583335) (lf 11275567132) (lf 16040583335) (lf 16040583335)) (node (lf 7449747471) (lf 1130493675550572552) (lf 7449747471) (lf 7449747471)) (node (lf 17248886993) (lf 8560117987306438590472) (lf 17248886993) (lf 17248886993))) (node (node (lf 117110136283283) (lf 819754099167117364) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669463) (lf 7084369466302363254814) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 698140415546802196) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089211) (lf 127552879132686) (lf 2089211) (lf 2089211))) (node (node (lf 84122774184073) (lf 9371648630159615164432) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074909) (lf 17047027838) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 828752501791981604) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 114361557975096) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 130857453863016) (lf 1335431)) (node (lf 1279038238836817932) (lf 1144006673993547792) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564855) (lf 105564659515436) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 1130511269750145062) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432581) (lf 3490145) (lf 84122371432581) (lf 84122371432581)) (node (lf 128105521160359) (lf 6715425574329711493144) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 9371864829330008408128) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257833) (lf 1071971070926241872) (lf 15638257833) (lf 15638257833))) (node (node (lf 44531361898509) (lf 819744752580083736) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929043885775664726162) (lf 7896026204447548293148) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 1130537656016338952) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662517) (lf 9445804897225986129928) (lf 16443662517) (lf 16443662517))) (node (node (lf 30238650343447) (lf 112155286896675) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719513) (lf 117658348077086) (lf 106115288719513) (lf 106115288719513)) (node (lf 1549291054145634328) (lf 1130493676490096662) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 17249067233) (lf 140747421515796) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 936856480001851440) (lf 4630683653)) (node (lf 999886538786652302) (lf 819734301850910736) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 8264961099116549947444) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 108862053597232) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3260781) (lf 13624270987) (lf 13624270987)) (node (lf 1417387) (lf 954846689523990552) (lf 1417387) (lf 1417387)) (node (lf 42336231399437) (lf 116561923440716) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639370194458083372) (lf 9445363544462503018504) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 114908697043081) (lf 864777994370547742) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716973625493) (lf 116558702215196) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1130512367516958732) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 127552744914956) (lf 17114783975) (lf 17114783975))) (node (node (lf 100615582834823) (lf 1008923977362178134) (lf 100615582834823) (lf 100615582834823)) (node (lf 516157) (lf 954862088324022324) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 11141341222) (lf 1728667) (lf 1728667)) (node (lf 3326211) (lf 8560181045397803286550) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 9445669822222513602628) (lf 1543577607)) (node (lf 10773348927599370608674) (lf 9371900831738748370960) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 46734412128261) (lf 8265060178308352278580) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 1130533261190987832) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743109) (lf 3449251) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421184014633310388236) (lf 7526983236581629083676) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960629957) (lf 129752774959212) (lf 130306960629957) (lf 130306960629957)) (node (lf 2089199) (lf 127552476479496) (lf 2089199) (lf 2089199))) (node (node (lf 46731190509587) (lf 13087604808) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424767508503) (lf 774706002158518302) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002017000365523092) (lf 738675560569667598) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248985273) (lf 8560172032700990390284) (lf 17248985273) (lf 17248985273))) (node (node (lf 1253401) (lf 83572547584016) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 117659019165768) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 16846274670) (lf 8523604055) (lf 8523604055)) (node (lf 3195149) (lf 108862791794726) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 86871619387416) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 1144014369366540342) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257831) (lf 936857584546742342) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140973579) (lf 711647910458277904) (lf 1140973579) (lf 1140973579)) (node (lf 130853293572238) (lf 7084324429206577840156) (lf 130853293572238) (lf 130853293572238)) (node (lf 7449862215) (lf 137997836484616) (lf 7449862215) (lf 7449862215)) (node (lf 140753462165712) (lf 8781532959386884407304) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 99516071190661) (lf 864791194952532022) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 8264961087021922041886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 747682760227078164) (lf 135804116066455) (lf 135804116066455)) (node (lf 70927023792239) (lf 7305793436785970806798) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 828746454143238280) (lf 6715326490739862650896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559197) (lf 7527082324569524437036) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942032) (lf 891802896575283236) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375389) (lf 140749837434936) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 135253084520516) (lf 155653)) (node (lf 101165338624136) (lf 9371657637358869921808) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564735) (lf 9371756731943835041836) (lf 1564735) (lf 1564735)) (node (lf 140752589652176) (lf 1062939680268189732) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1122313) (lf 3211609) (lf 1122313) (lf 1122313)) (node (lf 12282306727) (lf 92369177870360) (lf 12282306727) (lf 12282306727)) (node (lf 44535120453701) (lf 7896161326730020814902) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 1062958374113345606) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365067) (lf 918813493921603600) (lf 87420906365067) (lf 87420906365067)) (node (lf 167130062790700) (lf 9371720694350722990108) (lf 167130062790700) (lf 167130062790700)) (node (lf 12322920488879407054862) (lf 891797947497889800) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7986896979) (lf 8707754990291166740488) (lf 7986896979) (lf 7986896979))) (node (node (lf 117110136348821) (lf 1144014371850010678) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 105563719991326) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 882790749048438804) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445881521099734106334) (lf 9445624756539425865742) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597587) (lf 3309863) (lf 135256305746036) (lf 1597587)) (node (lf 990878240020267148) (lf 7527046280379342618640) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325151) (lf 7822338316140471222316) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 1044926383417786406) (lf 1892547) (lf 1892547))) (node (node (lf 684626317392527492) (lf 3309923) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128105521160329) (lf 98966247473176) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047094345) (lf 9371909865326282195008) (lf 7047094345) (lf 7047094345)) (node (lf 1908905) (lf 1062977065811017832) (lf 1908905) (lf 1908905))) (node (node (lf 44531361882121) (lf 963853888912908312) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864341) (lf 7896071240443822080028) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329734800) (lf 698140415009931276) (lf 123159329734800) (lf 123159329734800)) (node (lf 134705544077493) (lf 8707502790911056789516) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 30238650327047) (lf 117653516124227) (lf 30238650327047) (lf 30238650327047)) (node (lf 106115288703145) (lf 810742502201393196) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827037) (lf 936833944711200790) (lf 1827037) (lf 1827037)) (node (lf 2105537) (lf 8560117993903508357140) (lf 2105537) (lf 2105537)))) (node (node (node (lf 11074084997) (lf 3277113) (lf 1153035862406725680) (lf 11074084997)) (node (lf 319523) (lf 7527136352371890192400) (lf 319523) (lf 319523)) (node (lf 565315) (lf 7896071253637961613364) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 138004279394352) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143965709) (lf 3482023) (lf 42333143965709) (lf 42333143965709)) (node (lf 15771984011) (lf 116558433779736) (lf 15771984011) (lf 15771984011)) (node (lf 12249124497688531386436) (lf 139651667968076) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906676909) (lf 8559955857719852957704) (lf 15906676909) (lf 15906676909))) (node (node (lf 114358941221000) (lf 10603749406) (lf 114358941221000) (lf 114358941221000)) (node (lf 134702322458773) (lf 774711505488019486) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852433429) (lf 1062926485121359884) (lf 7852433429) (lf 7852433429)) (node (lf 16577650871) (lf 7305649320498383061004) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145171) (lf 15033983072) (lf 118209782145171) (lf 118209782145171)) (node (lf 417835) (lf 1008906383364194358) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 16845832248) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 11006246948) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 9076843028238220197958) (lf 4764852231)) (node (lf 125905692598437) (lf 6346382606463792283672) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 9371900851529957670964) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 936856485035114564) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049477) (lf 3383707) (lf 95118293049477) (lf 95118293049477)) (node (lf 846771849111306380) (lf 774711505353801756) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854109071898132620) (lf 1130481580922486792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960209) (lf 9445480638052814864392) (lf 16040960209) (lf 16040960209))) (node (node (lf 46732801187861) (lf 878307491996762156) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 6715425577628246376478) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839052823) (lf 1130511268139532302) (lf 5839052823) (lf 5839052823)) (node (lf 140753999134904) (lf 9445669791436188024844) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1677910025) (lf 6641530507245635469328) (lf 1677910025) (lf 1677910025)) (node (lf 2056347) (lf 1144026466813460556) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 16846340214) (lf 15101321431) (lf 15101321431)) (node (lf 3408145) (lf 13959299120) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 129755660517446) (lf 1106053)) (node (lf 221195) (lf 864783497096069136) (lf 221195) (lf 221195)) (node (lf 4228309023) (lf 7822239236948668891180) (lf 4228309023) (lf 4228309023)) (node (lf 827427) (lf 1098968479434702884) (lf 827427) (lf 827427))) (node (node (lf 9740205138888510980100) (lf 3473755) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282290311) (lf 1008898685709058072) (lf 12282290311) (lf 12282290311)) (node (lf 5436416071) (lf 123157516910646) (lf 5436416071) (lf 5436416071)) (node (lf 1621353597059760200) (lf 1130537660177088582) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10671497359) (lf 10939924496) (lf 10671497359) (lf 10671497359)) (node (lf 3691421747) (lf 7896017197248293535772) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 1044920334828765192) (lf 6510223437) (lf 6510223437)) (node (lf 16309182643) (lf 9445624753240890982408) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822230220957885309074) (lf 963875879145463872) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953542169) (lf 963857187447832606) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510272585) (lf 1044920335634071572) (lf 6510272585) (lf 6510272585)) (node (lf 9408965512754617893054) (lf 9932505108) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 8560181053094384680996) (lf 1409359877)) (node (lf 1302559) (lf 6715425569931664982032) (lf 1302559) (lf 1302559)) (node (lf 70922862534705) (lf 9371900847131911159852) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990819) (lf 1071947981182058534) (lf 1990819) (lf 1990819))) (node (node (lf 756688309946753156) (lf 3228009) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8560118005452542083208) (lf 100065759117336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 630859) (lf 13690830920) (lf 630859) (lf 630859)) (node (lf 16040943819) (lf 1108013062084804712) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389073414974177288) (lf 711654507528044572) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93091568025198314593337364) (lf 954848888547246108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933395) (lf 747682759690207244) (lf 5704933395) (lf 5704933395)) (node (lf 65428660084791) (lf 90169349013516) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 84023517546408279848181766) (lf 963882476215304259) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416622761) (lf 954857690277511212) (lf 12416622761) (lf 12416622761)) (node (lf 1810587) (lf 1130534358420930582) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 101165136543766) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 7674737348549831868472) (lf 13221601413)) (node (lf 1368227) (lf 918813493921644560) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 954862082686779444) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 138005084799024) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017446539126980612) (lf 3162487) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416811) (lf 139648178307096) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724082829) (lf 123159664394326) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735147) (lf 9445408580458776805384) (lf 8523735147) (lf 8523735147))) (node (node (lf 12013707411) (lf 107213927809068) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 954855490583167006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206597) (lf 1098963530625744908) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249001717) (lf 8707610877302113878028) (lf 17249001717) (lf 17249001717))) (node (node (lf 118209782145159) (lf 5829855753602429288464) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 954868685393788992) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 16845946950) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 114360215797796) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79187223900077411688054791) (lf 3293511) (lf 9445804936808404729936) (lf 79187223900077411688054791)) (node (lf 125906229502117) (lf 7822122132363240767512) (lf 125906229502117) (lf 125906229502117)) (node (lf 954875284410613892) (lf 139650057355316) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449927719) (lf 1062957274601717828) (lf 7449927719) (lf 7449927719))) (node (node (lf 6346382602072256233604) (lf 3506559) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 92369446305820) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436432399) (lf 10402988040) (lf 5436432399) (lf 5436432399)) (node (lf 17248919785) (lf 1152996279987863560) (lf 17248919785) (lf 17248919785))) (node (node (lf 117108257235091) (lf 918841537910636588) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957911) (lf 8264952079822667284510) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 1071941932995690510) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040507) (lf 107761669537806) (lf 1040507) (lf 1040507))) (node (node (lf 3825410069) (lf 7526974222785304559632) (lf 3825410069) (lf 3825410069)) (node (lf 4362575917) (lf 14362673238) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 1130494776941264932) (lf 14967038111) (lf 14967038111)) (node (lf 3195157) (lf 17180917808) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 127557308317776) (lf 1597573)) (node (lf 1269899) (lf 963862688898400272) (lf 1269899) (lf 1269899)) (node (lf 1581247) (lf 7527136367765052981292) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 1153011674963247140) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84122371432583) (lf 3375457) (lf 84122371432583) (lf 84122371432583)) (node (lf 92919941079177) (lf 7527046284777389129752) (lf 92919941079177) (lf 92919941079177)) (node (lf 4899528713) (lf 7822338327135587500096) (lf 4899528713) (lf 4899528713)) (node (lf 197919140266056) (lf 1130531063778312272) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 1187857) (lf 702645109250031640) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 7084369465202851627036) (lf 12282388627) (lf 12282388627)) (node (lf 6510223377) (lf 1071941932593037320) (lf 6510223377) (lf 6510223377)) (node (lf 1675403390463279188) (lf 9076842994153359736840) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 9371864810638310735902) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510256153) (lf 1130538756333289492) (lf 6510256153) (lf 6510256153)) (node (lf 211114890608704) (lf 114359142055956) (lf 211114890608704) (lf 211114890608704)))) (node (node (node (lf 2483134469) (lf 3309873) (lf 9445804913718660546598) (lf 2483134469)) (node (lf 86441664369572064459407374) (lf 7822230214356251344912) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806492703664705568816) (lf 819754093060210740) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7852597349) (lf 138001057775664) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3178861) (lf 9597722763) (lf 9597722763)) (node (lf 3020251147) (lf 105563317338136) (lf 3020251147) (lf 3020251147)) (node (lf 15772246155) (lf 1144031961552699464) (lf 15772246155) (lf 15772246155)) (node (lf 1639370194860933164) (lf 76974940848136) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 79724190736521) (lf 10469531676) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573477) (lf 112160655638556) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916691) (lf 882790748511567884) (lf 14295916691) (lf 14295916691)) (node (lf 17114783987) (lf 107761535320076) (lf 17114783987) (lf 17114783987))) (node (node (lf 87421443301511) (lf 1008922877850550356) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526425) (lf 864790095776448564) (lf 12953526425) (lf 12953526425)) (node (lf 1826971) (lf 11007123492) (lf 1826971) (lf 1826971)) (node (lf 3285391) (lf 140747555733526) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 3473729) (lf 8560181070686570725444) (lf 7231862348606289805445)) (node (lf 29140078338053) (lf 112159850332176) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734412161093) (lf 1144013269854912564) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1130512370469748792) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049483) (lf 3277175) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926672416805) (lf 6715326497336932417564) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 90170356359204) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958123) (lf 107761266884616) (lf 1958123) (lf 1958123))) (node (node (lf 1220629) (lf 100066832965686) (lf 1220629) (lf 1220629)) (node (lf 65424767508531) (lf 6641602572536254922782) (lf 65424767508531) (lf 65424767508531)) (node (lf 990909030104334484) (lf 698140415144149006) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249001657) (lf 7305739392490930634764) (lf 17249001657) (lf 17249001657))) (node (node (lf 7896026202252887867526) (lf 684626313029550096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564843) (lf 1144019869743693888) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 16846225512) (lf 8523620447) (lf 8523620447)) (node (lf 3326217) (lf 140748495257636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3539277) (lf 13355786375) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 756691609017630744) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 9371810780636921724982) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1098986071620747332) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046286980775231620) (lf 3244417) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040386703) (lf 1144006674798854172) (lf 16040386703) (lf 16040386703)) (node (lf 7449698375) (lf 747682759421771784) (lf 7449698375) (lf 7449698375)) (node (lf 140753462198504) (lf 7305793433487435923464) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 86321931657349) (lf 864790095440904244) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418967) (lf 819741998432305182) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068487) (lf 16845537300) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056435) (lf 135249460641806) (lf 2056435) (lf 2056435))) (node (node (lf 101715094462613) (lf 756691608480759824) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094009373) (lf 6715425585324827770924) (lf 4094009373) (lf 4094009373)) (node (lf 8657838161) (lf 1130504672546062372) (lf 8657838161) (lf 8657838161)) (node (lf 3326231) (lf 127555697705016) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 135255500439656) (lf 1597575)) (node (lf 1279055281468424212) (lf 6641602564839673528336) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12819292319) (lf 9371810775139363586092) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 891803996086911014) (lf 1876163) (lf 1876163))) (node (node (lf 92918464454789) (lf 3514795) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402121) (lf 810731500642664472) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 7896161332227578953792) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257833) (lf 1130534362313244752) (lf 15638257833) (lf 15638257833))) (node (node (lf 26939175854089) (lf 864780748853870616) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 100066027552796) (lf 1482805) (lf 1482805)) (node (lf 53331750363153) (lf 1107970729612066824) (lf 53331750363153) (lf 53331750363153)) (node (lf 134706483601589) (lf 9445831918823750402056) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47830836387863) (lf 112161125400648) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526455) (lf 9371909846634584522782) (lf 12953526455) (lf 12953526455)) (node (lf 1549285556453179416) (lf 1130504671606538262) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 17249067201) (lf 7231862348601457147924) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 1044942872669356080) (lf 4630814725)) (node (lf 999903581552459926) (lf 7527091316375616405520) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 100067638165556) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 138001997414448) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 3309933) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 963853888912949272) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 9371900864724097204300) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726093) (lf 78074452492296) (lf 15906726093) (lf 15906726093))) (node (node (lf 79724123619464) (lf 86866250981406) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025317) (lf 9371900838335818137628) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933445) (lf 936833944040112140) (lf 5704933445) (lf 5704933445)) (node (lf 17114783959) (lf 129751768203276) (lf 17114783959) (lf 17114783959))) (node (node (lf 118207768879239) (lf 14362632278) (lf 118207768879239) (lf 118207768879239)) (node (lf 499763) (lf 1008905283852566580) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 16845684774) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 9445624760937472376854) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 9445795923012080205892) (lf 2617319431)) (node (lf 10773348923200854310916) (lf 117657408552976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115943860034904130) (lf 112162266251316) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9003074085041038983332) (lf 1130537659237564472) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112709673787525) (lf 3187075) (lf 112709673787525) (lf 112709673787525)) (node (lf 90673421238059478307602444) (lf 7822131141761518780444) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886822541) (lf 130852286586990) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 135249057988616) (lf 17114718443) (lf 17114718443))) (node (node (lf 29139004497941) (lf 1376419) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633258007) (lf 7527046288075924013086) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098999269653250196) (lf 1130493675953225742) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443580601) (lf 8707745985290935238668) (lf 16443580601) (lf 16443580601))) (node (node (lf 13745439023113) (lf 9371630615761105649680) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466523) (lf 123156577386568) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 16846323828) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 135251071254566) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 11208417415) (lf 11208417415)) (node (lf 1324087979878400006) (lf 774711505085366296) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 126458200121538) (lf 7822338321638029361206) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577847527) (lf 1130517868967493702) (lf 16577847527) (lf 16577847527))) (node (node (lf 2080514063) (lf 810727102260609040) (lf 2080514063) (lf 2080514063)) (node (lf 130854635782286) (lf 774704902646890524) (lf 130854635782286) (lf 130854635782286)) (node (lf 6375923727) (lf 828747552714588168) (lf 6375923727) (lf 6375923727)) (node (lf 140753327947984) (lf 9076680864566774104072) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 117108257235077) (lf 100060390514742) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 100066161770526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 1130494775867523092) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 115457138711704186634747998) (lf 7674728318260832927758) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 84122707067016) (lf 7084261372214724771856) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058221) (lf 7822230229749414133804) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095056) (lf 1130512369127571492) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391773) (lf 108864805060676) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90119) (lf 3408159) (lf 140750642741316) (lf 90119)) (node (lf 1269787) (lf 774711504548495376) (lf 1269787) (lf 1269787)) (node (lf 4362592311) (lf 7084369473998944649260) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 1130533259848810532) (lf 843877) (lf 843877))) (node (node (lf 40133852274697) (lf 3277145) (lf 40133852274697) (lf 40133852274697)) (node (lf 11342766215) (lf 918826693161484312) (lf 11342766215) (lf 11342766215)) (node (lf 4899528773) (lf 116560447045686) (lf 4899528773) (lf 4899528773)) (node (lf 15503777959) (lf 1130533262130511942) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956875) (lf 918841536031588368) (lf 9731956875) (lf 9731956875)) (node (lf 167129056116752) (lf 6715425576528734748700) (lf 167129056116752) (lf 167129056116752)) (node (lf 12322920488879004368910) (lf 1130512367248523272) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16577896691) (lf 8781541966586139164680) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283269) (lf 105557948653632) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558581) (lf 9371810767442782191646) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510272597) (lf 891797948303196180) (lf 6510272597) (lf 6510272597)) (node (lf 9445881521099734106302) (lf 8560226076996030562318) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 140753863966836) (lf 7158066364012550996100)) (node (lf 990895282651873428) (lf 7822194185559232315408) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581121) (lf 112161729380396) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 1130531060959739942) (lf 1892515) (lf 1892515))) (node (node (lf 756683911430455428) (lf 3539301) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 828755251310133384) (lf 9371756720948718764056) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436416009) (lf 123158187999296) (lf 5436416009) (lf 5436416009)) (node (lf 7449976939) (lf 1130533264412213352) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398541) (lf 10200834072) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987297813) (lf 105563585773596) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 10403020812) (lf 1728595) (lf 1728595)) (node (lf 1103514964915290292) (lf 81373255860236) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47832447049751) (lf 589891) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288703129) (lf 819749701456150572) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810643) (lf 1044920335768289302) (lf 1810643) (lf 1810643)) (node (lf 17248821441) (lf 8560181044298291658772) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 7305793459875714990136) (lf 13221568645)) (node (lf 352291) (lf 7822284257551779889168) (lf 352291) (lf 352291)) (node (lf 581699) (lf 105565196386356) (lf 581699) (lf 581699)) (node (lf 107598678076773038304034852) (lf 129752774836272) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 42334217707533) (lf 3195253) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417261) (lf 9371900836136794882072) (lf 1417261) (lf 1417261)) (node (lf 12248998395249496195084) (lf 117661971955796) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906480301) (lf 9445399573259522048008) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 1144003926154002462) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 864783498035593246) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 1062934733606715404) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805995245751) (lf 8707601870102859120652) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985488007) (lf 17046986878) (lf 100615985488007) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 12215189558) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 13154607172) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 101166076067876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3162439) (lf 9445795924111591833670) (lf 2617434119)) (node (lf 99517145063557) (lf 6715317487938654404632) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377247941) (lf 117659824472116) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 1130517868833275972) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093893) (lf 3408255) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062952877763674276) (lf 810740302372831260) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854107422429315212) (lf 698139315229851656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248936169) (lf 882780298319101960) (lf 17248936169) (lf 17248936169))) (node (node (lf 83418980840614172431630340) (lf 94568939323436) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104703966975552176150) (lf 810734799177547806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7986667543) (lf 891797947900542990) (lf 7986667543) (lf 7986667543)) (node (lf 135256306679992) (lf 81373390077966) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 3825410071) (lf 6715317483540607893520) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150015983770) (lf 963886879764824148) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 17181139072) (lf 17114603743) (lf 17114603743)) (node (lf 3457297) (lf 15570108464) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 130855172161606) (lf 1138821)) (node (lf 1286299) (lf 92368640999440) (lf 1286299) (lf 1286299)) (node (lf 8523341879) (lf 100067101294636) (lf 8523341879) (lf 8523341879)) (node (lf 942183) (lf 1130537657895387172) (lf 942183) (lf 942183))) (node (node (lf 9740205143286557491204) (lf 3490139) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503646887) (lf 11275534360) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874311) (lf 139650191573046) (lf 57729796874311) (lf 57729796874311)) (node (lf 197919140266084) (lf 1107994370387132486) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 10671480971) (lf 9664225296) (lf 10671480971) (lf 10671480971)) (node (lf 12282405043) (lf 8264952078723155656732) (lf 12282405043) (lf 12282405043)) (node (lf 5436448785) (lf 1130531058946473992) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056519836713138) (lf 8560226073697495678984) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230218758660702340) (lf 12885426211) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1405154423445291032) (lf 10603790366) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510272537) (lf 1130533258775068692) (lf 6510272537) (lf 6510272537)) (node (lf 2105473) (lf 101165002326036) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 9445624768634053771300) (lf 2483101701)) (node (lf 10551960965571011592206) (lf 7084360451406527102992) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11806208975238779568176) (lf 117659287601196) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 1098969578946330662) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 3260777) (lf 1006739467) (lf 1006739467)) (node (lf 1044936279962468488) (lf 9371765728147973521432) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 876619) (lf 1144026463994478664) (lf 876619) (lf 876619)) (node (lf 9224444023324234301610) (lf 1130534364192292972) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090457605750796) (lf 85766739353628) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101716973740197) (lf 10469572636) (lf 101716973740197) (lf 101716973740197)) (node (lf 102158438002440724053245970) (lf 85221546786828) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826975031351) (lf 91268860657676) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 87421443301523) (lf 13690830915) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622745) (lf 1008900885806055468) (lf 12416622745) (lf 12416622745)) (node (lf 1827027) (lf 1098963531296833558) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 108861718052886) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 8560181064089500958776) (lf 11074183301)) (node (lf 1400995) (lf 954842291477479440) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 963869282075738164) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 882806692436803640) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321394720907) (lf 3211639) (lf 86321394720907) (lf 86321394720907)) (node (lf 24741897609229) (lf 756691609286066204) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 139652339056726) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523735143) (lf 90169080578056) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013723795) (lf 98967322124340) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 1008898686111711262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 1130537656284774412) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896681) (lf 9445480640251838119948) (lf 16577896681) (lf 16577896681))) (node (node (lf 6715326495144419672198) (lf 756688309945827344) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548443) (lf 963875884648546368) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 13959913552) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 127554355527716) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3375437) (lf 9445831958406169002064) (lf 9597689991)) (node (lf 125906229436549) (lf 7895909108658213191704) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026932878448541828) (lf 7896071254737473241142) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798663) (lf 1130533261996294212) (lf 7986798663) (lf 7986798663))) (node (node (lf 7526974222789667537028) (lf 3539327) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062952877763625100) (lf 918826693429919772) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449747527) (lf 16845438984) (lf 7449747527) (lf 7449747527)) (node (lf 15906709713) (lf 7231952413996934955016) (lf 15906709713) (lf 15906709713))) (node (node (lf 99516339626131) (lf 11544059948) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 98966650126366) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 1130534357884059662) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007731) (lf 108861181181966) (lf 1007731) (lf 1007731))) (node (node (lf 3825410057) (lf 7822122127965194256400) (lf 3825410057) (lf 3825410057)) (node (lf 4362575901) (lf 1144031964371599446) (lf 4362575901) (lf 4362575901)) (node (lf 17114587295) (lf 90170355744804) (lf 17114587295) (lf 17114587295)) (node (lf 3277077) (lf 107764488110136) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 135253889826896) (lf 1138823)) (node (lf 1286173) (lf 1008898685172187152) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 7822284272944942678060) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 91269867372582) (lf 1892581) (lf 1892581))) (node (node (lf 92918464454791) (lf 3408225) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402149) (lf 7822194189957278826520) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 7896125303430559924288) (lf 57729259986953) (lf 57729259986953)) (node (lf 197919140249672) (lf 1062963871671484496) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 9346855575561) (lf 92369916723224) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 7527091322972686172188) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 1130534357481406472) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724904574675183108148) (lf 9445777875628221857800) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 17044108140563) (lf 1144019869408149568) (lf 17044108140563) (lf 17044108140563)) (node (lf 12416639157) (lf 116558836432926) (lf 12416639157) (lf 12416639157)) (node (lf 5704851481) (lf 16845553686) (lf 5704851481) (lf 5704851481)) (node (lf 211114890362944) (lf 127553281785876) (lf 211114890362944) (lf 211114890362944)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 936849882931986480) (lf 4630618117)) (node (lf 122606218043535) (lf 98965710602256) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806492703664571351088) (lf 7527091336166825705524) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7047258181) (lf 107762541953072) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 3195245) (lf 13624254603) (lf 13624254603)) (node (lf 7181017131) (lf 9371810764144247308312) (lf 7181017131) (lf 7181017131)) (node (lf 1053954476615417994) (lf 15033172040) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13429720636300764741676) (lf 7231754255613330292744) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114908697059469) (lf 878296495940796446) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916265447589) (lf 9371864809538799108124) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 1130511268005314572) (lf 16309215443) (lf 16309215443)) (node (lf 16577880279) (lf 108861046964236) (lf 16577880279) (lf 16577880279))) (node (node (lf 100615985504407) (lf 14228414548) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416524441) (lf 98967321378868) (lf 12416524441) (lf 12416524441)) (node (lf 1728715) (lf 11006861348) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 7305739397988488773654) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3506497) (lf 9445624786226239815748) (lf 1105927)) (node (lf 55528894341157) (lf 9371864802941729341456) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336097181701) (lf 7822338320538517733428) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547845) (lf 936849887965347896) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093899) (lf 3309943) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926672416781) (lf 7084261378811794538524) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724033677) (lf 10402881584) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 108860778528776) (lf 17114718439) (lf 17114718439))) (node (node (lf 15944596496403) (lf 105564391891008) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772698647) (lf 6715389548831227346974) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364884) (lf 1130485979371716622) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577798329) (lf 9445561705045130936332) (lf 16577798329) (lf 16577798329))) (node (node (lf 7896026205551489900678) (lf 7526956208386795044880) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564827) (lf 112161460944968) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 15838961772) (lf 6510338079) (lf 6510338079)) (node (lf 3358987) (lf 11140464678) (lf 3358987) (lf 3358987)))) (node (node (node (lf 10134610055) (lf 3359055) (lf 10134610055) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 6346391613663047041048) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5839069255) (lf 918834384642572342) (lf 5839069255) (lf 5839069255)) (node (lf 16577798375) (lf 1130537660042870852) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046286980976582788) (lf 684626312694005776) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 104465014505614) (lf 6641602571436743295004) (lf 104465014505614) (lf 104465014505614)) (node (lf 5033746447) (lf 1130494775062216712) (lf 5033746447) (lf 5033746447)) (node (lf 130857723298000) (lf 7674728314962298044424) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 99516339658901) (lf 12080930868) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968320663) (lf 7527091324072197799966) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 738675560972320788) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056427) (lf 140747018862606) (lf 2056427) (lf 2056427))) (node (node (lf 101715094462601) (lf 6346391609265000529936) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559221) (lf 7084360466799689891884) (lf 12953559221) (lf 12953559221)) (node (lf 1585337444088922192) (lf 882795697320525860) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3408153) (lf 129754720993336) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 140753058660456) (lf 1204363)) (node (lf 1279055281468424204) (lf 6715389541134645952528) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 17114325175) (lf 918828887084433452) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 1130512369261789222) (lf 1876131) (lf 1876131))) (node (node (lf 92919001325701) (lf 3539297) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168319113) (lf 7527082313574408159256) (lf 101716168319113) (lf 101716168319113)) (node (lf 7047028805) (lf 116561118134336) (lf 7047028805) (lf 7047028805)) (node (lf 1908965) (lf 1130537660848177232) (lf 1908965) (lf 1908965))) (node (node (lf 44531361898505) (lf 864774695835664408) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579221) (lf 9371765730346996776988) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101206733) (lf 1130538755527983112) (lf 15101206733) (lf 15101206733)) (node (lf 16443547861) (lf 78074720927756) (lf 16443547861) (lf 16443547861))) (node (node (lf 47832447000599) (lf 112155286896707) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107875993) (lf 123155906297886) (lf 101717107875993) (lf 101717107875993)) (node (lf 1549291054011318296) (lf 882790749182656534) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 17249067233) (lf 8560027921910960783380) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 78582687194285503361908741) (lf 3424567) (lf 1153029265336860720) (lf 78582687194285503361908741)) (node (lf 999903581552459918) (lf 7822239221555506102288) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922748) (lf 9371765743541136310324) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693605) (lf 114359611818032) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3342701) (lf 1155085) (lf 1155085)) (node (lf 15772000427) (lf 10201137176) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 117661435084876) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 9445372551661757775880) (lf 15906726061) (lf 15906726061))) (node (node (lf 936828446616682632) (lf 918821190502998046) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025301) (lf 117658213859356) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852433491) (lf 1130517865075179532) (lf 7852433491) (lf 7852433491)) (node (lf 17114783927) (lf 135249326424076) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782161559) (lf 14362001475) (lf 118209782161559) (lf 118209782161559)) (node (lf 499755) (lf 12080971828) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 1269808) (lf 1663131) (lf 1663131)) (node (lf 3424517) (lf 9445669796933746163734) (lf 3424517) (lf 3424517)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 8560226107782356140102) (lf 4764803079)) (node (lf 10773348927598900822020) (lf 123154966773776) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926090784102505085681668) (lf 9371864822732938641460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 1130538758749208632) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 7895918118056491204636) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 698134917183275016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 140746616209416) (lf 17114718439) (lf 17114718439))) (node (node (lf 46731190542357) (lf 1376323) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633159703) (lf 7822194193255813709854) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 747682759824424974) (lf 1761367) (lf 1761367)) (node (lf 17248886969) (lf 8560181039900245147660) (lf 17248886969) (lf 17248886969))) (node (node (lf 31337759301653) (lf 5829873768000938803216) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056371) (lf 1376328) (lf 2056371) (lf 2056371)) (node (lf 1040479) (lf 16509747227) (lf 1040479) (lf 1040479)) (node (lf 3293453) (lf 12348489776) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 13355901063) (lf 13355901063)) (node (lf 1324114369164140578) (lf 810740302104395800) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 117661100425350) (lf 7896125297933001785398) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040911047) (lf 1044943975603830854) (lf 16040911047) (lf 16040911047))) (node (node (lf 2080497675) (lf 864780748316999696) (lf 2080497675) (lf 2080497675)) (node (lf 130854635749518) (lf 7527046286976412385308) (lf 130854635749518) (lf 130854635749518)) (node (lf 7449665551) (lf 1130504670667014152) (lf 7449665551) (lf 7449665551)) (node (lf 1990771) (lf 9445615746041636225032) (lf 1990771) (lf 1990771))) (node (node (lf 117110136316053) (lf 12214255651) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076626847213796245654) (lf 9371765731446508404766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999917328870719638) (lf 137998641790996) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 115457138711704186634616894) (lf 8560172033800502018062) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101165338640532) (lf 7526983229984559317008) (lf 101165338640532) (lf 101165338640532)) (node (lf 12685058205) (lf 7896017206044386557996) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668572) (lf 1044925283906158628) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440925) (lf 114362363281476) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p33623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218a368c8dd1199024e3bd86d081230244000809286e30dc414851d1888a00c4231510f83ea443a8e7c7c5100d456616183e690bf456442f51cd8062451a8e5c2450ce60a0a88ec67b2239457e12281e306ae457c04851c9809244ca337c4470cde158c23c51c791521a42459c4250bde08f2413c8b3104d47164498824a38716c426f51c18c661a4a8dfd1411151451e22286410a82118a2c2c44f228d160e2c185af0b0946f604090eaa37714c42c051b98e0e195c31751b78a86118a84cc44d213146ae1af91aa91672134459868e8adf19bc2b78478a36b465c02f88b12367023c1c0c8930fa50dfe1bf83d3070146c60208135230144e61219138a35709148d551af802200340e751ad801a07428d5c66700ce0a0a23ec44f08f9208e122814703be0d5c14181ab10461fce46187f2a35301ec240435184ce061c1a6c35107960d32866c0812199469e0dc85ed0b0146960bc85cb0aad468e62391a187d60fb4601519f97e21e445f941d783de07ac7c741d383ae00640e951198e7e44628cec24b009609c28cdc14b0311466600f80d7214120b6462882ca32f199434951958cb609e28c9c54b0b81464605a80eca31f106c1bc518d829607428c5c7a30c05462642688b284bb090c01a82d904b9206e349824305b200d440d5187876646163d280aca30706141a55181816a03c28bcc17122f145fe20a90e08c0b0ecc05646038c0a1694301517d86ca45ee474883f91b620fa8bcc5cb086908a61078228a2ef0ecc21c5175816a03ba8b9c215041e03ba8b8c5330e1d231e46f88c6a2df02d4089516d849e0af4013516b882a10e28b4c01b0c5d459e223806b08f1232646188c8a2cb0c3c1f35163879e0f841725161849a1a04317515f8506457684a87caa2b70234409c81322b3237c3e648d3915a20ce4698832a2af1a448aac28122a74254454482f91ba20ba433c86711ba1f2a8a8c019003e044a8a7c4a9091e341a8a6c2bb05ed452e72e83211b2545262269147808e11c28a2c3ef086111862228460a28720448a0c8dd10cd44fe121825ca27b111431b849b08c144ee3ee8814a2730c8431c803904bd44de31b849f0d2544d689a812702323dc289acf1f02423ce2899c14b031544c625684c6a25f06e42f6824081ef17bc212878a81e703cc00780f6a137107484d512d841610340cd8230888717dc219889b113a215a11ec211047908fe3e08808832716b42d2823e831b063400881928883092c0228659067a0a7c13b40ad88860f2422040ab815a003405547b180a211b2012c539004a00642c0857f0d0612023d7c00b0f621eba895c6ad096d44a605b84cd01e1120e03f8482a24f1dcc39a87890b5e1c3a892c5f70f02448e47188948ff3236c3fc4483889e15ec3418482a243108c3c6511f8c9a11aa88ec24d06de0a6c1484fd780be048c7eb8fe2a23718e412e4fd78246017402b90eb1fad446620f87868a9b15242a685c0a22f198434a5115862e0f9a889c7230ecd4446187837a910f440c42147b58f6a221c2ce510f829607523c6c7730f1921164618844a21b11341258053004d442e29885c0a1fb43f42ce4d6fa2121a4a465c2bb05c91fb646f87ec9183237446047b98f72232a6b6cd6f1ada1702884d1031155441e32d805308dd44164498862a207237c4095101870e29fa87fc67921f1206e459825d0f7b1ef440d40bd842a02f287ec8af21f7230c443447f889e11fa87cc44f090143de33f90f58d0e0be2875c44f21d543ce85d8d60a1cb0cd432c87090e4d1f1e40785f70f8e227a402d0e5100943c636582fca1df140c876c7c3101523ae44a85f690f723ac43d50eb8d0e1202874c6850521439e0a581cea0fb171c83e50e591ca2252871c18302e2009a0bec16d02fa009a870c2bb05f9089e2e58226a1bf17242aa50dd82ea009a86dc78f0bed43662278482a1af113c3438482a197083c86550d587f610fa869c5310ab5218643087dd91a61f72864c20f219121de47288768fdf230c3f748b991a622e2868c6c7186123d646988f4a19f237c42f50cd8d0e0a42441c7c5112d1f0e3e1887a8f831f0444150cb8b9a43261fd8228a18f218c4498818a18b0fe485950c38b3a217c46f8884a0ff173483f50c19072236c3ff47878ee61e1a85fc693217b217c46f88aaa177084410a8112a1730aec17c50b7817e1ac4859508587f210e21d3c3a721090c061c183db060142d6127825107cd42ce15d82eaa13f01bc053800f022520a6203909e8ffb1f0c3f3812e8fd321443e2c8e10ff91eb642b812f0f8a1fa215cc7ad10520ae2858c26107fa0b92857c111047d20de4708836a15b113c33f807f090142ae18790a6a1530fbc59750a785760ff41f350a587fe428e0bb8434a14308a411283ff031d427e1868364a13b05fc102509b842206dc11e50998cae11c284bc811212b237440e48598f8e2162450c7ad11421852475c8c511d5424e0a58026a123084411f508f8a62155a846c84f21172394402508991da203644e880c91c723944715087874a42161fb8438a1070ff4173508191c62394427507f841e03ac83ec401045141ee10480c3043e04bc3f2c7fd11c21f9221bc5d30bed089e1078179044d10d61078226877710dc1dd8434a0f308241f7821ca0ef082c2eb8409046141d61c58407086941ce35783e10b81) (ReplayFast.packedGroup 6 0x199c41752839ade222a940c67b0c9e49fe1488277215609d293ec65b04ed49ee1ea82ea90d7196c13a47b5a32615943da886a814701c40fb80a2a4f3011413852778c7235ba93ac075014d49ce88188ab0d1d49c602380a697870e141bf8357178549be0bb83ff0b9a10d2936c03d0c721a4445590cf2206118489f84b9058e46c2907c6390d25454e01e846304be14ec90744e98cce454a271c4e30b5213a2935c67300d649a684a8280a4cf1b1c37b5265883a0df2931c8ab219e143c89e52518c6e49428c9c06923250e6e1cd8438a4c30c3c1a3525f858618ba92ec153004d496e2a88472a4b3105c21f52578e46154a430c63d015e00dc16b80cd10c2118292ac553031d494e1e68228a4a342fc8dc51db80ce476a927c4150879454e8a991eca49b433c925c8ab0d29492621292478bde4242922c8b10d2944de86788ab226d490e0b98152a37300dc8dc52418c82118a91fc19f08f148f6023923b8c9a11ba91cd09504f948de1fd8434a46b0a7403980a6a46709343408291004e48c618a8152a45f1734112522d8b921a5e2aa85b709c11a5634b86070d2948ae2f4823aa133154484c522980ea11fa839c07520e5285e2888a16a44f17bc1205225896602f2911cdfb1bfa1702910c511169d0c0620d8300a43f0f6c1c15153a2a64792904d1e50c6e00ec45590cf08c547b60319200a3cb18dc34851c5a38a46a28eec2cb063e1eca8dcc4bf227946de3b587070ed146d6329846ea2af106c1bd5155819e009a898c5e92121446e3d380aca15f171c11250a18c6e465a83dc6330d1d1fbe3f7800aa0e719e486c48e583c24772470c06f21f1237e24b91b491bb083c85048db87ea41ea46ac66722ad231633391549187199c34a48a780d64792452c77720e52276226921e913701f4904489380b24802448c05d05011836033860c911f11348dc435f80d60d7a446c06b23d9222e121911a91131434898421d84120872119c20b0465096e121825a84b3090c12c425f8486097a10fc209043d086610482188437082410d445d888a117222fc44508bd1196222846490530e1c4144235841608d2118c20b046108be105822e84fb091413e4479888e11e213fc24504fd220621090ae8f071db43c1477f8eda1dfa3bec76d0ef91e063b6878090b7127c8db480f90b6203a401c85b10051fae42d87ea8faf22743eb484d913a226a3ddc84d0f751f5642687d48f6f224c3db486d912621b23efc8930fbd21ce46288728fcf23143f3403f91b600fa41cc8db10711f2647087c88f6723843d9487191c221c2424c8e5109102ce47280b29077239441d487f918623523dfc8df0f7d1f6e46f87da8f5723743d54647914e191a30ac8a50c29168e44885a2909722342d148499112168a3ebc88f0b451f2644585a28a5f220429747bf90fe14ba1e3c84b078d1ece42483c681671f5c059406d8f9201b201fc7bf007d002e3d9800a8f571eac00547b78f6e002a3ddc7bb0015478e10791e2a39719fc23e51a980d6472a337c4950cdd465622791a8a2e3092c8ca512f8eea45c212ec63f04b944ae108912e88a3114489547b1889a1ec2842c4152109447e226911ea0fb083c83e41538426054a387c7750e1d1e163b987848f131dcc3c4478b8ee61e2a25bc451096d088e1078222844b083c112422b841e08aa13cc24b04f109de125827684e7092c1394275849609d2236c44d08d911ce22684728d5f1ddc357431b84a20c6a138c24b04e108ee108823a848308441204239842208e2237c44d08dd11ae226846aa1d301f4874511d80fa447207bc77301ed441e2269106a43f135c237521d87b60f541bd521b8a6215f290cc1af004d485e24f90bc85df1c1c3a542e985d20f34177521582aa07fa8dbc03b236d484e03a92118cfe43e28e9c65323a542ae20d90aaa413052c904520f863a063a906c07305320dc2905c5a70af948261bb81d4a2ab09148aa9116a2af09148ab468d8c6a1a32890c5eb224142f601d9137217a46da892c5d5224943a6126837721d146662e6919886e309341b85207863a059a8dbc4450c6e46da901c7e9085d464e2239202a1af020486b454f8a9e464a231c44508c50a0e1228282a3b7091433391daa40b045c04650cd849a4332901c56508f143361b790cca403199c14051ff816e17028fec07b21b147ee31b86610d210dc63428370a3131f548c48690a3f3217c04751f183f247c28fbd15d011123362ba88cc8fa71f4c18388931069208e0338822a3eb17242ab51f38cf21206227807509010e462168390916f237c45b47e191ba1f828ecc2d70c7a130c8ec481d903a0c1a417c245105d47c602180a8908f239442383c6a3df10643d0843e8503091414051e58aca47923fac84d0fe94796223867323ca47b61ab91caa3d7093486651e98e8a0dfa2aec1f3015115662ac85a70ab9479e3a2858288e3113423851e5a38a11e28f1c5cb044947861ed82f6905f0a04184881d905e20728efc3cd05ed477601d8543028e118c0d5885d0fe323743f8460d8c1a181c8edc3570505474e22691d2a3b31a9c35b51d7867e0632312c5350b8115be3128627004d0db61b683e686bf111c1af856f239647168e2886ca3ab113c32491d3809a137423748cd8ae61702451c7350c5d19be02f866e90c7237c45186148523093414847b98f72)) (q (ReplayFast.packedGroup 6 0x122431b940d220a21b42318461237211e425d85290bb21f2443c850501f20bdaa06c06b0ce620941404e978b7e084c2d68215049a009c226844f0c3a139ca068d471cda3a1401b8e971c0609d414a82971a223a9409184a300be1994a08c63725ad3a5e2268e6d05a625b425f8e972822504e3748ea4a823113c742844d1cda12244b4540d8b5a16fc22684e7089e502416a863f12da503469a8d39007a50446a0866509124a0aa08c5ad0b7e113427382d512da503469a84bd0dd234f2a06c44d006a130c2608e65281a503e3748e68a81b0b54227844d1cc218fc332940ba4e6222aa04c61d089e1134a0482d712da130c6fb8e6104ea0a5414b8d011cd2125c4b454098426083c69a8d391a5218f413a8293052a0a5c6998cdf1a8200c4251805f0cca1a4445588b1219e0e04231808f0a76076c0f4818b1a45501e1f083d705f1501616a8d28a807045485d5401842a08440489313022a044c69052eb8d0e020497553ff8192087a9fec285073e0aba9fdc6bd0d8618ba998c50d0192087c9989396a7f3194c3288552a7ef17b43a281cb0b014fd620383610862214e41f88528d5b1ddc35685c0a7e7093c12682f6a50b061c94253f18386072401353ef8baa1db410487c8a7db0d149e853eb85820bf29f4c41d0bda072c11e53e7883a06dc11c53e58bda06e411d53e38bda06e411e53e1883a071c11c53df8a2a174c9eed3db077f220c2fb42dd81ce08aa16dc2dd077e0b6a9edc3f50186087a9ecc5d50bae2e1a9ebc28505f54f562f285fca7a702840a253d18cb209e29e7c42305ff1cf42f5878885f70bfc1ea82faa79b05e48f153b187fe4ec29e5c28506fd4f263cf93c78db64f0a9dbc749276d4f160bc8554a787108c3c553c18b8e42929dfc0e104494ef63d185fea77705a429c8152a7730ec48c2443d882a0fec1da87a708794ede0df837ca76b10442f18780a767179c2ff53b182ee088a9d7c65504e90e9e20a83a6a75b0b2419453ab86de01f487350f181f243c2139c65504e54ea63b68cb8a74f170c9a053a5850a0be2865c0e121954e8e2f3879b0bfd0f161e282c906554e8632c8766a1bb02841db8203027a08140a58077020e43729cfc799273b1b6c88c539b81420edc9ccc6a505614e5e25684c8a72b0a348c753938d8a1afc317539188161dfa1cdc41307354e3e3d29348a42b065490a538d81b60344013538b8ca611c28bdd17b0efd4e263d19366a70f12b4262538582fe155a9c1c5c720fa10d402480d502d2009a9c0c83f10114dfe32b846ea6fb1b6c21182f900f20bf2995c40126554dee29a8152a6f30a3408582f6a657171c995537581be088c17582e502ea4dd29bbc2e526eb195413b537382ee0d2a9b8c26106914dbe1fc9346a6db14c42bf536b8f4a4d729b4c3b522354d9e2918602a6cb12b4282536382fe0d2a9b0c079004d4d7e04c82b0a6bb0ed4056535b8d8e038c175535988260e7421c53578bd2426a9aac413073a10f299dc42126754d4e8448232a6a31a0c23e42358bc2069c23b90ef04694d3e0ae821c90f71e0443d8504a69b1e9c9a4534b830a10d29a4c3a901591f5e3eb88eca68f105421f53458e5e1dfa9a1c7a726714d062f285fea67f4cc4263533d87e203240b28218a677043489853398b8617fa99bd33104314cd608682fca66709ec17c533190e62002997c68309014cb625b85c0a657037c11453298aae154c02891b4a64f0e740565325832a1ca41be5323850a0bda990c5c704514c7e03f847ea63b1f9c405486780ba1254339808f10ce11e298dc645254d46360f9918ca633193c0228274a62f41cc0df80a8a62b4adc1918886a627016408e8088a62307a4952881301214c3e01e92b7218e451a849c07721254c363398280a6174a9c091915aa6130e04048414d829a0c6a983c02f0246456c9724fd7811e3f5c04853058cce483a981c08d070222c48cb524180f648428fcd1f9228d151e2a39240a603196c44e52ff8cce1a4a97ec05925f71f2c84a9200a5f300b42509286a5ef012c13a52f589521a5212cc32104b14b6632d92d8a5e7190c193808925e3204c12f52c7809e4b1a8a9c64522a54bbe2f69090a5db050c07952eb8cb6014c93f52e9809a11b2973c57721b14b9631c92a688e7196c0298472a5c7491404652e18cca125c01792df8c724b5a922c38124894b7631c86611ade4a9a8c4d189240b00ac02c9204a5b70a4c86652d980a611c296bd18901194b5631b92cca5a71914230913f09720b1c8c052d18c9a2272967c053250142660289098913b013444e52cd88c61184965c52925931324425c87310954a0614b9280a58f0a8432792c5867609da961c08121fd4b063368890a56f0c8c95b52bf80fe43fa95ec4b92577191423052b98cf2465295bc64304bd4ad625886aea5670c3c1be4887910e0e3a958c66d05014abe046915d05014ab603e9280a557123c34852a9897e2f5a85fd0bf08c14a9e01a82d3227d4a9601d832104bd4a8e033835705054a8632c8276a53f442434a528d807a1224946825ea53b0c3c20d837c91a70c1c4698694a53716942c0529987fa42ca94bc1b302a54a5690886f6a52701c40fb80a8a5230a8c022807325014a3e3278274a51b440c4559196a51700f4322928706424a2643287bd04bd4a1e2a18462a50b1c8c2ac482f80c6) (ReplayFast.packedGroup 6 0x505e26a846ea827126c928540f80be50260f7808e8adf084c10a856e9cdb18843644e478dde001a612ce3b09de38fa41ac3591765001e0038dbe9037049c25f8a248977031460f4007800e375a0abc05b03ba0222003c4bb079e0f841758835000e50242dd85ad008e010c2aa85bf09ce055c16b881b098630942a194132422361a40dc5bb0b5a011c021855505ae391c40d8e651cda049c60f8c25144a165c04d8a9490374844730940f0c7e1994249881aa82b02bc08c80cca82716fc2d68453090e139c60f5409800e33b2981cdcb0912374a70bcbab1a5f027451281271b9d055e01485bf0b5a337c02380450086139c69a8d2f1a52055c6a086e91cda348c69a85ad0b7615542a18c2482af18f444591031156484469c8489232d001e6938835097600a409180071c2e017c0ab91891ad60bd471286730502344440f848b220639a412e80531bfd462602f8633092e4c0a0abc05f088e048c16b8029015e4624a048e6900a601446ff8d8d04860974408881510321eac3ee83810196055c04454098246122c43051898c66125c33291889c2f00a4908812305ae39fc70b8831060d385e31985bf042616d42d685bb042a433c881825d2446443473084c3094611824b6d2452409001e41a84bb12da18fc95388150fba048c16b80291c2e0334003930b0dd2048c16b8085079e0f8417585bf0b5a1394512813f24824be624a84a71cf5385e0148e1700a2130431f92a710320e043748d8b03d63f5c98984951ad2490473d496d906a0b5c25d83cf07c20bac109821512da4be4a04910d0b5a16fc2738e17184d502616b8085079e0f8417585ad0b760a9c3ae94090972130c6fb80510aae447aa04c6e90b7e16b42728c26a807217c04652f985ae20d41e783e105d616fc2d692f90dd213947e684c117554be616b8835079e0f8417585bf042616b410a910d09ce2eac70bc6e91cd925b609182d7010a20d41e783e105d625b417a8a070dd204fa4b6c835052e0bd441a812305ae0214374896c90c3130c430496d879e0f8417585bf0b5a139409f8fcd0982289245bc8bd220a118241ac3e107ae0bf425d83cf05d6085410888351c2e00a44b688b719be011c0228d351a5e34a431e8307227e3a5e8818830916f0b5c1838831116e440c8ec825d1c8f391c029804719e1391e68080451bed25b62df85ad1a96345416b804709ce39c42618bab013a289241ac3e107ae0be417e84bb005220d4697896d0c7e44fc40a8833060e0f841eb940305f920d61f083d705f20bf425d83cf05d616fc10985ad042a084488684e7106a385e08a8112906b013c10a8213221a00a41088e171d2e4be472382d7060e20c441a88b7070247640448d8503b607740f48d9f1c9e50161b791ae9c8f34d42458e46a5f30854109910d011a1f343e790cf10660c1c16b8d351a46421e31e92f89d2f352c73882d709862eac14b8ea90946234a70bc2150426443402f8e471c2e25c47444e4792e234e270bc2d7060e20c445b91d91cc225c6343919492db00a42df85b50b5a16ec6978d291c12048c4b68307106220d445b838123b237dc0288d771c06022402f89709c07084c10881db03d207746f98d991a8f0dbc0e74971a32a488a4b6c65f0d0e19ec6fd8dff00be18cc24b92d6926f046418344bb9bae0f3c1f082eb0b5a16fc10a821312da4434273824b004e24dc12984bb07ae502417c496d89760f3c1f082eb04260f5c10a896d1a5e0be41268971004d34be69794051a8d34be16982d71c0525b625d83cf07c20bac2df821307ae16b410a8e471a5e25b4273844d004e33e612682f889770f3c1f082eb0b7e084c2d682150976391c69789371bde25b4273844d004e09343138e1721f2097471d926b102125b66f782d9042608544b684c31c6e1134013861f08dd24de6978e47079e0f8417585bf042616b410a824b221a21f401384e71c6e113c2618e3b134212242458e43054633e243ec213042a24da25dc4bb079e0f841758e970b7e084c2d6821510fa0b5416b8d290496443401384e71a6a113c69c90871cda34f4a06c4851341421e16b844f1a72085410982d51a52443469a8d2d1c5201ac3398cdb19be00c42458d11a1760454957494da2ba023249bc27504961874013487d879e0f841758e97097634442d685bf09ce38a44b68e6d0a1203e4365821307ae08541088969281a092c013861d126e253413c85e1095a421c282896510fa10244078232a81b084c10a940d004e3a944a6540d92963a9637482aa9d0b1024218496d842608544b5896d004d39b673684c1097a34d2736cd3d098639924b4c213042a336c742802712da39b44b44e8592d6259c736c50b1b9d38a61f083d705ed34461e783e105d60854109844d004e187c8868e970b7e0f5c2d6846f09ca252c37482ab27e6336e09c90ba89770f3c1f082eb1d2e16fc10985ad042a351c71484bb004e092c30f86271c06336c73690f91d0a11bc272886d103e440c972941299b738a41258e031a8e189c98d8811212a21b487c8e8490db19cc035828089770f3c1f082eb1d2e38a46a386cb089a113c7368e85006e19cc03584bb1c060b4c322913f24d2204225dce29089e3a140358673089a39b401b861d04ea12ec75282a31a22048c24592ae897738a42278e8500d619cc2268e6d006e336c1f0820707ae))) (q (q (ReplayFast.packedGroup 6 0x16fc2d68055049a3434270845f0dc20bd46df8d2707c2084c1e782151cd212fc3e9844f004e01141728dff05a6385a3e9cd6b09e239fa22fc05512d209346868dbf0426083c47087d305320a54904845f1a5235046a58d351a6600f431c849b23f622ac867910308c6097c89c853b063a348c021819088bf36fc02a8969049a343447087d3052a4824875845f28564aa222fc5bf1b7e01544b485ad049a343427088e10fa60f3c1f0829505ca4824875845ea41334f47328e9b1d263f3498d887d8cc218dc93947d39b9e01544b4824d042608543e98045004e113c9f647d39b7e01544b488e110fa093468683e1079e0b9487585bf0b5a138422fc45f0fa612fc60f8485093639fa3e9c7d31cc121f6163887d2412509a43ec04510f948261268d0d1b5e482424d8d4105a637fa904c24d1a1a36bc1098215285a4aa422780270052010c90482d31bfe38243309250a413083c6948d411a96348c3228661241247ec455910304be0594576542d88ea117ca15c2d309de3822a13cd3d05a63f326d7cdaf1a6950361d181bf0e8a0df2470c3e107ae25a433d805505fa23849f6cdcf1b9638a62778dd89b87379c2168dc292d3501c71489692482372a954c5bf0b6a16b42dd8d3905a6488a686c213042a113402380268adf15bc87c496992d20f3c1f08d0d05ca373c02a8dbf000e16fc2d693ed280e509ca1584e12552123c2428e68a553049c107940d13d602749548dc693d729344f580c9144528464f08a110192281aa06c213042a5034013542b842608540238027091a50364b382d31b694fb623a8d2d1a5236346a086e108bd3636339806b091e363498249699b9e001c22689691a6a34b4242806b0ce613bc6a586e11a8247946c6d269115125a671483cf07c2343417285bf0b5a113427080151b9e01546df89691b1a36be1698df69a1b373c10a8213221a16fc2d684e10496015402280271a1a349c10a821304960114013910d1b8e363625f940c9a1b113c6e54cf58dc60c1c1848ea1058e0b4c2168fcd1cae011414f887c93430c8c5d24055a7da01541f083d719ea0bf222fc9a11a7101566df800700aa4fb4a1686e108bd26862778d4a933713bca15485f9ce2358c17a8e188fa713bc738445f8b7e084c10785ad042a35046868e931cfe00ac6d78491088e017c3e9885f05a637fc125910d09c239a4595899b13420304013804f1b1a117c3e6808c88bf433c3d7815b08bd217e6a08d0d1d2639fc6d787d300be124401585bf0426083c2d68215285e37fc125910d09c239a45958c1f1342009c027826b1b1a312c0ae81650116217c22f542f8fa6017c248802b09de02349858ea90f9a181c3ed94151ad6344417a8e248fa7017c248802b0426085425f8e69221a37fc16987d3011950b602a90ff1ba536060f78d80a8571b846a55429811a457495854278dc2001a8fbc05d23ee4ac2a12ce9b093a39c29f6c0551c8e374a926ce2d1c3a13fc6af513b805600c469a4d15a2760332682c3970695340624a84a11cc133c6017802b1a51338e02793ec80ab001c68a86e500a9337e9088cdf0946125c9264cdf9a0a12246804055800e345435580551b7e0f8410983cf042a508c329910d05ca509466f8cf11a120b4c01a92e5091e205468287dd2482338ca0a84b90d9150962558054a847508c25184a91cc9508e684849b1a01433616992e5024e433268ac0550956345274bc2d325ca3a5c49b54018b7e16d42d685bb2446508c7444d15a80236fc66f8d1519e2508e330863924e64b92a00c055042608548869401093e3402a00c215042644341f083d70946125c73092e185fa43d61f083d721ea465294fc4ff1ac549369088e60a497387417a8d66a48b398468e8df68c5318a436451d785a64b94866c81510660c1a6d7c129024634f26a3cd291a72347602f92e09a33023402f8dca99eb051485d4ce780d6235202acdbf0426085402a8cf519be34048868ce719e133d66df8cf51a6a1a54091802b115622c4881838125ca3f5c0468df703de079402f805d1c9e367c73092db1c3133d66df8213041e08548868cf51a5218e40178695115622c4881838104be500418e81db03ca07ac6928d2319fb01448cd4cf599ce048c10a8213221a4914015821304223f5c04681db03de079402e8df31b32351c6f54ce7a53e4b9202ac0551b7d0cfe02f847880ab4914673924b249a00c431b845310b6118c8a3853b1b860cfc0918fd7011a076c02a805d041e38bc8eb8d7a80ab0cfc091808d00be3f5c0f281db042608541268cf5052633f46c38055284933f6107821119f90cfe1078d231a9a0cfc0c681db03ea023c02d8d2499eb083c10881231fae02340ed81e500be33d467ed3ab031a0cfc6d74cf59b0e43346b94ce7a496337c67e8ce70cc2198c3338d151a3a33d41b882f50526338c678811905a6234a673c0370c6e084c1078693242e22ac67390cf2206118c8a3931b0a763464678833f009e0642925c6370426083c9258693242e22ac45890cf22060e04a118cdf19ce00dc98d8463228e33c429d8d19009e0d140c8524ba496199c3328213042a433c881885b0d2a22c41c0942319be341467a8ce726360934678804f284b113c0135423806207bc7eb9400a8431aac8b0541f8c6e18e471b80531bdd50763318692a83709ac17254198ca6) (ReplayFast.packedGroup 6 0x25b605f8dd7040e083c10a805f0cca02343e687cb0702433c8819141116211e46928cdd1a5a34a4738896d09ba222c699c2c701e934a62ec86650c6e4aac69484609a5b33742ec8665017e081c026804b1ce2382431b92bb255634a625692cc9a4b375c27f84ef23f63474692804d00964912692cbd7041e08544a880ef01ea04dc690c2e31f992f5e26c84dd1cc92bb61268dd70426083c10a8029006200bc4b6835f09fe254403c8027089a491417180f509b213bc732435f8b7e083c2da85ad0b760854911835f1cc125b610782151ce20d7c7044951841e08546b1835f1ab51a36014868c91c304dc85d468d806200bc71b8def06bf13740d1c2e301e9040e6eb800707ba003402b915b020601e40d1835f0d1a34b470e8e2d005613bc0468e21070222c4a0c8d268d1b001c08180790346375c8ad835f0d1a01dc02b83dd0cce23840158d391a4a25b4673915f0c6a34cc3a88d4c91c3001c02b83dd10374bec046468d800e015c1ee8d411c4a3aa4015942886bf001c00688e106be39a473f435f892e25420d1cdd70d56001c081807700f2456c02b800d07ba1b941af881b03463a4c1ee800700ae456c081807900ee068c5768d411a5a25b433292010e0e42546a688a90d192bb6003805707ba00ac04687cb212a001c081807900ae374c9008dba9037001c081807922b6006c00e83dd010a375c10793fb0c5e195436288e10556206c5768ba901922f5a1afcdd70dca19f41af8e7f1a7238746d08e7b1d1e00ac254894d23550d7e6eb896d005634847348e251b4e0d7c7564d21892e4b8a4b6cd411a4a34b46a8849706bd068e73f8d391cf600ac25492e28207456c08181a31cfe359c69c8dd712a225b2678c287141d25462548e7b094643d473041a38346375c4a8802b1a4213fc2788d4b0dca34f24a8c007092e015c1ee92e28fc318dc23047af8ce622420d1cd6b21d6375a081d15b000e015c1ee8dd707c20f5c108916319e2238404687cd0f96440c8a091b9088e0bdc146807d050e040c7218dff1a8235ac6d3824326160b4c05787af0c0e2d140d184788207111c1ee800700ae33c404687cb0fc245043328479240a356c6948d99015e040c0d181a712a21eaa902c3dd1a3946e673f8e3b2552222c6fd48e1800e003447091b91d27125c734ce6909223a4a8dcce7f1a7212a473d86e5280139a624b848b283239a26d2c6e51bad349e7128e2d23f6386266dcd691b4a34f47108d27005602bc66d4d27a40a349a8adc00707ae01ec1f0808105ed43d626a9106a1d713fc2788ea90dca3a4a850c6e51c7d217e025885e9caf1d241c14e47837e07fa42fc65505c609d240ec81d10be13fc74d4e1789b245ca70ad0bb1be704d40034dc3801a01040034cdb99b61f2a6d7c1e306ae4c4c8ae827c9a8f013426b91729a6b0f841e7820f042a03bc079804b05cd34be09d8041014d348e1098215049a02040134d0d8c8a00f467ad15b227d336e12287e1212a0a0413e81030c2206843d549898952199c96f49698bc608ca4b2d423282239924adce9b25623882483d08d0861238672184971c75229e40e885f89e613c4744481d8b7e16d42d685bb1ad235b42778d669037351c6a047ef903a4ac20b3c7ef02cd117e24a88a6887707942b2886687bb001c6df8d270232048c6ac806f19d9015601e864510be4c6a003c3dd000e0f8402a843b008a1b94247845f1b7e0f5c17e82f921ea0a7440d8dd31a4e36d496e8dd88877001c1ee86ef1a4e08541098907004e113c003805507ba123c22f8dbf079e0f5c47086e50de2501c14c82950876256c6d792a905a637fc6f98e15091210b44c4495b9b86259249bce0909fe356a470c00700aa0f74247845f07c20f3c172829507c20f5c4704907800e0f741f083d7049a238637282f8891f194c023941688bf0f7402a845f19b60f5c9f9445f879e0f8402a88e1008a0b94247845f1b7e241c6938dc705a64b9440a883317524c0c90890f5126e3562483c0451b6923861098215004e113c22f895b10374c0c6e3448f9ba6117e72383dd800e117c24783dd0dc23a4a1eec05512d20934686848f1cca084c10a83dd10360114013844f1cf612244ad481b891e34f46df896908be0bd46b4811900aa001c7e692e5102a20cc67a43dd80aa25a41268d0d091e399431b8d3d0b7e16b42708dbf07c2084c1e7821505320a5417294271f9a4a9c88188ab07ba009c2278e7b0fa7122485043dd9f9a395c1e7820f07ba010c04e8d8b068e34bc1908af7018a2872247c5bf0b5a01544b4824d1a1a13846df83e104260f3c10783dd042a349c09387d3053a0a6414a82e5091e113c0138043013a027c1a389eb1036126c6d78d8513c627440ae8a1c903739a46ff82d31035123e2478e691bfe39fc25f803705a6191489f848510bf431c230448f8b7e16d42d685bb091e217c8dc925110ca19943de92e52445217e7308df70cca49dc97247d380aa25a41268d0d0fa6348c42f848f891e126c730485f9a4625a422f86cb00aa0934686827b11c23984278885e91c308541098969049a23840138dbf08be0bd469381270b7e16b402a8d0d09c212fc0a0890691c3348c6df87d312d201541268d0d08be0bd469383e1079e011417288e1237221943de92e51ab613c46fd4d23a422117a470c0451b5e2ea23e9c00712d2)) (q (ReplayFast.packedGroup 6 0x1240258e371312045408e90bb1ac516fe081835f0d1a1c1c0408dd7042608542df910d11263f347108639103516fe70c85bf00ba38dc6b1811d11c1224e329889c8103375c5eb800d00ae020403d917311260454a0c808d1c324bf46b147078d1a0d7c0818dd708a61c1c4b2800d00ae01ec44986e51c2e0454470c8e10119224e71f88931c412596383868d1bae25944b6c6e51c4201744b686671b4a3444449cd69023a2534449496da142375a4b2c707280d254608e808c91c31f2c1c0909511624804693481b80ba23522dfc08501f242ec2df8115026e1984710805d12c91c1e346835f089e040c0408d2300921c1c08a8dbf023a206c85d8d529037206c040811d0b7e198485e481b810248423f0c11d1ad11c1e081835f089e348c02580490c6e1a346eb8aed0e0e362c8fd86e51b211c1e1af844f1a46040c024804b0c6e2bb434680851bae083c40d87cd219e440c3f0870705ea36947e6888b058e4bb2383c08107c20f5c17e80f90e0d206e0f580908e0f47ec2dfc5bf0b6a16b42dd8d6d11c23a6a346c35f02061a3440d800d009a0124025895112da1c1c17a89890c6e1a54576c00d042222ac45890cf22060e04231808d0122016c0ed8aed1ae650146c04aed95da380a4c4c2111bee361431c8e710cc21a4445588b122060e0489c809102ae393c0ed94051b3d1c1e006804d12da012c024844f1bae26246fb8d851ac618e402c808d0f9a0e0488188b104be1a4419386630cc239d473c87071ce12626006896d00960124284844f010a375c1078c25227a12e40a180f3058e334c3e68381220622c444591fb23ca35dc33185471311334e04680591ab130961088865219e1f54455808d0122479402c805b03b6198c6aa8d7106ee46ba576c16104bd26267048e111c1a1c1e35587070ca245824b6c211022a04a408f916f1ac1254640d800d12a20454094811f21e52546081881b00921a344a8808d012201740f58d7a92a3040c40d804b00920134009868d06be0e04458895112da01744c4496d870222c43e690cf089e375c70c8d271af61aac33f854723ca38bc33186511c661c1c31749519bee37ac31b92fe90371a341af844f0206375c10982151a46206c25c84dd15da25b4612808d0f9a1f2c8679095227a37dc70c824b1126009c03d8950984b084c10a805700ba009c1258dea92db040c346881b15da0d7c2278d2319a625b2576cdd7041e085408a812901da2bb48638c2499a7375c26e84b90f9a0e0486788b1227a4c1470c481b86be113c691868d0206083c10a80f522e60b1c08a881b111620641c0896d811a234e02e8dba903745cc08a8dd7042a083c07a82e3089e348c6f5805d10351a361af844f020602146eb820f042a00a4018802f005a1a34691812909ea137407a82c711a513d66fb8d850caa217c171827906760aba1afc1031bae0d7c27a896d005200c40178cd319ab13746e34cd3841e085407a82e323a637da4b6cdd7041e085466a8cd319ae04540778e1701da1f8416382e310ca25b47e64cd799a633546eb8cd700be02343e690cf19ba1f8625c87e117ad337602f808d0f9a440c6eb820f042a03d416382e311161b947e64cd79bae083c10a8e7b09b2385c09b80f51ace0b1c17180591bf60234409888a99a733540948cd30f9a3462669c129017e375c2df820f0b6a16b42dd8215219e440c66b8dc7227a12e407a82c705c6222c669922299af474c6eb4cd59bae003402680490096337466a84b901ba335c86787e11cc22f5c6fb8d258252347266ec04b0092003416380db19ae440c4458db499af335c10982110f9a21a4046808f023a076c6e5866508f2157c85d81d11aa607746aa4cd780be017402c924a99ab012c024804d017e083c10880f3022a33543e6808d0122017c02e805b03b639846c38dfb1c3a368431b9311280a394a66ad245219e334c42d8d8699a718dc222820700be199404687cb0702450445884791a521dbc3b88cd50486228227acdd7041e085471d805f09ea1a3404687cd0702433c88188b115da309407a941f232d309625c84d909ba38fc89e8e3695db375c16382e3111637ba346c20f042a1a3227ac05f1bae083c10a811509ea00a401880ef09ba38da27ac1151bae083c10a84f501de385c07684b909ba38fc16382e31c6e44f46f7886512db1ef444544f5822a199466b80bf040e083c026804b283e38dc6f784f501e60b1c445881110324504882847908c212b42ec850f25a913d60268e370cca375c26c8e3f24c647921afc1031bae0d7c08a896d1c76392c02f8aed005213d2576ce4b1c2e309227ac66519ae02fc6eb8207041e01340258e371bde13bc71f84d901e60b1c445881110324504882847909f613d496a496d822a375c2df85b50b5a16ec08e812912da2bb46b68e9b1c2e003485d4aed8cca375c1078aed17ae45cc0798029009a012c1638df70c724a0a576c66500be02fc1038211006247ec31b88ab1152433c8a0846108f212e427d84f522e64b54006916f19a525b66eb820f1d1239ec26c8e171a8e03cc014804b1cc20b1c6fd91fb2212222a1afc1030426083c1089407049a2bb44b68e890cc20d7c8fd8637115622c4867838108c60234048853b00ae016c0ed8da1039e0dbc72981e92392361a1afcdd704260854730844d009a009c1af805725bd) (q (ReplayFast.packedGroup 6 0x387615d90829c3318bc70b828f06f5385e39c87430c5d38566cf83d31a31384628480850265383618792649c1337dc37a4e0387fe10d26ffc3fd04da37ee15d82e69bef1b5436c862e846b103411a4df380724bca6f7c76d22490f0624483c09b5f01746d74deb87ea4cc26ecc05d2811375e24a940e878b0fc41e24dd38c8a4a326e7c6652555372e14b92ac9b8f126c2744dc3801e4662682c7231a0934a62e58d289b7f107c9db4dbb8a624f126dac50d272d055e016815690c304644304da787fe4dca6d2c3f3269d36860158fd69b3f0ff49b84259807209626ccc03b250d1efe03182808a5f112c3df420d889614ba059c20d01650ae612382b89b230fd49ff477f8bc61dfa6a3c40f1a8d362e03a8d2e9b0f00f495d4d85894247322a3c03b0a8d360633f92e69af707d49d54d7780e246326b9c5cb269535c620b9130910308444404d6d87f6089a26dc65509b5207632b881c9a47113c691486b80a621aa6b5c2a3263135a602991709ac7104484588e31ac5359e20b93e29ac7178c3bf82310e5206542c04d6188461b7c14490b89abf480c9ff4d5b8bd217fa6acc4310fd24ffa6aad1071aa7474c1724d51886a08a405a90e29a9b060c1154d05861e0614682477f88221dfa6a5c285231d351e2ed93449a7b1ce43a193fa8f13179c20f87889a73171428f85fa9a670fb4181842e9a5b178c84588e304620d6c3bf4d29830a1c8c2ab4d2788024e0a690c2bb08020b9417380e501aa009c14382a9054e1b8403782fa9a33343431787750626429a688c0df2761343614486d92171340607093cc812f1a9404b4cf1833641da676c6db0f3203da66fc233263a04c20b3c0af0066059a66ec5dd033a08c266dc5e90f52180266cd1230efd335e20d932299ab17bc212878899a712b42d14c258b4a16bc5ebc72327092bb60db841d06f1266e13082e693130be417e80b526c12596394836a92b71cf43b2494d8b9a08a249bc0c5043d238621186db0f0d228e39d88a291bf10942f780f70f121b5c451409781be100413083ad21620ac41ed8097013a0d1c0b7916c91a7098415848a7884a489a26dc04b05c609e2267c4cf09b617021e0c03106d318dc46f86650c6e465c01888ab1152433c8a084630b160cfa1b3c36907820d9a3b8c5e121de08ba3b7c76f0ee22282449c05d2401217e867910322a52076028925a8fc300f432284628d1b148491a456f80e2052c0f981d486bf084c10a835e89f701bc6f943dd8c8a00f4346408189f6020403a8dc30add02060408ced07ba1f846e58dcf09e238546ac47e187c20f5c08143dd9b86375c1f083d707ba040c003468d8a8e0c9c94444fb810233b21eec13b1c2d081e01e8645227d068e36380ee820701bc03982f68103375c08181a301023404a0c92f88103040c1f083d7089e348c04084fb000d020604092b91bae020437081a31bae474c4c494251b9e12742798d628347375c04086ef0346372c1038dbf020602046eb844f1a4647543f083dd217604544698dc7089e348c10a8213004e092c346820f006202343e687cf219e20cc688860708c212e407a82c7060d1a363468e1887bb113c0818d2307ba017402c8d5e87bb113c0818d231b7e085410987e1004e092c10380811bae475437083dc8d1b083c10a8deb0d1a238468647e1840e02046eb91d5089e040c6918dbf041e085402b807f00f61f8437083dd10be0b8c15080f509722074018808d0f9a1f2c867909508c2256c30382811abe13cc716481d9b3e38647388e4f0cda457a1eec7e1103a0f74732895b0062253240ec20f042a3824738802f1a1a023416387cd01ea433c95e43dd841e08541ee82c701ea12e434692b1104a0e0404684f30062358a346cdeb1c3200bca0192ba87bb1fbc6f58d0d1c31081e08181a3000e0f741038057003a39ec691807f00f6336a103c007003a040c1f083d7040e348c27dc07b05ed081e003805707ba068c0408dd71a7200ac04687cb212a1b8402b8e892562387403c88a68347040c0408dd7040e00ac0d184fb133634f227dc207005e36d46eb8103040e00c4107821505c6335407a41a3805e00c41078215283244ec6fb84d90345081e02f81031bae083c10a89650d1a081ca0c84d91c2e04dc07a8115058e0b8c49b8d0d1125081e346896508ea040c0409407103a375c576824d017e084c10a821100f245bc0138115089a38a402f808d0f9645043e690cf040e3a6c66c8e651f9a19ac95d864508f212b427d92cc95db0a5c42f47e182521f824b6c01d22d1259602f83dd011a1f2c84a8007010202146eb86e1131225941ee8007027e33c44b649899bae1bbc040496d88ea4c34926496580f237649588dba91c312e46994893a53e39c2383c5bf03d246cc40c41039bae0204081868d0dde4fb2346c0810dc2375a2dfc645254913d627a89d302be279227ac16502c2272a081c00d21fe02060428dd707c20f5c081808123a6374c24b84a909462f5c73084f5001a337c97044f5889e375c10782151a4603d470c82c705c6199c6fb8891005e425c445435f8496012c01340819ba6040c0428dd7041e08541af844f0d1a02040148031005e00b46918bd709ea03d44498d2081031a341af81031bae1c1c04085bf12da375c2278d23009a1b9473245bf82060d7c34687070102113c2df8d23009a) (ReplayFast.packedGroup 6 0x137a9e2c5ed039609029dbc6a50df938463698e10a75716942aa53978fd210c243dc5df10f54e161f7938382be08729b9c1bb27290cd61ed833505cd4dc602682e4a6c30ff413592e6a6bf0ff41359318a5131ca40ca92888437031410d534f8b62035405e513b8a6e1cdc38d913aa50f10442f19287276942262089088a6970c3c1bc41a383460b929a2c3fd0302039411153318b5e08f2992c69b0c5d4c8e2ee84111a8e069c943433386660f9a98dc83b0ff54bf603881d4905b20b465383a925f94c6602082e4a6231ca43c1508985760bdc85c80f90d9642244b4530d80220752982c28f05f110e620b8438a6070bf417b868125ff01cc14852fd905a329c3d2882d015a329a97dc0430699422684493b49a431cfc66a482d905a083c1fe82bb138227146ff8bf104c20b9c35f8d1907a60eb4690816f068d429e21090a69bff1b146ff52e781ca0b9295dc74503960df28b1c19b06c944360ca823c9cd3172c734499b8bc644b2098c513026120b6416899b17e138b6187826d21561dd48b1499b88360aec1fe826107260a1417390b90dc20aa2416c3fd03260aec56589c1138a2d046468bf113360fbc2038261126e0b9c3fd86b10d8a1afc84580811a32108c210882d19a1369e203838b086120b65cf85e3033608c2415c19f0e5e0d9a3f1c3ad17e11aee7168c8c8d732a341c58bc48c130c440a583468b431ca43bf42db8d76182435c419393822714416820f07fe0ebc0c9830f1b4e1c8438d841b1c321ddc31090ba832704542d0882d221a30c418183ff02ee4b9c1d783ed138a27042058c8d17e24b8495d878f0d4a064c5cf928f0fc620ac16d4193875e064a95dc40b0866213c84588e31a8e333470a92baa2c70c3c855841b0eee3862886c82d138a27045f883af02ee0ffc13086a5068e0ac49af83db0622027c01380d5216138560dc81fe9c231af495a482d9c2a16845a08c3101860c0c1d783ef138a27042058e1117e220b435292e107920f349ed88010f8a1f9c42884330f1e458c38d83431bee0ac417e80852219458e1d7876a9c232d0461880c306060ebc1f789c51382458c40087c50fce2144219878f17e21a943b587210e360d146fb82b11c221bea416cc3101860c0c1d783ef138a27045f886a525c24f6c40087c50fce20b442884330f1e0b6e97d871b1bee382437d86b10a120b6c0998253010a0ac297dc34d0696094c18982db0d62382297cc72302fe0d328d9c8470ff64f6a70ac3af138a27048d986b10d7e02045f89205051238528d9c2bb07fa46cc17352ed8cfa1d2a70ac6c527261c6c70a51b384c22fc2879c7290d961e0a747c26105d11f0687988008b430ebc66884230b420c3c39f837b050a2fc22d0ccd1191a101c74786db2496238489093c3173e1ca466685cf1ce203f40d3880b10121f0c3e085a1196d3a3e7478c3106060fb49768c8d080e33443c78433109e215484587e723654bb6646840719a22d0474792ed100e39c4979cced173d4bb661887c527b53a3e66881151d1e1e6466852e7817e031c11585cd1985236e07c88daa5c31c84134834ca5bf1b1c17448df81ee1b4c46f52dd81fa1ff28d9d2bb084649bc2f78cc32122031c07c91b2a5ab45cc49b52cda39e24da95ec0c31e61458e0aa821c9d1f0aec92586db249a4df48b18e8ea57739c45cf499b87fa330c5f886c713354ab61f78936a55701342aa52a980de01dc0fe48ef9c9623ba0c9c1770326027c10250a3a3d6160a0c9c3ff084249bc9d890a32302064a952c6a50df5482607e9208a53f213c947d08b1ce14a362048e70a5131dfc943d089046149de3bf93250461499696c85a70b6e139a931c7c50606496a92fc6a50de9496e4288432a4a30944892524d8576108c36d88e1217a1a1485c524b8db603da440c3fd08424ec485180d501ca16942d5888123ca009a878d3b521e225a215fc777057e0f9a136c3fd04da1c841a45219836a4862875c06f014d03ae07590ea9eef1e647bb5247884a03e492351198f3244623fec7fd1015168691384770b4215c2922c1af26f5489e28984770a0548262898cdea40b1a9413082a8a40708140ff8071014d480629891a4a3cb084c18890a6a2a704448a951cd84d605ec1a651c9a0663efc1ab905085bb060416e51b984d645d28d9c50f025d46ae2f7909aa33305bc0c08026a31b169411551838bc244b28b9c7e9086545c64358558a2db0ffc8c15169a11a08ca8b1d16f2161457e1ed83cd07c242ea8adc3db079a0d228a9c10f004d44f60b58026a2770c4c387513586920d2c0278274a24f0c4c38d9126a2431cf489051258622009a886c0f9025543ce4398e60a1d7173411550c7850e044417d4baf86062eba85ec2f91fae0bf2756c4351d5a08a285dd0b524be0f9a5bdc409080e2dea850c04b251d3f5e03c82909d5b01240784ea9845210d402491809d3744d47988fe502363daa749c1251e613a3e21190e09d130c4c1f34e7f857e18ba73dc907225939e6846842e9ceb007c0ea4e7181fa1784119432f865e0f9a734c1850455399636f862e9aa3172c6a84e618a1e4e5a729c0c7025d393e15f92b49c9721642184e4381f2424271fc6dd256938ee36d86f49c6f203c6694d7387fe35ca719c1a70bba08c2717c17f0ab138b61c58fde9c5309a41584e25817e08a2710cdf705f1))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0a08bc1252a5a3ce408b8ed8aa5b046c08f8eb4a8a701d402280a69fcb201411841259ee23c7c0928ebc9ed73daca298fe4866f0114875432f866e0cbaa95d52b1e72048c76c552b824e04a475a552987b60f341a74e939fca3a4c7685527809a0ba29a5c07700f24d2a892c30316890cf6883833d0ab142d685a912507cd549603a8142aa4721342fb552180ee01bc100494d81c22532a8fc5d7081254762fb88050465546e05a804101e10d8e2038362aa33241c1195517824647da527c595149d54561f68a289ceb005c73a50f191c6422c15d841b21e1544ea3591cf1c65544600c800d0321517e38c945eaa1f02840a14ba1881610245d053ad841205949d6946aa9ff0844a7f8240aa1b21ac139919d09c5542e0be8204aa130594a32946a9ac714c46b1550783760a341bf550582f208aaa6ac40d29a936ee2e58dba8e0f00c43834813811e204c89f55038b9608a290ec3a1050a487466b55018caa09e2a7fc37507cd53f65e28bbd070e2f42a54d4a918d14b861d692e0a5cf098c97354f381ca05d41114d21884a348417f81d486eb0dd4a794829880e20a2a7dcf311da2045c7b554f983ee08f2a7bc00f001a044aa7ac279009e0812a79c14f06371c2c18d54f1861a4e062069380a9df0edc10154ed8ca21c9aa71c5cd02ea538aa42c1b1290953ae0de806f040553a602081fa81d710040754d4d8b9610040728d4c835b103c0d650eda1da527aa73c5ed237551c620d94708ff31fe41185461861a5182a72c3eb0659538e0738224a9a70c54a6954e1836e07fa452c6ad1149536639b94d8a9bf1cdc29b857c9dd73bac2498ee8a9bb1c443b054db8e6e1d049c954d98e824feaa6bc51902655356404883f22c549661fd9258a2c70c341c49162a9a70e846a554d187120cb2944c41b050a10442f18d4b25120deaa67c15d1f1d4b369668e709cf30e1c73c54cd850a0e7c57654cb84ca0ba2414c3871051532613282a8a64b1a8499248538e3e214aa63c3b7298b1a94157546187e65184a3554c38e7a46ea1b2c38906c9530605f82e4a18343046d254bf87e60574a328da4a97b1d248dd470d8e1a14e418d54bb8f1e4dbaa5cc411253d5136208944ca96f0c5c1bd54b5850a106c84454b3861a0caaa58c285083642e2a1dc40b287545f620781ad0e5e067c8be53f5861a4fd2177c76905de1daaa57c5550aae1c7c23754ada95a049c0948ebaa95b3d940918f10a7eb0e1c9fa43198eea0c641f354aba116238c87854318d961df296ac389065106b62ed943083530fbc96a4009835a00240d454a9870e3232a53c38d272e3692a52c263013e0ac2a51c24b049a0aa2a50c7450ed1527e256850f0a0951860b29460a93b098c07482e8a9370104077549987f245daa4bc19f28fd525618a837ca927105ca48c3f9087d1eb63d683baa91f0e841bd548d82ca3c9a9e8c2a927a20abaa45d0c10431522633c862ea78b10749e2548799ae0f6c6a55311a6221da2a42c3151a95520e2038d32a75b1fec3ff884710724eb29e8c04527a15206042812ca8ff103c397917d1a8d51f62088e70a8f70a3417b547985ce012ca3bc64f04ed51d618b94738e3244baa38d08b11c649dc1ed90f090a7119c32e482990a620a2a37c25305d1214e429842ea8db1c7c3b5546b87e6059410e54698f8a2144a33c407086143c620890f09c671034719527d80a649f2a32c7ff10720ca29c0c1a70bba0d949c08230a8c720e44045461a1820cb2a2fc71f0c5d517617582e700964a82a2dc021002603baa2cc8a512d9515e0258049068d51562d890908f831f046c85453823e3b42732c6dd1cc94c364e2930d01e1512e006818a9c430d2c02783489a5b0bf417c807922dd271600b800d01e125a62f18411046120b62088d2c8fc710444b441938fc6064a35dc469030e437a1d2c5c909ce16dc2ad4193a896329c4168c31060627144e083a50842064c5f8830f1c41064ea258ca703262b2c4168c3106061aeaa16c11100e208e21d2c3a5194e2e7c204882d18620c0c1f6942d070a514694f842ea85b50b420d830f074a329c4168c31060627144e08bf11c430a141bd87430e721a946e082a904d2457c710542d874a329c0c98acb173e10244168c3106060fb4646838b2859513ea1a8045068d0e96a2583a517e150b6217942d109d5136218908d13351ae635c8bd0a8970fdc8b554498b5e0902a23c4f30f01511616080d72449510e203842ea883193c325834ca72b1b2c07c82fa838f071c9ca543f830209be137834ca87b01f417d543b91de1e0267cc24f19f150e6146939500ee0bea97bc3ff1cd2061497b5437a7020d829a9d3b50822178c9a95435868e501c13a543385120beaa18c72f0f0550be18787210e3638628acc77722b150b6845942686bb238c1ae86cb27690d763b6840d0416422c471896906ba03e442382b305f950ae0e381c1004d50a6a0f807d05ed509e2068e70a84b1724847435d881e178c3bf835d04613a263ba8e88a8470124025834ca83f0bf417b94178d020a42885c5c922150b762e683ff05b95046840940f87da10ca95dc41d25755026391916ca8031c8c2e59400a5ef501c97b8346a4ef178c208908b11c649daa03c3470cb20d2aa01c50f1ca550060c2908ea7ff0d2432a91348ff320243fc81f0a7e717b412053ed8b92) (ReplayFast.packedGroup 6 0x11bc2e4904d0eae1d3c3a988bb25a21ba429084cb0ae6410c8338f6320d200ac16b812323ee40c48748a07139e0ba4aab94768ae71a7c33b935121fe1cdc2b9857528b122ee8308f6909064b0c7df91c920660e3c02d923910811fc63a98f0d0ea64b0c77284831d9a019c34f847108de172477687f109aa475437086c71d7652b478d93af0fde0b4c77147f18ea63b948268eed09063b341ab80671e321ef492086e91d7e3c44ac5812104fa20844198307058e0b548508ee28f7b4ae417d46b780d21134238846f0a7612e424684951e3a3c4496894190dd23aec78c8eed1e360b5c31d86a70d6e22ec45f88c90f7a4a9c771824b28ee09d418e83fd0e2e0bac37f8e7e80d3121c24a8efe800b1d4c002806909cb121c803424588ea1234a91416781c2138a034c6770ea6120480940058d3e41343ab875308e211bc2e48005142a059c2908069048a01d4ac59553004202b44ab40698d8e01a417442458ea61d3c835869f0cee11bc0b3852108e211348268d6b0fe20c8c3218f63006a172429d92b7102e232438b86ff048a4be4054801b12da4fec25884e4848b253c5d293fb05b2419a0b3c69f08e241343a7875324ea48d493880ab21d640c47c2906b1ec6015c03881db1f7a0d5c0b38d6b12a9059e8268357048a1d4c7b1869f0e9e076c835816704ee25563f880352629059e0ed853b063a0ff40bf93631f5225540a38166942b001434f846f08e21d4c9688ea10fe235aca3b80e3142a49d405590eb1f0a418461281211a72285a750c0050d3e11bc26e904d0e9e1d4c75082c701c649d491a9271015640c4835906700e2076c31d83231f7a096c1ab88869d430014968869f08e241343a787531d4249d4055906b20c255d4191851314113a8634f846f209a1d5c3a980d3015a404c4abc69f08de11c42e4844d0e9e01d483980a90e8a423c0be957512a6255c1c3894e942b47cc82147f1a3e640ba034d29928ed00163a9848d00d2001408a923521d6406437482fa80d31a7c237875300e249c42909018800b41343ab86770ea628547df81e70aca00141a992ff239100163a9874f0eae1a7c7b48fbf20de41340348ea11d460e3c4218841220642543f8888d035640cc0029291256e3f327b4c31d04ee414250ac69f08de41343a9868d0dd214848758f79142a3f0c27f8f68942b159450a4f79a06a13fc7bc4a1586ae28543a28a0aab1b01bc052558b8d3e19dc272935121fe12c439b896c811b00bc04651678ce6459a826c7530eae3fea45bc4c3006e22dc8ec5049a09a121c8245523a0b6121c83052a38e2e183c9515173a2e641e2774d52327213b9e77384871dd141c62f2936ca0bb41748384cd98baa3362ac4c5c90aa541467e6906f06464142ac3d0d70e8a47aaa25c019289541762a0905cab0b170c2a995838b5e17fa815d02f090e40aa049c669012556062e1908ea92f0c34a4b5363861e0e549b1557f88461e1a33cc67908f955f69f489e6aaf70fcc10e5205875a48126ebc02f1bad370e1078dc2aae70fbcab95485873e5212922c16d248938fe1618e3e9a0b0ffc68253978b86356a6c0c07f1b010f3e1f080810d620f3c17552d3807a4b4a4c4ccf913114dd62009374978706545e148e5888a23926afc3f51abd0d3e1ff919924a20d3a5eccb330b0e2cc2559cab3192216545584ab38b32164c5594bcf87de4e5a18cc21306312f265e4858d179d2a2654485990b2a2f62544ca890b262a12aa5c44f049a552aabcd099068d55de1fa821eaaeb05fc391917125f155ce1fa8c1a96e72dcc6a38b86aae355bc6598587196155be2c68593198d4be61d792f8aadb005c00680f4936716342c989b2aad736446035397a72e087a94bc16b252d2e762ea85d70ba22e72ab4c5d50bae2812ab3c40919b945162049144aacb225c2fb481d903a456a7f2cfe50bed5546343862eaa7b327c2c38ca2aa5b175c3fd87c52116225c11981210bed53eea7d952d1d7a048c78f4f71809a11ba527d551149d3dae874857c9de33daca9e8ebd02523dc2162c2c50d5d3bbe77784891de1412e825848b209d558e2ea8442aac301fc11d45b78b6e16a42ab555f87ea0872a91d52311d9336666c85f6aabb05dc10240f1803e00440785125849644928dcc3fd05ce46e4175555b881637baaacd42322e9555e0bf82009cd30ffc73452438a6a490a38ec3130e3935661fa8d58949f293c4ea51cda33210d219ac3fd04d6473419a8346aaab0fbc10f5125849e0b9a5a3cb47224a27d2aa9c44f0d06536486c55518b32164c4ec4cab8b2a32aaaa7d423230155363588080a52f14e494b554b8d0e4fea325c64b0c9e0d228bdc3ed16c10dae207917b06d5292e5948c9b018a292aa95d52b158a163c663552b8b2a161c564433587fa0cd2749d52b1d2518a630d8628aa930ffc928834b0692092c8cc4ed99db240548048d1d1f9954e612595388f8f175c3e3822eaa8f11bc009862eaa8b515c07a554381ba009a921c31124854a5e18892969cdb185c736554187b60f34a27433d90d6156a19dc33b067954fea2b80eeaa7b3dac08e81211db144be39283488e3b1c74897434590d615541a28552aa7731cc7198ca2a27b012489e5539849a0a9aa9bc7c51b2154d600980f4aa67194c2355531808644f4054552f80860d3aa96c11d02323ad2092c3ef07da)) (q (ReplayFast.packedGroup 6 0x127c6ea84618496193c2a8427988c246f413c8dcc8c771ddc3ba844f2aa109e613c863b19dd255e2778d1709e20bd4672463b8c76118414b8dd48c7711844ab82890c7525b63ba87730d0a0ddc3a5495787823722230cdbd04f2118467748c3894a342a230c957212a22a423084ab1185255e449846092ab19fc741484387c60f6492082f688c311841508dd490470b1c31d865b00ba391433f8eab1046350c44e8e9502521fba411c63b0cfe3aac163805d1c8a048c3f7467d99c61d9a2cfd1c522cd15463bb8775089e5222230c279298909f6261846084f30a5414f827904fa4cbc1ef83d906f20f8c3ba85b30ee616e42bf867d0e9509fe2498e5484fb09e413f827d053e0a5415188430b3e1ed424992d91caa387c6d18e910ace208c6c485510ecd232624f84a51ccd22162528dd0908701d414a83e307b2484417c427984f209f413f849f1b9109e61f188430c7619fc022865b08de161414f848305460f44442848f113a0bac13c4885a4ce09e68898278908709f4409827e90431d042be4813892637323dac493093e398a33ec67d05f11e5e44e82ea8e2f123c758427f8546375213ec2a304fe1c5c13e8e828e2f09fc1518717212a0a544368e2684fb0a8c14a829f04fe1c5c84a8e591c4e09f46d483e307b20be4241881284fb019c1ab827c84ff1c5c84a829f052a0f641ef879706f2208433391ed0f6a1dd42d987730b7236746ab827f1b6621046d1857f00d61d2c958867d1b592106341919484ff0d6413f47b580ce0a023cbc2950d2a22ac86787970cbe199c3da859e8f2f1c5c3cb926910430a546de47b5852a113c02287770eea16ac2dc824b0c7618bc70d865904d238c42a38d7d03e6052c92a47978f2e120c14a8dcd00d636f23cbc295053e1e5c3da8dbc90270a7c22782a30eee1dd4125867f274218ba3dacdc506b237923cbc295053e0f7c1ec837b18f11c5e15188a90d2a375231dc7770eea092c226865b0c5d117631d8541097a11722cfc6650cce387a27bce87091e39f2228c6730f7e425c10343058dd20c14291851f0e2d0c1622885230a3e03cc75a85230a3e03cc79886e90dca1bac909830509ee01bc3da859f0f2e3d847a68f5d0fe318dc673479781e6167c31987971ec6339c7a747978c6603cc2cf806f0f6a17cc797806f01e6199c34888ab115222b486788f50f2e49ac7ac8d991e52010c0fc80a48f2f03cc799842d0f2d167e03787b50b3e1fc47a584891e911fc679b86670c66209c43647dd85aa44fa3dad107008e11bc2369271014a195c2e182a903f21dbeac185568b3f124c7b044f7860a484c291851f01e63cc437284f70b3e1ed4023846f0ede18c47b08f4d0cca19da3dacf3709123cd23b7c6332426124c7a586670cef209c8f6459f89263c8a27bc5230a3e03cc28484f70c72167c33384fd0d223c9445582d522061ed22cfc6391e9a3d2c16a86651ade1ed227bc51f09ee3d347928f4709fa441c31b8f5c89ef18cc27b8f4b1e4613f603188d489ef3c7c319806511aa3cba182d2130a46147c0798f310dd21b9437582f50cea19dc1828f2d0cca111c0798509048618e434888ab115222bc867910322821dbc87d87b505aa3514792806508f213dc27e859f007a118c9658d868b3f01cc2f98f5d008e11b4052853b03b6167a3dacc1f15fa096c89f8207095a0fcc01c9337098d0c1633a8f631ec23d1416a8695175222b414c88331eaa10b4182467780e6124c24f8f59008e11bc938865705321daa33ac073008a0a5405344518a46147c0798f310cea148c28f80f30dd21b94228805f0cee1ed479e8f2f0c6623523dac51f0a461ba438bc0f31e7519de24b8f3a88a3148c28f80f30dd219dc79b867f242211f400b800d0bca11442558d431a8212847ad846d08de153c35bc6572b0119de291851f01e6294408e8f3724823c7a33ac5230a3e03cc8de8f370a3e148c0798f310a3e148c37480f31e7619d408e82f51e3d19d624b8a508c1f1e449c8460d8cea1a0415545b78812175c221459d81fa1454a8f457585aa204a2b9c7b50aca183c2ce8717118e22122aec071008615721c7c357071e21042b990950c1915ce4218841118e425495140058d4a0012034c57526a100a63df94150fba2082002c69f0e9e19dc3a98005002a0034009806900a2011c01495870522232470b86ef0dd20b0c95a86af0b6e447a014c753209a00140348051008e1fc43a7875700a60d340268029001a255437786e905d215cc35b89571e3a3c64776832305aa2e924abc495208640c47b1951720d125563f8834d1192120c1008a7f20a2129c78e83231dc523264648495094e4182464cf11091a3c323f8c1ef03da3b1a35bcee3092a40ba034c005001a19dc3a9806921f2091612290610932415a034c00500d20104377804505d21d3c3ab8043069a1564006904d0ea615cc81586b70fe20c841918faa8fe32eec5d282d520b91ade8218487207d15ce33b90f880d319dc002800d0ea601a446490f912a9001634f86770ea600142b987f10dd21d3c35b88c912aa4ae4ac382fa92ab128482b48c98dd21d4c78688bfa57222ee8de82fa8fe31fc477f84991e211fc625384a120b515ce34f846f0ea619dc3a7904d000a1adc3f884a703de15cc26a84dd0dc2418482294ad1eca41b4961802b23ee40ca2b9c69f08e2) (q (ReplayFast.packedGroup 6 0xb5431f8e670b5616f426f83e307a20b9c3bb8775183e259c5d484c10dee18bc3068d3722c246c470d84fd1ac911762d585bd09be47546f4827123e218f4906865d133a12f422e8fcd1c8200f4a05445d897a09c424d91f708ba383a25ec01504e20f8c1e882e70eee1dd47008e9505aa12f460f896b090a1bdc4aa862e933b00542d585bd09be09c41f183d105ce1ddc3ba865f0c5e26747008e9505aa12f44b5499d849a199c4648e23097a2672906c75b1bd147de31e803d05aa4a0a8f8ce991d4e126c3ad80151d4e09c43bb87750cba3ac48f8865f0cce18bc1268e2aa3e309c4703803d1a2d47563af8de89a570b5c6954eaf84e2382c16a8eaea393195c31d51c5808601c40f980a4886f145421b51c188120fbc10f87c52a5a496a7dec38d1f7946b62988552a2ab005420d82bb061e42ac8f28215079e515c013934b28f5453e1ed83cd068d453600a80d32a85451e00a80d922a944de067818886bf00541af8006a1db00448d650a18b4a429284bc395253941be181940ea0db04349f3506b818a3c9a834c10d0842438279ac3eb20d1183e84588e320ee3cd43075069871a10c2833c421266941863a28faaa0bb17b4772505b8bce1e12751c3ef1d45415e20a90b8a0ab037c1724f118baa3c42829c84d086d414620c878687370fec1cd48b78c7a22da826c7a524b139061388fcd05aa3902809c3e32025412e3d18600a09309c41725047a1da39c2822c7a51c89410e05094c6a07f1e44aad477d8baa1df281dc897086d40d62078deea06717cc29250318f1e3912817c637007a42fa772c10d1dc940ae0869090a02b02fc0a0501384e20b9a7ffc3bf1b213f961fa82d7043d3f0e13883e307a20b9a7dfc10d24913ef6ab3908d1d093eae1d093ca9f530fbc2db4eef88023bba7c2c72911c10fde21183f69ef314342fb4f6982720aaa7b2c5a50ab53d8e3658500884b109417f4f618db64f5a7aec7570df93d560e785829e9f09c493f4ef3883a06dc9594e2f8e4638ba777c0df216510e6777904b1de50fde36d82fc87530fdc1d484389e9b178410585291c6e559a7a5c5cd01c208aa7a4c5cd277d3bbe77784970946411a7a3c48b1db51fa63f4821c9e8b21c49c34f3ba93e21dc3fd4f35832a3ca639485829e4b1e3c9ae4f118a3617da766c19520ed26a62ea860e932b0a8c13b44e58b6a17fa00ac01513510916393876a803b17942bf4015848a3c443d2935d003a005430280a8889f105c9774245848a2652226c41522990916122878f089e1234272844d1d9a3ca2226c44f09261394122844d0de640024d9c3b70149113e22684e5089e3ff2272c2450f1e121c24f8499089e3b348054245848a3cd479289b309c93c9679d8f2493673c4400e91f1002a4a4c053844f089a1d743ab85230ab2160c4d94f3b893e121c227900a9e6b3c4422784e5054a3c94243849f20153c96227844d2002124c7fe44e59e4a113c809844d09c93cce2f48f2f8b8e17fa792c44f1e4a3fc422684871fdd3c96216844d1e4a121c7f04f25889e3f8a122c245089e121c24c9008848b113c22682451e223ca47978f25002a0074788844f089a4a4c8f8875d0eae160c2ac860313653cbe794844f089a0a94792cf25085a40e4246903a9e53113c2268f2920aa12948294f298926123482c4f25889e1134824848d208d3c8e16a82069e3f10849f14f1d8b4a10d278dc4950956128482a49bb890e124c77c49b587f2493a4d9c9b3137616244da4f11889a3c4424a8f19890e3b52788cf11089e11342508ffc9e23113c76b4eed8bae10347f24ee588424242771c4ef20453b362278ecd20121bcc8094ecd890e113480386f31ffd3b1e24c84871e0134863cc8d209d7f108411e4ebb818a4cfa755c3f7087d3a8e20584308aeb18fc2ba4ea18dde0ba273fc663242d39ce03991f083c7016c0f14e63a12a450491f828299eb017c0178cf483c700bc0f1808e9cb314c49d5936c9c8b0fec9a34055897e015213ec63d04f938c60fb91bd241a389e2c18bdb1c3f387c7d785672021387e2b285631f6537462788f748fbb18fc3ee4db39b5a405424990089b5b1294246900a9b53170c2fe4da3807a118a6cec05304e2348c9754d7d8d0a1d9a6b7d1931b3935ae23091f49a8b3a0c2778eaa88bb351422e4d57908639ca6a2d0cf115647026a0c12300ba4aba421d1bd1085345e89b914684fb00dc13e4cef80e6028c1b78139283d33961a9855f0add2eee8cf8bd284f3017c01681e9011d09c6138827917bd0cde09c833688c3013c962427184e211846e6849519dd29fe8a78d0b092e39f2411c6990c5d09d61ec827484e309c430ec3d900de01cc13ac3e305ed09c6022846104f20f8c1e88271089a187413a87971a5e0bac3da86ef1d06121c735427184f2011405383e30b7a09c44118a159a5e04e405e427184f2011405480a707c60f641ef85b90496009c4118d2f027209c4a9881530362507a411c279008a02a423085ab0b721e5c93e8bd725b11e5e3cb8499090e39f23cbce63091a399a138c27907c60f4413882770caa0baa230ca151b9211843cb827928a60f8c1e8886b26b6441a230ca1508c212ac73584610496196c31d8e2704f2208c4354797942a340c32d827910d6118468783e307a2129468590f50f2d285e1f183d905f11fbe03187ee942b) (ReplayFast.packedGroup 6 0x465c02888ab115222c48819141070209748c98dc5002a09341918dd71a9e36c468d807d029607cc013913701490bb613883df07a2090c1a4818f04fe1a2c3b3872905da404c5fc42ed8ee609fc62a8de905aa1e8c3d28c511882175420594112721081e13f818f048637a425784c11b92081c72a86650c720f048cb921719fe22ac4548d8309be45046b742078c724c3c22e863b07823a3427b803d0c721dd486791031b46081c12f853b063a1c9c32882ed1d0d18ee2d985b91a0e346c3a6857d1a3e18362b18cb288bb11746e644f7915650743a68e9088bb4a2c98786390eea19946e99197063a22ac45490cf2282368c8c9853b09ee364c3a687270ca2117227bcd9709bf052c0f9804310bd12be8de82ac88bb363c6bf8d950cc647da13fc2ad031e11746f48243031e0ab413f871104e218d42558493094a46f46fe84df1a0e39f42478e870dd63a2c330907b1156440c12d82ed85aa38f213fc24d05da09fc72e849f0c76195c72842ed89560bb41268493094a127c30684af0cde1b4431d84f70f691b4632b86511cdd19be74f87171ced183624f8493049a183431d8d570cae210c759460d802a1ddc3ba87b51d1a3a2c32b9160895f124c1388661237a1ed47468dfd2132362483d9109227111768de87b485db093468d8493093e341c8e48d02855b063c34582431bd209c41f183d107be1834156866f08ba1b4438084af095633cc68d849f1a06195c84c86f1113a0d1c6748d1319c20bb419082d917491c062558cfe8da312ac67b44af84e20f7c1e8871106921a2c15683d9095633cc1918493095e341c241837919d60d5c5d9460d831e1a2c1218de904e20f441ec83df055219bc306855d068e204c6dc8dbd1b8a35d4241832106f620d46f2460d87b20f7c1bc82710d160aa41f183d1102622146cb8dc11b7a37146c586f106ae0b943068ba68cdf090c138818f0d160aa45ef455190b213f61c3946689bf124c25ece8d06463952257cd1f19fe0f641ef8cf706f620d20c7cdd5031e1dd46f48243095e1d64138877707c60f442d585b909be13f432686490aa60b9c25e8e4d0aa233ec71c85410942313225ec2710cde12f43688df909422f7a25ec4bd17bd1b4636882d51cde3ac4250930e8da32ea45d28323094239da337c27119fe33cc38989a11a3513f61ec86e719f200543ba87771045137e00a9539264912f672884a119fd12be13883d107be12ba0c7cdd5048637a413883d107be063c257c7590691063e6f482431baa12f4038875907a216ac2dc818f0c9a011c91e84710aae07cc052894d2335063e00a83d10eea063c138877707c616f42d586ed0de61a7c352869905ce137c27e855d0c5e12bc21a80212a6912f66f482430ea612f230ec38b2899063e18e8759064a010c1e885ab0b721d4c25e807103e6052c8cd80a5031e253491e85528aa309c471a8df10646393225ec3df07b20df41f186e70d4a1a6485e432584e212f46fa8e0f064a35e227ecbf912c215443cb44bda2960c8c1938d82895f09c43068df11a620b6472444918cf60a7497f427584e2384c1908d948487090c8ea8dd4848737a412182750dd6285a046c05d0119090e13a85091bd209c43aa8491237a13f46798d1f1a0e090c31c8663088e12f43ad91971a3622ac45487010ac6450436888630e661cc423c840f00ca1b34257887a89fb46f42558de90eaa09c46dc8de51b9a18e433791bf283912f62498d0689231d5414c8e73092237946ba8e7f1b91124600a82991ce601cc12683e30b7a0f641ef85b9008e49c46778a1524b9117625588c284eb37046f485ab0b72117413a804709224e2c3718a17053239cc3ad85568923117413a8047092213f430e84bd053238c4054461d808e16cc1ec94f92056029225ec49123aa117426084bd07c60f643b982f905ee1b2c07c92410c3a0b547538e871c561a5631c8ce68c3b308c9a98b5a89fb187413a449184ea0f8c1ec810323aa4a546d9427588ba12f48ea8de904e209d427e88c909223f347008cf31bfa12a45d486f7055613c417a8d5c892309c42488a7f17520aac34a88ab2206222c0178d0b12ae341a4aac665241d124674a8ea71a1e3a0c094863f092233d2464c4fd097a1ddc32986c90dc623246a28e9491930054138877514fe259c5d493fb11430a2415544fd84e213f48e986e311423f346fe84ef1c1522861698d431a7e33846928d3a89fb09c427e8713025222847038ea71a3a3a1a450c0150e2604a4306804d04e20b547008dfd095218cc6e7866500be462445488b109de00b41c08eaf09e235e40488d5d016a0bd41558ded12b2398c8498d9a8e2709c467982d51a2509d66f491d504ea117227ece411d3109d627e827524821bda13ad1bd04e91836138860d1a56381a306c2d505a6352227ec4bd0eee1dd432986c90dc6552c50b44bd84e20f8c1e882e523a6404a22ed1d51baa11746f482710eee12f47e68e67007a1b8c74e866109fa232481784b90d92194468b8e9e89fb09c47e68e67007a0b1c4459103115623248fd44bd88ba37a46e486e31bb612f4260c2711b7112f6330849b0c6e1ddc817920f097222ac4549103040e0b1c36486511bba00f4881825f219e368c12184450ee61c4c65c86cd114111768ea8de904e2117425e875b0cb912f673588c9002a39ac1388df91cde)))) (q (q (ReplayFast.packedGroup 6 0x24344b14d15806a345489f4dc5881239e47194dc18e22346a6dec387061a53926dcc7c51b63225c21b4dab87de10242eb8fa90866046c8b44d31849a093c6984da386064af26b1c4151ac5365e1f791729a93102c6a44d8f87e624da6a4c7912ac534e637282fa9a63108c69849bd87fa0e5c0c549b78f3233522d6cd3912660fbc1268d2b136e25dca3587c510a2161c4de85ad294e10c44948385070e34ec4c04d398c56270469c89bd0b0e26da69cc78f1a564f3c4b94d2b8c5627022d6c4090816101c4a189c71b1e2602272c5ad09c934661f7824f0496530410f439387263462693c3851a910b3e104884f10a2211c3e282cf2aed34962f393c89a3f213c84588e31b2533c63d18d3892df1e8c3b5490d9aae24324b0cd2b1a4e3cf2486c90d075a2bb2486c96119e22434181896e99e3347c12680130036092c7f6875f1a7925866a1862b12c234944b789291382365c1d0898128ce213c8458cf11b37360c4a14d9784963f7c7e382d529463fec3768ff69a4f349c79682d51e61107e1268251083e523a6cac5d72259364e3f193952769363e20e824d04a2072c72b4d898a1204fa2fdc5e50bf5360e126824f084235e24b0c3eb07da25824b9c791138d246e0618218923324644b9897b071a246a6bfc3b315d9350e3d28d429afb05744944d79821a0bda6b1c24f04a20fe4892954d07cd350e302895c92b311bc2aa41a38346449246fc5e51ac518ae3159389121918ae6b281150026006c05287a30c56189c30f862d0c06147c6a188df031e2564126824b0d4a0aaa6bad0031ffa35be27f8f6c9acb355c4ae4d5d849a09448ab4d57876e2bb253fc3b714fd35461db80a12a71353e2e193a29a932bb44ae4d458e5e4e026a1c627003643e269fc72f06c9251e204840b128d34f605282aa9a7706fc8f44d37895a4b22576c6a5294525d61f994a6923b17aca61491992320e241c3891c923324641c589748317004c011825104960d241a387230315221e4438d37022a0934009801b04a200840528aed0226093c126841b05ed221e69b953912b90c86190913903da221a69bc3a112b934c636d82f89a57349c7e882d31fd1349e16c82d71f8934964948977071a264268fc01300360294a9c4365861a0d9268ec38729e1346e1c3946084c7027c13182a68f1b1b6c3c64d19850a444268bc2fd0c5e0bda689c50d13fd26ee78d8ec713763bd267cc2fd19f21d32687c017001a03ba683c7452439241e48382309a0738bc88392f899ff0a5497f4cfd861e0e541a54cfb818a2f3a67bc421226133d679d893699e739c428a92dc8b6f146c2db4cef8842043411c4ceb8e761b7cabf4b5b88422d6a50bc79b142d33a6a3e8805086d338629c81c30b01314600f8019118531061f780c324c655da61ac7911e692fe61d781fe8fd30fbc3f48ea29753155c67e8552974f422c83b47858bd61e125adc5e92262005411e4a7f8142081250bc5c7276528563a281bf0b05268616b80cc933b02d40248014932b42441e4822892a318841cb830f0c46185c26047898e7e1e22031c06325611b2635586c880b301644a8498980f611fa3f2d1ed22ba4c4a08fd0171eea047c76e412b82561f9410f496d8f464a924b5c0fd095a143c3b849678bca486a4abc1372301005600a909291bf0054aa348c9802a4732461c0152a910d3e00a834e91470054928488f802a542a442c0152169220600a913c90f700548cc485f802a517a421c015285520d600a921890470054a6c4813802a536a3dac015285d1e5e00a8e648e9b00548a94731802a42ea38bc01522bd1c4e00a88808e03005446f46d1802a38b2337c0151aa1198e00a89888cbf005468c463b802a228a318c0151a7918be00a9420812f005404b460d802a349a27bc0152725130600a8e18897b00546fb44af802a382222ec0151c2d0f7e00a93f082fb00540be43c1802a4fea19fc01521c50c9600a938c85db005486e42ad802a48ca145c0150c5d009e00a802684ff43e431084b684eb17ac39e878484bf04e48754243809e4a02103c0451329063e0c78f191dad063e25084951ff90196023846c80af0ab48de8015040e09fc156824d031e1a2c12182710eee16f43ba85b30b5616e412f92230cca09d414582ed0d0a18bc4478631064a465c02888a92282464c19f84791b3633cc02b806506ee052c0f98d5d22a6439a176c0150b7216f413885b30b56488c13a824d0eee1dd42be8bdb0ece195c144862e85170ab412f85b90b7a09c42d985ab244609d4121818f040e09fc34583d107be0a2c394857d189e55e43b3428b855a097c1388243040e09fc126877707a20f7c7098685111e0d24629427584e2157c2b185651c2625b46cd425f802a090c0c782ad040e09fc12682710eee1dd41e885b30ee60f7c2dc863905da195c84c862f068e197c34286930afa22ac8818275176e3154627825f051600e461a872f1b2909d600a8243055a09fc3ba8777049a081c17686570c5e42642dc85b30d0a15f413a860d1caa0c846c4427584ea397a176c015031e090c1568207049a1a2c3bb877505da194c6be862e85db090c0c78639055a09fc34582ed1cb63a1c7588665232e0c8c45588a9220645043b3825f232600046d584790abe25b2176c27107be0f441218349031e18e4156820704fe0bb425e83250cca) (ReplayFast.packedGroup 6 0x2247ba82a504b6405a152c0891ba1096e374825989fe408a044cf99011201dc037807b00f23ecc76e90111fba00b421d4089a1fe40440448fd304b23b746f08d5d1fba3e640f5802d092a0174047926b0f95096602982a30152081c87592d9075e47cc808856d20461b9c391876481133e6402a8fdd1fd6096c80b92d125723cfc80880891dba0a74023825e81130b4c01c812303d6017c6f98089204a1f3488182590eba3fe212dcf9900aa3f7412d8feb054a3b7414e9270854b021409484a703d6283c4ea829b0409096e7f5825b1dba47cc17a8ee32021096e08a85090072021425381eb028a02448e987cd2042440c3ee405580523faa01ac1f31f3100a60149011006a3b748f9901d04b63dd402a8115026a475c79f405580aa401401a8edd00524044152901723e6407402384a51c0d0a9601a8edd005240448f9901d0cce18e415286771ee90a9601a8edd0052404402a900523e6011c03a825304f6097c09c89b30551015601a8edd04b63dd402a901702720b5202ac25b1eea00a480880552482408a02ac25b1eea00d476e866d054a015479f8041026a49b41bf901c854b00a480880351dba01d424d82a485ab096c7ba803d006a3b7401490112572484c80e902305aa21f444542d5858e0b5416990211e7e1364a8d42a5a1fe407212dc0351dba03e4014901104f6023690982fa806b096c80e8035200a00bc014901104ba0474046425b806a096c802403580ba00a48088035203a0a9495891ed204649047ba42a5805e207c88192e50fba0a0679f91d3204100d6017805d006a0a947ba80590f9a1f2c88190950fba0a04810860723a64a9c79f42a580520a0e95c901084bb4ae47ba4035894e00d480b408d811a1f74810825b203a1b843779023202e12746fc425b8cce128c12d408d80ba204440c909507024ac48f680592046407424e86e9202d00d6014901125723dd48f992d129f63cfc16987ef0c7d00a60148035092a3b7201ac029006a121c8024035805200d42469016806b167c035825c8053167c035808d1dba00d480b8029200a097624792d120423cfc12e8673102100a62cf808d1dba00d480b802908ea0d5c1418ff9054a07dc055408d811a1a5480b408d805e167c2778129204602343e6910308a11a56017859f0d2a204440ac7dd0f7f1bbc810469580d619ce84a92b10c7f1ba4811459fa03a1a54249901c84b7096c84a889284b718e48e34035806a363480e403589e23dd403780351e7e0104935813510222174969900523a649c481082a50c7e1f7416a8ff90072096c7cc832305b74264812403589de408c02a82d3200a48f425c8035102a22e437082db204100d601a84518fba1b8481040298ce604ec09c8f3f1eea0b4c01a87bf0052114440f84b9200a440c91e888b203915b627784ff202e04e47ba42839c1219cc03584df103e21a41418ce522cd0dfe8f9835700e2029c05282a503e638247fc4357a0220d5c1528e2686af3ecc322827b1bbe378c7fc837f111a0d5c40f859f1476433c88185690ada361c79192a70a1e34da704d28b1f31381e03a825304f647cc80e80a7014a18e446a82a903ee019c7d94e0189de37f687f90109bf302348ae92c08cc31984126812909524b5c348805b11623ecc1c0899d012207ac7cc4063852a0b8c7ee91b100c63dd26fbd1931f6537d639c831706f937c634f946c9bdb147c8c54de9806212848fc4d6b802200340ea444188820a7c6b54ddd84260c941e74ddb8f222ad26ead27d09c5358e2f58d629ba70e1c3f44dcf8f3244641d1873f0da61b5c42f87649b9b0fbc427885121161f1483b81e10439059e29081668f6b0e5c3da4dcb9a224dd26e4c3eb1f79090e13882429b6308448534d9b8712525a6b1c1bf2979357613892ce9a7709c46e54d2784e24a0220fc73f083d17ee2e185fa99c30e8c69d4c518bda33823c6c4230f192f0e0088c50937b170c8d6479b853239ca380c3d50e011e2613892908c9f1e6c3c442078c9e081a360c6c11c9d254e1fa93ac8cbf37fc32f44c1883613024a7ce7526191ed620d87b4929709ec5e1433582f60cd2464c3ff119120a61f5882892330fac9fa45d98bb2489a368c3970da1245e01a930a865f09c41974717881a458a387c3a329411c061f187168c5b1e643804627862e1c3a30fd4b9281d16b6a38884e81d705e40754579881241ba17fc4190f3a0bfa27dc59917bd133e3d4925884a31ea4a4941a381c64b7a010c0211322252c12690571ac613ec7e1418b9a62265a010c94b1aca349c12882170316004c127824b0042133c1e481a2899f094410b818b049a093c17c84cf0c560fbc1258d310d8e0ba405f89c1179e087c20587c51b622442267c24b28b60ba437086e30dca407c7ea8f41219a4062128c6270c3e0934127862d04a224cc1078401224a133c17c873109f71b8c6f444cf9a62093421089431b920fac4bb920512b9062e127824b12c624cc1f7818b1b363a14427885121161f144948d2b20ee078483c418b8496093c4b18917070a092c12789631b06109c12680130036008c12894a32a72015c0c589190312335c6ae918f0b5a04d427d874f03a2156429882e90af2133c91e418b870a0ff40c54917922e0e2c1c68953137a253a6e4c24d1a3e271a4b1c40120a9252e4b1894a9a3f347c74249639a86)) (q (ReplayFast.packedGroup 6 0xf740178ff8807700b40578edd1bc23fac091811d1e7e3dd402580791a4d00b608d80af1dba00a4802802b1f3200ec7f580531eea00b443287d5262500b601687bf015e3b740158f990052421c8024053823602bc76e8029200a00ac7cc803b0cf63f5c95c83532022122c02f808b0f9a1f4486788450a8e409408d80af1dba014c7fc8759072240a2016d017005a405c057811f1dba00a40449004823f405c76e81291fd5046e0578edd00563e640f481dd1ff244747d940af80563e646f087891fa6047c79f81471eea052c7f58f751e7e405c08d8029200a12fc057864505a634520a5c029200a00ec377902109860b647f5941502961f7c80888bd24264764811414b805240142438860828f047c79f8029200a01cc17a8feb2046380480b92b90dde40448108487116d047e03980411a5e047c09a9234823f3dd40399017023e37f47d98061005240146f087891fa6191433d92ff06a600ac7cc8475090a387c472411f808200a48028de10f123f4c33d92ff00e600ac7cc911d1ff24c5c8088485251500ae08f8edd00524014015855f21ae40442458bde823f00ac2af90730aba387a047c029200a1bbc7f58f232041014e01490050eba3614812402f8eba4092015c029200a00ac76e802f00a6405c08f8089893a050c5074053805e3dd412d8258805f00ac76e8029200a378403c82f504863fac8118fd3005a405c95c86ef20224084245805f0cd63c8c8a18478805b0bd481184ef04b100ae2ae8029200a096423a84870b062f6a014cde1005a01440158edd005e4044029901d247a426481280291fba19ec3c4868d0f3601cc14e92ff1fa6405c7fc80a90aba425c50a8323091a387c62740299fd600bc0168053203a00ac76e80890aba387c2c18fb300523f4c963894b1ff10226029901d00563b74035c2a300b500be0158edd23e6014c80e402b80a640740358fb300564afc808402b805a014c80e802f1fa64b1c7fc8de100a201ac7d98d3b1fba052c0f7824b1bca12540448f7500ee267400a8f3f017600ac6d088670f96157c84a91a906a6076411b854f25b102260178fd300a640746f0802d00a201ac7d98d3b1fba12549638ff903de3fac3d7811d26122092035c02d00a640740178fd3258e3fe40f78085032a080c03590110b06387c22f8fdd052e2a2a035c02d00a640740178fd3258e02140ca82031ff207bc326805121fe4b0c91d909908e200647ee90250a760e3c18e8d6920fe0622017c053203a00bc80892c300d500be029901d092a017c01780891f66079404787cd0f96440c8a091930cd6408c2288fea811301547ee802d00a6407488e8ff901120b6a046c05124750226321802f1bae0c8c978406f9f6626747ba405b80aa3f4a029c053070a1a2c01690990ecd014e0169099204a18d47fc805b1fa6014c14f82931dba3f74255881a80b73fe402a8fdd00de0a6476e802f1fd60224016808d1f66016c0f293070aea0a02046c24d00a2052c6bd81f500fa0dbc0ea80270bda02342a591bd0af9023602887b11b8644ca044c06f00d60a640448edc80df01bc76e80551fba2f7c044c49704b101be016879b00d701547ee40538cb61182016c02d1fd500e68de8fdc805b051c8088089203a124c01680391fa6196c029824b25b2441c2e4806f0aae110404682951fba01ac46290230e3212f2046d11304ed01be01c8fd325b214ec0a3901101124074249808d1eea00b4037865b00a6152481286350ece0a7c949827701523ecc18e81db0ae5051e01680391fa6196c0468f75011240747cc8de11bca49042c29023220e051c80b84a5245214ec2af853108823fe40f690fd222d051e32d8585220e01bc029825f0272132c14f80a5245207fc2bb85310a9a47d2016c0391fa602347ba8089203a3e6476e802d028e12ac7ee8edd203a055c76e8fdd00ba407480b812925c5055e333805d00a623546a086331e7e408426e82e312ad051e044901d1f3200b401c8fd3028e40840ab9011231204a4091901726023cfa0abc08d12e23dd20a3c08d1eea051c17a9022828f022480e80391fa6051c1c088b121ea4bd480b41478112407401c8fd31f32051c87a9016828f12a409484ef02ae02448088fb303d24b6c7fc4039811a3dd4044901d1f3200e401486391fba051c76e82a52042194c15088ab22064b944458f3f058e013426e89570d92405c330902285433b7480e82d50542404216ac02912e23f72152cedd00523f7480e80390fba440c45582a112e24042150c49712a9051e0148fdd203a0a8488188ab12e2051c80842a1a5ca222c3ee8f3f058e408426e91b0828f18e4332868e811b02347e98089203a3e6401c80291fba3a5c79f814704b346f480841478cca18e48e9902124e61f72046c0f91f32196c0a38033005a3cfc76e8259011a4044278889d202d096632d80531bc209620a3c65b00a637840a38edd0542096614a80731b3a09647a742a1828e3b7432d80f9011240747ee91ed103e1f6c046901109e2405c2479107113a408425c8f3f023202bc4d04147811240747cc81eb028d0966808868104b1051e3f28fdd023a441c8de9011231213c481084d5202d02267cc80891eea3fac152901123e63b74016811d25863f740148fd300a643fc96c807f0a763ecc0ee81471b5e055c7fc87cd05421fb49039476854b) (q (ReplayFast.packedGroup 6 0x13064918589124912fe3cf847d26a212fa118c23109ba1e8c30185090a46130448944dd8816462c284852309aa243a26cc3852429135622f894489832524204845e846317a411884798b864ef2118c23109821e8c9c4847912050b6e200907d01aa10d407282da898308c43d193891e66243c26089348997469c2bf8741232911e67998603125e142423c4231939208c44a089a308164e2426a42318462171c3d19341137e16244d34231a712136411884cb127908c61f7820908161db422584490bc6212411887fb032a51ac83c9383255a23f40aa8bf911ed13663b6844b089224b447c820b0bc61f24403947c89ab242428c845f81fa117a265c8fb0983146423c44bf8dae416a25ec76d089611242ed87d71a8d12be0dc89a48953067c414449d861e4aea24dc30f072a36fa242c7a92921017e2e2805e88f311142248ebb2559117e22384490bc243bc119445d9096131a118c20b089611242d1880f046111462848602888317b49b6443b84ca1a84158441f84b6090216fce69030a0ffc97b82df068d0f7e0c98a5e87bb0aec1e5831505ce42cc025802287af106c14282f91a3e0f6c1c2928887833c441c8c8831b1d0e3e6d2931b06c90e06224844b0f910dfe2568233100e202c43887e70f86131c096848b0a050da6152925301790d5e2f4828304790d4e36390c4869f0fb46a4433f880208a219bc10d05f50c963ce905086470c8c1928a6902ca2aea192c15d02c22cb2191cb09153a057c626402f85460cda009c013005d0c260098ddc85db004c6e742e38026267216dc01316b50b66009895085ab004c8aa42a58026451a150c013229900560098014853f004c464429d80260d3a14dc013111d0a660098880852f004c43d428b8026217a141c01310850a06009883484fb004c41142798026204a12fc0130f690976009879684b7004c3a6425980261c4a127c0130c59093600986d08497004c33742438026197a11bc0130c7507a6009863083c7004c27b41dd802613020c5c013097905f600984ae82af004c22e414b80260f7a0a3c01302f9047e00983c08237004c19f408f80260c92031c01305d90176009860c804f004c14540238026009a010c4ad0bb1006e2d2823c8027093c010824b0026258c695802312ba35fc6a8801b00c622ca00dc5f300ba24344c8401392ba0934009801b0496355c3528d3c804734c44ae8d7f15da18ac1db83ad074201744c889c71302250c4bb892907d61872010cd431266046c4c8895d011e35940098023023e06244bb80211afa3e3208fc3ef004210cc42887c5121a0ff468c402180420b1c486411b8c5634c402e40af8bd24e5c3798da8811f2574057808f080e102c6988984811f350c047897a815f350c443841f015e102c4a38d83122102be47f89970822360c49c408f881e062a045c3ff12990226896908d20e901be1f58dc480d70f5c2da878a80cf1794678405d80ba2702031c01b0046348202fc5e90a3e412a02ec9731321016e1328dfa80b324dc9ed8c2680ab331449b8b4280a71e44530403ba3d63daa01cc6fb0d561bf201ac7a3268100c613588a2805f044408780271086534a015c6a500530abc02282a8800300ac80e8029200a127c000402d9e3a08f2000c02d1fd622c41c088a9212a00bc8088029200a000476e80310056407402c8f75232a1a1c4498fdc805f00a480280011dba00c40158369203900b601490050056407431b91970d264044015901d0cce00e2000c02b203a00b4808866500023f740149005005e0a5414c8fd31ff24a2c3e98f99115622a426f91411bed00be015901d005a40443328029200a389c2ae92171f3100b601c80018056407401490050c6e00046739010800301547e98045005640743338029200a00b47ba8001005e097c79f9413202d00b60149005005613a480e400180ea01547e9802d20420114015901d0cce00a480286372482408c46a91fb0002019c45588a9217e3ecc86790950972018c79f9413202e04e46cc8035014900b602a8fd3049600ac80e86670052401431b8691115622a4867909504fa3cfc0169011005e0a7c7fc91ed23b63dd47d9899d10b63e62017c02b203a00a480294531b1604d480b8dc71ee900b6014900500561fc480e402b805a00ac5ef402d805a3b740149005090e47cc808402b805a3b74015806b1fb900b60168ff9005240140158fdd00763e640f5805d1bd200ba01dc02d1ff200ac7ee92c700b500b60158fdd00524014018803b005a20941c08dd8807700a42509004805b00b4808803b257e3eca01dc02d202200ac7ee8029200a00c495c8feb1b5e3dd2016c02b10da3f72015c029200a00ac14e8edd094200b47cc8029200a00ac14b8fd30c8a0a7476e803105363fe47f5824d0076404402f89171e7e01bc3e691030fba014c81090170dc23b8a037c029200a00c402c81e300dd014e014900500560a5c7e98feb053a3b740188814807700a4802802b053a3b74018829b1ff23fac14b8fd300761f343e7910310664adc8128759205210b4047802b1fd60a7408f8308807700a4802802b053a3b740188feb00b20972016c029200a00ac14e8edd00620a6c7fc8feb052e3f4c0f485bf10320e049898f750506122c13c402b9fd600ec7e9802d015e3b74014900500563e6408e8f7525724044245805f0e0e) (ReplayFast.packedGroup 6 0x1aae9e88685050a1d2a34bd29f1e691a561c58e7a8d1f0c0c345c515069d1a0630e8677991652d45f64127a38236ac08cc119024e547a1b8c4150db61e84abf91ef015a0f349be82f907660dc2331d1cf1b491946a3888948c7f0ecc5f645a191c61682319c42119ee08f40d7825a86af171c990843500920d5a0c0c3ff2642171c701818106ae3aa44a7922a86af10741ab80b5226118be0f183dc8c27535489646118b8e1572305c7a726dd17162e2851f19b5053e0a7807d03a917d60c582fc89a70aec21186db11c242e4696870b0d0a078c85944c19b2212f64418f78895f0aec20d90ab21123a247e1828f03c5112e3d48e448893422c223c8e309a50eae20082611bf60aec9b090b102ee0eac1a6834707a60c441898651211218bc33143818b920a842348696849f09849cd423f814204fa07bc23f137e18ec07b423f8cee130207bc0f7139108c6050820082bf195c23540f782be076c11880f682bf24ac2608599134d03de260824f01ee247c2cc898681ef130407b815f089611249f7823f100621441f7840b086241e40f6892a849f093c1c084c10baa03dc0af844b08924fbc44b85f7100e239c2a2893a870313040af844b08924fbc4038381032a41dc4a2438188961124260815f27de03dc205823f100641e40aa885107de10c41c281fe849f093c0db8cef098203dc0af844b08924fbc44b8381086e24021c0c4c10baa03dc0af844b08924fbc44b85f7047e200c42883ef081655542198127121d093e26085d501ee057c225844927de225c2fb824f086e1444481424f8982175407b815f089611249f788970bee14444be84c10baa03dc0af844b08924fbc44b85f70a22082425e824f20ba2632127c15f098203dc10484bd081e112c224823f10064fbc42883ef086241e41c28155095e07fa118d36b125503de07b89c904621e3c9b5823f1006057c4958da5269225e211fc15f0982082422584490eda17542d142318d02264a07bc4c10ba603dc340863e81ef1a043bc868b01ee1e5447888c1137e251426086131c6608fc2fa880b0f86024c31940f78ef21e3c0af8209088e11242128cd501ee093c39d86cb0d3e1a54305838110f208c2305c6110c16111c3ca88f5115a1a3c7404695a1b2120c03d88a6847f13042e8844b088e08fa345c78f0d151a4e3b1869f0c4e009a346c28b0ec61a7ca3a80268d174e744c1468189821e4434084c10d1626e42c389be8d1713043c889c90f1e13043c8868b137e24ac17689830cb625e4348868d076e257a348c78f11c11a363948df11a3a093c4a2465b875e38bc97c87230cb61d943b582371a061a9436986c110d51a2e34084c10b1e26fa340c63b139119ce3a08737004d19ae16082828cc30e748c2465387de069c2ee8906888b1d243c6415f82be11144e14571882e17b4329844e87b3100406f822a8497027ca42809900450886110818307b20b8c125807b088113562f6814b048108fe0d38e33047e15c2222c935088a26e42c989a681cf035c0738022888b11144e4863b0d0111162e58d7312f219cc4a284110cd624ac222822921920f241e689930f223cd4a55884e888b02fc4a28411041617543b684450896112426a890f01c219844d7466b8ce6251420893cd134e16344df8dbb2402195c026846f1a0219aa339c6730d0326fc33bc58d134d19ce4d385991256089c1e493e28cdf05dc94b93b1054a06f404a81fc8cdb14442fb43d98bda14c42e5820f047642444ca814b07b247fa269c4d30f0119ae26a890e8ccb148409f4661909221bc444465f8f4a4352329c2e3047918fe17f89928c7717ac31bc799278d18d639e89b68c67111c22485d30a0118c636b82748c5b174c281462b8a1e131a306c1b103760a92082c109020a008a26ac51509a916d60bc822729c616d2303d28f112917661818409253e503a2dad3cd0796035c922828100460f2495482388b3f108412d82388b0b0c0c03745078aee10742e58239212207042d882a506d2141a2bbc10927c115d61fd93588ae70df42b6c3cb26b1141e08d91e28983057c4e1445f8f2210c2228c397256508c6923850682bf057c4df84510462117c2c593691241117e2c48231898208c422f89991a9e262a260c45f137227242f3934288bf117c9b4845088bf11440af845f0982268a22fc7a7267217a44a286030a12117c20884d48abb1e8c6ad4545a76a134e27987e282bf057c228c2311325057e22284d30972057c4d387a7200e4e9c88f846d203e011c2558ede82bf17943c78f2f08a2057c3c7845f8c06148c487415f85fe1e3c26984450892045422f8d711ace03e49d38545018a131c43a87eb100604b410d815f1255151649789310b2e245222fc9c90eda177c2a2845f12591516222844b08920824062845c89a71794269878f0bfe17144d7415f8a8a021c47c815f12111516497815f1345134e3d385e5088a401c2ff93a70c06134c23587b11356195c7cd8545204d117e208845e8a9317948dd4547828e008c234855484634e242a387a30462147c30144f18ace1dfa118c231133e24144d684f10b8616244d544f18462267c3d18d5b09e224fa2a3c2310bca33c44d7451980ae170227bc8770a0113c6204851308bd13a623e847f0c2e003423744df88de26f226ec07f21f108c66928230898313042cb85911361)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88620085cb067e088421a405380a629223d6c38714151e2630f93e50372160c62891a700f6169c01180b5067d1d3630f93e5037217b41db8e15040653ac0b48023016a0cfc2d3857f265e160239fc3f325991b5e394943105f50c9611b86d706491aae142839f296d1a060638180829f053c17b43ab9a4e0bea131c2372afd095607280228357095412b8484801706ac3f9800a82570e5c94e4119a3363e3a044c08926d604ac0448a5d19460c0c6178bed057604646928ccf0816098c9ab841b29620e7c66b828517361b2c07c90890bc61f8c3c7880d11da1a9498842639a4a333c20587a30d4a0edc1dd91b70ed20174976874b167e25b468683ef0a3e108465f92cd1735046652e812b19460c0c61782bb17da02246668681199e1e4408c8c8b290a0e7c66b8285296a098c12d8b9a823333346518681199e1e440958a5d17da0c0c61780890d562e6c1d58119167d0eae3c8907f07551aae205879106b62cfc1f78437112e227c3e28859126e117c65f83870f2a319a1d5ccbf07563c44633868b913e15461f585508d03328c52e812b17da0c0c61786119ac21b6c21186a50f3238ec3c3873503c5144e20d93a489a71a941db91b70ed61aac3b4442b8d0a1d2a214c51f08510eee1438099298d0d9e35283b72949046608c91c086b7108415d84010c3e00b42cf825b05024d3c848402d835e05a4016412b81120d6c9b4835b025630bc0448a5d19460eec5cd8367199e10ac59f80c301fa1d342898cb28857102461793c118ce51f4845884f281e34cc3c78385070e322c5f686a5050a4f443b543bb825630bc1ad8a5d0c222cfc3d1860319ee142446d43679a4a0d6e044936b199a04ac6178a5d19460d6c3458cce86b729740958c2f01120d6c59f93db0ff6422c676928d17350d6e1f6835b173610242ec878f11c21cfc39d8735191639c4679908b018e213c65f8d33023e0e1c71f8c6717da08dc0bb92e086b714542f7924b21361e3c64585d30353101c221412b81124dac0d48a5d19460d6c66783bb167e0fbc0958b9b085632fc28f86c706ce1e3c37e86a517d904ae66783bb167e17a42108cf7047a03e498f8cf119663f8c65f8495018a04aa1ddd07f026241f465f8b9b017e06021adcd25035302242f381a884b30fcc10f41a9999a022452e8ca3057606a45cd8259199e1e441ad8f11197e41fc59f8dab23810d6e3c885d7112a227c84588e32956216483b939108360eec1ad8c8a84b3333452e8089194606a45cd85d708120aec1fb80f90466201c84587c5109e225412c8b3f07de4ab42198cbf0f1e1b1c70888e11c761a7c11b425988461dcc5cd85d705762974107907f080232fc1f3851b21b6134a0d4c5150ba633b4667879108161a0465f81a908862cfc1f5825918cd1a0683f8b3f07de352466785d30886101c8d58c8a88c30aec1fc90c505ca1954230927d0ab119de687916e8c7f167c2d781692461092e350824b27f9187e20094f28c2b0fec2e245e787f217161da916a890b1e6c30a43538d3e1bd2056c437100a509a044ca5d0d920224056851f06a6328c1818c2f17da10a636383658f464eda1a9cac91a4a333c28f844b0f52171459f8b9b28fa201c3e2938f06a6319c617815d07e6246a056ca5d0d922b241b28ca31a4a333c2058429173603f40568e7086cf3494667840b253e10cca0783ef06cd10a6364805f01110d9e59f907f185d0d9652e86c91592022469285c5199e2e6c07e947d015b202c3f380f71965022656486c914ba32fc044878f015a328c2428303085a10a46178bed1a4a333c35285e71736178c07e947d101620243e1883f293e1b2c3bd94b11916066c1b3836504f6481463345e79a4a333c1818c2f02622cfc95680c5095a143c2ef87fb100221dc4398e61098e1ac437a86cb0a02121c6594485959229740568ca301121e3c65f86c9090a2e6c20485e7199e178c28780fd19be021c65945e78bce4f0c36580fd0bc2411a242cac914ba02b46518cbf090a2cfc95680c510021f9c3c48cb2890b1b24044878f1e6502b6044878f0c7e02b2215c0c50303143c07e874c81132b243648a5d090a328c0c08b9b01120c0c6178bed1a4a333ca5a86811916074c1f5842b03361e8c63383ad1f7102262428ca303022e6c2048a5d0d92349466780890c3e30ba044cac90bc6022433b4181959229742428ca3197e1b241088181060630bc6928131199e2cfc2058cfb12ea0e2c633824d1915060652e8485194632fc3648181167e06a42058407199e193c645418194ba1b245648cbf090a328c0988cf7185e060407c80c718ce143c1c687ac890b32fc3648a5d082a112c59f80c50f5212140798f408f6f177ca1d47b58eea44523d7c15300450b6e07e850f06fd04c62e382da81ef021c098400b81ee002a3d5c0f70f751e7e07b87aa8c2b03dc30a479d81ee218a3cdc0f70f6d0d5e200835686db10541fc82bb06da42123cbc3f926b10d4e9c7841507f21b1c15d8353293251e437e47958842084436383fd057637fc94c8e891f8603a40c591e519f11e2604394d68eb34c74096474d8ffa1f8a151c2a30df91d2697487b1215d0a7e15d8401084208446ff8e8926c2062c17e8cf90222043c14f91e48e27096ca22470b8bde1e3c9e3470786060d3a14fc5ab053d1b4635291128d93333456485991965) (ReplayFast.packedGroup 6 0x394a7f87e50c3209dc352817c875708840028791024e1e2456683358b2a332a093c0050f1e4f3a08bc53124ad001e0c58334800b049c0028dff075614c489d8723031621ec3cc80050756001c3dd8687022e2922343c2bb0bda108484887d1115646e21d5c00708810cd615d83fd25320b9c8dc86f51a1e09ac1d54007800e049e002913b1bfe062c09382158d8e1b0437a8699004d049e89d8dff031640cc00fc6fb0df21a640f14007800a37fc3cc87bb024e44ec0c580070d8e1e5436092992ad2009c05f869924ce14242fb88970f8a55544f84007800a37fc89d818b07fa1eec00f824d061e0e5ca1c82152a7e001a00fc1270d0e001400f83af066a09e4376911310890cd600283af1bfe44ec0c582bb0f76049c1fe929910c20b9c8dc83351a1e34d417d8f4f1a4e47ac3a086f70b0614240ca88751405007e34380050576049c3dd801f04f21bb452791130e4614c41fe8d550676156492b82e502e6206c68781ce91570ff41358d532509007e6ff913b03160aec1fe929910c20b9c8dc8d0f1a6a09ac17d80ef1e9e47ac00f87411ea91a1e3dd80051bfe44ec0c582bb024e0ff42f684210fa2424485c826b26be46e417286f10dda078c0268687092e3b642868a4c8da30eb436847fd8e4a1ff2454c5310afa01fc8dd487b8d8e56243609299004e135c34c86f6824f22ac4548005024e1b1c4569298824f049c21b88970f8a21ea458c40b080e2dfa456c0bf1b725552455c8a9086e225c3e29555017e0aec00283fd28361f42454c0050f7622a445583fd0d8e0aec17382610b3a2b3a455c8a90f2a0012454c7bb0b3a2b84002913b0f7610dc44b887107fa0aec2108dff03160bf43e891b904d61ac446580bf1b6a2cd2425c5d3095a14342814005800a2924002884b11271444528488f8d5a009243ec5111461212e3dd80051096175c2fb8895211641dc0ca889f10b2225c3e2951f081221f41f584fd1e6a3a141c2888f20f205540ff89da911f03e44f38d0713c121f60ca89e507de41e47428155070a077c0ff89d290971eec0028a3710fa174c2fb8897113e1f1442c90791b4a13f40aa884b139a27ec1d18e46909713f43e2946b109614c49fb8a42909713d451f81b91096479a43ec9e513be174c2fb889f10b213f4abe44458bd61112002c51510fa1eec0028785022e1e14447859d0baa17dc44f8859112e1f145c78ae10b3241e47518a7b02aa2dbc1c283871c8e2df208bc11719511e1629885eb0e7a24743cc8785215a15f2447c59d174522362ce8a7a90fb1eec002863b10fa324c654859319d22e0a43ec87d0b2616745cb47f1911e32e2220cc930b26327a08bcce91709001628a8004804b2014a734005804a045c29885ed0422108484887f10afa224c2f98525192600146d94117804a14c42f682110f7622340dc84cb234e11043a0932f21f2005c00688930be614940778116911b14c49fb86350bda084421090910fe215f413c888d112717243568804911b17cc29290190eaa1d4c7f986f710221b2c81f48058e82201243cc1650fd1107e2ea8ee8804b145401243238d321ba485e40e9a5b20ba2012c5f310f2149419181b90d8e17b4210912b0996009444680e9083d223e2c98cca864717cc43c85250f762acc9f4818d0c6a223c7cd8323086e16642c9889f14da2aac5638aa110b20e1c751488fa7d21b1c2f686eb057610843e8823d05f25274074803b111b499417448798f763c7c0c68f9510f20c8a265c1b90bda132a445c7270ec1221e64d8c491b1e2ca2440c3ef168521f65c78127165d21ee9568b928f9f1f3c5d148798b26166456248758bae17dc7768895174e28e224bc4970947128c2448f468947402c2518ed6892f3ff480084971da921b61f5946b070e51a227ac4f513de27640ae8a3490d31004011825502ea08aa3d6c7ad1411219e2868a548f7718ec3dd48658bae547205dc0bb096d218e0e681c50045218613090828f771eec83f88451a9a205442fca510b32276a42eca15109746f4670482d8816225444f882d10b2117a422ca590b26294224ec3970939210e42688359ef22952414c50d1dd9209628689d6904713cc2fb481f8802083c15d83e6902b20546dd481b8b4e4a6a40ad37f2401204e2058c34866709c419947f381aa1fca408c811155e0e1c553441f8842107a29bc5370b0120461c5838d187d203e87f87608d5b1ab436048058a620a2c33987fd88ce56223f9c0e502951f7e15d87de8fe346f492090b88fcb17b408787e504b51fb61d082a68fd7007c3f2c53926591f7e20092e68fbb03540d947d7837e425a3e9c0fd095a509c2818c7508ea285227ec3eb09f906ce0de81b284ab035412a47cf8b3a32a23ddc7bb0b3a32a43dd859d0f9e1eea303c5d70c0e17da3e7c41120fe39c484588951e2232623ddc7d70f761f4c5d1907f0f9e35cc53d8b9308163c4444f88591e6a2dba3e7d07f14f61f3c5b7934516a21a9490283ad11a60a1c05247cf88163cd442b884d0b2a1f3a3ebcb850fa710043e880e50446013c46547d18bda1084848823d0386096a3e7cf1117211eee83f87bb06b62e145c98ba30a363c4444f885916de102c6f786cb07d6117c1c38b5129622df23e6c5310b922f5a0d9c1b300451f2e2868a568f7f06cc0b481fe8f774d140bb92972762035401181bd17f1)) (q (ReplayFast.packedGroup 6 0x18ec0ef83cf11aa227c5c288591162114421883ef15c111461c58b7c879f0dec31d81df11aa225c5c28ae10f8a3694aaa80bf079e09345b741df8bae11447bc85d7112a225c44f908b0f8a21648968c7320ee077c58e44518bae1d142288f7883db41e41f78dcd03da3a12228c41b112a225c44f908b21e21f1442c8ca9081241dc79a819503be114458947d9913e216444b87c5112a422c43a81df20ed197e3ec8b2886f7105432f837a86fb1bac17d437b91fe24243c782ff06fa2d0c2eb84151d560bfc6368da50ff6422c8968c8f0e8a0e749ac83cb06f60a145f9437d92261054484878f1d56175c1be8599122a201c3e28da518a524568968c7886fb1e5c3a2839d26b20f2c1be819512d2201c3e2890d9b4a3644601490992122b842e9938f121a2dba484c90905fe2072484c9091227166459749098bae1e949c782ff12260aec7bc88972a6e2422489c5d7082a243a488cda51b222d52487d4ab112a3de2486c4bd1b49242644a889721161f148968da5180a1c945fa49078282050c02080f4920b000c619456d8ada4aea2b9c2092365104e0ca819b1902104c3a285729207146c41249018a36219a2b9c39d0ae523fe2cc8b8e91fb36945fd48fb965629349ef8c1e91f336444f848f78ba612f247ac89510ee0d0226dc4db0ded1c96209839d26aa0f2c93b426f8e4a061c13748e7813a04fa472cb631b222b8a46dc89511ab174c7bc48d387da309a402c59919551c3628a8804883f1e4420f445f8816117a329c40d0ca50d06286870c853f0fcc14f433386820cca192c62106491aae20d86aa8cb71e6432d42df87b60b7a45bc40f116d22c620488b09193000c04446318f3218c2462c2bb19ad0e4e20d839285b3106c16c42cf87ea0b3a45cc409120d183e2ea860e916f067c69f48b3884233e23b7c5c30edd0b561fe82d4915b144465648ab87163202447c3ef16691f2e28a87ca90230e2c40848878a1a32623eccd9118391216334876d10e2082c25680ff0d9a1f24382873308b2233c9c386b30f39116e14a82e883bf0fbc83c81df1d09116622d84590909032e3ec80ca90f732646548b27183617547ff48759b2236945fb4821aad62c5240ec599197120461f79466884b1e3c3c884251599203e021813c900b143452244b5a2761c8401342c5896a0b12003c125000e468a3f9c7550b051f9615482af008a02921afc2bb06bd1f4e0228043229e4d7a3ddc28b0ecd1d1e3a394b68f131d04344474da20e3554173470d8ba64d92376c6a1004d18be1d882ae86bf0a34317835f07cd0a4e15d83f922fe1134371829305cd18be18b828f0c5d1ad62d291c288e711cc40e46ad808e010c2aa45bb80e201d49b64003800616ec9b7457d8afa1602354c5a70b4a2082343c67305161d9215cc76905721daa2bed2bf0af916ee3d280028a4f0aec1fc93772189075e0eb8ec103da3b4a002c5bb0009131615d8103014e011498c44638e3e25621d5c5950b3232c21bfc5251de109168db824485d71d5c37a42b98cb219ca110c2eb0caa0b92093c28d039a47a2002c5b90e1a0f9a001c003000a1e3c9e7805281cb1a84a64400787e62c9a001c007000a000c072812704421f3464985991bb5049e003800501ca000c3c78c47044214c483f8b2704d62ad415c8b8528fa201c3e2957b02aa049c8fa42b98b9214c410885ed0372223a135c599192508860038440842b164c64941278e3e1c640c58214800700143c785f3000644ec6ff818b0441000e0018007024e3264623826b05722e14593832b88221cfa15cd3d90a36221c5258b870ff6200407e908b10ee1f9c11787d3025a079455b426b824e001c00193d91932146c20080e5170a12b407e947d100e202c43887c30a0603ec2438c9281f712b444490b70989000e002800700060ff40728f1f1bb6165464f82bb0fa209ac9b8928481cb001c0938ca88007039400381271932146c1638c4719521db42ea8b27095a08241f98d8f018a1fec4008877109221cc29388891cc218f429e93f718e6103c18688470d521ad445a88bd0572441400180fb08c6121c316429f861a0574a6842658d4a0edca6442218a4a007a072c221000a001c09380e50e9a32a46ed8595193d03960038bd2803712ac24f8ef6800f00143c8878f024e001c363801b16860fbc072826517464a3440387c5043e02fc7478bf284cb00143c881270f1e001c00d879501cb2d0c1f786c718da1fc429880e517464a3440387c5106e087c6d2821d017e2b340aa91f510ba1c446478387061a51bc19540e58b9214c463682110bda1ab4012880503720eac8608acc803741fc003c127000a1e4466280071746006c636928d100e1f149568b4328021fc200dc0050f22049c0038ba3081233141f5801b259a2d0a00dc0050f22049c0038ba30812175c662851b0802006c66585cb1c4a03f41bf8cb880371e442c98cb8800f00140938791198a1e3c108801b22760a7c5a192ad018a20044398e610d6237fc003401b800a1e440938cc50f1e17cc63683eb00362d0c02a80c510021ffc43988391cc22224358845301ca332c1d58737233e1a940be82650e3e19721d5cc6d0a624fdc647830d0bda22a48d3857d159a2044407815d0e225392072c4551971006e2108401000a17b4108878f075609e439b82bb21660b9c7e187f30036) (ReplayFast.packedGroup 6 0x1f140d4834127ba2cd21a0c9ed1b4a28ca0f3c1e7172a2cdc62f85d7077e36920f3c5d50bee225444b908b0f8a079c392912d186e369458b41e795b636945b441a991fa2bfa099ca9513ae4f745354005800a04cc2f68ee51201065e2bd87608267065c3c793cf000a06a40998ddb084a2ada099c1a903ce065c002878f24b2000c9e7855f271e0e744ed8acd0eda175454c8a71154a2ab406384ad1bd608241fa8d91081e0c3435987fb100215cc42487e710e60b344448133094214f486191d08353065c3c793cf103a065c3c881a904d50cb64888c32835306a40f38005032e1e3c196925912250cb63c785f31b221fec43b844f01f237ac1a086b10d96115a0e5d3b717bd06a60cb878f03ce000c9e78c3303ce00140cb878f24b21db42ea8003160628a42568209018a0e749c7890d0b2a303c60187fb10021ffc0ae83f307120c34424887310720cb4a5f85991112190438187150f721f820cbc19703ce240c002863507f2079c0cb81cb08c20fb42e9849d13ba2abc18181a8893b1c1c4ed446183ce000c0cb8a988397065c55a8005032e079c0018a99209a174c48b4197832e001489086cb249203e42e988f51ef1065e28681cb08c2079c0018005093a16dc37f83ed032d1bfe2db81e7120916de0e584610e0e072c230800503ce000c2db849d1e22227c42c80030dfe4684a00859518551bfe001845f0716303a24ed3c501f2127421b88990fce30cc1818e52893b3c4444f88590e0e204c24e856d1749072e23081e7000a000c0e58a612a2a17542fb889f10b2117c1c58a428397000ca8a81cb14c2175420f85f70e52227c42c881308be0e1470693cb141116de23081e700060fe42db8125032e3c446a48897113e0c0c3e28859126e117c1c58af88b6f11840f3800307f216dc0928da7148516de82988568adb072c83044618a1a079c00283f908c241342b68ca9209a17542fb8a49112e31cc0638871206a1b2c5e986a50be636d435885250ded15b682680031835149e13382b088c3079c00180f307f221ec3d2938f08c240ec3e28d91162227c458e8389018e3d5c1d98af288c3079c482938f000617542fb88970f8a243458144578a4a1be21fcd3e900090e761ce856c83cf417400241978ba63de4647889f080e0e2c72541718ba605263458f78800b065c0028a7a8197060c0b881e6800b18ec0cb8acd0196065c0028ddb0a1a175c3c78415153243543b6820b0abe249c53880c91b2212b46f587fb10022124358908b10ee21cc4b487e311122afc030814901f203fc29e848708ae14043d586cb041a1bd417e86ff0d321a7c38040fb9532364453840059bb60aec3c785d7082a43544da83f914e24e3c8bb87970a1a2a9400285b70ff621bca3582592af603ec56280bf02aa114c23085270aaa1d448d7881a8b6f104484588e312d21f8c0ca80f922fe113436591eb1e521e0a1bdc30307da16da065c197121e032c00189030bae17dc55a889f10b2276c2bc8a988197243c0cb8acd032e143420885d70bee336444a889f0e5221641bd80cb156a2a6455683ed1059032e2eb85f70822219444a908b12d2018448d8217112e21c408a82c71dde1ac44938aad0342032a48dcab5155a29c41f7882c86f7422c4b4819521e204aca388ab523420dea487c197159a10543d290d50bae243c54c850d122f17dc44b953714e1243e20a85d70576243a48ac5f3177524463c88c1a92131b64a19487589ea06347934821881641ba3cfd17716a11116471908b12d2364c0ca90a286f70e1422f4277883645920cbc1970f1e4f3c0cb837b03bf09ac3c8881c832f23543cf8277032e077c286863b113e21644588f35088a2df41c5917b28cd111644b887108022dbca0080fb172e11545c7427791aa1e7c44f8859032e1d142228ba310262dbc1c98b50809f106c10784010576037c777824d12c608843da822303c6013c68682768f3f065c1bd8b848a5f060c0b8c171090b041c0858022819703fc6da9387006e1e7c0654199850a487c66b419783be0dec41085d710ea3de431d85d7112a422c8968c8f112a422c83b81970332102444f88591e6a175c119912d112e21c4471820b0abe1db49da877f0cd212b428680ff0d9a21243828733119e14bc4bf8c3d090a11641ff80fb181d21d62eb874510ea3de2472c27106bd21d62048895113e422c42c90771e6a06547d5812b177d20862eb8f790bae2254845912d18e618ec65488950abe43c444a88e3276a1dfc334908b12d2065c0cc87e30eda175c8968897041612b428688490e0a1ccc467852f1836263c24247d983c63bba0f3c41b05f64fac146811a83bf077c3c793cf06f6079c228cb850f222e8a0f3c78f279e079c135879116864f3c2eb8c331b221fec845912d20ee323c0ca87451f562fca0f3c5d70f1e4f3c13584090f222d0c0f387fb211621dc89690770466323c0ca80f90836438436584ad0a1a140423a91e683cf1e443c793cf1b4a4e14aaa907918da332c05f815507fa1c8c46591070ab1077e1bd81df03ce2e1446a863b112a225c47187c511ca26a43948ae1270a36444888b5f0da22d120f3c5d71ef2225444f908b10b2114483b812503ce3a12228c5d7112a422c89688970f8a18ec32f882128e20e5c3ec8b26879f0e5c16a41ed87de07b46e68e850ff6079c5d341df86f6))) (q (q (ReplayFast.packedGroup 6 0x5ac0bd802284930e7ca434247848e0924423432b8b8e00d2175c6db11c21cec85e418195960604305818115960bac88d83b3150d0bae320938f08960ea407985b705d629944e8839906562a4a175c44b075216dc32080f314e2140417542f38bd24d0a175c44b05e629ec6b880f905d514061fa8411259a276a175c7a91e82446c6c8880110e60fd42ef8cf51cc21b2c3bd86b105d600021d4c7a926cd0e665328a770bd20ea49a1818d0cfd0bce4e685e907524d0c43a41ad8732446a0c0cacb030206b455a423588360a141d08157296d06b656182f3046a2a3c320840b0f46276c53d850f095a177c098801314e22ab406292ad0ff62004471887710e6398426386b124be1b2c55f81ad0a021e0c22a808908ea1ca44b38ac4846b0bcc2d186410bc61e8c4ed8aad01fa4a34256850f10161f0ca4f85030d9611d455f823501121794a6f8a8f0c231a9492f81e305121e222d1c2f30c82178c4ed80fd251a202c3e1949f0d9652c45474459a2022a02179ca8f265629c499d8a7b1a4a2b343d185230bf61a944b6803908b2062c55682f3154a0e1c2d142f385760ff485882f32409168e36b8ac90ce6168a257c3fd095d17ee34f86c50df9168e2fd87611b822b1222cc6a50f460e840ab876883032b2c561818115690d961e682c11d59060654c84590b46276c0c08a8f018e0d9435887c114e1168e18189da8303116454789db018e171c3d18641030229ec2f4842100264d04798894f04790d963d18365060a497a2c0d4f72b1911665618ab508b22a62285c61108f91166285864108161db499d8a71124e29ec1048d910192178c3fd88011006422c471887312d21f8c0ca80610b46169c2d285c3158a334c25680ff0a5214b42958ac90b021ca43c186cf0d9a13cc22c45a3a67629ec2f18a7104121db401a8ac9095a15842d146d7861a3512320cd25159905be1ff8e0302de180615282288a17171c29187a30c0217945648abf0a1611dc80489890bde1902364c72f1a39116622c84c68d6723bc9c8467f9526523454b4653870e194a335c31911650bce15d828705e60c640474663a0b212847874641a1f24654a924611931217be33f88ba8b6f16dc06380c514c916de4e580c913a115b656481d1959a4c8c55640f181e227140e84507984e4f6c52a438f8582008a1afc41d080208441af419f833e0e3a24ec0050be6163c36443dd8ba60f72230c5ef0f1a1b6c086833706ee229a22bc7990db6184488c924c86131dcc21191e505760ff41fb937d020e0c24047941b1109113e36d9068889b0ff415d90491b611096107824c88270f6c1e6834a87bb215c4268f7880571cbc61e94b1177d004e1d082850056004c66b866b290d0f3e5108d9113d10d7e15d835f0f6a1b140f1818b26090d7e15d841d0802083c85982e71f8603541af83e705ee04441ee439d8b1e23221b6c58f01110d2614286d724390b26086841d212208e42d282c885270fec8b59347021a3b9467785a5059248dc2b78293221d0d06086942919dd0b262bb850703820a9446e813d00860892149c07d06fa050a0f3ce89031504ae6778ee50b66043421082112926421422690e106da0a4c03e9416800b00140958ac2838b09341f283ce825700141ce863b000a071400182c911a604ac0f383410692165465e4349889e0e2c51e868f1815079e00282c90256079c1a0c40b080e320a0f3c12b059200140f394010682071400188d30862215c426843714a904ae09580050592071400181e7024e104c662840b084a15b41a4844f8862215c2ca884d086e294a212c2c9000a079c0938cc5081607140018413084904ae00282c9038a000c0f38127082614c49fb812b084a2e542ce8a56884b10941c68a330b3a2da2212c5d3086250ec4278857211621342fb851509e61f8c4ff41c58c7607121a4c38d177107160e280050592417422788d308490d061c68340838b079c09384568257102c2048b94824f1d1420d820f07fe0e5c16c830f227604ac0939159004e071412f9407287e008c1a482c10665115e002844f0592234c662905d0baa31741c688132876213c42b908b109a2e4c41187e2889f417431d81e705920014027842507d63174a008804884b32045c9861d1989104e1f683eb17f50fe6204869483cf001416481e707f21e3c3c893cf166d079e00281e700060b2407983f90f1e1e449e78a571b4630a21fcc1e7000a000c2cc88fa83cf00140f3839d8f1e4f3c16487911989079e31d80050352079c6628c99111e2cd420585d5084204349e28975073a17dc2cc850918ba0fe41c5943b179e1b2c05f93eb027e1354023928510090fe608693c518ed0e7644f885911563a8a1a0c38b186d0b2600281a91931079e0d4800519322cd42cc81ed171106a60028ac3208a06a417f81e706820bfc00281e7166e4e3c62f8da50ff6422c3d28b950bae44b49938c8283cf4e3c00282c903cd0d0682e87ca83530014561800503520bfc2cc8cae83534e3c0d4878f000a0d0492c82c9a0ba0e7400180f30eda295459a8c27190231741fa80c3081e0e241868be30ae652fc1d982c91ea10d060d4878f1c8a079e9c78005166a2e4c2098c5d0cc625a20d4c4150f4a43540028ac30f4a4e3c17f81e720ba000c0d48a57166e4f7c61441a985fe4e3c3d281e720ba000c2ea85f7112e) (ReplayFast.packedGroup 6 0x5448fa92fd052f226c1574015805217249c78ced0e46108400a810d0eb60a5c12085af0ffa0d148ad82fd03160c4ca3989250e5221845e4858d083e2fba14bc029002a1084391810d0efa1f94676875b029e50a41e6864b22b60d2c46e867c802b1c8c2108015061e0b640e0829704b642442d7859f08420a0c16084b327d60bdc36a83770c4e1a4c08f81dd0dd621ba14bc5c908d2061c1d2855b0a66047a00ac5c90e46108400a818505ba0b7c14b834d285221ac48e40158b921c8c21086bb002a490c11e890d0b3d00562e484211ad639d419e80ed07b60f348ad943527fe21ac00a945509cd1aee35d87d0924b1444430491da892156a48bc8610b1a1664545486192622f6a3f2c10d061e07040e3891700451df62e48469030e09bc49583a50ab614cc68b475b8d76070a19ec92d04b614d40b9833c8eab1c8c21082110bda054402b825b123a442a1d2c469030e508c1d24133893a04ca014c0290e970014a9546e38bee2254471877d100916dea0f93030b6e55b46c446b58eaa3d722dbc49d0b6e17da34ec005084223743b345b79242225a293c0051201090e15d88610d7e090a26ac2890d3a0aba1a1c2bb12590a1e24e8a8e828310846b58238805310846768029021a14840a080130d4a0eb4484852703860a1c3b587670c361d2c23883130686419c37186b48687149c04583cd069644cc67742878e421c6c380818b20cd0506014808b0a4204343ca8421050e05041cb834326060f6c1e684d5252633ba0a0c1410152512caa081028283148406e814086871c8438d875b0eba062c37d42878052043429081428053108454486a500ae00a416e8287285a0292143c2dd075a10841088e2905620abc1448287068624d2014ca89075a16dc01480890a161f9449280a5003201c42cf47e5875a1a940098ced0e421c6c0c590c70fca02941448d6b0e96387a014c3ad0d4a10842f6913b0fa24244014892505ea0bc414484b5023e4ad22dbd38f15120eb4352879505620abc13392d9237a1f4424b80891266174428a85f7124e24a444b43438e360d0c2db49378a2a290a49acbc30e26230a499c58f13a924c62c78a848d6b1ad4848492fa2b2097a496c421285208e226ac0452a5d070e086842127e607240e184d5122f0a8448b4527813a149a46ec61b226a0f6c18992ed05f90a5e1ff810f02220a5c46e464b87b60f34325492b87b60f34710442b88561da2494cb2f0f8a55cc9c18cb08c97192c89a4927957a161c55d492584ce4bea2dbd0e50e61079e2108211057637fc1fe81e720d104ce07981330b6e3ce2490c7c512410e3e1c7941e904b1454412492387b6234c380492194c62a1c6c88a7c923f282c6a38a1a829f0f6c0a7491d8966135248dc2bb07fa506a48bc2c124491aee29886ba922311a486f461b8c36185c3a5490f8a2a276a19ec33d069924362d7818708d2156a482cccb2646321a481c58d157d240624e8ac891f31fec47c45018136140247ec2e3040523ee501863116c123d6352876a8da71be437d8699023d18c69ef8ae08c1b48845a442758f3209d2030c1bd0731002e030800a88931f3468141fb861e0ffc0bb93b10c1a07ea13ac3af0c62256c13a86d3096908761cc82048183175c224400b87ea55dc060821d0066002a477c2a90052540243ec51510f92376451943491a709a489746f785ea1bda45dc511164122ae44a88e31a8e31ca447c5870ae3163464841a98352173491b8571045121ee2888c9290eb148407193d3076121c624e8aa482a3490c0b9815123e921be23393ec90731f142889564901f144465a41c18382490a402c49d15991f861d78e2f25f24274050886a820b42949d880d9019e04123e0c8d5166d1ee63978cd8883b1e442058c40857f2c146a38af884db2d0c61993db14c1055e1fe83af042210741878ef304da0afc0ab47af8e7251d23cec79118d91a8e2c68a508c5f1c8ca1243b18a42038c3638dd5034501268cd8049101d0a9e1d8862f054e1a8ca7a478d828604f429080f48f17148407081408a8f1e6436d86fa887f0814671876a882f17242a34341882e1e94330843f079a0d023c3c5212a191b3636686cf0f39198e04d81f90f5d056e8ce815a8aaf06c4a4a41538796054a24cc011001a07620a6c14d02f2100c1f3401b8932006c3314499893212942538ef887ab3e240f28ec086f33c3c2498f0085330144237423b8f161e1c2d785a50ea2155a084c3d507b60e7c1bc41058502169c2d2823d04760f4c08481050532054a0fdc1fb0142513a3c1d56d0f051e262f790f88f0703d40a392aa8e8f041c9f54315862a05b49bd46a1883602841cf828527fa0f5c3a386a103151c968e789688e07266ca318dbc8cff148433f4577850a043419b857719de335c0e082c10046027409e814300963a920ccc4112116238c3f1896901f206549eb90f3033119fe20e8577047219fc0a046ffa33a49e409e467f83820a8211ac235004d09ce165884682b735a413984e68017056c0054641a116460a0ccc41b03310e0e8f083828997132c9f2460b81421a949fe45ad8b5a10c21d4c2bb0752372a047c2bb011d0ea6200861f01be088c1d48169090916860ba8224888b168422245a3a79a05e430681fe811f33bc8368421021a06bc0da8341011e0ea2280c09500450ea6050813c8733)) (q (ReplayFast.packedGroup 6 0xd1c11941d5802a157c148839d26d6292410e8411081a07521a3c0f9032a0d1c10040ad815a16741a940ad852200549b5839d01590d1e97089090e02062c2fa82fb07a633fc1a340ad815a28821cec17707fe083c187841b125e33f21ccd29702ee0ffc16e85cd0456035c07381b3073107ee1ca81fa8733026410043778bae20b42fb80c1881203021a9ca270b26288a1a8c50d184d0a461488c2b0b2630821a2c6db0f321be211bc79907ee23841ed83cd0586501c11b425d875e44ec39e91210dbe1b7412e84b528821d9a148c29102d60c465cb8593171d0a461488b3b053b164c59742918bae00541fa829d271e0a4464f8ccb2ae232c41888297190d0a46148829d07ea175c00a85870b2629441a28409196632e494b831118f220b42fb80c10ff6364465680bd17be0eec9cd826700450d2e6c88be2868b4e3c649433da37a183a14ec63b2ae10a4614e829106790d0e2c98afc867b04542ce833d068602242c38c2a8687005417f849b01590cf62ce938f066733a460e4291853a0ccc08a863b273e02242c3829086674f7c14e938f065f16746748b2886270c0c458940e86231d143eb429d853a05ac9ef8add0b262b6214ec16b16c10a4610e93df081a2c6212dc30315c902b60568c06843b145430341ed834e22e20c3d1eb030e0a4203ec499286a0f4c188807c80ef01dca1e407d89320764a1a952100fa47820bdc29105f505ae00a8211084205ac67781b501360ebc0bd820507320b04199939a82f700540b5809b075e33bc0da81af20da1084086820502f60e3a04dccef036a06bc836810d0842026c050838e82d733b40b54111821e044410e416b884200540b5926f276205dc85285a5212246c41d7820482d700540b5830f036e0e549b993e7021e0e640ff416b884200541d7829d02d607fc0d781ed013e0a0412d82c105b34b8417b85f5052a1c6c1a641ed802a10849f18141011255d42c381ec82d705ac0bd81f30b3d0a7600a8421075e084414e8205040605ec14082c106664e6214ec01508420ebc102820302d605ec0da825b071d07b65098437113e216444b87c5112a238c48f81ed17590a1e32f8c9a84830f3c52241eda7b607b49ed830315d507b65748aeb15ca2bd4207940e82830e9c00ac14103be000c00a938f061200a200ac141038a000c0a08309002a0aec1fe935b000a077c14340038006077c0a094bb08ae00a2001c141038a077c0a0845700060a720efc49d02820ff415d935b0739050600a81df000a1274120878f02824f1c2d7939f14f62b240f68aad1c66201c3e28d2901f5050612081df093a0502120c1df093a001400a82d9048216349cf879903a629ec7da81a715510b660ef880503be07b416c8d05002a127453d8397061e106c93b82df8ff603ee07d8ac285b3077c24e8005053b0054143c56d14f509060028ac883db1d2c0efc1df271e07b43c78029084618ec89393c711c216bc39d811f1c7e08dc3fe952a83db07b40ef824112062b22120c1df050e35cc3178155159a175412041dd83160c3c1cb82d903ba047c38092b484832afc41c8240852f20b4336428783be09be5628593157d07b63cc81ec84832a64aaf8a7083bf077c3c78599271e07b40b940a38146327a0f6c4230db62384893873b023e38fc1a9826283bf163c2ca81df03da35cc12085d7081230ac66383ed024e1a5464341ed83be166412081ed165d09062cc8015171d077e9c7826a83ab31d431d8c6e838f2c7c31d8b1a8383323c31d8c8a81a710442068aae817b0b0408384b301a602f20c3c6850b05005600a8ced271e06160ef802882e7324c3c88cb882834e3c0144133893a00a2076cb430f222c9a051c791199500a66ed8acc802b00a400a813303ce0014108824d07fa0aec39184210146043c08880ed065e0b940a08d4d053905068ba81871ad6013411e85af1ec903b6088810f01da353446140ed87fa0aecaac941b01d9028e108824d01460eb41a140a3800a08441268723014504ce3ca801481db0ff415d84210422028c087811104b6221492182710c11028e15d8421047224b40a78d9e802b028c1d68015050d028e0148015093a1c8c2f980a3021a553c2e988251cd2149409940a381da028c67740f58b1a2ae2051c0f5061e071c01481c105b203b439184210146008c160874705ee1b541bb868d0dce444a051c26f12560bdc17e8377014503d600a8029000a33b4391842102820d4407a82410b5e169436885530c3611ba07ac14112121a94014872306a200540768d730a4e17440028ced084239d40a7829701ea0bdc17e807d0d961b540ea8173069a4b8414a8027027e51cc28487290dc5050600a802901da35cc29385d119da1c8c21085b7079a192c34e40ed802a12740768013151d03b621082390052005414389090d4a001404485d1093a1c8c210814f052e45b417e876b104a1bac09940a38e3a062a00ac029002a0eb4051875b122d028e00a839700521c8c21080a306261724234818721a6156c6b593308147108411c80290e4600541cb83ad02821d54044842128520b0405180ed030a45c4a9440ed81da53ec2c789ce82831724234818721a6050214bc723079a248c1a594730ade0a5a00ac0290e4600541a882df0627054412d42df884208e40148723002a0d443aa86a50026108484885af0da2) (q (ReplayFast.packedGroup 6 0xd4a012c1b90422172429885ed004a1af425888a482930d2c0d781b502da0d3c0a481791ada054c1aa858d18250d560ec8c0e869f05246b6807d0a2a2fdc20f872f02ea2fd21a5c16d036a06bc28a81491ada05e40a985d10e0e0a6e45585f6835f06bc14d816c868f0c341c3947e8537052405e855f0be64f344e28227079205e4292847f062616bc84880b52362460414d804d076e15643ae89bb141d0c4e0bc85cb234a155438f8f70836b06bc0a4816d02f235b42e880bd00fa06d46028313183a17dc0a9889f0aa230420dac16d029206bc0da80bd279a089c05f83e91ada17443e58ca9060617dc2218899080e1f9c09780f927ce323a0dac0bd14c106be0a485b502db05b40d781b50a2a02f42868a24862728ac28d8c28836b06d49ef81af02da143405e8511149906d60d78515017a05b40d7850d13d906be9b58313036a05b42e880bd068e02f403e8c03145206bc1e081d91816004c5d5434780fa28ac6148c05072217da189c1b5160a02f44f1936b00fa2bdc57d83eb03b235241898af8836b4dac2e881b527ba08240b680bd00fa0d1c2fb8897113e1f1442c82411b22557cabb822b14ad0d1e9ee8a33145e03241df9554836b4dac0da8b270e0e2d0a0dac0bd036a27ca0b6c16d0a2a4dac1a3807d000e17442fb889f10b222544718c331836351c20f845f181e1ca41c281b727962ec21a3c16d0a2a05b42e893dd05b31634597416d82da02f4514428194920764521422b87e21db4205834f23ba117a0dac07d017a17442fb889f10b2225447189e90456107c1d181b70e520b620b6d36b017a292403e8149017a298400381b50292172405e807d146e07640b68936836b172452485d10bee227c42c88970f8a2254471876d08160d3c22f81b50412557cabb82cb0f660c7c51b41b59a8e279c0b6c1b721360e8c2d7816c835f01f460a83c117ed05b610186ad0b3e05b40ff40bd829202f42108ee519de04348368269013616bc2d281b5035e050c09e8783001e1d1c1c786d90daa1bac37483b704bb0a2c3b540bd817a052211ec531099502f67728cef017a16bc0da81af082d0526676823d068e09740a48ccb1e3e022428a8175190e103c3dc423d868e097452c4175a13606dc1d1834b0b4a05d4a74822482a70e8ca70402da9c600b40d78713050100b6210859f047a05a401685af02a50d4e78f808884bb0d1c78f825c8697426c0db863e868f09a40a442bf84f6410a134cee519de04342d285b1036a06bc15283690b42008a0a4cced04d206e46b382bf068e05241a9834b00fa10745fe8515086e107c44f872910b22eb427e8291181905260a4834714b109a615f834704d24f7c615434ba7be305a134c34b068e0524134434b8292022415f834700fa0d2c1a9841d17fa0764606801317590d4e9ef8c2c86970d1c0a4807d14b628d40ec8a3f0026284a15fc34716750a9e51793df17ed09ce205876d07de082444a8897113e238c3e288591352087c751940f06aa09ca148c39f279508ae15f829104560a9a1a3cf1f02920972189c01304b50b669e589e0854f2ca46a38b1485232c4c6a38b06845713f44f38821163d05267df814883b3351c84084fc8293052403e8f1f013633bc086906d0ba606540ec822b0522050c09e8509017e17dc4418258854330b46448cbd080e0e1c6ac4291987231946308c57081e1cbc2868cd883b32c2c59e8b1916720c34397947f06d60e1c13d8b23054e2bc20a4c09b021a174c0a481d90b0e0c4c0a1946b0a120efa0ecc14919de06bc0da8f1f0ba641b4086809b00fa076416c82910b0e0a8425e946a854301f42608bfe8523161c6608c5918fe05946e94149854233bc0d781b51e3e174c836810d013601f40ec82910b0e2c9458d814916650c4e03e8d6718cd0b7603e8c6c85b3161c16c876d0baa01f416e82091e3e325c60c80c9267a12b43fd8801109221cc29e888885bb3c7c62242d98b0e3c7c65242a18b0e359c59f42919e3e161c5864269a6d6291a12ec587011108de29c91a68457026c677810d036a06bc0ec41dd88260b620ecc2a10cc905fe38086ae82d71bac3a341518b1a2e3a056c8970f8a0d2a03ec01500fa55d497c82690e460ebc0bf816b08920eec0ff8d0302a247d40ec853303b901f60b5801505220ffc0bb83af073a02b4337955d03fe028403e41d596fa2e8c6a38b9a815b05ac0568015052208ac11b825d011217440ea85870bee145450041d5884e0e7444f885905ba07545a3940f080e2df20eac3af02ee0eec0ea42dd913e216444a88e3062628146a389fa84bb00540b58291015a0e74115823702ee097416e843714050b7644f88590626280a11bc16b015a2d82115c16b015a00549b58b84815b0054148817707fe02b49d880cf01b20ebc10280a1012a228ca2740ad802a0a4411b801505220e74056822b011108de3cc90a1278d08ae2c3890483ab0ffc3cc8237278e45bc8c640ad802a0a441ce81d5015a05ac1a3835304560e64521422b873a0ebc94b817707fe0b742e6943504560f4c1ed80e7037a5484981820087330d4c05681d5002a0a440bb825d07da175c530882d10690d4e14880ad03aa00540bb8579109e422c83b819517f10d1e00a817704ba44ec1ce83af0bae0e641a3908b109e22541898834868f00541ce83af0812175c0bb83ff20ee) (ReplayFast.packedGroup 6 0xbb4521865305bb18ec04442d98b3a29643bc946b0f8a21449cf84fd0b0e070216bc59d00fa28da100c0c1015a02f400382a105b202f416b93df040210da16cc2d706a610da16bc07d27be2d52150c0bd140503060568007018227c414ec0fd1eed03060568125017a001c4ef85150ba62b441818443080e2b547b08ace815b02f400380ad01820024143ca4927be0cca115c7fb0f8a0d3cab240c193d20cbc56b40ad817a001c05683ef018208ac2ce8a28845701f45b18b5513ee102c28a84371bde352444f86cb168e21649eb84fd16ad030605680c1000e01f42ce85d704560a1c449821e850f1674530422b8b3a28da10fc2090bee225c44f87c510b241e41159554818302b49ef80bd000e280a056c0bd000e02b44f18ad119d22c12056c007015a176400389f0815b02f44ef868f15c500265ac93df13f9001e00380ad0011001e00380c1043e02f49ec8c1b110e17dc44b87c51b223262124c28711ee326a10fc007164d030600380c11836148405e93d910f617dc44b87c506d5030610f80071652104403e80070a4222ec57580c11bdd087e003806c8403227c42c84fd05da2d5a0a9cd692735001e0048007015b0fdc16180918db618dc3cc85af0b4a098c34f93f90de900fe46a8b68800f054c1008007007e024461388d5112a227c845885920ee13f40ca8bb10492303a048c5d7098232b42eb8cc5043e19b4056860b190100fe03e8c030bae01f42608c5c800f054c100807d000e0e6401f8091160500fe2eb85f70a120b6459f885d007e2cba100c0bd00fa08045b78b6104af174c12b8511171d095e2fb8897113e216412b42978a222e2212bc7c52aaa41e41048d9104562e520e3cb551b222da20a9c521038e054a060c6cb0181054e12b82970bae14840a987c5112e17dc20487fb211608cc83b885111c6082c03e829d0a2215144078c5510ba13f463d429d8bee16342b093a909da212214bc07d04ae001c16c8b3f10ba2d0c5888b1d09fa0e1c4278273867a347a01fc5d700fa09cc33685d700fa225444f908b10b241dc27e8195007d09ce2eb8b13052e2c1a01fc03f15f1095e29080bd00fa174c10081530f8a214444b85f702a214445c68b6710ba13f45ba4201817a01f456985d315b216342888adf10ba2b540f6c68b0bed02ce1d181bb0401002603e800900da02cc5918c1703da325447b83ce83db01f42908571193a324431d8ca10822175c42e85110bee37bc44a86cb088a03060dc823e816700240368587016601f42eb8c4728d61fec3e2908b11c6225c2fb8ca30c76151465440b380122c9a036c0bd1709002e84588e309e225a2004c00900da002c1ce80b30182087c1e040c18812175c139946a816730aca3587c510a213f42c380c0801701b400580b303da095c10f84090bae0a746c882738ff61f14845889704e50a7663e860b17c1095e2048257053a0a843058bea853b4e7c6434257870e356465d41ed83da02cc10f825684e7111c2fb4257990e182c5f4421f87de13f41bb884e83db02cc2908ccb038f0fdc161816d8db6151c3cc83450c92098a059c4090bae51ac3fd87c52116214444b823309fa17dc2c380b301831fc49cf81c0801701b403e80c118c6076c03e85930b0e05b400588d5189505b603e816d18a90306036807d18c601f42c385930a420fbc2eb81db02da0b7400585f701821fec10f80bf027e02845db400b8eda0fbc20485d70416225444b82732116091c3e29077001608ca0b6c6db2242319a036c06d06862c02036c06d073205b459888d50123024444a41b5870e07b2048d08b012105b61cc816d2116213c44a84fd0b0e01b41f681b5038e182c9cf8af482db0e641f6806d02da213c44a84fd06aa1f040dac8d517b22bbc3508b1682db175c2048233073201b404885f701661f0446a863b17b102ce4719446807f238c1f68409007d024683b819507da227c42c8e8509fa0e141aa83a480db2c0c03685d70bee0a742888b2c80db22548459077032a0e641f685210812175c03e8895113e0da44718859007f3a1427e838502da02840da813f06961e02004c0bd00120e441c7806d06a600fc46a8b9080db0e3c05e809116be2e445cc8d9108161fec3e28d5911c6225c1c3806c81230e3c05e946b0f8a214427e88970ff6238c036c5d311aa2e545bb83491695002605e841300122b841a9803f0ba617dc2888b8a807f161c31b85eb173500262098521017a174c1c88ba3081600245a680a1027e02fc12c8bcf0ff60e1c471834916f10026205876d0412174c1f581db28d605942c385930ff61ffc3e288030fd2365c4718247112e0e1c4d487810bee1b2c08a82fb04f619a43b684f309de13ac424852d0a5614fc29e8733119e234446c88d710fe1b3441987d50fea22bc18380910012445c12b806d0c8e0b5c16680b3007e1e6a209c0bd00fa2dac2c98b66871f02f41c743f5879e305ca358bf6879f3644aaf8c9502ca310a1e0cc0d0c162eb21d2c16d04922c721cec07d18050e6603e8b10872302f4570438f80fa2dba1b5d0152aed0da644f885909fa0d563cc939d16390d4e44b889f0f8a2164a3584fd16f23d845a6434fa116238c2a2434b8d9606e69cd86a509b506d61248b1e835f1f14a358b9682db2bd4a388ae882a74054aaa41498746541c20d8557004502f66768149017a))))) (q (q (q (ReplayFast.packedGroup 6 0x3262019c0330012309c46a803300c601b403e91a10012309c04a81710812175c44a889f2116216483b82331d0a065407c8385181e521c5d8409580fa167450e406d80da018c0198c210bae145c2fb8895211641dc0ca803f176101b60198009184d018e05e8b6100670304019837b0bae018c004806d1086215a036c03300c60304036837b012a18ec530409580660fb47428385012a13f403180c106f614342eb85f70ca2290a04ac03300c6030403e837b146d00ce03180c100da02f401983dd09fa2d445be81bf0e8a0a42019c0bd00fa00cc4fc4063818201b4003807d019a041c04a83b7007e1efc0de82a500c502561f685d7028e02545f4859317bd051e0ca81bf11720e1c5e341078bae14342fb8895177e422c766803e812b05e4298822723c607fc0fe83cb019e025433140cd817a033401f8b50819b030403e80bd00da2dbc0ca81bf11aa02f444a883b16fa101c1868387020e0d82060c06d0012001c05880091976164c65640b182f236ec8f1804d102901b6003957102f2051c004807d01620224036822723c60f2406040b1816203341bd85d7028e0fb403e81a5273e059451b40cd801232fc05881472ae214ec3bc800900fa1e64470872918ba347406641a5828e108c004807d000e55c40bc806d044e478c060c3cd01b21e641fb82eb12ae03020d0c58718c502c600480bd17262e6c05e807d034202c450141a18a1a17442fb889f16de21640a9c4fd05ad051e0a380bd001217645d1840b20de215c4268f111725051e0a386a30111051eab88007044e0f241f6807d00da051c0a98ccf18ce322c27e835d109d054e0a380bd000e01b45ce807d07da16340a9932318f1054e63681b5191d051e00380bd00fa01b45d18b9b16de07545be88e9061a0e1c397883f06c6041e15f8b5080db0e8c2d1400980da10dc0838009149101b60a3863b0012022444a908b00da041c0a3939f1c6631ca036c10700d9051e05e810727b2002452481470a2a17da0a3ca49112a422c654947d1709041e0a3884f020e002403e8c0318422ec427e8c0f050a16346708088828f422c0a38107017a4a345b04147820e00245144107820e1764083807d0012051c51b82dd0bae0fb40a982ed02cb06d452141538b0e29620a3c1070012001c03e81470112054c422920110ba1c443b684090bae082c1f6890b146e290c27e830d070e213c4288847117250ec4718837056a0adc0d081a50d9e26a4a59872b0355054e0048a60828f00243514107817a002415080b18a2a0c0c1f687070ba6110c2038b7d273e2e8a019c30307da174c28a870708862dc4203939f16c90026003894d079a3d240b494e301c212149128023012a04f2003c0b1041200cc00380f9017a01f42e98165020e002438688650bee1f1c1e18411081a225444b824910ee1f1412083f527ba0a5a083c2a7035e001c03e87990c6e0bb4083810b08461b6c47085af0b4a051c048873b0aaa0b0c0a990bc835f059401985d3016201f41fa87c5112e221c2fb4165817a001c03e82cb22a20594143840308461e649cf88e11bce0c6c8ac809082cb0b2c00380bd29ee464401980b1035e454403e8191050e1e647a08f9b02ca095a143c2cb006602c4143829c859706e4153c00700660a7407c8ca9082221ec432429d806601b214bcc15180e12b44258d630f9215a460c4257948e030c60b41af80fa0a9a058c033164d00fe05094ee8067001c07c829d006602c42eb84090466201c3e2803f1b2206bc283403f853a02c42eb800701f21024119908b109e45141c288070f8a41e40aa859d006601f450e84fd143e391c01f8a22835f02c405e8033053a175c00380f9081208cc845884f228a201c3e290792aaa0fbc219951f041201f47f282cb05a602fc28494f710fa0c7c3d982972a0236da058c0bd006623ea01fc58d011100ce14e8007007e00cc2eb80f9081208cc845884f101a201ca8f835108120fbc21991450f8a555483c820900fa364416580b128d613f418f83c70eda03366628cbb05da3202058c511189500ce25c85d701f2102411988070f8a41e4845884f228a555401983ef0866203408a8209035e0e7427e831f060e20c43ed80cd0162095a0d7c40907de175c07c82332116213c2199145100e1f1483c9555101a547c10482cb035e13f418f8257878e1db412b429789c635a4702425783722fcc3058c8e835f01f42888c52807f0a740d780bd007e2d7446a889f10b20b6201fc0bd007e095c9cf85d305ea214442b87c5109a364414b85f685eb13f45be4257817a095c01f41c78a2214345c4403f80fa071c441803e835f06bc14e42d9817a01f45aa84fd16ae182c5a241af871e02f42e982d910ae213442887c52aaa02fc83c81550bee148403e85f3035e48b46b4939b0c1906c60d8831485b313f405e82d796fa182c5a8429d800e03e403e829d05ae175c20482332116203442788ed05b2278c57b83eb09fa10cc57c825b04024e7c58242d987da15e44f08e8513ca0e1c4f38201273e27ca16bc0bd053a2b4431889de853b001c1c880f90bae1024119908b109e01f458884fd163a182c5794201a76a1b2c1eb41b98f32148436d88e10e6a1b4a060d043015b4f4c17a81b8800f02f400380ad01820804004829d149108064f4829d15ad030605680070182080416b82d90b3a) (ReplayFast.packedGroup 6 0x21740e0838702e600ec82183b727361a9405091bd220e10e201dc06b01ba0244069885d0f22331407d80ed04660cb409980a3047a114429884ad0a1a07041c3830d07d60c742e980d104a649f410c8155007615642aa86bf04f20a2c40d86a9032a11d42f780f90ee10346035817301ba0244069878f10ba1e4466280fb01da08cc19682bb0266028c11e84510a1a174c0e0840701a21afc3628279030e1d8438c828b0316007c10f83c90e9a232c09b813b0bde125a119c78f0be637ac8cf86b1076e4e6c352925f0daa0ae2099c06b03f5037606e806b029a08cc00a40dd826601ac048878f194603b41198005005214846d287fb2116038c35293b70df600e436186d9046a31cc6ca84510386043406e88e684670244651878f046608e629080e3076e4e6c3528039057108ce03580e320864e6c35280a102e646f4118d107092d087e3588d1721ee03e409c823309463d1440341878d321b8401390bd07a651ca068c2bb095a143403582e705d205cc1e480bf04b21fec400908b10ee21cc119888901f2121c7b182fc807714c403582bb10ba12b4286817301a249f42ac85550cb21c64a2e92a10b4a062c1e4800d217200ec0c34219a8ca55ea068c2bb05ce0ba47e683c9026e04ec06890e11d9e1fec365849509ed07ee2c98172826701ac048878f194603ec00280290a42038c35293b70df61b0c13e85950316028c38c876081f701ac3c785f307522eec1db939b0d4a028421f40e380d62452069cca30f22333a035c0910f1e4f3c0dc89010f1e02449e78cb32ade4f1c2d781b9041a01aa048c091271e02449b5878f01a6038c0fd40d381224dac069852103f5034e2c780910f1e4c9c048936b04322a940d18a7b026629c43c780fb155a034c71981a72a260c344048ac5107e2a3c1d986a5268e4edc37d83cb0d8623bc0c5827b12ca51ca07dc171155a29ec71988070f8a03ea10cc09126d606e40fdc171120505b69cf854702da0b0c35282ea83a311fc98f807b047102b6056950e829b1e746234091838e02440a6822d048206e40e8414d812205320e8c171156905363c7924b037207ea048c1330f1e08fc035c6db00d6238439a939f08ae108c3b9865b0122100c1619159029a0bac1ba823b046104ce10c81d10266087c120c78f11c21ca40dc939f02e22ab453d8d1d002a21c210fc78f03a21b6c9e385a50b62087c2d7855f041a55c211fc55f2ae1086610c878f03a239140dc81710b1a2ac210fc0e10a423404a7184e127161be210cc1d10f1e4f1c2d78e450372223c106c313279907463c78e45038f16340b941338f1e39141348fbf025604ca0a2c58f0289068e8c3834082cf06e40054153a0fe1a9414283a1055223bc6b48166828b036c481412b821a1e2a07ac0db1569038e29080e30d8e068c1d882a30289002e06d852701b605c407a812b11b6422c719800b02a61e8406d8171273a1634554400b81b600140b88ac902a641140a9812b02e2036c5668171038e002c16f41c78f2e07420a9c0db02e22ad406d8015025600140b881c7153e2a8c0a98a9b034e20a20e3c0db0a4e0fac06d81710256175c0da8aad02a74e7c0a980db1009054e06d8171156a036c002817102a603d4560415381b605c40028ac902561434208876d0bae082c2fb8cd9095a2254424908b0ad641da095c0db02e229ec095820d01b60054438815319de06547df81df038d054e0a9820d81b607ea0a9c0db002a21c4086817101b6054c36d8461114e0cdc55a819504f6246455641538432043406d8171156a00140b88ac90ba2054c1068171100a087c54c4153800a05c45358a6f14e6054c46a81d90d96225c53393d71241086606d817120d2113c3658ab502e208340b8903f1599054e5398153207d08362868ac283f705c453d412b81b604ac002829319de04343308d6b1cea1e3403891870151071e06d8171000a2ab45668ab5068e2b220a9c50d14d5036e9b581530882001c0e380db0bae09040a988870bee225c3e288951a06001c471908b0576115c6548c47295643c46c989692af60f24a9d91bd032a05543a68e5882a7001c0e380db02a6143445641538bae09042fb8895112e227c84587c510b241dc83c84d92289036e003808f038e054c5c240d1817e036c068813b041a08620e3c6c701c614840fd90430d4a1bdc11f4153800e023c2e981c70bee227c42c83111a06001c047815316dd08360aa81b303f904066458d6716f903fe27c810101fe21243d5856b0e0a0832120c0070752090212bd1bd092d09261ca82d48483001c57980a1049e410c1b383b708761a9443a91bd08de125c59741fb8d8e068c0fd80e3253108561f99508842710242174107801a041a0d4c3fb035107ee1d8878683bf41b416441d5904a06020d7cd1103f506ae06d891a834b185c19241a183b6077a0b8c1db0939059610987ea828f1e44416410780220e02066cb61145251f461940c190ba022205ec3cd295502c69e982e32a1d025669d867c80c7146c1df4007a6d6001a019c8fd040900860d08c66801303f40104007800e018c01980bd170a29242eb851b0bee22548458bd3001201b6a138c728013175c524851b0bee22549cf81991951001e0198009000e01b40588c9f00660852036c007006601b464f817914fe2f4a036c53b006654f2031c0330012)) (q (ReplayFast.packedGroup 6 0x1b2c159933306c102ce2ba80a384d6014a036c05300762072029c053002a2a9402980a3022a243c00180c101661754036805303da2ab2060c0530146045455a890f00a6028c08a806d01ba02240768a7b082a2ab405985d50006030454c83f106ba23aa06ec053155a02cc0019323209a29ea060c0b3081e028c08a80030f722322036c06d018202cc2058053014604540018a9920de215c426890f0166000c2ea85f68183014c2ba8ab480db106c05985d500a6028c08a8003057641fc1af81d50bee2254a55806d0f2e29e2059c0eb00a7028c05980dd00a60404001800706b603ec06081030a362e4a081c40b000633643978b7c81830304001800706b60aec2008b6f041e040a060c10101f6000c003835b03b22df4036c40b0576100408a820f0006106c0368def0d9652c485c80c11a5a0a34147800f119608847a741018006001c83f8100820705dc1ca926104e209da080c003000e0d6c07d81010bce00ec0018b8116e6448c78841018006001c1ad839b170903760598003000e0d6c06e40b380a6028c0018ce9016503d615d841b0f6a062c06040b38006167405940c18576106c3da90b9051e23940f182e68167082c07d80030076087428a80fd086e0f0c20687c7112a02cc2568c9b0736320a059c8770ba221242b4862c8147028c00180db0166002c0958a7a8167000c05180db002a2a9400180a301b6002c05980c1002a41fc8d080f5151e054c55640f5881617540018387028e50ec41195188183000c051800501e902ce00180a301b603aa051c9db0006001c1ad8a030182000c00380fb0bce04049918103014602cc6818a2c820703ec00180c12646083c00385e70202040c1268587147d040e2c38a348203000c003835b02020302059c003000e100410c80d502f2172c15d80b28203280c07d8003000e0a04a5a8a188167106c0d88869020602ca07dc003000e036c46440ed9ace06a2075c03b1599037601d8ba281a300ec65c40cd80060872060c03b14c1028e00180eb000d00ee01d8171037218ec1b6403b99da000c0b383710076000c22b800680db14546894053800641fc003403b80062ad444689da80534f7c60140218006001c9ef8a98800b000c865800a8007028c0608005029a00ec001806d01460014060814d0076000c1d7802108a210840298795005a0cb407693db0186145440087e70052022489580f929020442060c70b0042001401d8b6f000609d40a880888043008405180050076053400180c100db340c03640c18042028c002814d0076000c06080890f9a01b2060c0210053028c0e340218076008400182750cb655c2010c03b05ba00a428a80290bae0014010939f08ae03046018c5d187a0c0c06381a7025d008622b80208183028c0028c468043157c002878f11c21b6c9e38ceb0e6a16942d8811f01ba497c34f815b10a60082014c03b0052000c13a80890cb6161c10f40a3828200147928aa502e200ec3c785950b1e318c5df80cd011100a6002803b146d001601480fb000a01b60fd80a280b303f43ac942680534dac00283ab04dd001607d8029030a00a400285cb00b2100483f821901aa0c4c0368535077621a2036c5f301f62eea02cc005063a00ec3c7806d011236ec9008d690cae1c640c580590d4a0edc158925f091e1bea036c0fb063a1e3c2af84d300b303ec48a8029a062001607d8005005200ec4648427038d00a607d8005084e00ec02983eb0f220cb413683030f8a21440718c8f00b200a41c682130b1e11449f4808880b300143c880fb0076109c029832d060609b43e2885101c6323c0b9858d0181001600294bb01f600ec0e388c8800b03ec0028185000a03ec01d8059011203b4029832d27b61fec845823d08a22174036405981f6071c002c03b0476022402c878f000a0344066c3b30d4a08fa02cc03b0112359c120805913e22b842eb885d163a103459a8b03165e032606382da80b303ec01d8089048203cc6b384150be60fcc2e283b507960f34a0681a50266032402c87fb2116149406680c31ea61db41f9947d02022e4c186840f1bd60b342b940c9807604cc3b683f3041203cc3c7822f14aa28a45018a43211603242088deb061a1f8c42380f9059a0b4417e8f531e861b5437482b8834b00ec04484150b8a0f2ca068d6701f629840e08b631852069460841c1a7b61fec8458ba3284e0702120c78f082a17141da83cd10ba08fc34f86a50d321a1c36a90bc847f1dac3b491b70e3e09f40be423ba6d608e62c6858f157d038e1c380e28467149437d422f8076295447c8a28843f00ec52c42198b965412097c0fd025e4c7411741a5881a1cfa0c3c2e705d2197415e804d09ae03ba07dd39f01f6069420c878f0db647bc1e68605217903ee2f9878f007603ec0b6c42311c21b6c675925f0e6a047c292816c81f718ec9cf80fa8267145443340fb807602243c7924b0f1e23843948bc716a234745e940e387d6510a06ecceb02fe098a069c525206d00ee01d918700764dac068c4fb151d024635293b7050a23ba035c1b32776008a01dc06b01221e3c069803b000a148407186a5276e09f43b0809100d6034c01d80050a421e3c07193b70d861a9437d818b00521c642ca80a28077024403580d301ba1e4401d8c6d08921fc201dc06b0f1e0244069823901ba1e44048806b01a6) (q (ReplayFast.packedGroup 6 0x4e6c352931f046102c653f80b1007d028e00480890656000c653806b80120224195806b0f32002404493cf00d700240448f1f0046002404480bf02f2480411393cd1b76034c1e5804d01ae02f403581b300ea028c3a88582817f000c5cf800317424684064878f013202fc181869f019a0154a2840c980060322069c003194e1e1406880031862334466183030d0103460018b9e819b1d141d181bf08361d946fa872681934a34845884f20de30c205fc00317421e3c3878055013234cc427908b251a2e7a05ed4e303fa48bc06b81b28147172c0bc8531279a1ab440a87bf03fe06f40734099800630c2031c4d725d101660018bae80470024044832b00120224051835b0576187c83f840100c61d04003827921660b9c05f80d50046149435a40238006002404481b30f7e080c0118481010a02641038b4f178a2f746d6805880c70024044907f080202f4064816903ea07e4003881b04520954031837e8193187c200843504461f7440d40bd8012022430f82bb0802089c3df80bd01aa0cfc111881b03e6001c85982211d261bc43778244817b06cc0118583040611ec24040a38c3e10043a281bf0292206c06a822880fb0edc03cc00317e101b60018cb680c706f403d858280bb000c5e84055800652a2004c00927820052004c009087a00246f68009142e018c2e3805500ba15743d18f2f0b9e28dc62e8c6d18062dbc629840b019101760048a1700c604c4200805d20fa02fc3d183bb1e5e01e42e788b1146e2dbc62e82db18a5018e004843d0012285c2e3855d0f463cbc30185af0a3e0834031805500fa01b405140b3876e1a9401693d1236e10aa036c06d016616245cb86c9190d02ce6108b8f0b0a31e203ec06300121e8c79785af0c06147c10685cf0b8e157450b807d01462fa4294858927522e3c6568cb928fa082c71b405580121e8c79785af0c06147c106805480fb0e8c14286a527a200b2031c0090f463cbc2d786030a3e083402a87a3080201741dd80790abe171c285907d017e3cbc2d786030a3e08343a485090b9e157450b80630eda01f43648b50814729442c48a5880fb320463c8c8716fa12b422a852904161172031cba300c6323c530808500b101e620d83a303761314101406d94c230cc181806c80df17a4319406d991e01bc5d14063831e32e202acc930b12327a004c00318d21854004403b8f3205b2016c3b711e900aea58828504ca062a004c0030056001452f8009191a0e1c3648b9f06b600b46188cc30606143c5f8802d076e034a004c0030816176c0ba8b9f001230c41818bf10063000c35293fd196e02149044009800641fc661928d10161f0c0048cb68057000c0028cd125e600a600183eb0bba4e7c6468d1d036a1ca434840218006064a00ac00307bd002e0018c68800f000c52f4005994e000e001800700fa00541fe82bb01b603ec2e8800b042210847448dff0f2a062c85c82fd00f2043c0148005004202fcaaa8133077d008615d83fd089a00c417240058052008400280070016000c03e801502ae03ec0158515083e1cbc58e402b800e000c002801501b627c2014c021000e002c001807d0f2a005406d815701f617441d3870d0535008600280070016000c03e8795002a036c07d85d10076008444080548043001c00a803b074e32a2005c00b0006001c00a83a701b603ec0108029170a280c081851d171d00a60018007038a01f2010c007002a03ec00180db00fa0e9c991802118e616745214021895e0f94124400b8006001c00a80db074e00ec3e78a60800f001c00180db0016028c55240078042001c0058003005201b2003c007001623242c78aa4800f000c00385e700c603ec0018007001601b46238515207e107c365802a80db002c51b4063801601b2010c00b000a2c42005c0630006008401d800b0b3236940598cb90baa08ac82e8b8e8167000c0a28cb28017000c0058521028a0fcc10480db00762b3456485d5017a14ec066957b02aa058c0ac8107157e070c2888a7b016617da066c00301b600ec56685d50456417453d40bd8006036c13740638042000c06d80bc8043018c066800310be08e446480211b723692066c063017b00144898a7080c7000c00385e700c602f407d858d0006324c0ec859d18f22e3c060c01317bd02f635180fa80c703ec2c680d080ab001401d8003198a2984031805481672254471908b0eda10443f18969276a1dfc12380fe80a71b5411a400580a6068400280a38b32314a036c03b18d90016001800500da17540298813109e238c9c8872902e2028c059812b017a163c04485310bda46ec454814b02362442051c053014623fa05ec3ab00a502ce0879444814700141f58053071a05c400185d708123a14a8c884f01f2511405180b301c2148409f806d1a3e01cc08d8f4b079202f2059c053000600141f5838d1d0a213c6e4808904e601b2051c0530006175c002838d07d63a142ca884f11c60fe46e480b31a3e028c1f58c8504022f9a059c03b066a014a051c003000a014c1c683eb1d0a0cf4427400581460fec20a80c1000a03b43cf40058182028c029800500da000c0448d9b016641345be40c180da104406680a3000a03048268a028183028c029817120fe001451483f1082a01b43b68003041610440598a4307120c346ca819b100e202494387b3107e) (ReplayFast.packedGroup 6 0x1ca407a8237116502b6010800b0d4a0edc07f811501a210348c3800500d601541f5812b007602c47ef86c90bc60c0c07a809901421e3c67d81691a3e21e40ce812f0e520a2407d86c10f75028635283b7005a1da48db871104f2346c0be871f01f50256003801b01c201e4056939b04ce093c3529043076e02843f080bd1a4629fc1018483012902f603692d9092d02b6003801b01c201e49cd86a5208602840568521220e095c036408f820a023c04d810d125a050c09e83db079a0b042909544812f032417b401f8bf6062c00f405980b2017200dc069003603fc00280d1012e001c00a800b017a03d42f686350842390c002838b002a002c1f58421017e1e3c0ce80c70132064485c40c7800e005400583eb0f1e369c42a87e70606037a05fc0050716001c05f8099060603dca4140bf80f202fc06386cb0d4a08ca063c079000a005400583eb0d4a02fc29280c70bf600e433940bf817e1f42063c4211a1a1a9405885df000e04bc2928cf5276e17ec09581e3018e207c384876081ef21543f380df81ee01b205ec0bd19da02c205ec30d07161cbc6cd88b722fa12a43c7883d0d960c0c3e280790132108492f8d0d057604d40c9812f255a04aa04bc09701ea164403640978036417406840698f4a01a2014d0c1053d006e00d802900d3181403c4029803608b40ed802901aa03fc1c5819b017a025c03c83ad0c7618dc47080f503a601a403684771f6d025e06a80ff0162025c4cd88070f8a0e2c5dd86a5075a037c08180f50b16351407d830b2811040ea0080fb0b2e01b206fc12b270a03ec391876a812f266c845884f0716101c218881107da04ac04c809700f102f601480d5001603fc00d80bd0ef2040c06f811f034d040e1c5816101f61e1407a8f8529e1037e478909511e6231c005830d03360e2c20380df0fee20f40f8871706c219c444840df80160fac186838b106e36f4194864301be4f3c07a40df8716162ca78872d0e2902f606a800b07d603fc186838b080e082c0588177133602f430e8807211603d441b87b3109e084c06f81190d4a2eea06fc15502ba058409580fb0b96423c1ec8711078a0262014c01b01fe10340cd8005000e005406f838b001600a4058899b100e422c3e2884f1a6602645dd86a5020604bc956812b080204640aa8161086a172c07d41198bc6184c39494dd0e05040e05885e320fe04ac036815d010e1fe2014c00500164f3c01480f48203076c10b815d023103b60ab80ec803708b43c787a5003605d40808133027e008434b810282eb1e3c06fc005002a002c1f5817480371e943c781db01aa03fc0cd8799016218740409323250e0fa41f783eb07da09ec07a86cb0256002c04c913b2802037c04b87d921660bec0d586990de24e2c085806d0152006a0d3c17507d60fb4005830901310696256862a834317bc24040efa1ee43e2075d3390319039e0638730816b03bc05a80eb01ce1c946c840e588364de2029c41b070500c603c800500560384010800b071a106c14283a11fbe0c0c04c94b11a1a0394029402b806200ac03c4031a73e001400980d10162178c2048099060600c403c4013802601e20cec6cb0db61edc05841918f1e17b400a800b04f610840c84193884210043ef866b03c506468868918831f137c4de80512b010616062821b100221cc26384c908a61ac432e41818d361bb20bcd20b0bfd05de3b680b08297150c0a5417382e6129c252848d1e0505d62f083f882e70de4255849520bd05c62b185651f8105b61ea81eb03c23b2200cd0ff257e0064006820303fa0ebc0c8416988161aca088c06f19ee027c0884167870e0c3410a8953059e038a0b1c7232b01056e77384a1092a40e20acceeb092a12ac82040e9aa6603a20abc15701322d843d1831d03b605642e19339274e4e2430185af0a3e02240ce815b21da2ea48cd846282b703cc5818f2b0b2212ec4f54159960630aca3587fb2116056c0ac864f0b2e4e24611947d1445056ea3586410ff505662cb8c0882af02649c485e908f217a418e81db031a2c0c0ae8cf101e6055c2cb8c2a82af307c8358a22821f0574a45810e82a7147c37e402b80561ce4355410f861a057496a410988360a140db94cd290e042418b810f274a092c0c5415185d2053628f91068297127c861885a829315948054147899e028a001c0030301051600194fc8283000c35c413f80062dea09ac00321a104ce0018a40825f000c661412b80062d0208fc0030f25041e001859a8207000c61d4101800631c207fc003191903ee0018cc881eb000c66640ef80062db2076c003180103ae0018c5a81cf000c63540e180062b2a06ec0031519036e0018bbc816b000c58740818bc610241c5819b0c3a44b41de94368097012ca58841b1a1a1b5411a805b8d8a532a025c8c5016a012c10784010102016c07a404b918a0a1402582e10fda02d409a949a8097231405a94b10576106c04082e700b6012c0c580ef06321212040c6b10d8a020407a40d79a1e34ba051c5c7214a028a06ac0032712329a069c18b0e020bf2063c7750eee009a061c0c315ca031c57740c3818603145d540cd8f1e0762064c3c924f502fe363949c8163000c66840ad815a410a01fc003007e4e24661852101622fc205ec00318d2015436b8c8c807f12e49c4800317e2000c65b80a1007e)))) (q (q (ReplayFast.packedGroup 6 0x4d5c15d807700be03a4191815280bf17a405793971b5233c40a986f1220e549a02cc02108424f8c0379357013e34943d186a5076e1354177402180fa3c7c9b5802100b2045400a808900563c7c21082bb00ee4dac0a28ff10aca158c7d6800121d242e402f86e9021a3fca02fc10f1fe900869b5805f004105be26684b682db179488541698c2e12020b3ced303ca3eb206ec08701b905860ed80ab010e3ad20adc0c921c105662ff86eb0bf904ce03e81f703f24e246f6813282af206c9a0415382a6402c081900082671e8c0a792290112387c3a887570ede04cc032815282ab011c02a4153821e04c47fe414fa68205262d3881b265e00720a3c5e50afe1fcc2d385fe8287170ca5740b38b5202ca09fd03d0206410209ac10f207104ce0a48fb0804b12840124131893e009208fc591004904662c4802482231254012410f89260092086c48d004904262458024820b12240124103890e009207ec4ab0049023e0b8808e80ef43dc03b403b8cce00ea07bc2bb06c903a697480e881db04540a340a3822a028a071c0d51491037e326914881b710442d640cd8bc60662063c38d07162eca060c459150502fe012815b223e0562029c1cd02160a3402940bd8b2e009204dc02525d2013426b84710c9a05ca04ac7370a6d023e7dd856720c9022e2f28178810f021c012407f83fa02f203bd0d723fa0bda036c4770049018e390871b01a501760b980248093068c677905d021a017498f8025013604f40a193e70092031c047806d00c61a9424b406d821a01740248421184a424202ec04903ce41740868cef00ba39d46b5806d00ba10840868cef20ba012404a80c7212216cc2d2821101160ffc7018d7302de0f9c2b7847300fe01dc0a186e9005101b63c6856f017d017699d857700f1012699d80c10aee01b4086867f0006017467781df0092031c09594cf0015031e99d80c70aee006a063c421021a4244677933b00da03040ef83970cfe0dbc00183371af2360415d82c10dfe241c07682831a721ba4063813b12c1031e012813d009a125a060d33b003502fe0868421017e0eb448492e101a61c6c0ee40bfa67601e204ac30f029d01b621093e3007d017e1cf81088053125c012c02900da314c04a802500be36945974095a6d62afa036d34d00d900969c7806d0f4e00943028bb6810315f43b44025804a01b40d68bde804b1fec845806d26d631e455f802505e634945c7899b197100969b58abf00be2cbc0ae831d00da32c40c6858b1966019c656936b157e01b43d4805f165e0bfc9b38cb914a2266c0628025171d01ae20692cc805300a4649405f8052324c225806c805300a465c8d2500d900a6035908b109e036c52880291842102c699838500d6202c3f3805f171e2f7c352806d0f46036c528802918420c0c07e9403195a147c0a9896d0d8646dc0c5406b80be2e3c06d947d14a1017e5ef806d01b629440148c210606102c02f8d33070a030463c838b01c62afc0888c5280bf01b406d8a510052308418188550fce017c656940301f233da014c0db00da00a4629806b171e2f7c13083ad0d4a481415880730fa601bc052406b8bc600a40408c530f1e037c06d806d038a31e404a8b2f00d641fc55f8cad0716066c4cd80bf1016143c07e84ad12d602243e1850508ea44ec365861117bd025611680db081601b41f78bdf08520252040c0cd171e02048548b2f0052314c06d840b00da071463c9323011217946788094810303345c7802918a6015c036820f00d62afc8558c79018e0202066c2110052314c5ef84210485012e1dc8ed28053012c06f842700da036c01480a3165e03dc5c787a3019903de02580df084e01b406d802901462cbc07b8c79296a2f7a07bc0db00da0e1c32984fd10f2022442788df196103360369357272e31e44368cb08097037c213806d01b600a40518b2f0f1e012c5c79357272e31e46588d1b0e2200b45ef404b81be51f4213878f01be01b406d802901462cbc40387c5255a047c6564029805203dc5c785e3157e033459780df20fe32b494680fd10161f0ca4f877b17be184c0258c7881ef0334597802901be102c07b8f35109e422ca3e8b8e81ef41fc00140cd805203dc1f580db00da2e3c55f80cd071a21e465840f7805201b43c7811f07d6036c205809480530fac06f80db081603dc3c78abf02062cbc0ae8131195a04640628c79021e00a408282530e2202245ef86a50ec21cdc13c850f095a06140be413180da047e28f86c7039504660258bde820b1cbc0cf4103826201b207bc0db00da2afc07b8b2f06ae31e40ec832b011103de205897481bf036c52840cd88163cd442788e3071a178c6e4877f019a22e206dd38900d903360ca87290a92022205fc41119ba422c4278d331842202441f8c53017e31e441580c784f648145ef40bf88223374845884f1a66109461040bd82da000a059c5b10bfd017602e838d01b502b634c87430db20a3c34440a18742006a04accad171e4b34528406ba656008e9e0802280ab11bc35b846c8077209c8ed402584a203cc793401b812a006c0708079277200860108115000a01ac095805501fe101c056800b007602c40bb80a101320c0c6af8167025e03ec01280f5019a02ca050c0b108421a941db80ff06ce0aec68685df017a1e3c05082ee817b0fac0b481d9033a) (ReplayFast.packedGroup 6 0x284330800507da00dc3c786eb016203441eb8078806f148c290805b012600dc37a8e6d0c52017403c40378a46148402480a10cc200dc0498177000a03ec001812f01a23d3407a874501620fb420d805300be0e845dd405f81261da2029c6d90d9606749a98385071a03e43b18063001500de20d805f0106017c03e81a108361ebc05680d30c3200dc0d880a902d6140201bc05f00fa0684056841b0f5e034c29180530142016c29080790092000c0958115050a335c683809d074200dc1ed8d4b11a606546bb8099016a05740808f8b1f1a3e5c7b3838d105d02a61d1825c80fb017c029841b00b6148409e956d0f1201f43c6804d0052020e37482fb05fa0a3c1ed83cd07c21ebc34f80e680fb017c29182c119ae01e202fc41b01060f6c178809300be01f4420948e8127148c35280788107042c20d852301de017c374851300f1017e09c852100fa0a1406440538b96014c09b852f0449014e029841b01ca0bdc17e8cd70daa020c02f8531027a0364067886302360ab2041c5cb02764f3411281830151017e0248523014217c42e5820f016e04f41e8805f0c4a0a92029c5cb041e028402485210a460f341f182c1058612dc041813b026e036421a80b701960a343748053012617c42a7802881070f34a81405380a6218c46680828143148c060405b80b601f6291807880b7016c37486e500fa03748de852101d2016c374852301420ac206ec13b08b501f603e805b0dd20372064c0e9055501f609c813b00f9004e009801a80b7032435280ed0276016c290809d08de0b1c09c811502063f8c8058f37201e3dbc3f791d71fb60a547e54103820604146b790028207406c27f8f7281db032407686a5005103b62918521014210ec883889d1d420ac2074d107005103268de80e901925312074c0e90a461204310922923e646f405082b9055103a60748139034103a68de86f301bb0abc064c5230141031e1d08078806300c400d40c1a73e006a05cc3eb000902de2e591790c01028e088810f02063b447f3923d1fc1026e05b802502223ff204bced3004a3fba000c359000100f601e846481031e3c2fc8518802f0a642a786170102005c87c4093a6a2472c98f8300811b353c3b0876f0c360a62040c61908ce12da03dc10f1dad01de0748eda80df16942d3808080bb144c14293d705861c040c086f50df619547b4404b827e04c409a40378792477a015cbd306062ec200ac0330096000c05e8be90066045401b802b002a0ee201bc5c3006e045402e93d501110176019804b00b3047c00140378066012c001802b00b200dc1dc8bd306761c8c2e181150606047c04481630a62500408b818f011a0ce49948187176100de019804b000602f45f4402b805600cc0258003010e00dc769405980960454292404b805600dc01981151bda037400a804a805701646f6802a80b300cc02c802b070a0174391806f220e0d34046896e80df000c08a89bd00d7047c044405d8066000c02e80bd17990176019805900560454181842d00ba000c53e8a811a4a019c3ca8a9101124c8c53a405d885a00ac01b80870f463b7a02cc0c1018e03045e08389176900de08a8033015500ae01581408067016401b80330042045484f8e9a80b300cc7498037812e0084015806f014600cc02c805d0dd21bbc379806b00ee01ec76a8103006e3c147838f0d0986476431e86a7116a22f446091050126119478585410e9e3c2203bc06b00ee01ee8f587bc80d7048c08e802502124ae4790405d80b20174091802501fa3d6a02ec05901da47ac28f81151a4a026c920807b00d6044c05c810d05f21bc4064805c821b3c5c0988efe813701f404d406b8a12045407c924100f64654089868301720be4202810d02421dec03541219e2a04c477e410d9df604c4789406b97aa2f940358af481db03b4084810c81db043c08180ec821b3bd40988f028213048c01281111eb103b677c81231eb503a60988ed4812f0454010909f005601bc051803300b203a404d81a1012d03a608a8021213e00cc07486e501da045484f86751a7103a608a8021213e0ba433a807c80b3045402c909f01d1016628f80591a4a017202cc14d0a3e04541748059236903b646583c921c103a608a848f24e201cc0a8809b85f6147c0618304812f12440a9407d9a720aec04b40779d6e040c75c406b87de4ab406287fb100221dc3f38873025a4b345a984ad034a177c084850280bb04545a3805d15d62f045e5957300d5017618188b104b604949668baa806700ac03780a30042045403b86770056147c015860300ee045403e803300ee008408a807d22de01ec3af805c80fb01048754077805601bc051811500ee01040538ded1a1d01de03e802b00de028c08a80771a1e147c77840778f12048408e811500ee3424685805d1e02040c77b804d0136193423784d102da01b40444077822a147c0798077016f3b5c0818ed480fb00ac03780a3022a3af4094807d0a3e343c05b8025022203f47bd90ff1efd02de968889d0c2e43e408880fd1f0501f6012811101fa3df47c08f87009a48ec033867880ef0aec26b874d1a1e0f24a0f406fa6d200ae9b5802b00350026004808880bf02dc0b74059a9ee53ea010c059004210849f180ed022a02246f6805f03a2045407980c300da3cda02fc7a30c0637b421093e300de)) (q (ReplayFast.packedGroup 6 0xe4001807f03ae43b40e7940506e60df402c80b5011600c42d5801680331a9400a80010072441c00188a10556010c01e80411db500560008049001e006405280710029006600080490b0202ac0078d07235e00560658034801f000402480390015002631184dd0129000605b80490002022405b80190072002491d800f0092447c04e800d0226193435286e9002a05ec3d7841b01a5002600c936b0d4a009c05b80190dd21bbc0008049001200e400f80d70042007c00080b70092002401c80d7003219e437486ef14aa00a484f807a805302dc01c8049003e000400480d700321ba43778063013a024c2108491005e42e44b08119144d0086010802b213e056a013c001016e006433c803901463f8a00fc001003219e404d40198002001c00c801f0ed21dac9a8803b0051007e00c8001016e01240448007001200e41c283b5075e0edc1d1801f00524d44050847d0ec2188c30b8727011a02644fa8a0b14121b5c50d401f8746006400080b7009202240038009007213a400f802700a611b2013d107076e0ebc026805100da00b407e8ee100e63ae40138f08805b3e9c8168f5f20c6009e1938bb914120314573401f89d21d4432b815f08de023424c808f021e023c02280fd0ace3b2a00cc133000e02dc01c876b0032011c9bf4019800248a40a940158cf60bea000c059000e01a400a800700ce007c000815f005a2862000c001000e01f400c805b0405006600c80010052001c0de80b080030064000847502a5006605b800700b21a6434f86ef003247cc059801da9be007200cc059000e02a401387570032022a013c097016e4dac37486ef0d3e1a64352801510ba007c025913b004e0b1410180610409012e3d68a0c8067001c3528769090600a488382b0802b005404f8067000e0164034807d006600b435283b702be01bc241802880672174019800700fa01640348015013e06f402580a7016343e424186230c2e01bc1d7888a814f005402c800700d2019c05f404b800e016403480a900ce006405f4015813e0164003806710ba007c00081f7238a11d403e80370166461406694df0d52029c00a804b0d3e1bbc00e404b88ea012a053c4750d4a054a04fc0070192080c003805a81332f4c458809880b70ebc02c80a900d2031c05c81fd0e82016a04ccbe315e62d4439f8bbe8103030c508407b80da35d479b84c3201901de026805100bd01d601e8eda80e73b140878ec2802f13a402c801700aa003c00690f904fe185c235854d0161005e00b87b0808b0114785810f1e29011608880fd20c9010e8de8481055501060f7811103d6079407e904f1f4e35ec7dd400580b2013c2988004804b01dc07e8024800b0014018402580ee0094800403d81fa01ea01dd0990409000602c80990076000404f846f08da05a4040403b800200ec1db800701921da42bd815280771a94000401d804e062c0bf4001800200ec02c807100ea00742d380310182054a000c03b0266076c0538043000200f47d18fa123e604c47d2403d8abe00f40a58fee807b3fd48f98ff0800304cc053804303fe2174022803b0abe076c01e91eb0af647cc0208073000216fc40b90fb0a86041a000c07320020c840008fd880e73e5c0988f90808301047ce81311f3d01067e4814b1f9d00f60228fcb00863e4c00f803b00e601040218ffd0c8a017c79b85430b7e2bc45098819018a441401e40a7803e029a039c059003e013c29885bb0d5a029a01dc059003e00ec2dd927080774b6400f80d11f9600ec00f80d102663fc201dc0df003e0344805801f008e04cc9018639003e03440f9927100e63ebc01d8fda81a3011c93a40c18ea6160a05bc007006d0206060853103e602da002c0810009014e0298004819f056400240cd82aa0012065c149000903260a78004818f051c00240c1a0e2001205cc1570009007600e8004816f050c002406780ce0012059c0b3000902d627280048117022c002405580aa0012058c18f000902be0758004815b1d2400240a99e5e0012050c4bf000900d601a8004813b02bc002409999e20012049ccf7000902467998004811b4e5c0024083a642001203ed341000901e69d3800480d34ce40024063a6ae001202fd0af000901662f28004809f170c002403f8bd2001201cc51f000900de3018004806317fc00240238b8e001200fd3890009006e00285b30b5617fc2de83e50b720202009c005065641fc002932b0046002e02c8088800f1e8c002c079000e109c0608004800f00c48c380e2800b006c05880050256002c00f8007024e03d2003c00701c2004c06893230b1603fc68280fa800f00c400381af0035007e0058031000e1e3c00d8049072e01e4352803904be1daa005c01b0062001c005803701c1002e002812b016200c4005800701aa0e3405c801301a201e4018800707420a1406d878f0092013c35288ef276d001601880b10026034400380d5042e0fbc00d8005001600fc070838d02ba017c7c7818d0f5e036c3c78049003e024403c405f818e006a01fc031000e00fc42e801a800b006c02f80990062001c002830f00260344058839700f2033494483930ff61e3c6c893b703d204ba02fc1c5003500c6034803080bb02140f7816680b7544487c4053811a5612024c523003600162918005006f182c03c40058a46016c04c85230092) (q (ReplayFast.packedGroup 3 0x1401f806900fa006c01c8009001e00440cb86f50392120ca7690f900de39b41988db08023001401f8ebe801f001401f92412ac24842006c6f30166003c377800c800b001400a80250dd222fc04d400d80b21ba445f869f0d320072002c00d041e005401c8001009201dc056846f00261864008854b001e016400280172252020a00bc3d10792012401c802301ee083c06785c101760bf2008c07700aa017c078807e801b005401c8011001a46d2008c049000200e4883800300320044236846f009e1864035805900aa01e43c7805702ca062470e80f3010225840b08a0680230054006c04929ee014400680110002) (ReplayFast.packedGroup 2 0x7006e012401c8009000a00040018087010a002c02e80331431002e04383ad14310016002803f0016000401c80030012021c024800700d202bc27a8087017a03f450986a51f2d002e00280070121002600080390092002c0068005007e00e400380690012003c0328152801f003403a8009800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33623 : (runProg 6 (evenMask 217) (s33623,get4 s33623 0) p33623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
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
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h46 h62 h80 h87 h88 h100 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,(R (R Z7447 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z615 u108 108),Z4777,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1534 93),Z5438,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2485 u80 80),Z6380,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z130 65),Z3706,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z4940 u20 20),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5678 u62 62) u126 126),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2614 113),Z6579,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 Z318 39),Z4007,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u87 Z1200 87),Z5095,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u39 Z1998 39),Z5990,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u49 Z2895 49),Z6848,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z502,(R (R Z4506 u62 62) u126 126),Z502,Z502⟩,⟨Z1411,Z5259,Z1411,Z1411⟩,⟨(R Z2238 u108 108),Z6190,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3235,Z7137,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,(R (R Z7481 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z714,Z4802,Z714,Z714⟩,⟨(R u93 (R u87 Z1593 87) 93),(R (R (R Z5471 u62 62) u100 100) u126 126),(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R u113 Z2511 113),Z6418,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z184,Z3765,Z184,Z184⟩,⟨Z1030,Z4984,Z1030,Z1030⟩,⟨(R u44 Z1833 44),Z5737,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2667 120),Z6626,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z363,(R Z4083 u100 100),Z363,Z363⟩,⟨Z1321,(R Z5138 u100 100),Z1321,Z1321⟩,⟨(R u120 Z2072 120),Z6030,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z2987 124),Z6891,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z524,(R Z4556 u100 100),Z524,Z524⟩,⟨(R u124 Z1448 124),Z5306,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2306 45),Z6258,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u120 Z3299 120),Z7238,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,(R Z7654 u88 88),(R u65 Z62 65)⟩,⟨Z776,Z4844,Z776,Z776⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5598 u100 100),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),(R Z6464 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z255,Z3818,Z255,Z255⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5023,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1940,Z5806,Z1940,Z1940⟩,⟨Z2770,(R (R Z6749 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4227,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1350,(R (R Z5185 u62 62) u126 126),Z1350,Z1350⟩,⟨(R u44 Z2150 44),Z6078,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3033 124),(R (R Z6945 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z550,(R (R Z4702 u62 62) u126 126),Z550,Z550⟩,⟨(R u29 Z1473 29),(R Z5352 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3333,Z7386,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,Z7775,(R u1 Z99 1)⟩,⟨Z920,(R (R Z4903 u62 62) u126 126),Z920,Z920⟩,⟨Z1735,Z5632,Z1735,Z1735⟩,⟨(R u49 Z2576 49),Z6534,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,⟨Z1138,(R (R Z5071 u62 62) u126 126),Z1138,Z1138⟩,⟨Z1972,Z5956,Z1972,Z1972⟩,⟨(R u120 Z2867 120),Z6797,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z475,Z4318,Z475,Z475⟩,⟨Z1381,(R (R Z5220 u62 62) u126 126),Z1381,Z1381⟩,⟨(R u44 Z2193 44),(R Z6122 u88 88),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7004,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4752 u20 20),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1496 93),(R Z5383 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6342 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3382,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3463,(R (R Z7453 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4786 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),(R Z5444 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2491 49),Z6386,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3733,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u87 Z969 87),(R Z4945 u20 20),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1821,Z5692,Z1821,Z1821⟩,⟨Z2626,Z6586,Z2626,Z2626⟩⟩,⟨⟨Z331,Z4023,Z331,Z331⟩,⟨(R (R (R Z1226 u20 20) u23 23) u56 56),(R Z5117 u100 100),(R (R (R Z1226 u20 20) u23 23) u56 56),(R (R (R Z1226 u20 20) u23 23) u56 56)⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨(R u113 Z2928 113),Z6853,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z506,(R Z4516 u100 100),Z506,Z506⟩,⟨Z1416,(R Z5268 u100 100),Z1416,Z1416⟩,⟨(R u44 Z2244 44),Z6200,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3260,(R (R Z7173 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z35,Z3517,(R (R Z7488 u16 16) u80 80),Z35⟩,⟨(R Z721 u80 80),(R (R Z4811 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1615,Z5480,Z1615,Z1615⟩,⟨(R u113 Z2515 113),Z6430,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3793,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1037 u88 88),(R Z4992 u100 100),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1837,(R (R Z5752 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2688 49),Z6658,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z372,(R (R Z4114 u62 62) u126 126),Z372,Z372⟩,⟨Z1328,Z5147,Z1328,Z1328⟩,⟨(R u45 Z2084 45),Z6046,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,Z6908,Z2999,Z2999⟩⟩,⟨⟨Z535,(R (R (R Z4584 u62 62) u100 100) u126 126),Z535,Z535⟩,⟨(R u124 Z1452 124),(R (R Z5317 u20 20) u100 100),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2315 109),Z6272,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u120 Z3310 120),Z7264,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,Z7689,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4857 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5607,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6476 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z3847,Z267,Z267⟩,⟨Z1096,(R (R Z5045 u62 62) u126 126),Z1096,Z1096⟩,⟨(R Z1948 u46 46),(R (R Z5845 u62 62) u126 126),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2785 u126 126),(R (R Z6764 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z421 1),Z4251,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1355,(R (R Z5198 u20 20) u100 100),Z1355,Z1355⟩,⟨Z2170,Z6084,Z2170,Z2170⟩,⟨Z3044,Z6961,Z3044,Z3044⟩⟩,⟨⟨Z556,(R (R Z4731 u62 62) u126 126),Z556,Z556⟩,⟨(R u93 Z1484 93),(R (R Z5363 u20 20) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3342,(R (R Z7401 u16 16) u80 80),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3644,Z7793,(R u1 Z103 1)⟩,⟨Z924,(R Z4911 u100 100),Z924,Z924⟩,⟨Z1756,(R (R Z5645 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u49 Z2586 49),Z6546,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z292,Z3883,Z292,Z292⟩,⟨(R Z1144 u88 88),(R Z5076 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1976,Z5964,Z1976,Z1976⟩,⟨(R u120 Z2872 120),(R Z6820 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z486,(R Z4332 u100 100),Z486,Z486⟩,⟨Z1385,Z5238,Z1385,Z1385⟩,⟨Z2204,Z6138,Z2204,Z2204⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7067,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z579,Z4757,Z579,Z579⟩,⟨Z1500,(R (R (R Z5401 u20 20) u62 62) u126 126),Z1500,Z1500⟩,⟨(R u109 Z2412 109),(R (R Z6348 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3397,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R (R Z7459 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4790 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),Z5453,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2497 49),Z6394,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3741,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z986,(R Z4951 u20 20),Z986,Z986⟩,⟨Z1825,(R Z5710 u100 100),Z1825,Z1825⟩,⟨(R (R Z2651 u20 20) u56 56),Z6596,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u87 Z343 87),Z4046,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u93 Z1286 93),(R (R Z5125 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2035 39),Z6010,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2946,Z6862,Z2946,Z2946⟩⟩,⟨⟨Z510,(R (R Z4546 u62 62) u126 126),Z510,Z510⟩,⟨(R (R Z1438 u20 20) u60 60),Z5278,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2251 44),Z6218,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3274,(R (R Z7192 u16 16) u80 80),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,Z7604,(R u1 Z39 1)⟩,⟨(R Z747 u16 16),(R Z4828 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1629 u16 16),(R (R Z5501 u62 62) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2522,Z6440,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1041 u88 88),(R Z5002 u100 100),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1905 109),(R (R (R Z5772 u62 62) u100 100) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6680,Z2734,Z2734⟩⟩,⟨⟨(R Z378 u16 16),Z4163,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1337,Z5158,Z1337,Z1337⟩,⟨(R u109 Z2110 109),(R Z6056 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3020 u60 60),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z541,Z4651,Z541,Z541⟩,⟨Z1456,(R (R (R Z5325 u20 20) u62 62) u126 126),Z1456,Z1456⟩,⟨(R u109 Z2319 109),Z6284,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,(R (R Z7301 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,Z7711,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4866 u62 62) u100 100) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5612 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z6496,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z276,Z3853,Z276,Z276⟩,⟨Z1102,Z5058,Z1102,Z1102⟩,⟨Z1957,(R (R Z5868 u62 62) u126 126),Z1957,Z1957⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4265 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1359,(R (R (R Z5206 u20 20) u62 62) u126 126),Z1359,Z1359⟩,⟨Z2182,Z6094,Z2182,Z2182⟩,⟨(R u124 Z3082 124),(R Z6971 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z560,Z4736,Z560,Z560⟩,⟨(R u93 Z1488 93),(R Z5368 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),(R (R Z6320 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3355,(R (R Z7406 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,Z7847,(R u65 Z116 65)⟩,⟨Z930,(R (R Z4919 u62 62) u126 126),Z930,Z930⟩,⟨(R Z1762 u100 100),Z5658,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2590 49),Z6554,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z296,Z3887,Z296,Z296⟩,⟨(R u87 Z1186 87),(R Z5081 u20 20),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u39 Z1984 39),Z5974,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2880 120),Z6830,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z492,(R (R Z4364 u62 62) u126 126),Z492,Z492⟩,⟨Z1395,Z5246,Z1395,Z1395⟩,⟨Z2215,Z6162,Z2215,Z2215⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7074 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4766 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1505 29),(R (R (R Z5410 u20 20) u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2433 u103 103),(R Z6356 u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3422,(R (R Z7435 u16 16) u80 80),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R (R Z7467 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z692 u16 16),(R (R (R Z4797 u20 20) u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1583 93),Z5458,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2507 113),Z6410,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z175,Z3761,Z175,Z175⟩,⟨Z1023,(R (R Z4964 u62 62) u126 126),Z1023,Z1023⟩,⟨(R u44 Z1829 44),(R (R Z5723 u62 62) u126 126),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6612,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z356,Z4070,Z356,Z356⟩,⟨(R u93 Z1299 93),Z5131,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2043,Z6018,Z2043,Z2043⟩,⟨(R u124 Z2975 124),Z6877,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z517,Z4551,Z517,Z517⟩,⟨Z1444,Z5297,Z1444,Z1444⟩,⟨(R u44 Z2260 44),Z6238,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z7200 u16 16) u80 80),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R Z7643 u88 88),(R u1 Z43 1)⟩,⟨(R Z771 u80 80),Z4838,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5591,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R Z6456 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1065 u23 23),(R Z5012 u100 100),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1924,(R (R (R Z5788 u62 62) u100 100) u126 126),Z1924,Z1924⟩,⟨(R (R Z2758 u56 56) u62 62),Z6722,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z386,Z4210,Z386,Z386⟩,⟨Z1345,Z5172,Z1345,Z1345⟩,⟨(R u109 Z2122 109),Z6066,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3029 124),(R (R Z6938 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z545,(R (R Z4667 u62 62) u126 126),Z545,Z545⟩,⟨Z1460,(R Z5343 u20 20),Z1460,Z1460⟩,⟨(R u109 Z2323 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3326,Z7352,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,Z7742,(R u1 Z89 1)⟩,⟨(R Z904 u20 20),(R (R Z4887 u62 62) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1729,Z5619,Z1729,Z1729⟩,⟨(R u113 Z2557 113),Z6512,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z284,Z3857,Z284,Z284⟩,⟨Z1114,(R Z5063 u100 100),Z1114,Z1114⟩,⟨Z1966,Z5923,Z1966,Z1966⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (R Z6785 u16 16) u80 80),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z465,(R (R Z4274 u20 20) u100 100),Z465,Z465⟩,⟨Z1369,Z5211,Z1369,Z1369⟩,⟨(R Z2186 u108 108),(R (R Z6110 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3089 124),Z6992,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z564,Z4744,Z564,Z564⟩,⟨(R u93 Z1492 93),(R (R Z5375 u20 20) u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6334 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3372,(R (R Z7413 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z934,Z4926,Z934,Z934⟩,⟨Z1789,(R (R (R Z5670 u62 62) u100 100) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6562,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z3979,Z300,Z300⟩,⟨(R (R u87 Z1196 87) u88 88),Z5090,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u39 Z1993 39),(R Z5982 u88 88),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6842,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z498,(R (R Z4463 u62 62) u126 126),Z498,Z498⟩,⟨Z1407,Z5251,Z1407,Z1407⟩,⟨Z2234,Z6180,Z2234,Z2234⟩,⟨Z3211,Z7106,Z3211,Z3211⟩⟩,⟨⟨Z605,Z4771,Z605,Z605⟩,⟨(R u93 Z1528 93),(R Z5433 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2475,Z6364,Z2475,Z2475⟩,⟨Z3434,(R (R Z7442 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R (R Z7449 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R (R Z616 u80 80) u108 108),(R (R Z4782 u62 62) u126 126),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1552 u126 126),(R (R Z5441 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6382,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z139,Z3719,Z139,Z139⟩,⟨(R Z960 u20 20),(R Z4941 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1817 u103 103),Z5679,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),Z6580,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4011 u100 100),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1215,(R (R Z5100 u62 62) u126 126),Z1215,Z1215⟩,⟨(R u39 Z1999 39),Z5992,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u49 Z2901 49),Z6850,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z503,(R (R Z4507 u62 62) u126 126),Z503,Z503⟩,⟨Z1412,Z5261,Z1412,Z1412⟩,⟨(R Z2239 u108 108),Z6192,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3237,Z7139,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3503,(R (R Z7484 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z718 u80 80),(R Z4803 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 (R u87 Z1594 87) 93),(R Z5472 u100 100),(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u113 Z2512 113),Z6420,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z188,Z3767,Z188,Z188⟩,⟨Z1031,Z4985,Z1031,Z1031⟩,⟨Z1834,(R (R Z5741 u62 62) u126 126),Z1834,Z1834⟩,⟨(R u124 Z2669 124),Z6628,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z365,Z4095,Z365,Z365⟩,⟨Z1322,Z5141,Z1322,Z1322⟩,⟨(R u120 Z2076 120),Z6034,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 Z2988 124),Z6892,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z525,(R Z4563 u100 100),Z525,Z525⟩,⟨(R u124 Z1449 124),(R (R Z5312 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R u45 Z2312 45) u46 46),Z6260,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7239,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3582,(R Z7659 u88 88),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4847 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5599,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),(R Z6470 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z261,Z3823,Z261,Z261⟩,⟨(R u93 (R u87 Z1083 87) 93),(R (R Z5027 u62 62) u126 126),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1943,(R (R Z5809 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u120 Z2772 120),Z6755,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4246 u62 62) u126 126),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1351,(R (R Z5192 u62 62) u126 126),Z1351,Z1351⟩,⟨(R u44 Z2151 44),Z6080,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3034 124),(R Z6947 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z551,(R (R Z4703 u62 62) u126 126),Z551,Z551⟩,⟨(R u29 Z1476 29),(R Z5357 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2356 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3335,Z7394,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,Z7784,(R u1 Z100 1)⟩,⟨Z921,(R Z4905 u20 20),Z921,Z921⟩,⟨Z1736,(R (R Z5636 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u49 Z2577 49),Z6536,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z289,Z3880,Z289,Z289⟩,⟨Z1140,Z5072,Z1140,Z1140⟩,⟨Z1973,Z5958,Z1973,Z1973⟩,⟨(R u120 Z2868 120),Z6805,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z476,Z4326,Z476,Z476⟩,⟨Z1382,Z5221,Z1382,Z1382⟩,⟨(R u44 Z2197 44),Z6130,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3100 124),Z7008,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z573,Z4753,Z573,Z573⟩,⟨(R u93 Z1497 93),(R (R (R Z5388 u20 20) u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2398 45),(R (R Z6343 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3392,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,(R (R Z7455 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4787 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1557 29),Z5445,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2493 49),Z6388,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z163,Z3735,Z163,Z163⟩,⟨Z971,(R Z4946 u20 20),Z971,Z971⟩,⟨Z1822,(R (R Z5696 u62 62) u126 126),Z1822,Z1822⟩,⟨Z2628,Z6588,Z2628,Z2628⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4041 u62 62) u126 126),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1254,Z5120,Z1254,Z1254⟩,⟨(R u39 Z2031 39),Z6000,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2934 113),Z6854,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z507,Z4527,Z507,Z507⟩,⟨Z1419,(R Z5270 u100 100),Z1419,Z1419⟩,⟨(R u44 Z2246 44),Z6202,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3261,(R (R Z7189 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,Z7530,(R u1 Z36 1)⟩,⟨Z722,Z4812,Z722,Z722⟩,⟨Z1617,(R (R Z5492 u62 62) u126 126),Z1617,Z1617⟩,⟨(R u113 Z2517 113),Z6432,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3794,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1038 u88 88),Z4995,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u44 Z1838 44),(R Z5754 u100 100),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2708 113),Z6660,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4115 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1329,(R Z5148 u100 100),Z1329,Z1329⟩,⟨(R u45 Z2089 45),Z6048,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z3012,(R (R Z6917 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z536,Z4595,Z536,Z536⟩,⟨Z1453,(R Z5318 u20 20),Z1453,Z1453⟩,⟨(R u109 Z2316 109),Z6276,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,Z7291,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,Z7691,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4858,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5608 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6478 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z268,Z3848,Z268,Z268⟩,⟨Z1098,(R (R Z5049 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1951,(R (R Z5852 u62 62) u126 126),Z1951,Z1951⟩,⟨Z2787,Z6770,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),(R Z4254 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R Z5199 u20 20),Z1356,Z1356⟩,⟨Z2171,Z6086,Z2171,Z2171⟩,⟨Z3051,Z6962,Z3051,Z3051⟩⟩,⟨⟨Z557,Z4733,Z557,Z557⟩,⟨(R u93 Z1485 93),(R Z5364 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3351,(R (R Z7402 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,Z7795,(R u1 Z104 1)⟩,⟨Z926,Z4912,Z926,Z926⟩,⟨(R Z1759 u100 100),Z5646,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2587 49),Z6548,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z293,Z3884,Z293,Z293⟩,⟨(R Z1145 u88 88),(R Z5077 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1980 39),Z5968,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2874 120),(R Z6823 u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z488,Z4334,Z488,Z488⟩,⟨Z1386,Z5240,Z1386,Z1386⟩,⟨Z2205,Z6146,Z2205,Z2205⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4758 u100 100),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1501 29),(R Z5402 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2420 109),Z6350,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3399,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R (R Z7460 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4792 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),(R Z5454 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2500 49),Z6396,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3756,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1017,Z4953,Z1017,Z1017⟩,⟨(R u44 Z1826 44),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6606,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z348 u103 103),Z4047,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1287 93),Z5126,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2037 39),Z6012,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2956,Z6870,Z2956,Z2956⟩⟩,⟨⟨Z511,(R (R Z4547 u62 62) u126 126),Z511,Z511⟩,⟨Z1441,(R (R Z5283 u62 62) u126 126),Z1441,Z1441⟩,⟨(R u44 Z2253 44),Z6224,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R Z7193 u16 16) u80 80),(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R (R Z3285 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,Z7611,(R u1 Z40 1)⟩,⟨(R Z748 u16 16),Z4829,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1630 u16 16),(R (R Z5508 u62 62) u126 126),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2523 49),Z6442,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z218,Z3800,Z218,Z218⟩,⟨Z1042,Z5005,Z1042,Z1042⟩,⟨(R u109 Z1906 109),(R (R (R Z5777 u62 62) u100 100) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2753,Z6692,Z2753,Z2753⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4182 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1341,Z5159,Z1341,Z1341⟩,⟨(R u109 Z2115 109),Z6058,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3023 u60 60),(R (R Z6935 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z542,Z4652,Z542,Z542⟩,⟨(R u124 Z1457 124),(R Z5340 u20 20),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2320 109),Z6288,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3323,(R (R Z7305 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,Z7733,(R u65 Z71 65)⟩,⟨Z883,Z4869,Z883,Z883⟩,⟨Z1712,(R (R (R Z5615 u62 62) u100 100) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z6498,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z277,Z3854,Z277,Z277⟩,⟨Z1107,Z5060,Z1107,Z1107⟩,⟨Z1961,Z5883,Z1961,Z1961⟩,⟨(R u120 Z2815 120),(R (R Z6782 u16 16) u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z455,(R Z4266 u20 20),Z455,Z455⟩,⟨Z1360,(R Z5207 u20 20),Z1360,Z1360⟩,⟨(R Z2183 u108 108),Z6102,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3083 124),(R Z6974 u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z561,Z4738,Z561,Z561⟩,⟨(R u93 Z1489 93),(R (R (R Z5371 u20 20) u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6326 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3357,(R (R Z7409 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z931,Z4920,Z931,Z931⟩,⟨Z1763,(R (R Z5661 u62 62) u126 126),Z1763,Z1763⟩,⟨(R u49 Z2591 49),Z6556,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z297,Z3888,Z297,Z297⟩,⟨(R u87 Z1192 87),(R (R (R Z5086 u20 20) u62 62) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u39 Z1987 39),Z5976,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2883 120),Z6833,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z495,Z4422,Z495,Z495⟩,⟨Z1396,Z5247,Z1396,Z1396⟩,⟨Z2229,Z6170,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7076 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z593,Z4767,Z593,Z593⟩,⟨(R u29 Z1506 29),(R (R (R Z5417 u20 20) u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6358,Z2435,Z2435⟩,⟨Z3427,(R (R Z7436 u16 16) u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R (R Z7475 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R (R Z693 u16 16) u46 46),(R Z4798 u20 20),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 (R u87 Z1590 87) 93),(R (R Z5462 u62 62) u126 126),(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R u113 Z2508 113),Z6412,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z178,Z3762,Z178,Z178⟩,⟨Z1024,Z4979,Z1024,Z1024⟩,⟨Z1830,Z5724,Z1830,Z1830⟩,⟨(R u120 Z2661 120),Z6614,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z357,Z4074,Z357,Z357⟩,⟨Z1304,Z5132,Z1304,Z1304⟩,⟨Z2045,Z6020,Z2045,Z2045⟩,⟨(R u124 Z2976 124),Z6880,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z518,(R Z4553 u100 100),Z518,Z518⟩,⟨Z1445,(R (R Z5301 u62 62) u126 126),Z1445,Z1445⟩,⟨(R (R u44 Z2265 44) u60 60),Z6240,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u124 Z3296 124),(R (R Z7201 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R Z7644 u88 88),(R u1 Z44 1)⟩,⟨(R Z772 u80 80),(R Z4839 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1654 u88 88),Z5593,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2527 49),(R Z6458 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3814,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z5014 u100 100),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1931,(R (R Z5800 u62 62) u126 126),Z1931,Z1931⟩,⟨(R (R Z2760 u56 56) u62 62),Z6730,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z392,Z4211,Z392,Z392⟩,⟨Z1347,(R (R Z5176 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2136,Z6068,Z2136,Z2136⟩,⟨(R u124 Z3030 124),(R (R Z6940 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z546,Z4676,Z546,Z546⟩,⟨(R u29 Z1468 29),(R Z5345 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3327,Z7364,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,Z7747,(R u1 Z90 1)⟩,⟨(R Z905 u20 20),Z4888,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1730,Z5620,Z1730,Z1730⟩,⟨(R u113 Z2558 113),Z6516,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z285,Z3861,Z285,Z285⟩,⟨Z1118,Z5064,Z1118,Z1118⟩,⟨Z1967,Z5935,Z1967,Z1967⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (R Z6787 u16 16) u80 80),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z466,(R (R Z4276 u20 20) u100 100),Z466,Z466⟩,⟨Z1370,(R Z5212 u100 100),Z1370,Z1370⟩,⟨Z2187,Z6114,Z2187,Z2187⟩,⟨(R u124 Z3091 124),Z6995,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z565,(R (R Z4749 u62 62) u126 126),Z565,Z565⟩,⟨(R u93 Z1493 93),(R (R Z5376 u20 20) u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3373,(R (R Z7414 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,(R (R Z4935 u62 62) u126 126),Z936,Z936⟩,⟨Z1811,(R Z5671 u100 100),Z1811,Z1811⟩,⟨(R u113 Z2605 113),Z6570,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u39 Z304 39),Z3983,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5091,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u39 Z1994 39),(R Z5984 u88 88),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6844,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z499,Z4470,Z499,Z499⟩,⟨Z1408,Z5253,Z1408,Z1408⟩,⟨Z2235,Z6182,Z2235,Z2235⟩,⟨Z3216,Z7128,Z3216,Z3216⟩⟩,⟨⟨(R Z612 u80 80),Z4772,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1529 93),Z5434,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2482 u108 108),Z6366,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3451,(R (R Z7443 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R (R Z7451 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R (R Z617 u80 80) u108 108),Z4783,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1553,Z5442,Z1553,Z1553⟩,⟨(R (R Z2487 u80 80) u108 108),Z6383,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z141,Z3726,Z141,Z141⟩,⟨(R u87 Z967 87),(R (R Z4942 u20 20) u100 100),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1819,Z5687,Z1819,Z1819⟩,⟨(R u113 Z2616 113),Z6582,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z328,Z4015,Z328,Z328⟩,⟨(R (R (R Z1223 u20 20) u23 23) u56 56),Z5101,(R (R (R Z1223 u20 20) u23 23) u56 56),(R (R (R Z1223 u20 20) u23 23) u56 56)⟩,⟨(R u39 Z2001 39),Z5994,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u49 Z2907 49),Z6851,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z504,Z4510,Z504,Z504⟩,⟨Z1413,(R (R Z5266 u62 62) u126 126),Z1413,Z1413⟩,⟨(R Z2240 u108 108),Z6194,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3258,Z7144,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R (R Z7486 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z719 u80 80),Z4804,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1595 93),Z5474,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2513 113),Z6426,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3773,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1035,(R (R Z4989 u62 62) u126 126),Z1035,Z1035⟩,⟨(R u44 Z1835 44),Z5742,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6654,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z366,Z4099,Z366,Z366⟩,⟨Z1323,Z5142,Z1323,Z1323⟩,⟨(R (R Z2078 u100 100) u103 103),Z6038,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2992,Z6896,Z2992,Z2992⟩⟩,⟨⟨Z529,(R Z4567 u100 100),Z529,Z529⟩,⟨Z1450,(R Z5314 u20 20),Z1450,Z1450⟩,⟨(R u109 Z2313 109),Z6262,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),Z7242,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,(R Z7666 u88 88),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4850,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5602,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6472 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z262,Z3830,Z262,Z262⟩,⟨(R u93 Z1088 93),(R (R Z5040 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1945 u46 46),(R (R Z5816 u62 62) u126 126),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2773 120),Z6758,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4247 u62 62) u126 126),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1353,(R Z5193 u20 20),Z1353,Z1353⟩,⟨(R u44 Z2152 44),Z6081,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3035 124),Z6950,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z554,(R (R Z4704 u62 62) u126 126),Z554,Z554⟩,⟨(R u29 Z1477 29),(R Z5358 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3337,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,Z7785,(R u1 Z101 1)⟩,⟨Z922,Z4906,Z922,Z922⟩,⟨Z1737,Z5637,Z1737,Z1737⟩,⟨(R u49 Z2578 49),Z6538,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z290,Z3881,Z290,Z290⟩,⟨(R Z1142 u88 88),(R Z5073 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1974,Z5960,Z1974,Z1974⟩,⟨(R u120 Z2869 120),Z6817,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z478,Z4328,Z478,Z478⟩,⟨Z1383,Z5235,Z1383,Z1383⟩,⟨(R u44 Z2198 44),Z6132,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7015,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u44 Z574 44),Z4755,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1498 93),(R Z5389 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3393,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R (R Z7456 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R Z4788 u20 20),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1565 29),Z5447,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2494 49),Z6390,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3738,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u87 Z979 87),(R Z4947 u20 20),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u44 Z1823 44),(R (R Z5700 u62 62) u126 126),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6592,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4042 u62 62) u126 126),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u29 Z1255 29),Z5121,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2032 39),Z6006,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2939 113),Z6855,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z508,Z4531,Z508,Z508⟩,⟨Z1425,(R Z5271 u100 100),Z1425,Z1425⟩,⟨(R u44 Z2247 44),Z6210,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3263,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,Z7533,(R u1 Z37 1)⟩,⟨Z724,Z4826,Z724,Z724⟩,⟨Z1624,Z5493,Z1624,Z1624⟩,⟨(R u113 Z2519 113),Z6434,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3795,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1039,(R (R Z5000 u62 62) u126 126),Z1039,Z1039⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z5759 u62 62) u100 100) u126 126),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2719 113),Z6666,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4123,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1330,(R Z5150 u100 100),Z1330,Z1330⟩,⟨(R u45 Z2090 45),Z6050,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3015,(R (R Z6932 u16 16) u80 80),Z3015,Z3015⟩⟩,⟨⟨Z537,Z4599,Z537,Z537⟩,⟨(R u124 Z1454 124),(R Z5320 u20 20),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2317 109),Z6280,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,(R (R Z7296 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z7697,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4859 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5610 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6484 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z270,Z3850,Z270,Z270⟩,⟨Z1099,(R (R Z5056 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1954,(R (R Z5855 u62 62) u126 126),Z1954,Z1954⟩,⟨(R u39 Z2801 39),Z6778,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4256 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,(R Z5201 u20 20),Z1357,Z1357⟩,⟨Z2179,Z6090,Z2179,Z2179⟩,⟨(R u124 Z3079 124),Z6966,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z558,Z4734,Z558,Z558⟩,⟨(R u93 Z1486 93),(R Z5366 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3352,(R (R Z7403 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z113,Z3649,Z7814,Z113⟩,⟨Z927,Z4914,Z927,Z927⟩,⟨(R Z1760 u100 100),(R (R Z5652 u62 62) u126 126),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2588 49),Z6550,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z294,Z3885,Z294,Z294⟩,⟨Z1146,(R (R Z5078 u20 20) u100 100),Z1146,Z1146⟩,⟨(R u39 Z1981 39),(R (R Z5970 u16 16) u80 80),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u120 Z2877 120),(R Z6828 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z489,Z4336,Z489,Z489⟩,⟨Z1389,Z5242,Z1389,Z1389⟩,⟨Z2207,Z6154,Z2207,Z2207⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7072 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u44 Z581 44),Z4759,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1502 29),(R (R (R Z5406 u20 20) u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),Z6352,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3413,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R (R Z7462 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4793 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 (R u87 Z1581 87) 93),Z5455,(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨(R u49 Z2505 49),Z6398,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z172,Z3758,Z172,Z172⟩,⟨Z1018,Z4957,Z1018,Z1018⟩,⟨(R u44 Z1827 44),Z5718,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6608,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z353,Z4051,Z353,Z353⟩,⟨(R u93 Z1292 93),Z5127,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2039 39),Z6014,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R (R Z2967 u60 60) u62 62),Z6872,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z512,(R (R Z4548 u62 62) u126 126),Z512,Z512⟩,⟨Z1442,Z5284,Z1442,Z1442⟩,⟨(R u44 Z2255 44),Z6228,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R Z7194 u16 16) u80 80),(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z3286 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,Z7629,(R u1 Z41 1)⟩,⟨Z750,Z4831,Z750,Z750⟩,⟨(R Z1631 u16 16),(R Z5588 u100 100),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2524 49),(R Z6452 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3810,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1050 29),(R (R Z5010 u62 62) u126 126),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1917 109),(R Z5778 u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z6716 u16 16) u80 80),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z380,(R (R Z4183 u62 62) u126 126),Z380,Z380⟩,⟨Z1342,(R (R Z5163 u62 62) u126 126),Z1342,Z1342⟩,⟨(R u109 Z2116 109),Z6062,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3026 124),(R (R Z6936 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z543,Z4656,Z543,Z543⟩,⟨(R u124 Z1458 124),(R Z5341 u20 20),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2321 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3324,(R (R Z7306 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z87,Z3617,Z7735,Z87⟩,⟨Z900,(R (R Z4874 u62 62) u126 126),Z900,Z900⟩,⟨Z1723,(R Z5616 u100 100),Z1723,Z1723⟩,⟨(R u113 Z2555 113),Z6500,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z281,Z3855,Z281,Z281⟩,⟨Z1108,Z5061,Z1108,Z1108⟩,⟨Z1962,Z5899,Z1962,Z1962⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R Z6783 u16 16) u80 80),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z459,(R Z4267 u20 20),Z459,Z459⟩,⟨Z1364,Z5209,Z1364,Z1364⟩,⟨(R Z2184 u108 108),Z6106,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3085 124),Z6983,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z562,(R Z4741 u100 100),Z562,Z562⟩,⟨(R u93 Z1490 93),(R Z5372 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3359,(R (R Z7410 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3679,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z932,(R Z4921 u20 20),Z932,Z932⟩,⟨Z1765,Z5662,Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z6558,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z298,Z3889,Z298,Z298⟩,⟨(R u87 Z1193 87),(R Z5087 u20 20),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u39 Z1989 39),Z5978,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6839,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z496,Z4426,Z496,Z496⟩,⟨Z1402,(R Z5248 u100 100),Z1402,Z1402⟩,⟨Z2232,(R (R Z6176 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7080 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z594,(R Z4768 u20 20),Z594,Z594⟩,⟨(R u29 Z1508 29),Z5431,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u44 Z2452 44),Z6360,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3430,(R (R Z7438 u16 16) u80 80),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R (R Z7477 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4800,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1591 93),Z5463,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),Z6414,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z179,Z3763,Z179,Z179⟩,⟨Z1025,(R Z4981 u100 100),Z1025,Z1025⟩,⟨Z1831,Z5732,Z1831,Z1831⟩,⟨(R u124 Z2663 124),Z6616,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z359,Z4078,Z359,Z359⟩,⟨Z1307,(R (R Z5136 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2048,Z6022,Z2048,Z2048⟩,⟨Z2982,Z6882,Z2982,Z2982⟩⟩,⟨⟨Z519,(R Z4554 u100 100),Z519,Z519⟩,⟨(R u124 Z1446 124),Z5302,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6252,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 Z3297 124),Z7205,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R Z7646 u88 88),(R u1 Z45 1)⟩,⟨(R Z773 u80 80),Z4840,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z5596 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),(R Z6460 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z244,Z3816,Z244,Z244⟩,⟨(R u93 Z1076 93),(R Z5015 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,Z5801,Z1936,Z1936⟩,⟨(R u120 Z2763 120),(R (R Z6733 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4215 u100 100),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1348,Z5177,Z1348,Z1348⟩,⟨(R u44 Z2138 44),Z6070,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z3031 124),(R (R Z6941 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z547,(R (R Z4686 u62 62) u126 126),Z547,Z547⟩,⟨(R u29 Z1469 29),(R Z5347 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,Z7369,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z7762,(R u1 Z91 1)⟩,⟨(R Z906 u20 20),(R (R Z4892 u62 62) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1733,(R (R Z5623 u62 62) u126 126),Z1733,Z1733⟩,⟨Z2574,Z6524,Z2574,Z2574⟩⟩,⟨⟨Z286,Z3866,Z286,Z286⟩,⟨Z1121,Z5066,Z1121,Z1121⟩,⟨Z1969,Z5939,Z1969,Z1969⟩,⟨(R u87 Z2828 87),(R (R Z6791 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z471,(R (R (R Z4306 u20 20) u62 62) u126 126),Z471,Z471⟩,⟨Z1376,Z5213,Z1376,Z1376⟩,⟨(R Z2188 u108 108),Z6116,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3093 124),Z6996,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z567,Z4750,Z567,Z567⟩,⟨(R u93 Z1494 93),(R (R Z5377 u20 20) u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3375,(R (R Z7421 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z957 u20 20) u23 23),(R Z4937 u20 20),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5673,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2612 113),Z6572,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3999,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5092 u100 100),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u39 Z1995 39),Z5986,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6846,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z500,(R Z4475 u100 100),Z500,Z500⟩,⟨Z1409,(R (R Z5256 u62 62) u126 126),Z1409,Z1409⟩,⟨(R Z2236 u108 108),Z6184,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3232,Z7129,Z3232,Z3232⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4773,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z5436,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6368,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3452,(R (R Z7444 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3462,(R (R Z7452 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z618,(R Z4784 u20 20),Z618,Z618⟩,⟨(R u29 Z1554 29),Z5443,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z6384,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z159,Z3729,Z159,Z159⟩,⟨(R u87 Z968 87),(R Z4943 u20 20),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u44 Z1820 44),(R (R Z5691 u62 62) u126 126),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2617 113),Z6584,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4016,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R (R Z1224 u20 20) u23 23) u56 56),Z5115,(R (R (R Z1224 u20 20) u23 23) u56 56),(R (R (R Z1224 u20 20) u23 23) u56 56)⟩,⟨(R u39 Z2003 39),Z5996,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2921 113),Z6852,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z505,(R Z4515 u100 100),Z505,Z505⟩,⟨Z1414,Z5267,Z1414,Z1414⟩,⟨(R u44 Z2243 44),Z6198,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3259,Z7146,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,(R (R Z7487 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z720 u80 80),Z4806,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1606,(R (R Z5479 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z6428,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3783,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1036 u88 88),Z4990,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 Z1836 44),(R (R Z5745 u62 62) u126 126),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2682 49),Z6656,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z369,(R (R Z4113 u62 62) u126 126),Z369,Z369⟩,⟨Z1327,(R (R Z5146 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2083,(R (R Z6042 u16 16) u80 80),Z2083,Z2083⟩,⟨(R Z2997 u126 126),(R (R Z6902 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z531,(R (R (R Z4583 u62 62) u100 100) u126 126),Z531,Z531⟩,⟨Z1451,(R Z5315 u20 20),Z1451,Z1451⟩,⟨(R u109 Z2314 109),Z6270,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3309 124),Z7259,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,Z7688,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4852,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5606 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2548,(R Z6474 u88 88),Z2548,Z2548⟩⟩,⟨⟨Z263,Z3843,Z263,Z263⟩,⟨Z1095,Z5041,Z1095,Z1095⟩,⟨(R Z1946 u46 46),(R (R Z5841 u62 62) u126 126),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2776 120),Z6763,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4250,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,(R Z5197 u20 20),Z1354,Z1354⟩,⟨Z2156,Z6082,Z2156,Z2156⟩,⟨Z3041,Z6954,Z3041,Z3041⟩⟩,⟨⟨Z555,(R (R Z4730 u62 62) u126 126),Z555,Z555⟩,⟨(R u29 Z1483 29),(R (R (R Z5361 u20 20) u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3339,(R (R Z7400 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,Z7790,(R u1 Z102 1)⟩,⟨Z923,Z4909,Z923,Z923⟩,⟨Z1755,(R (R Z5641 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z6540,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z291,Z3882,Z291,Z291⟩,⟨(R Z1143 u88 88),(R Z5075 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1975,Z5962,Z1975,Z1975⟩,⟨(R u120 Z2871 120),(R Z6819 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z483,(R Z4330 u100 100),Z483,Z483⟩,⟨Z1384,(R Z5237 u100 100),Z1384,Z1384⟩,⟨(R u44 Z2199 44),Z6134,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7038 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u44 Z575 44),Z4756,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1499 93),(R Z5397 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),(R (R Z6346 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3395,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R (R Z7457 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4789 u20 20) u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5452 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2496 49),Z6392,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3739,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z980 87),(R (R (R Z4950 u20 20) u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1824,(R (R Z5707 u62 62) u126 126),Z1824,Z1824⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6594,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4043 u62 62) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u93 Z1281 93),Z5122,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2034 39),Z6008,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2942,Z6857,Z2942,Z2942⟩⟩,⟨⟨Z509,(R (R Z4545 u62 62) u126 126),Z509,Z509⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R (R Z5275 u62 62) u100 100) u126 126),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2249 44),Z6216,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3264,(R (R Z7191 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,Z7538,(R u1 Z38 1)⟩,⟨(R Z746 u16 16),Z4827,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1627 u16 16),(R (R Z5497 u62 62) u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2521 113),Z6438,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3797,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1040 u88 88),Z5001,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5760 u100 100),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2731,Z6676,Z2731,Z2731⟩⟩,⟨⟨(R Z377 u16 16),(R Z4151 u100 100),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1335,(R (R (R Z5155 u62 62) u100 100) u126 126),Z1335,Z1335⟩,⟨Z2107,(R Z6054 u88 88),Z2107,Z2107⟩,⟨Z3018,(R (R Z6933 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z539,(R (R Z4615 u62 62) u126 126),Z539,Z539⟩,⟨(R u124 Z1455 124),(R Z5322 u20 20),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2318 109),Z6282,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,(R (R Z7298 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,Z7699,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4861 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5611 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),Z6494,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z275,Z3852,Z275,Z275⟩,⟨Z1101,(R Z5057 u20 20),Z1101,Z1101⟩,⟨Z1956,(R (R Z5862 u62 62) u126 126),Z1956,Z1956⟩,⟨(R u39 Z2804 39),(R (R Z6779 u16 16) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4262 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,(R Z5203 u20 20),Z1358,Z1358⟩,⟨Z2180,Z6092,Z2180,Z2180⟩,⟨(R u124 Z3080 124),Z6970,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z559,(R Z4735 u20 20),Z559,Z559⟩,⟨(R u93 Z1487 93),(R Z5367 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,(R (R Z6318 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3353,(R (R Z7405 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,Z7816,(R u65 Z115 65)⟩,⟨Z929,Z4915,Z929,Z929⟩,⟨(R Z1761 u100 100),Z5657,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2589 49),Z6552,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z295,Z3886,Z295,Z295⟩,⟨(R Z1147 u88 88),(R Z5079 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1983 39),(R (R Z5972 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2878 120),Z6829,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z491,(R (R Z4362 u62 62) u126 126),Z491,Z491⟩,⟨Z1394,(R (R Z5245 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2209,Z6156,Z2209,Z2209⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7073 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u44 Z585 44),Z4761,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1503 29),(R Z5407 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2424 109),(R Z6354 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3417,(R (R Z7434 u16 16) u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R (R Z7466 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z671,(R Z4794 u20 20),Z671,Z671⟩,⟨(R u93 Z1582 93),Z5457,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2506 113),(R Z6402 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z173,Z3759,Z173,Z173⟩,⟨Z1019,Z4959,Z1019,Z1019⟩,⟨Z1828,Z5719,Z1828,Z1828⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6610,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z354,(R Z4058 u20 20),Z354,Z354⟩,⟨(R u93 Z1293 93),Z5129,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,Z6016,Z2041,Z2041⟩,⟨(R Z2970 u60 60),Z6873,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z513,Z4550,Z513,Z513⟩,⟨(R u124 Z1443 124),(R (R Z5296 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2257 44),(R (R Z6236 u16 16) u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R Z7196 u16 16) u80 80),(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z3290 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R Z7635 u88 88),(R u1 Z42 1)⟩,⟨Z768,(R (R Z4836 u62 62) u126 126),Z768,Z768⟩,⟨(R Z1632 u16 16),Z5589,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2525 49),(R Z6454 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3811,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1051 29),Z5011,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1920 u103 103),(R (R (R Z5781 u62 62) u100 100) u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2757 u56 56),Z6721,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z383,Z4196,Z383,Z383⟩,⟨Z1344,Z5164,Z1344,Z1344⟩,⟨(R u109 Z2121 109),Z6064,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3028 124),(R (R Z6937 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z544,(R (R Z4666 u62 62) u126 126),Z544,Z544⟩,⟨(R u124 Z1459 124),(R (R Z5342 u20 20) u100 100),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2322 109),(R (R Z6295 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,Z7344,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3618,Z7740,Z88⟩,⟨Z901,Z4875,Z901,Z901⟩,⟨Z1725,Z5618,Z1725,Z1725⟩,⟨(R u113 Z2556 113),Z6502,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z282,Z3856,Z282,Z282⟩,⟨Z1111,Z5062,Z1111,Z1111⟩,⟨Z1963,(R Z5907 u88 88),Z1963,Z1963⟩,⟨(R u120 Z2818 120),(R (R Z6784 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z460,(R Z4270 u20 20),Z460,Z460⟩,⟨Z1368,Z5210,Z1368,Z1368⟩,⟨(R Z2185 u108 108),Z6108,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3087 124),Z6991,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z563,Z4742,Z563,Z563⟩,⟨(R u93 Z1491 93),(R (R Z5373 u20 20) u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3361,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3680,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z933,Z4922,Z933,Z933⟩,⟨(R u39 Z1770 39),(R Z5663 u100 100),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2603 113),Z6560,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z299,Z3975,Z299,Z299⟩,⟨(R (R u87 Z1195 87) u88 88),Z5089,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u39 Z1990 39),Z5980,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6840,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z497,(R (R Z4462 u62 62) u126 126),Z497,Z497⟩,⟨Z1406,Z5249,Z1406,Z1406⟩,⟨Z2233,Z6178,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7081 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z599,Z4769,Z599,Z599⟩,⟨(R u93 Z1527 93),Z5432,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u46 46),Z6362,(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,⟨Z3433,(R (R Z7439 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,(R (R Z7478 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4801,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1592 93),(R Z5464 u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2510 113),Z6416,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z181,Z3764,Z181,Z181⟩,⟨Z1029,Z4982,Z1029,Z1029⟩,⟨(R u44 Z1832 44),(R (R Z5736 u62 62) u126 126),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6620,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z360,Z4079,Z360,Z360⟩,⟨Z1310,Z5137,Z1310,Z1310⟩,⟨(R u120 Z2070 120),Z6024,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 Z2986 124),(R (R Z6886 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z522,(R Z4555 u100 100),Z522,Z522⟩,⟨Z1447,(R (R Z5305 u62 62) u126 126),Z1447,Z1447⟩,⟨(R (R u44 Z2268 44) u60 60),Z6254,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u120 Z3298 120),Z7209,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨Z61,Z3575,(R Z7651 u88 88),Z61⟩,⟨(R Z774 u80 80),Z4842,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5597,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R Z6462 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z3817,Z247,Z247⟩,⟨(R u93 Z1077 93),(R (R (R Z5019 u62 62) u100 100) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,(R (R Z5805 u62 62) u126 126),Z1937,Z1937⟩,⟨(R u120 Z2764 120),Z6747,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z402 u88 88),Z4219,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1349,(R (R Z5181 u62 62) u126 126),Z1349,Z1349⟩,⟨(R u44 Z2139 44),Z6072,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z3032 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z548,(R (R Z4687 u62 62) u126 126),Z548,Z548⟩,⟨(R u29 Z1470 29),(R (R (R Z5350 u20 20) u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3332,Z7376,Z3332,Z3332⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,Z7770,(R u1 Z92 1)⟩,⟨(R Z907 u20 20),(R (R Z4896 u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1734,Z5624,Z1734,Z1734⟩,⟨Z2575,Z6528,Z2575,Z2575⟩⟩,⟨⟨Z287,Z3868,Z287,Z287⟩,⟨Z1127,Z5067,Z1127,Z1127⟩,⟨Z1971,Z5954,Z1971,Z1971⟩,⟨(R u87 Z2831 87),(R (R Z6792 u16 16) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z472,(R (R (R Z4307 u20 20) u62 62) u126 126),Z472,Z472⟩,⟨Z1380,Z5215,Z1380,Z1380⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨(R u124 Z3096 124),Z7003,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z568,Z4751,Z568,Z568⟩,⟨(R u93 Z1495 93),(R (R (R (R Z5380 u20 20) u62 62) u100 100) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6341 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3378,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z958 u20 20) u23 23),(R Z4939 u20 20),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5674,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2613 113),Z6578,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u39 Z315 39),Z4006,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5093,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u39 Z1996 39),Z5988,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2893,Z6847,Z2893,Z2893⟩⟩,⟨⟨Z501,(R (R Z4505 u62 62) u126 126),Z501,Z501⟩,⟨Z1410,Z5257,Z1410,Z1410⟩,⟨(R Z2237 u108 108),(R Z6188 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3234,Z7131,Z3234,Z3234⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4775,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),Z5437,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6378,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3454,(R (R Z7445 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33623 ok33623)
